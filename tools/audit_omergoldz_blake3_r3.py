#!/usr/bin/env python3
"""
audit_omergoldz_blake3_r3.py — Independent verification and defensive-theorem gap audit
of @omergoldz's 129-byte real-IV full collision on 3-round BLAKE3
(https://x.com/omergoldz/status/2133592917159629282, 2026-12-17).

Checks:
  1. Official 7-round BLAKE3 empty-message KAT (sanity check of the reference code).
  2. Exact 3-round BLAKE3 collision of (m1, m2): full 512-bit state collision on Block 1
     (flags=0) and full 256-bit digest collision on the complete 129-byte messages.
  3. Exact Lipmaa-Moriai xdp^+ weight of Block 1 under the exact ((a+b)+m) grouping
     used by tools/blake3_arx_sat.py, compared against the exact signed-modular tail cost.
  4. Mechanical check against D3 (output fold), D6 (b3Diag + fold coupled-pair law),
     Spec.H3 (1-block domain), and all 81 BLAKE rows in datasets/drat_receipts.tsv.
  5. Behavior when extended to 3.5r (Block 1) and 4..7 full rounds.
"""
import os
import struct
import sys

M1_HEX = (
    "bca95512495a58bc1300fd19495a58bc"
    "00000000000000000000000000000000"
    "00000000000000000000000000000000"
    "00000000000000000000000000000000"
    "b42045f6873f1776290682afe5459481"
    "71e61cba2f0d5037b83e7ff646db4823"
    "177ed087c2c23bcfc9c8fcd7a65d59ec"
    "cb8140fb07fdf245f149ba8304fc24e8"
    "00"
)
M2_HEX = (
    "bca95512495a58bc1300fd19495a58bc"
    "00000000000000000000000000000000"
    "00000000000000000000000000000000"
    "00000000000000000000000000000000"
    "b42045f6873f1776f92352cde545a4a3"
    "71e61cba2f0d5037b83e7ff646db4823"
    "177ed087c2c23bcfc9c8fcd7a65d89ce"
    "cb8140fb37dff245f149ba8304fc24e8"
    "00"
)

IV = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
]
MSG_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
G_COL = [(0, 4, 8, 12, 0, 1), (1, 5, 9, 13, 2, 3), (2, 6, 10, 14, 4, 5), (3, 7, 11, 15, 6, 7)]
G_DIAG = [(0, 5, 10, 15, 8, 9), (1, 6, 11, 12, 10, 11), (2, 7, 8, 13, 12, 13), (3, 4, 9, 14, 14, 15)]
CHUNK_START, CHUNK_END, ROOT = 1, 2, 8
M32 = 0xFFFFFFFF


def rotr32(x, n):
    return ((x >> n) | ((x << (32 - n)) & M32)) & M32


def permute(m):
    return [m[i] for i in MSG_PERM]


def g_fn(s, a, b, c, d, mx, my):
    s[a] = (s[a] + s[b] + mx) & M32
    s[d] = rotr32(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & M32
    s[b] = rotr32(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + my) & M32
    s[d] = rotr32(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & M32
    s[b] = rotr32(s[b] ^ s[c], 7)


def compress_state(cv, block_bytes, counter, blen, flags, rounds):
    m = list(struct.unpack("<16I", block_bytes))
    s = list(cv) + IV[:4] + [counter & M32, (counter >> 32) & M32, blen, flags]
    for r in range(rounds):
        for a, b, c, d, ix, iy in G_COL:
            g_fn(s, a, b, c, d, m[ix], m[iy])
        for a, b, c, d, ix, iy in G_DIAG:
            g_fn(s, a, b, c, d, m[ix], m[iy])
        if r + 1 < rounds:
            m = permute(m)
    return s


def blake3_single_chunk(msg, rounds):
    assert len(msg) <= 1024
    cv = list(IV)
    if len(msg) == 0:
        s = compress_state(cv, b"\x00" * 64, 0, 0, CHUNK_START | CHUNK_END | ROOT, rounds)
        return struct.pack("<8I", *[s[i] ^ s[i + 8] for i in range(8)])
    nblocks = (len(msg) + 63) // 64
    for bi in range(nblocks):
        chunk = msg[bi * 64 : (bi + 1) * 64]
        blen = len(chunk)
        padded = chunk + b"\x00" * (64 - blen)
        flags = (CHUNK_START if bi == 0 else 0) | ((CHUNK_END | ROOT) if bi == nblocks - 1 else 0)
        s = compress_state(cv, padded, 0, blen, flags, rounds)
        cv = [s[i] ^ s[i + 8] for i in range(8)]
    return struct.pack("<8I", *cv)


def xdp_weight(alpha, beta, gamma):
    """Exact Lipmaa-Moriai xdp^+ weight matching tools/blake3_arx_sat.py:add_xdp."""
    if (alpha ^ beta ^ gamma) & 1:
        raise ValueError("infeasible bit-0 parity")
    eq = (~(alpha ^ beta) & ~(alpha ^ gamma)) & M32
    if ((eq << 1) & (alpha ^ beta ^ gamma ^ (alpha << 1))) & M32 != 0:
        raise ValueError("infeasible Lipmaa-Moriai carry")
    return bin((~eq) & 0x7FFFFFFF).count("1")


def d6_g_ok(ab_i, cd_i, m, ab_o, cd_o):
    """Exact Lean D6 gOk predicate from proofs/Frontier.lean."""
    if m == 1:
        return True
    if ab_i == 0 and cd_i == 0:
        return ab_o == 0 and cd_o == 0
    if ab_o == 0 and cd_o == 0:
        return ab_i == 0 and cd_i == 0
    if ab_i == 0 and ab_o == 0:
        return cd_i == 0 and cd_o == 0
    if cd_i == 0 and cd_o == 0:
        return ab_i == 0 and ab_o == 0
    if ab_i == 0 and cd_o == 0:
        return cd_i == 0 and ab_o == 0
    return True


def d6_diag_fold_ok(pat):
    ab_li, cd_li, ab_ri, cd_ri, ml, mr, ab_lo, cd_lo, ab_ro, cd_ro = pat
    fold_ok = (ab_lo == cd_ro) and (cd_lo == ab_ro)
    return fold_ok and d6_g_ok(ab_li, cd_li, ml, ab_lo, cd_lo) and d6_g_ok(ab_ri, cd_ri, mr, ab_ro, cd_ro)


def main():
    # 1. Standard 7-round KAT
    kat = blake3_single_chunk(b"", rounds=7).hex()
    assert kat == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262", kat

    m1 = bytes.fromhex(M1_HEX)
    m2 = bytes.fromhex(M2_HEX)
    assert len(m1) == 129 and len(m2) == 129 and m1 != m2
    assert m1[:64] == m2[:64] and m1[128:] == m2[128:]

    # 2. Verify 3-round BLAKE3 collision
    d1 = blake3_single_chunk(m1, rounds=3)
    d2 = blake3_single_chunk(m2, rounds=3)
    assert d1 == d2, (d1.hex(), d2.hex())
    d1_128 = blake3_single_chunk(m1[:128], rounds=3)
    d2_128 = blake3_single_chunk(m2[:128], rounds=3)
    assert d1_128 != d2_128

    s0 = compress_state(IV, m1[:64], 0, 64, CHUNK_START, rounds=3)
    cv1 = [s0[i] ^ s0[i + 8] for i in range(8)]
    s1_end = compress_state(cv1, m1[64:128], 0, 64, 0, rounds=3)
    s2_end = compress_state(cv1, m2[64:128], 0, 64, 0, rounds=3)
    assert s1_end == s2_end, "Expected full 512-bit state collision on Block 1"

    print("1. VERIFICATION")
    print(f"   7-round BLAKE3('') KAT : OK ({kat[:16]}...)")
    print(f"   len(m1) = len(m2)      : {len(m1)} bytes (3 blocks: 64B + 64B + 1B 0x00)")
    print(f"   Block 0 identical      : True (m0[0..3] nonzero; q1 - q0 = {struct.unpack('<Q', m1[8:16])[0] - struct.unpack('<Q', m1[:8])[0]:,})")
    print(f"   Block 1 full 512b coll : True (flags=0, cv1={struct.pack('<8I', *cv1).hex()[:16]}...)")
    print(f"   3-round BLAKE3 digest  : {d1.hex()} (EXACT COLLISION)")
    print(f"   128B prefix collides   : False (Block 1 needs flags=0, not flags=10)")

    # 3. Trace Block 1 exact xdp^+ weights (matching blake3_arx_sat.py's (a+b)+m grouping)
    w1 = list(struct.unpack("<16I", m1[64:128]))
    w2 = list(struct.unpack("<16I", m2[64:128]))
    active_words = {i for i in range(16) if w1[i] != w2[i]}
    assert active_words == {2, 3, 11, 13}

    s1 = list(cv1) + IV[:4] + [0, 0, 64, 0]
    s2 = list(cv1) + IV[:4] + [0, 0, 64, 0]
    mw1, mw2 = list(w1), list(w2)

    def xdp3_weight(da, db, dm, dz):
        """Exact 9-state bit-serial DP for -log2(xdp3^+(da, db, dm -> dz)) on (a + b + m) mod 2^32."""
        import math
        dp = {(0, 0): 1.0}  # carry state (c1, c2) in {0,1,2}^2
        for bit in range(32):
            ba, bb, bm, bz = (da >> bit) & 1, (db >> bit) & 1, (dm >> bit) & 1, (dz >> bit) & 1
            ndp = {}
            for (c1, c2), cnt in dp.items():
                if ((c1 ^ c2) & 1) != (ba ^ bb ^ bm ^ bz):
                    continue
                for a in (0, 1):
                    for b in (0, 1):
                        for m in (0, 1):
                            nc1 = (a + b + m + c1) >> 1
                            nc2 = ((a ^ ba) + (b ^ bb) + (m ^ bm) + c2) >> 1
                            key = (nc1, nc2)
                            ndp[key] = ndp.get(key, 0.0) + cnt / 8.0
            dp = ndp
            if not dp:
                return float("inf")
        p = sum(dp.values())
        return -math.log2(p)

    def step_add(x1, x2, y1, y2):
        z1, z2 = (x1 + y1) & M32, (x2 + y2) & M32
        return z1, z2, xdp_weight(x1 ^ x2, y1 ^ y2, z1 ^ z2)

    half_w = {}
    half_w3 = {}
    print("\n2. BLOCK 1 HALF-ROUND ANATOMY & EXACT xdp^+ WEIGHT ((a+b)+m split vs exact 3-input xdp3^+)")
    for r in range(3):
        for hname, calls in [(f"R{r}_Col", G_COL), (f"R{r}_Diag", G_DIAG)]:
            if hname == "R2_Diag":
                r2_pre1, r2_pre2 = list(s1), list(s2)
                r2_m1, r2_m2 = list(mw1), list(mw2)
            tot = 0
            tot3 = 0.0
            act_g = []
            for gi, (a, b, c, d, ix, iy) in enumerate(calls):
                da0, db0, dm0 = s1[a] ^ s2[a], s1[b] ^ s2[b], mw1[ix] ^ mw2[ix]
                t1, t2, e1 = step_add(s1[a], s2[a], s1[b], s2[b])
                s1[a], s2[a], e2 = step_add(t1, t2, mw1[ix], mw2[ix])
                w3_1 = xdp3_weight(da0, db0, dm0, s1[a] ^ s2[a])
                s1[d], s2[d] = rotr32(s1[d] ^ s1[a], 16), rotr32(s2[d] ^ s2[a], 16)
                s1[c], s2[c], e3 = step_add(s1[c], s2[c], s1[d], s2[d])
                s1[b], s2[b] = rotr32(s1[b] ^ s1[c], 12), rotr32(s2[b] ^ s2[c], 12)
                da1, db1, dm1 = s1[a] ^ s2[a], s1[b] ^ s2[b], mw1[iy] ^ mw2[iy]
                t1, t2, e4 = step_add(s1[a], s2[a], s1[b], s2[b])
                s1[a], s2[a], e5 = step_add(t1, t2, mw1[iy], mw2[iy])
                w3_2 = xdp3_weight(da1, db1, dm1, s1[a] ^ s2[a])
                s1[d], s2[d] = rotr32(s1[d] ^ s1[a], 8), rotr32(s2[d] ^ s2[a], 8)
                s1[c], s2[c], e6 = step_add(s1[c], s2[c], s1[d], s2[d])
                s1[b], s2[b] = rotr32(s1[b] ^ s1[c], 7), rotr32(s2[b] ^ s2[c], 7)
                gw = e1 + e2 + e3 + e4 + e5 + e6
                tot += gw
                tot3 += w3_1 + e3 + w3_2 + e6
                if gw > 0:
                    gidx = gi + (4 if "Diag" in hname else 0)
                    act_g.append(f"G_{gidx}(W={gw})")
            half_w[hname] = tot
            half_w3[hname] = tot3
            act_words_out = [i for i in range(16) if s1[i] != s2[i]]
            print(f"   {hname:7s}: W_split={tot:3d} (xdp3={tot3:6.2f}) | active: {', '.join(act_g):35s} | out ({len(act_words_out)}): {act_words_out}")
        if r < 2:
            mw1, mw2 = permute(mw1), permute(mw2)

    w_r0 = half_w["R0_Col"] + half_w["R0_Diag"]
    w_r1 = half_w["R1_Col"] + half_w["R1_Diag"]
    w_r2 = half_w["R2_Col"] + half_w["R2_Diag"]
    w_r12 = w_r1 + w_r2
    w_tot = w_r0 + w_r12
    w3_tot = sum(half_w3.values())
    assert (w_r0, w_r1, w_r2, w_r12, w_tot) == (485, 374, 51, 425, 910)
    assert abs(w3_tot - 705.60) < 0.02 and abs(half_w3["R2_Diag"] - 6.0) < 1e-9
    print(f"   TOTALS : W_split(R0)={w_r0}, W_split(R1)={w_r1}, W_split(R2)={w_r2}, W_split(R1+R2)={w_r12}, W_split_total={w_tot}")
    print(f"   EXACT  : 9-state xdp3^+ derived live = {w3_tot:.2f}b (split overcounts by +{w_tot - w3_tot:.2f}b; R2_Diag={half_w3['R2_Diag']:.2f}b vs 12.00b).")
    print("            Random-state Monte Carlo (@0xplemonade, issue #15): R2=2^-11.37, R1_Diag=2^-37.6 (combined ~49b, 95% CI 47.1-52.0b; NAF sum=52.21b).")

    # 4. Mechanical audit against D3, D6, Spec.H3, and all 81 BLAKE DRAT receipts
    def pnz(sa, sb, i, j):
        return int(sa[i] != sb[i] or sa[j] != sb[j])

    pat46 = (
        pnz(r2_pre1, r2_pre2, 0, 5), pnz(r2_pre1, r2_pre2, 10, 15),
        pnz(r2_pre1, r2_pre2, 2, 7), pnz(r2_pre1, r2_pre2, 8, 13),
        int(r2_m1[8] != r2_m2[8] or r2_m1[9] != r2_m2[9]),
        int(r2_m1[12] != r2_m2[12] or r2_m1[13] != r2_m2[13]),
        pnz(s1, s2, 0, 5), pnz(s1, s2, 10, 15),
        pnz(s1, s2, 2, 7), pnz(s1, s2, 8, 13),
    )
    pat57 = (
        pnz(r2_pre1, r2_pre2, 1, 6), pnz(r2_pre1, r2_pre2, 11, 12),
        pnz(r2_pre1, r2_pre2, 3, 4), pnz(r2_pre1, r2_pre2, 9, 14),
        int(r2_m1[10] != r2_m2[10] or r2_m1[11] != r2_m2[11]),
        int(r2_m1[14] != r2_m2[14] or r2_m1[15] != r2_m2[15]),
        pnz(s1, s2, 1, 6), pnz(s1, s2, 11, 12),
        pnz(s1, s2, 3, 4), pnz(s1, s2, 9, 14),
    )
    assert pat46 == (0, 0, 1, 0, 0, 1, 0, 0, 0, 0)
    assert pat57 == (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    assert d6_diag_fold_ok(pat46) and d6_diag_fold_ok(pat57)

    print("\n3. DEFENSIVE THEOREM AUDIT")
    print("   Spec.H3 (1-block <=64B) : OUTSIDE DOMAIN (collision is 129B / 3 blocks, Block 1 flags=0)")
    print("   D3 (output fold)        : SATISFIED (0 contradictions; full 512b state is equal)")
    print(f"   D6 (b3Diag + fold)      : SATISFIED (0 contradictions; (G4,G6)={pat46} has mR=1, (G5,G7)=all-zero)")

    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    tsv_path = os.path.join(repo_root, "datasets", "drat_receipts.tsv")
    b3_count = 0
    b2_count = 0
    micro_count = 0
    r4_other_count = 0
    hatch_counts = {"msb_only": 0, "word_subset": 0, "weight_cap": 0, "hr5_only": 0}
    with open(tsv_path) as f:
        for line in f:
            if "BLAKE" not in line.upper():
                continue
            parts = line.strip().split("\t")
            target, name, status, ver, sec, cmd = parts[:6]
            if "BLAKE2" in target.upper():
                b2_count += 1
                continue
            if "blake3_arx_sat.py" not in cmd:
                r4_other_count += 1
                continue
            b3_count += 1
            if "--g-audit" in cmd:
                micro_count += 1
                continue
            hit = False
            if "--msb-only" in cmd:
                hatch_counts["msb_only"] += 1
                hit = True
            if "--active-words" in cmd or "--words" in cmd:
                flag = "--active-words" if "--active-words" in cmd else "--words"
                aw = set(int(x) for x in cmd.split(flag)[1].strip().split()[0].split(","))
                if not active_words.issubset(aw):
                    hatch_counts["word_subset"] += 1
                    hit = True
            if "--half-rounds 5" in cmd:
                hatch_counts["hr5_only"] += 1
                hit = True
            if "--max-w" in cmd:
                mw = int(cmd.split("--max-w")[1].strip().split()[0])
                actual_w = w_r12 if "--free-r0" in cmd else w_tot
                if mw >= 0 and actual_w > mw:
                    hatch_counts["weight_cap"] += 1
                    hit = True
            assert hit, f"UNEXPLAINED CONTRADICTION on receipt {name}: {cmd}"

    print(f"   DRAT receipts checked   : {b3_count} BLAKE3-r3 xdp + {b2_count} BLAKE2s ({micro_count} micro-audits; {r4_other_count} Rung-2/3/4r+ receipts audited separately), 0 contradictions")
    print(f"   Escape hatches hit      : weight_cap={hatch_counts['weight_cap']}, word_subset={hatch_counts['word_subset']}, msb_only={hatch_counts['msb_only']}, hr5_only={hatch_counts['hr5_only']}")

    # 5. Higher round counts
    print("\n4. HIGHER-ROUND MARGIN ON THIS EXACT PAIR")
    for nr in (3, 4, 5, 6, 7):
        h1 = blake3_single_chunk(m1, rounds=nr)
        h2 = blake3_single_chunk(m2, rounds=nr)
        hw = sum(bin(a ^ b).count("1") for a, b in zip(h1, h2))
        print(f"   {nr}-round BLAKE3 full digest XOR hw = {hw:3d}/256")


if __name__ == "__main__":
    main()
