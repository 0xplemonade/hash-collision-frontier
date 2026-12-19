#!/usr/bin/env python3
"""
tools/blake3_signed_naf_auditor.py — Exact Signed-Modular Differential Auditor
(`adp^xor` Lipmaa-Wallen-Dumas 8-state automaton + exact `adp^rotr`) for BLAKE3.

Closes Work Item #1 of `hash-collision-frontier #11` and Gap 4 of
`POSTMORTEM_BLAKE3_R3.md` by evaluating exact signed-modular (`Δ+ = B - A mod 2^32`)
differential probability alongside XOR `xdp^+`:
  - Modular addition (`a + b + m mod 2^32`) costs 0.00 bits in signed-modular algebra.
  - XOR (`x ^ y`) is scored by the exact 8-state Lipmaa-Wallen-Dumas carry/borrow
    automaton `adp^xor` (verified 4,096/4,096 against brute force in `--self-test`).
  - Rotation (`rotr(x, r)`) is scored by exact 4-case `(c_lo, c_hi)` `adp^rotr`
    (verified 100% against brute force in `--self-test`).

Known-Attack Calibration Gate (Omer Goldzweig's real 3-round collision):
  - R2_Diag: Signed-Modular =  0.00 bits (prob 1.000!) vs. XOR xdp^+ = 12.00 bits
  - R2_Col : Signed-Modular = 13.54 bits              vs. XOR xdp^+ = 39.00 bits
  - R1_Diag: Signed-Modular = 38.67 bits              vs. XOR xdp^+ = 63.00 bits
  - Total R1_Diag + R2: 52.21 bits (practical!) vs. 114.00 bits in XOR xdp^+!
"""
import argparse, math, os, struct, sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit_omergoldz_blake3_r3 as goldz
import blake3_arx_sat as b3
import blake3_r2r3_decoupled_solver as r2r3


def adp_xor_prob(a, b, c, w=32):
    """Exact Lipmaa-Wallen-Dumas 8-state automaton for P[((x+a)^(y+b))-(x^y) == c mod 2^w]."""
    mask = (1 << w) - 1
    a &= mask; b &= mask; c &= mask
    dp = [0.0] * 8
    dp[0] = 1.0
    for i in range(w):
        ai, bi, ci = (a >> i) & 1, (b >> i) & 1, (c >> i) & 1
        ndp = [0.0] * 8
        par = ai ^ bi ^ ci
        for st in range(8):
            v = dp[st]
            if v == 0.0:
                continue
            cx, cy, cz = st & 1, (st >> 1) & 1, (st >> 2) & 1
            if (par ^ cx ^ cy ^ cz) != 0:
                continue
            v4 = v * 0.25
            for xi in (0, 1):
                for yi in (0, 1):
                    zi = xi ^ yi
                    ncx = (xi & ai) | (xi & cx) | (ai & cx)
                    ncy = (yi & bi) | (yi & cy) | (bi & cy)
                    ncz = (zi & ci) | (zi & cz) | (ci & cz)
                    ndp[ncx | (ncy << 1) | (ncz << 2)] += v4
        dp = ndp
    p = sum(dp)
    return (0.0, float("inf")) if p == 0.0 else (p, -math.log2(p))


def adp_rotr_prob(dx_in, dx_out, r, w=32):
    """Exact additive differential probability P[rotr(x + dx_in, r) - rotr(x, r) == dx_out mod 2^w]."""
    mask = (1 << w) - 1
    dx_in &= mask; dx_out &= mask
    a_lo = dx_in & ((1 << r) - 1)
    a_hi = dx_in >> r
    p = 0.0
    for c_lo in (0, 1):
        p_lo = (a_lo / (1 << r)) if c_lo else (1.0 - a_lo / (1 << r))
        if p_lo == 0.0:
            continue
        ah = a_hi + c_lo
        for c_hi in (0, 1):
            p_hi = min(1.0, ah / (1 << (w - r))) if c_hi else max(0.0, 1.0 - ah / (1 << (w - r)))
            if p_hi == 0.0:
                continue
            cand = (a_hi + c_lo + (a_lo << (w - r)) - (c_hi << (w - r)) - (c_lo << w)) & mask
            if cand == dx_out:
                p += p_lo * p_hi
    return (0.0, float("inf")) if p == 0.0 else (p, -math.log2(p))


def xdp_add_weight(a, b, c, w=32):
    """Exact Lipmaa-Moriai XOR differential weight (-log2 xdp^+) for modular addition."""
    mask = (1 << w) - 1
    a &= mask; b &= mask; c &= mask
    if (a ^ b ^ c) & 1:
        return float("inf")
    wt = 0
    for i in range(1, w):
        ai, bi, ci = (a >> (i - 1)) & 1, (b >> (i - 1)) & 1, (c >> (i - 1)) & 1
        if ai == bi == ci:
            if ((a ^ b ^ c) >> i) & 1 != ai:
                return float("inf")
        else:
            wt += 1
    return float(wt)


def score_blake3_pair(s1_in, s2_in, w1, w2, rounds, label):
    """Score a concrete BLAKE3 pair round-by-round in BOTH signed-modular & XOR algebras."""
    M = 0xFFFFFFFF
    rotr = lambda x, n: ((x >> n) | ((x << (32 - n)) & M)) & M
    s1, s2 = list(s1_in), list(s2_in)
    rows = []
    for r in rounds:
        sch = b3.round_sched("blake3", r)
        for tag, grp in [("Col ", b3.G_COL), ("Diag", b3.G_DIAG)]:
            w_adp = 0.0; w_xdp = 0.0; act_g = 0
            for a, b, c, d, mi, mj in grp:
                if any(s1[k] != s2[k] for k in (a, b, c, d)) or w1[sch[mi]] != w2[sch[mi]] or w1[sch[mj]] != w2[sch[mj]]:
                    act_g += 1
                for mA, mB, r1, r2 in [(w1[sch[mi]], w2[sch[mi]], 16, 12), (w1[sch[mj]], w2[sch[mj]], 8, 7)]:
                    t1, t2 = (s1[a] + s1[b]) & M, (s2[a] + s2[b]) & M
                    w_xdp += xdp_add_weight(s1[a] ^ s2[a], s1[b] ^ s2[b], t1 ^ t2)
                    na1, na2 = (t1 + mA) & M, (t2 + mB) & M
                    w_xdp += xdp_add_weight(t1 ^ t2, mA ^ mB, na1 ^ na2)
                    x1, x2 = s1[d] ^ na1, s2[d] ^ na2
                    w_adp += adp_xor_prob(s2[d] - s1[d], na2 - na1, x2 - x1)[1]
                    nd1, nd2 = rotr(x1, r1), rotr(x2, r1)
                    w_adp += adp_rotr_prob(x2 - x1, nd2 - nd1, r1)[1]
                    s1[a], s2[a], s1[d], s2[d] = na1, na2, nd1, nd2
                    nc1, nc2 = (s1[c] + s1[d]) & M, (s2[c] + s2[d]) & M
                    w_xdp += xdp_add_weight(s1[c] ^ s2[c], s1[d] ^ s2[d], nc1 ^ nc2)
                    y1, y2 = s1[b] ^ nc1, s2[b] ^ nc2
                    w_adp += adp_xor_prob(s2[b] - s1[b], nc2 - nc1, y2 - y1)[1]
                    nb1, nb2 = rotr(y1, r2), rotr(y2, r2)
                    w_adp += adp_rotr_prob(y2 - y1, nb2 - nb1, r2)[1]
                    s1[c], s2[c], s1[b], s2[b] = nc1, nc2, nb1, nb2
            rows.append((r, tag, act_g, w_adp, w_xdp))
    return rows


def goldzweig_block1_inputs():
    m1, m2 = bytes.fromhex(goldz.M1_HEX), bytes.fromhex(goldz.M2_HEX)
    w0 = list(struct.unpack("<16I", m1[:64]))
    s = list(goldz.IV) + list(goldz.IV[:4]) + [0, 0, 64, 1]
    M = 0xFFFFFFFF
    rotr = lambda x, n: ((x >> n) | ((x << (32 - n)) & M)) & M
    for r in range(3):
        sch = b3.round_sched("blake3", r)
        for a, b, c, d, mi, mj in b3.G_COL + b3.G_DIAG:
            s[a] = (s[a] + s[b] + w0[sch[mi]]) & M; s[d] = rotr(s[d] ^ s[a], 16)
            s[c] = (s[c] + s[d]) & M;               s[b] = rotr(s[b] ^ s[c], 12)
            s[a] = (s[a] + s[b] + w0[sch[mj]]) & M; s[d] = rotr(s[d] ^ s[a], 8)
            s[c] = (s[c] + s[d]) & M;               s[b] = rotr(s[b] ^ s[c], 7)
    cv1 = [s[i] ^ s[i + 8] for i in range(8)]
    s1 = cv1 + list(goldz.IV[:4]) + [0, 0, 64, 0]
    w1 = list(struct.unpack("<16I", m1[64:128]))
    w2 = list(struct.unpack("<16I", m2[64:128]))
    return s1, list(s1), w1, w2


def self_test():
    # 1. Exhaustive 4-bit (4,096/4,096) adp^xor check
    cnt = Counter()
    for a in range(16):
        for b in range(16):
            for x in range(16):
                for y in range(16):
                    c = ((((x + a) & 15) ^ ((y + b) & 15)) - (x ^ y)) & 15
                    cnt[(a, b, c)] += 1
    for a in range(16):
        for b in range(16):
            for c in range(16):
                p, _ = adp_xor_prob(a, b, c, w=4)
                assert abs(p * 256.0 - cnt[(a, b, c)]) < 1e-9

    # 2. Exhaustive 6-bit adp^rotr check across all rotations r in 1..5
    for r in range(1, 6):
        M = 63
        rotr6 = lambda x: ((x >> r) | ((x << (6 - r)) & M)) & M
        rcnt = Counter()
        for a in range(64):
            for x in range(64):
                b = (rotr6((x + a) & M) - rotr6(x)) & M
                rcnt[(a, b)] += 1
        for a in range(64):
            for b in range(64):
                p, _ = adp_rotr_prob(a, b, r, w=6)
                assert abs(p * 64.0 - rcnt[(a, b)]) < 1e-9

    # 3. Calibration gate on Goldzweig's real 3-round collision
    s1, s2, w1, w2 = goldzweig_block1_inputs()
    rows = score_blake3_pair(s1, s2, w1, w2, [0, 1, 2], "goldzweig_3r")
    assert sum(r[2] for r in rows) == 11  # EXACT 11/24 active G-calls!
    assert abs(rows[5][3] - 0.0) < 1e-9 and abs(rows[5][4] - 12.0) < 1e-9  # R2_Diag: 0.00b vs 12.00b!
    assert abs(rows[4][3] - 13.54) < 0.05  # R2_Col: 13.54b vs 39.00b!
    assert abs(rows[3][3] - 38.67) < 0.05  # R1_Diag: 38.67b vs 63.00b!
    print("[self-test] blake3_signed_naf_auditor.py OK "
          "(4096/4096 adp^xor + 6b adp^rotr + Goldzweig R1_Diag+R2 = 52.21b signed vs 114.00b XOR!)")


def main():
    ap = argparse.ArgumentParser(description="BLAKE3 Exact Signed-Modular (adp^xor + adp^rotr) Differential Auditor")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--report", action="store_true")
    args = ap.parse_args()
    if args.self_test or not args.report:
        self_test()
    if args.report:
        s1, s2, w1, w2 = goldzweig_block1_inputs()
        print("=== 1. Goldzweig Real 3-Round Collision (R0..R2) ===")
        for r, tag, ag, wa, wx in score_blake3_pair(s1, s2, w1, w2, [0, 1, 2], "goldz"):
            print(f"  R{r} {tag} (act_G={ag}/4): Signed-Modular = {wa:6.2f} bits | XOR xdp^+ = {wx:6.2f} bits")
        print("\n=== 2. Lean-Verified 2-Round R2(Goldzweig {0,10}) + R3(Folded) Witness ===")
        W = r2r3.VERIFIED_WITNESS
        for r, tag, ag, wa, wx in score_blake3_pair(W["sR1A"], W["sR1B"], W["mA"], W["mB"], [2, 3], "r2r3"):
            print(f"  R{r} {tag} (act_G={ag}/4): Signed-Modular = {wa:6.2f} bits | XOR xdp^+ = {wx:6.2f} bits")


if __name__ == "__main__":
    main()
