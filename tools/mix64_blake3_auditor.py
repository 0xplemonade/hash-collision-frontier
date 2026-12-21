#!/usr/bin/env python3
"""
tools/mix64_blake3_auditor.py — Exact GF(2) rank & 100%-sound all-planes 7-round
BLAKE3 active-G SAT auditor for byte-aligned reversed-Feistel Mix64.

Mix64 (10 XORs, zero bit-shifts; byte rotations 1, 4, 5, 8 bytes = 8, 32, 40, 64 bits):
    a2 = c2 ^ c0              ^ rotl128(c1, 32) ^ rotl128(c1,  8)
    a3 = c3 ^ rotl128(c0, 64) ^ c1
    a0 = c0 ^ rotl128(a2, 32) ^ rotl128(a3,  8)
    a1 = c1 ^ rotl128(a2,  8) ^ rotl128(a2, 40) ^ rotl128(a3, 32)

All-planes SAT soundness argument:
    Because every rotation is a whole-byte shift, the 8 bit-planes b in {0..7}
    never interact inside Mix64. For any nonzero input difference dx != 0, at
    least one bit-plane b has a nonzero 1-bit slice dx^(b) in GF(2)^active_bytes
    whose exact GF(2) image y^(b) = M * dx^(b) forces 32-bit BLAKE3 word
    w = j // 4 active whenever y_j^(b) = 1. Leaving words with y^(b) = 0 freely
    0 or 1 soundly over-approximates arbitrary activity across the remaining 7
    bit-planes. Pairing these exact linear clauses with the exhaustively checked
    32-bit BLAKE3 G activity clauses (128/128 forbidden half-step transitions
    proved UNSAT) gives a 100%-sound lower bound on 7-round active G calls.

Usage:
    python3 tools/mix64_blake3_auditor.py --self-test
    python3 tools/mix64_blake3_auditor.py --audit-ranks
    python3 tools/mix64_blake3_auditor.py --audit-sat [--drat-dir /tmp/drat]
"""

from __future__ import annotations

import argparse
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import _sat_core as sc
import blake3_arx_sat as b3
import blake3_r4_weakness_auditor as wa

MASK128 = (1 << 128) - 1


def rotl128(v: int, r: int) -> int:
    r &= 127
    return ((v << r) | (v >> (128 - r))) & MASK128


def mix64_forward(blk: bytes) -> bytes:
    """Forward byte-aligned reversed-Feistel Mix64 on a 64-byte block."""
    assert len(blk) == 64
    c0 = int.from_bytes(blk[0:16], "little")
    c1 = int.from_bytes(blk[16:32], "little")
    c2 = int.from_bytes(blk[32:48], "little")
    c3 = int.from_bytes(blk[48:64], "little")
    a2 = c2 ^ c0 ^ rotl128(c1, 32) ^ rotl128(c1, 8)
    a3 = c3 ^ rotl128(c0, 64) ^ c1
    a0 = c0 ^ rotl128(a2, 32) ^ rotl128(a3, 8)
    a1 = c1 ^ rotl128(a2, 8) ^ rotl128(a2, 40) ^ rotl128(a3, 32)
    return (
        a0.to_bytes(16, "little")
        + a1.to_bytes(16, "little")
        + a2.to_bytes(16, "little")
        + a3.to_bytes(16, "little")
    )


def mix64_inverse(blk: bytes) -> bytes:
    """Exact 4-line Feistel inverse of Mix64 on a 64-byte block."""
    assert len(blk) == 64
    a0 = int.from_bytes(blk[0:16], "little")
    a1 = int.from_bytes(blk[16:32], "little")
    a2 = int.from_bytes(blk[32:48], "little")
    a3 = int.from_bytes(blk[48:64], "little")
    c0 = a0 ^ rotl128(a2, 32) ^ rotl128(a3, 8)
    c1 = a1 ^ rotl128(a2, 8) ^ rotl128(a2, 40) ^ rotl128(a3, 32)
    c2 = a2 ^ c0 ^ rotl128(c1, 32) ^ rotl128(c1, 8)
    c3 = a3 ^ rotl128(c0, 64) ^ c1
    return (
        c0.to_bytes(16, "little")
        + c1.to_bytes(16, "little")
        + c2.to_bytes(16, "little")
        + c3.to_bytes(16, "little")
    )


def mix64pp_forward(blk: bytes) -> bytes:
    """Forward byte-aligned reversed-Feistel Mix64++ (14 XORs, all 4/4 R0_Col cols hit by every byte)."""
    assert len(blk) == 64
    c0 = int.from_bytes(blk[0:16], "little")
    c1 = int.from_bytes(blk[16:32], "little")
    c2 = int.from_bytes(blk[32:48], "little")
    c3 = int.from_bytes(blk[48:64], "little")
    a2 = c2 ^ c0 ^ rotl128(c1, 32) ^ rotl128(c1, 8)
    a3 = c3 ^ rotl128(c0, 64) ^ c1
    a0 = c0 ^ rotl128(a2, 32) ^ rotl128(a2, 96) ^ rotl128(a3, 8) ^ rotl128(a3, 72)
    a1 = c1 ^ rotl128(a2, 8) ^ rotl128(a2, 40) ^ rotl128(a2, 72) ^ rotl128(a3, 32) ^ rotl128(a3, 96)
    return (
        a0.to_bytes(16, "little")
        + a1.to_bytes(16, "little")
        + a2.to_bytes(16, "little")
        + a3.to_bytes(16, "little")
    )


def mix64pp_inverse(blk: bytes) -> bytes:
    """Exact 4-line Feistel inverse of Mix64++ on a 64-byte block."""
    assert len(blk) == 64
    a0 = int.from_bytes(blk[0:16], "little")
    a1 = int.from_bytes(blk[16:32], "little")
    a2 = int.from_bytes(blk[32:48], "little")
    a3 = int.from_bytes(blk[48:64], "little")
    c0 = a0 ^ rotl128(a2, 32) ^ rotl128(a2, 96) ^ rotl128(a3, 8) ^ rotl128(a3, 72)
    c1 = a1 ^ rotl128(a2, 8) ^ rotl128(a2, 40) ^ rotl128(a2, 72) ^ rotl128(a3, 32) ^ rotl128(a3, 96)
    c2 = a2 ^ c0 ^ rotl128(c1, 32) ^ rotl128(c1, 8)
    c3 = a3 ^ rotl128(c0, 64) ^ c1
    return (
        c0.to_bytes(16, "little")
        + c1.to_bytes(16, "little")
        + c2.to_bytes(16, "little")
        + c3.to_bytes(16, "little")
    )


def mix64_byte_eqs(variant: str = "mix64") -> list[set[int]]:
    """Exact GF(2) support of each output byte j in 0..63 as a set of input byte indices."""
    def xor_sets(*ss: set[int]) -> set[int]:
        r: set[int] = set()
        for s in ss:
            r ^= s
        return r

    c = [[{16 * L + i} for i in range(16)] for L in range(4)]

    def rot(lane: list[set[int]], shift_bytes: int) -> list[set[int]]:
        return [lane[(i - shift_bytes) % 16] for i in range(16)]

    a2 = [xor_sets(c[2][i], c[0][i], rot(c[1], 4)[i], rot(c[1], 1)[i]) for i in range(16)]
    a3 = [xor_sets(c[3][i], rot(c[0], 8)[i], c[1][i]) for i in range(16)]
    if variant == "mix64pp":
        a0 = [xor_sets(c[0][i], rot(a2, 4)[i], rot(a2, 12)[i], rot(a3, 1)[i], rot(a3, 9)[i]) for i in range(16)]
        a1 = [xor_sets(c[1][i], rot(a2, 1)[i], rot(a2, 5)[i], rot(a2, 9)[i], rot(a3, 4)[i], rot(a3, 12)[i]) for i in range(16)]
    else:
        a0 = [xor_sets(c[0][i], rot(a2, 4)[i], rot(a3, 1)[i]) for i in range(16)]
        a1 = [xor_sets(c[1][i], rot(a2, 1)[i], rot(a2, 5)[i], rot(a3, 4)[i]) for i in range(16)]
    return a0 + a1 + a2 + a3


def gf2_rank(rows: list[int]) -> int:
    basis: list[int] = []
    for r in rows:
        x = r
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


SHAPES = [
    ("1child_n128", 16, 4, 0,   41),
    ("1child_n144", 18, 5, 0,   41),
    ("1child_n160", 20, 5, 0,   37),
    ("2child_n128", 32, 4, 0,   33),
    ("2child_n144", 36, 5, 32,  28),
    ("2child_n160", 40, 5, 64,  20),
    ("3child_n144", 54, 5, 176, 15),
    ("3child_n160", 60, 5, 224, 15),
    ("4child_n128", 64, 4, 256, 15),
]


SHAPES_MIX64PP = [
    ("1child_n128", 16, 4, 0,   41),
    ("1child_n144", 18, 5, 0,   41),
    ("1child_n160", 20, 5, 0,   40),
    ("2child_n128", 32, 4, 0,   34),
    ("2child_n144", 36, 5, 32,  29),
    ("2child_n160", 40, 5, 64,  20),
    ("3child_n144", 54, 5, 176, 15),
    ("3child_n160", 60, 5, 224, 15),
    ("4child_n128", 64, 4, 256, 15),
]


def audit_ranks(verbose: bool = True, variant: str = "mix64") -> None:
    eqs = mix64_byte_eqs(variant)
    shapes = SHAPES_MIX64PP if variant == "mix64pp" else SHAPES
    for name, ab, _nw, exp_ker, _exp_g in shapes:
        def mask(s: set[int]) -> int:
            return sum(1 << i for i in s if i < ab)

        r_col = gf2_rank([mask(eqs[j]) for j in range(32)]) * 8
        r_diag = gf2_rank([mask(eqs[j]) for j in range(32, 64)]) * 8
        r_a0 = gf2_rank([mask(eqs[j]) for j in range(16)]) * 8
        r_a1 = gf2_rank([mask(eqs[j]) for j in range(16, 32)]) * 8
        ker_col = ab * 8 - r_col
        assert ker_col == exp_ker, f"{variant}/{name}: ker={ker_col} != {exp_ker}"
        assert r_diag == min(256, ab * 8), f"{variant}/{name}: r_diag={r_diag}"
        if ab == 16:
            assert r_a0 == 128 and r_a1 == 128
        if verbose:
            print(f"  [{variant:7s}] {name:12s} ({ab:2d} B): R0_Col={r_col:3d}b (ker={ker_col:3d}b) | R0_Diag={r_diag:3d}b | a0={r_a0:3d}b, a1={r_a1:3d}b")
    if variant == "mix64pp":
        min_cols = min(len({j // 8 for j in range(32) if pos in eqs[j]}) for pos in range(64))
        assert min_cols == 4, f"Expected 4/4 cols on all 64 bytes, got {min_cols}"


def _add_xor(cnf: sc.CNF, lits: list[int], out: int) -> None:
    if not lits:
        cnf.add([-out])
        return
    cur = lits[0]
    for nxt in lits[1:]:
        tmp = cnf.new()
        cnf.add([-cur, -nxt, -tmp])
        cnf.add([cur, nxt, -tmp])
        cnf.add([cur, -nxt, tmp])
        cnf.add([-cur, nxt, tmp])
        cur = tmp
    cnf.add([-cur, out])
    cnf.add([cur, -out])


def build_mix64_7r_cnf(ab: int, nw_out: int, max_active_g: int, variant: str = "mix64") -> sc.CNF:
    eqs = mix64_byte_eqs(variant)
    cnf = sc.CNF()
    x = [cnf.new() for _ in range(ab)]
    cnf.add(x)  # At least one active byte in bit-plane b
    y = []
    for j in range(64):
        srcs = [x[i] for i in sorted(eqs[j]) if i < ab]
        yj = cnf.new()
        _add_xor(cnf, srcs, yj)
        y.append(yj)
    dm = [cnf.new() for _ in range(16)]
    for w in range(16):
        for yj in y[4 * w : 4 * w + 4]:
            cnf.add([-yj, dm[w]])  # Sound over-approximation across all 8 bit-planes
    st = [cnf.F] * 16
    ags = []
    for hr in range(14):
        sch = b3.round_sched("blake3", hr // 2)
        calls = b3.G_DIAG if (hr % 2 == 1) else b3.G_COL
        for a, b, c, d, mi, mj in calls:
            ags.append(wa.encode_g_word_activity(cnf, st, a, b, c, d, dm[sch[mi]], dm[sch[mj]]))
    for i in range(nw_out):
        cnf.add([-st[i], st[i + 8]])
        cnf.add([st[i], -st[i + 8]])
    cnf.at_most_k(ags, max_active_g)
    return cnf


def audit_sat(drat_dir: str | None = None, variant: str = "mix64") -> None:
    if drat_dir:
        os.makedirs(drat_dir, exist_ok=True)
    shapes = SHAPES_MIX64PP if variant == "mix64pp" else SHAPES
    cmd_sfx = f" --variant {variant}" if variant != "mix64" else ""
    for name, ab, nw, _ker, exp_g in shapes:
        t0 = time.time()
        tag_u = f"slincs_{variant}_{name}_r7_activeG_le_{exp_g - 1}_Rung2"
        cnf_u = build_mix64_7r_cnf(ab, nw, exp_g - 1, variant=variant)
        drat_path = os.path.join(drat_dir, f"{tag_u}.drat") if drat_dir else None
        res_u = sc.solve_and_certify(cnf_u, tag_u, drat_out=drat_path, quiet=True, tlim=30)
        dt_u = time.time() - t0
        assert res_u == "UNSAT", f"{tag_u}: expected UNSAT, got {res_u}"

        cnf_s = build_mix64_7r_cnf(ab, nw, exp_g, variant=variant)
        res_s = sc.solve_and_certify(cnf_s, f"{variant}_{name}_sat_{exp_g}", quiet=True, tlim=30)
        assert res_s == "SAT", f"{variant}/{name}: expected SAT at {exp_g}, got {res_s}"
        print(f"SLINCS-vNext\t{tag_u}\tUNSAT\ts VERIFIED\t{dt_u:.2f}\tpython3 tools/mix64_blake3_auditor.py --audit-sat{cmd_sfx} --drat-dir /tmp/drat")


def self_test() -> None:
    rng = random.Random(20261221)
    # 1. Bijection & linearity check (10,000 random 64-byte blocks) for BOTH Mix64 & Mix64++
    for _ in range(10000):
        x = rng.randbytes(64)
        assert mix64_inverse(mix64_forward(x)) == x
        assert mix64pp_inverse(mix64pp_forward(x)) == x
    for var, fwd in (("mix64", mix64_forward), ("mix64pp", mix64pp_forward)):
        eqs = mix64_byte_eqs(var)
        for pos in range(64):
            e = bytearray(64)
            e[pos] = 0x5A
            out = fwd(bytes(e))
            for j in range(64):
                exp = 0x5A if pos in eqs[j] else 0x00
                assert out[j] == exp, f"{var} basis mismatch at in={pos}, out={j}"
        audit_ranks(verbose=False, variant=var)
    print("tools/mix64_blake3_auditor.py: ALL SELF-TESTS PASSED (Mix64 + Mix64++: 20,000 bijections, 128/128 basis eqs, 18/18 exact GF(2) ranks, 4/4 R0_Col cols on Mix64++)!")


def main() -> None:
    ap = argparse.ArgumentParser(description="Mix64 / Mix64++ GF(2) rank & 7-round BLAKE3 SAT auditor")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--audit-ranks", action="store_true")
    ap.add_argument("--audit-sat", action="store_true")
    ap.add_argument("--variant", choices=["mix64", "mix64pp"], default="mix64")
    ap.add_argument("--drat-dir", default=None)
    args = ap.parse_args()
    if args.self_test or not (args.audit_ranks or args.audit_sat):
        self_test()
    if args.audit_ranks:
        audit_ranks(verbose=True, variant=args.variant)
    if args.audit_sat:
        audit_sat(drat_dir=args.drat_dir, variant=args.variant)


if __name__ == "__main__":
    main()
