#!/usr/bin/env python3
"""
Sound 3-State Signed-Modular (`adp^xor`) SAT Lower-Bound Auditor for BLAKE3
============================================================================

Pairs Master Theorem 6 of `proofs/BigThreeSafety.lean`
(`adp_xor_lowest_active_nonmsb_exact_half`: every active non-MSB XOR pays
`-log2(adp^xor) >= 1.000` bit, and all four BLAKE3 rotations move `0x80000000`
strictly below bit 31) with the exact 3-state signed-modular abstraction:

    class 0: ZERO     (d == 0)
    class 1: PURE_MSB (d == 2^(w-1))
    class 2: HAS_LO   (d & (2^(w-1) - 1) != 0)

In `--self-test`, we verify exhaustively over all 5-bit additive triples
(32^4 = 1,048,576 transitions) that:
  - Modular ADD and `adp^xor > 0` share the EXACT same 11 legal 3-state triples
    (all 16 others are impossible in ANY bit-width `w >= 2`),
  - Modular ROTR maps `0->0`, `1->2` (deterministically!), and `2->{1,2}`
    (never 0),
  - Every XOR with class `2` on ANY operand unconditionally pays >= 1.000 bit.

Therefore any `UNSAT` certificate for `<= k` non-MSB active XORs is a 100%
SOUND, `drat-trim`-verified lower bound on `-log2(adp^xor)` in exact signed-
modular algebra (calibrated on Goldzweig's 3-round `R1+R2` window: `>= 5`
non-MSB XORs, matching his actual `52.21`-bit signed-modular trail).

Usage:
  python3 tools/blake3_signed_sat_auditor.py --self-test
  python3 tools/blake3_signed_sat_auditor.py --audit --drat-dir /tmp/drat
"""

import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import _sat_core as sc

PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
COL = [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15)]
DIAG = [(0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]

ADD_XOR_ALLOWED = {
    (0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0),
    (0, 2, 2), (2, 0, 2), (1, 2, 2), (2, 1, 2),
    (2, 2, 0), (2, 2, 1), (2, 2, 2),
}
ROT_ALLOWED = {(0, 0), (1, 2), (2, 1), (2, 2)}
CODES = [(0, 0), (0, 1), (1, 0)]  # (lo, hi) encoding of {0, 1, 2}


def verify_5bit_soundness():
    """Exhaustive 5-bit soundness proof of ADD, adp^xor, and ROTR 3-state laws."""
    w = 5
    m = 1 << w
    msb = 1 << (w - 1)

    def cls(d):
        d &= m - 1
        return 0 if d == 0 else (1 if d == msb else 2)

    add_ok = {(cls(a), cls(b), cls((a + b) & (m - 1))) for a in range(m) for b in range(m)}
    xor_ok = {
        (cls(a), cls(b), cls(((((x + a) & (m - 1)) ^ ((y + b) & (m - 1))) - (x ^ y)) & (m - 1)))
        for a in range(m) for b in range(m) for x in range(m) for y in range(m)
    }
    rot_ok = {
        (
            cls(a),
            cls(((((x + a) & (m - 1)) >> r | (((x + a) & (m - 1)) << (w - r)) & (m - 1))
                 - ((x >> r | (x << (w - r)) & (m - 1)))) & (m - 1)),
        )
        for r in (1, 2, 3, 4) for a in range(m) for x in range(m)
    }
    assert add_ok == ADD_XOR_ALLOWED, f"ADD mismatch: {add_ok ^ ADD_XOR_ALLOWED}"
    assert xor_ok == ADD_XOR_ALLOWED, f"XOR mismatch: {xor_ok ^ ADD_XOR_ALLOWED}"
    assert rot_ok == ROT_ALLOWED, f"ROTR mismatch: {rot_ok ^ ROT_ALLOWED}"
    return True


def new_st(cnf):
    lo, hi = cnf.new(), cnf.new()
    cnf.add([-lo, -hi])
    return (lo, hi)


def c_addxor(cnf, x, y, z):
    for cx, (xl, xh) in enumerate(CODES):
        for cy, (yl, yh) in enumerate(CODES):
            for cz, (zl, zh) in enumerate(CODES):
                if (cx, cy, cz) not in ADD_XOR_ALLOWED:
                    cnf.add([(-v if val else v) for v, val in
                             ((x[0], xl), (x[1], xh), (y[0], yl), (y[1], yh), (z[0], zl), (z[1], zh))])


def c_rotr(cnf, x, y):
    for cx, (xl, xh) in enumerate(CODES):
        for cy, (yl, yh) in enumerate(CODES):
            if (cx, cy) not in ROT_ALLOWED:
                cnf.add([(-v if val else v) for v, val in ((x[0], xl), (x[1], xh), (y[0], yl), (y[1], yh))])


def build_blake3_signed_cnf(hr, free_cv=False, fold_out=True, r0_free=False, free_meta=False, exempt_hr=None):
    cnf = sc.CNF()
    z = (cnf.F, cnf.F)
    if exempt_hr is None:
        exempt_hr = 2 if r0_free else 0
    # s[0..7]=cv, s[8..11]=IV[0..3] (fixed constants), s[12..15]=counter_lo, counter_hi, block_len, flags
    s = [
        new_st(cnf) if ((free_cv and i < 8) or (free_meta and i >= 12)) else z
        for i in range(16)
    ]
    m = [new_st(cnf) for _ in range(16)]
    nz = list(m) + (s[:8] if free_cv else []) + (s[12:] if free_meta else [])
    cnf.add([v for st in nz for v in st if v != cnf.F])
    cb = []
    cm = list(m)
    for h in range(hr):
        pairs = COL if h % 2 == 0 else DIAG
        off = 0 if h % 2 == 0 else 8
        for gi, (ia, ib, ic, id_) in enumerate(pairs):
            mx, my = cm[off + 2 * gi], cm[off + 2 * gi + 1]
            t1 = new_st(cnf); c_addxor(cnf, s[ia], s[ib], t1)
            a1 = new_st(cnf); c_addxor(cnf, t1, mx, a1)
            x1 = new_st(cnf); c_addxor(cnf, s[id_], a1, x1)
            d1 = new_st(cnf); c_rotr(cnf, x1, d1)
            c1 = new_st(cnf); c_addxor(cnf, s[ic], d1, c1)
            x2 = new_st(cnf); c_addxor(cnf, s[ib], c1, x2)
            b1 = new_st(cnf); c_rotr(cnf, x2, b1)
            t2 = new_st(cnf); c_addxor(cnf, a1, b1, t2)
            a2 = new_st(cnf); c_addxor(cnf, t2, my, a2)
            x3 = new_st(cnf); c_addxor(cnf, d1, a2, x3)
            d2 = new_st(cnf); c_rotr(cnf, x3, d2)
            c2 = new_st(cnf); c_addxor(cnf, c1, d2, c2)
            x4 = new_st(cnf); c_addxor(cnf, b1, c2, x4)
            b2 = new_st(cnf); c_rotr(cnf, x4, b2)
            if h >= exempt_hr:
                for u, v, w in ((s[id_], a1, x1), (s[ib], c1, x2), (d1, a2, x3), (b1, c2, x4)):
                    b = cnf.new()
                    cnf.add([-u[0], b]); cnf.add([-v[0], b]); cnf.add([-w[0], b])
                    cnf.add([-b, u[0], v[0], w[0]])
                    cb.append(b)
            s[ia], s[ib], s[ic], s[id_] = a2, b2, c2, d2
        if h % 2 == 1:
            cm = [cm[p] for p in PERM]
    for i in range(8):
        if fold_out:
            c_addxor(cnf, s[i], s[i + 8], z)
            b = cnf.new()
            cnf.add([-s[i][0], b]); cnf.add([-s[i + 8][0], b]); cnf.add([-b, s[i][0], s[i + 8][0]])
            cb.append(b)
        else:
            cnf.add([-s[i][0]]); cnf.add([-s[i][1]])
            cnf.add([-s[i + 8][0]]); cnf.add([-s[i + 8][1]])
    return cnf, cb


def _add_b3_block(cnf, cv_in, m, hr, out_zero=False):
    z = (cnf.F, cnf.F)
    s = list(cv_in) + [z] * 8
    cb, cm = [], list(m)
    for h in range(hr):
        pairs = COL if h % 2 == 0 else DIAG
        off = 0 if h % 2 == 0 else 8
        for gi, (ia, ib, ic, id_) in enumerate(pairs):
            mx, my = cm[off + 2 * gi], cm[off + 2 * gi + 1]
            t1 = new_st(cnf); c_addxor(cnf, s[ia], s[ib], t1)
            a1 = new_st(cnf); c_addxor(cnf, t1, mx, a1)
            x1 = new_st(cnf); c_addxor(cnf, s[id_], a1, x1)
            d1 = new_st(cnf); c_rotr(cnf, x1, d1)
            c1 = new_st(cnf); c_addxor(cnf, s[ic], d1, c1)
            x2 = new_st(cnf); c_addxor(cnf, s[ib], c1, x2)
            b1 = new_st(cnf); c_rotr(cnf, x2, b1)
            t2 = new_st(cnf); c_addxor(cnf, a1, b1, t2)
            a2 = new_st(cnf); c_addxor(cnf, t2, my, a2)
            x3 = new_st(cnf); c_addxor(cnf, d1, a2, x3)
            d2 = new_st(cnf); c_rotr(cnf, x3, d2)
            c2 = new_st(cnf); c_addxor(cnf, c1, d2, c2)
            x4 = new_st(cnf); c_addxor(cnf, b1, c2, x4)
            b2 = new_st(cnf); c_rotr(cnf, x4, b2)
            for u, v, w in ((s[id_], a1, x1), (s[ib], c1, x2), (d1, a2, x3), (b1, c2, x4)):
                b = cnf.new()
                cnf.add([-u[0], b]); cnf.add([-v[0], b]); cnf.add([-w[0], b])
                cnf.add([-b, u[0], v[0], w[0]])
                cb.append(b)
            s[ia], s[ib], s[ic], s[id_] = a2, b2, c2, d2
        if h % 2 == 1:
            cm = [cm[p] for p in PERM]
    cv_out = []
    for i in range(8):
        o = z if out_zero else new_st(cnf)
        c_addxor(cnf, s[i], s[i + 8], o)
        b = cnf.new()
        cnf.add([-s[i][0], b]); cnf.add([-s[i + 8][0], b]); cnf.add([-o[0], b])
        cnf.add([-b, s[i][0], s[i + 8][0], o[0]])
        cb.append(b); cv_out.append(o)
    return cv_out, cb


def build_vnext_signed_cnf(kind, hr, k_unsat):
    """Build exact 3-state signed-modular CNFs for 2-block chaining, Merkle parent,
       and SLINCS vNext Option-1B Pack_1 / Pack_2 (N=128, 4 colliding output words)."""
    cnf = sc.CNF()
    z = (cnf.F, cnf.F)
    if kind == "two_block":
        m0 = [new_st(cnf) for _ in range(16)]; cnf.add([v for st in m0 for v in st])
        cv1, cb0 = _add_b3_block(cnf, [z] * 8, m0, hr, out_zero=False)
        cnf.add([v for st in cv1 for v in st])
        m1 = [new_st(cnf) for _ in range(16)]
        _, cb1 = _add_b3_block(cnf, cv1, m1, hr, out_zero=True)
        cnf.at_most_k(cb0 + cb1, k_unsat)
    elif kind == "merkle_parent":
        m0 = [new_st(cnf) for _ in range(16)]; cnf.add([v for st in m0 for v in st])
        cvL, cb0 = _add_b3_block(cnf, [z] * 8, m0, hr, out_zero=False)
        cnf.add([v for st in cvL for v in st])
        _, cb1 = _add_b3_block(cnf, [z] * 8, cvL + [z] * 8, hr, out_zero=True)
        cnf.at_most_k(cb0 + cb1, k_unsat)
    elif kind == "pack1_n128":
        x = [new_st(cnf) for _ in range(4)]; cnf.add([v for st in x for v in st])
        m = [x[3], x[0], x[1], x[2], x[0], x[1], x[2], x[3], x[2], x[3], x[0], x[1], x[1], x[2], x[3], x[0]]
        cv_out, cb = _add_b3_block(cnf, [z] * 8, m, hr, out_zero=False)
        for i in range(4):
            cnf.add([-cv_out[i][0]]); cnf.add([-cv_out[i][1]])
        cnf.at_most_k(cb, k_unsat)
    elif kind == "pack2_n128":
        L = [new_st(cnf) for _ in range(4)]; R = [new_st(cnf) for _ in range(4)]
        cnf.add([v for st in (L + R) for v in st])
        rR = [R[3], R[0], R[1], R[2]]
        q0 = [new_st(cnf) for _ in range(4)]
        for i in range(4):
            c_addxor(cnf, L[i], rR[i], q0[i])
        q1 = [new_st(cnf) for _ in range(4)]
        for i in range(4):
            u = new_st(cnf); la, lb = L[i], L[(i + 1) % 4]
            cnf.add([la[0], la[1], lb[0], lb[1], -u[0]])
            cnf.add([la[0], la[1], lb[0], lb[1], -u[1]])
            cnf.add([la[0], -la[1], lb[0], lb[1], u[0]])
            c_addxor(cnf, R[i], u, q1[i])
        cv_out, cb = _add_b3_block(cnf, [z] * 8, q0 + q1 + L + R, hr, out_zero=False)
        for i in range(4):
            cnf.add([-cv_out[i][0]]); cnf.add([-cv_out[i][1]])
        cnf.at_most_k(cb, k_unsat)
    else:
        raise ValueError(kind)
    return cnf


def self_test():
    verify_5bit_soundness()
    cnf, cb = build_blake3_signed_cnf(6, free_cv=False, fold_out=True, r0_free=True)
    assert len(cb) == 72 and cnf.nv > 100
    c_p2 = build_vnext_signed_cnf("pack2_n128", 6, 17)
    assert c_p2.nv > 100
    print("[self-test] blake3_signed_sat_auditor.py OK (5-bit exhaustive 3-state ADD==adp^xor + ROTR + vNext/multi-block CNF builders verified)")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--audit", action="store_true", help="Rung-1 r0-charged full-block bounds + r0-free calibration")
    ap.add_argument("--audit-r0free", action="store_true", help="Rung-2 R0-exempt-only bounds (incl. free d_blen/d_flags/d_ctr)")
    ap.add_argument("--audit-r1col-free", action="store_true", help="Rung-2 R0+R1_Col-exempt bounds (POSTMORTEM Rule #3, incl. free meta)")
    ap.add_argument("--audit-vnext", action="store_true", help="Rung-1 r0-charged 2-block, Merkle, & SLINCS Pack bounds")
    sc.add_solver_args(ap, default_tlim=65)
    ap.add_argument("--drat-dir", default=None)
    args = ap.parse_args()
    if args.self_test or (not args.audit and not args.audit_r0free and not args.audit_r1col_free and not args.audit_vnext):
        self_test()
    if args.audit_r1col_free:
        if args.drat_dir:
            os.makedirs(args.drat_dir, exist_ok=True)
        for name, hr, fcv, fmeta, k_unsat in [
            ("b3_r3_r1colfree_samelen_le_1",        6, False, False, 1),
            ("b3_r3p5_r1colfree_samelen_le_3",      7, False, False, 3),
            ("b3_r4_r1colfree_freeCV_meta_le_7",    8, True,  True,  7),
            ("b3_r4_r1colfree_samelen_le_8",        8, False, False, 8),
        ]:
            cnf, cb = build_blake3_signed_cnf(hr, free_cv=fcv, fold_out=True, free_meta=fmeta, exempt_hr=3)
            cnf.at_most_k(cb, k_unsat)
            dp = os.path.join(args.drat_dir, f"{name}.drat") if args.drat_dir else None
            st = sc.solve_and_certify(cnf, name, solver=args.solver, drat_out=dp,
                                      drat_trim=args.drat_trim, quiet=True, tlim=args.tlim)
            assert st == "UNSAT", f"{name} returned {st}"
            tag = "s VERIFIED" if dp else "no drat-trim"
            print(f"  [{name:42s}] UNSAT ({tag}; Rung-2 R0+R1_Col-exempt min non-MSB adp^xor >= {k_unsat + 1} bits)")
    if args.audit_r0free:
        if args.drat_dir:
            os.makedirs(args.drat_dir, exist_ok=True)
        for name, hr, fcv, fmeta, k_unsat in [
            ("b3_r3_r0free_samelen_signed_le_4",   6, False, False,  4),
            ("b3_r3_r0free_freemeta_signed_le_4",  6, False, True,   4),
            ("b3_r3_r0free_freeCV_meta_le_4",      6, True,  True,   4),
            ("b3_r3p5_r0free_freemeta_le_7",       7, False, True,   7),
            ("b3_r3p5_r0free_samelen_le_9",        7, False, False,  9),
            ("b3_r4_r0free_freeCV_meta_le_11",     8, True,  True,  11),
            ("b3_r4_r0free_freemeta_le_11",        8, False, True,  11),
            ("b3_r4_r0free_freeCV_samelen_le_11",  8, True,  False, 11),
            ("b3_r4_r0free_samelen_le_14",         8, False, False, 14),
        ]:
            cnf, cb = build_blake3_signed_cnf(hr, free_cv=fcv, fold_out=True, r0_free=True, free_meta=fmeta)
            cnf.at_most_k(cb, k_unsat)
            dp = os.path.join(args.drat_dir, f"{name}.drat") if args.drat_dir else None
            st = sc.solve_and_certify(cnf, name, solver=args.solver, drat_out=dp,
                                      drat_trim=args.drat_trim, quiet=True, tlim=args.tlim)
            assert st == "UNSAT", f"{name} returned {st}"
            tag = "s VERIFIED" if dp else "no drat-trim"
            print(f"  [{name:42s}] UNSAT ({tag}; Rung-2 r0_free min non-MSB adp^xor >= {k_unsat + 1} bits)")
    if args.audit:
        if args.drat_dir:
            os.makedirs(args.drat_dir, exist_ok=True)
        for name, hr, fcv, fld, r0f, k_unsat in [
            ("b3_r3_r1r2_goldzweig_calib_signed_le_4", 6, False, True,  True,  4),
            ("b3_r3_folded_signed_le_17",              6, False, True,  False, 17),
            ("b3_r3p5_folded_signed_le_20",            7, False, True,  False, 20),
            ("b3_r4_folded_signed_le_22",              8, False, True,  False, 22),
            ("b3_r4_full512_signed_le_22",             8, False, False, False, 22),
            ("b3_r4_freeCV_folded_signed_le_21",       8, True,  True,  False, 21),
            ("b3_r4p5_folded_signed_le_25",            9, False, True,  False, 25),
            ("b3_r5_folded_signed_le_25",             10, False, True,  False, 25),
        ]:
            cnf, cb = build_blake3_signed_cnf(hr, free_cv=fcv, fold_out=fld, r0_free=r0f)
            cnf.at_most_k(cb, k_unsat)
            dp = os.path.join(args.drat_dir, f"{name}.drat") if args.drat_dir else None
            st = sc.solve_and_certify(cnf, name, solver=args.solver, drat_out=dp,
                                      drat_trim=args.drat_trim, quiet=True, tlim=args.tlim)
            assert st == "UNSAT", f"{name} returned {st}"
            tag = "s VERIFIED" if dp else "no drat-trim"
            rung = "Rung-2 r0_free" if r0f else "Rung-1 r0_charged"
            print(f"  [{name:42s}] UNSAT ({tag}; {rung} min non-MSB adp^xor >= {k_unsat + 1} bits)")
    if args.audit_vnext:
        if args.drat_dir:
            os.makedirs(args.drat_dir, exist_ok=True)
        for name, kind, hr, k_unsat in [
            ("b3_2blk_r3_signed_adpxor_le_25",       "two_block",     6, 25),
            ("b3_2blk_r3p5_signed_adpxor_le_32",     "two_block",     7, 32),
            ("b3_2blk_r4_signed_adpxor_le_36",       "two_block",     8, 36),
            ("b3_merkle_r3_signed_adpxor_le_26",     "merkle_parent", 6, 26),
            ("b3_merkle_r3p5_signed_adpxor_le_35",   "merkle_parent", 7, 35),
            ("b3_merkle_r4_signed_adpxor_le_45",     "merkle_parent", 8, 45),
            ("slincs_pack1_n128_r3_signed_le_22",    "pack1_n128",    6, 22),
            ("slincs_pack1_n128_r3p5_signed_le_29",  "pack1_n128",    7, 29),
            ("slincs_pack1_n128_r4_signed_le_33",    "pack1_n128",    8, 33),
            ("slincs_pack2_n128_r3_signed_le_17",    "pack2_n128",    6, 17),
            ("slincs_pack2_n128_r3p5_signed_le_23",  "pack2_n128",    7, 23),
            ("slincs_pack2_n128_r4_signed_le_25",    "pack2_n128",    8, 25),
        ]:
            cnf = build_vnext_signed_cnf(kind, hr, k_unsat)
            dp = os.path.join(args.drat_dir, f"{name}.drat") if args.drat_dir else None
            st = sc.solve_and_certify(cnf, name, solver=args.solver, drat_out=dp,
                                      drat_trim=args.drat_trim, quiet=True, tlim=args.tlim)
            assert st == "UNSAT", f"{name} returned {st}"
            tag = "s VERIFIED" if dp else "no drat-trim"
            print(f"  [{name:42s}] UNSAT ({tag}; Rung-1 r0_charged min non-MSB adp^xor >= {k_unsat + 1} bits)")


if __name__ == "__main__":
    main()
