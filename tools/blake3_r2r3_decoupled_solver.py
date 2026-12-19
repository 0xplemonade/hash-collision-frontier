#!/usr/bin/env python3
"""
tools/blake3_r2r3_decoupled_solver.py — Reverse 3-Stage Algebraic SAT Solver
for BLAKE3 Round-2 (Exact Goldzweig ΔS_R1={0,10} -> ΔS_R2=0) + Round-3
(256-bit Folded Output Re-Collision) on Message Support {2, 3, 11, 13}.

Design principles documented in tools/README.md:
  1. Reverse algebraic stage ordering: place the most message-constrained
     active G-calls (R2_G2 + R2_G6 + R3_G2,G3,G5,G7, reading active {2,3,11,13})
     in Stage 1, leaving R3_G4 + R3_G6 (with 8 completely free 32-bit words =
     256 free bits for 128 target bits) for Stage 2, and the 4 untouched words
     m[7, 9, 10, 12] (128 free bits) for a 0.03 s Stage-3 polisher that nails
     Goldzweig's exact 2-word entry state ΔS_R1 = {0, 10}.
  2. Always use `kissat --sat` for model extraction: `cadical --sat` omits
     BVE-eliminated variables from `v` lines, corrupting witness decoding.
  3. Always verify every decoded witness independently in pure Python forward
     through unmodified BLAKE3 rounds.

Run `--self-test` (zero SAT solver needed) to verify the Lean-4-checked
56.91 s witness (`proofs/Blake3.lean: blake3_r2_goldzweig_0_10_plus_r3_folded256_witness`),
or `--solve [--workers N] [--solver PATH]` to synthesize a fresh witness.
"""
import argparse, concurrent.futures, os, subprocess, sys, tempfile, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import _sat_core as sc
import blake3_arx_sat as b3

SUPPORT = {2, 3, 11, 13}

# Lean-4 kernel-checked witness (x86-workhorse: 34.97s + 21.91s + 0.03s = 56.91s)
VERIFIED_WITNESS = dict(
    sR1A=[0x153ecafa, 0x3eb0c002, 0x02adf11a, 0x56cf2d84,
          0x245bf5e0, 0x3b95f246, 0x9e51fc97, 0xf3e0696a,
          0x99db892c, 0xad81be53, 0x918f40d0, 0x05b8e0f7,
          0x5406b036, 0xb841b2b6, 0xa3f76dcc, 0xd5f5b351],
    sR1B=[0x1468aabd, 0x3eb0c002, 0x02adf11a, 0x56cf2d84,
          0x245bf5e0, 0x3b95f246, 0x9e51fc97, 0xf3e0696a,
          0x99db892c, 0xad81be53, 0x50acb6c4, 0x05b8e0f7,
          0x5406b036, 0xb841b2b6, 0xa3f76dcc, 0xd5f5b351],
    mA  =[0xa3250cbe, 0xba1f38be, 0xa86b1e18, 0x328e961e,
          0x88000000, 0x4cfc9f68, 0x9de6a020, 0x5516ead7,
          0xde8a9fe6, 0x23258e63, 0x7a00cdb7, 0xcf41711b,
          0xae6a84bb, 0xce039358, 0xc45af10e, 0x939519a4],
    mB  =[0xa3250cbe, 0xba1f38be, 0xe38bc3d1, 0x3364b65b,
          0x88000000, 0x4cfc9f68, 0x9de6a020, 0x5516ead7,
          0xde8a9fe6, 0x23258e63, 0x7a00cdb7, 0x0e2d0c07,
          0xae6a84bb, 0x53f752b3, 0xc45af10e, 0x939519a4],
)


def g_concrete(cnf, s, a, b, c, d, mx, my):
    s[a] = cnf.add_mod(cnf.add_mod(s[a], s[b]), mx)
    s[d] = cnf.ror_vec(cnf.xor_vec(s[d], s[a]), 16)
    s[c] = cnf.add_mod(s[c], s[d])
    s[b] = cnf.ror_vec(cnf.xor_vec(s[b], s[c]), 12)
    s[a] = cnf.add_mod(cnf.add_mod(s[a], s[b]), my)
    s[d] = cnf.ror_vec(cnf.xor_vec(s[d], s[a]), 8)
    s[c] = cnf.add_mod(s[c], s[d])
    s[b] = cnf.ror_vec(cnf.xor_vec(s[b], s[c]), 7)


def g_py(s, a, b, c, d, mx, my):
    M = 0xFFFFFFFF
    rotr = lambda x, n: ((x >> n) | ((x << (32 - n)) & M)) & M
    s[a] = (s[a] + s[b] + mx) & M; s[d] = rotr(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & M;      s[b] = rotr(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + my) & M; s[d] = rotr(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & M;      s[b] = rotr(s[b] ^ s[c], 7)


def inv_g_py(s, a, b, c, d, mx, my):
    M = 0xFFFFFFFF
    rotl = lambda x, n: (((x << n) & M) | (x >> (32 - n))) & M
    s[b] = rotl(s[b], 7) ^ s[c];  s[c] = (s[c] - s[d]) & M
    s[d] = rotl(s[d], 8) ^ s[a];  s[a] = (s[a] - s[b] - my) & M
    s[b] = rotl(s[b], 12) ^ s[c]; s[c] = (s[c] - s[d]) & M
    s[d] = rotl(s[d], 16) ^ s[a]; s[a] = (s[a] - s[b] - mx) & M


def verify_r2r3_witness(sR1A, sR1B, mA, mB):
    """Independent pure-Python forward verification through BLAKE3 R2 and R3."""
    active_dm = [i for i in range(16) if mA[i] != mB[i]]
    active_ds1 = [i for i in range(16) if sR1A[i] != sR1B[i]]
    fA, fB = list(sR1A), list(sR1B)
    r2_eq = False
    for r in (2, 3):
        sch = b3.round_sched("blake3", r)
        for a, b, c, d, mi, mj in b3.G_COL:
            g_py(fA, a, b, c, d, mA[sch[mi]], mA[sch[mj]])
            g_py(fB, a, b, c, d, mB[sch[mi]], mB[sch[mj]])
        for a, b, c, d, mi, mj in b3.G_DIAG:
            g_py(fA, a, b, c, d, mA[sch[mi]], mA[sch[mj]])
            g_py(fB, a, b, c, d, mB[sch[mi]], mB[sch[mj]])
        if r == 2:
            r2_eq = (fA == fB)
    yA = [fA[i] ^ fA[i + 8] for i in range(8)]
    yB = [fB[i] ^ fB[i + 8] for i in range(8)]
    return dict(
        active_dm=active_dm, active_dS_R1=active_ds1,
        r2_full512_eq=r2_eq, r3_full512_eq=(fA == fB),
        r3_folded256_eq=(yA == yB), y=yA,
    )


def build_stage1():
    cnf = sc.CNF()
    MA = [cnf.vec() for _ in range(16)]
    MB = [cnf.vec() if i in SUPPORT else list(MA[i]) for i in range(16)]
    for i in sorted(SUPPORT):
        cnf.cl.append([cnf.xor2(MA[i][b], MB[i][b]) for b in range(32)])

    # Exact Goldzweig R2_Col G_2 entry: ONLY c0 = word 10 differs!
    r2A = {2: cnf.vec(), 6: cnf.vec(), 10: cnf.vec(), 14: cnf.vec()}
    r2B = {2: list(r2A[2]), 6: list(r2A[6]), 10: cnf.vec(), 14: list(r2A[14])}
    cnf.cl.append([cnf.xor2(r2A[10][b], r2B[10][b]) for b in range(32)])
    g_concrete(cnf, r2A, 2, 6, 10, 14, MA[13], MA[2])
    g_concrete(cnf, r2B, 2, 6, 10, 14, MB[13], MB[2])
    for idx in (6, 10, 14):
        cnf.eq_vec(r2A[idx], r2B[idx])

    # R2_Diag G_6 collides all 4 words -> binds sR2[2], sR2[7] into R3
    s7, s8, s13 = cnf.vec(), cnf.vec(), cnf.vec()
    g6A = {2: list(r2A[2]), 7: list(s7), 8: list(s8), 13: list(s13)}
    g6B = {2: list(r2B[2]), 7: list(s7), 8: list(s8), 13: list(s13)}
    g_concrete(cnf, g6A, 2, 7, 8, 13, MA[11], MA[15])
    g_concrete(cnf, g6B, 2, 7, 8, 13, MB[11], MB[15])
    for idx in (2, 7, 8, 13):
        cnf.eq_vec(g6A[idx], g6B[idx])

    # R3_Col G_2, G_3 + R3_Diag G_5, G_7 -> 128-bit folded match y[1,3,4,6] = 0
    sR2 = {
        2: list(g6A[2]), 6: cnf.vec(), 10: cnf.vec(), 14: cnf.vec(),
        3: cnf.vec(),    7: list(g6A[7]), 11: cnf.vec(), 15: cnf.vec(),
    }
    sA = {k: list(v) for k, v in sR2.items()}
    sB = {k: list(v) for k, v in sR2.items()}
    sch3 = b3.round_sched("blake3", 3)
    for a, b, c, d, mi, mj in b3.G_COL[2:]:
        g_concrete(cnf, sA, a, b, c, d, MA[sch3[mi]], MA[sch3[mj]])
        g_concrete(cnf, sB, a, b, c, d, MB[sch3[mi]], MB[sch3[mj]])
    midA = {k: list(v) for k, v in sA.items()}
    midB = {k: list(v) for k, v in sB.items()}
    for idx in (1, 4, 9, 12):
        v = cnf.vec()
        sA[idx] = sB[idx] = midA[idx] = midB[idx] = list(v)
    g_concrete(cnf, sA, 1, 6, 11, 12, MA[11], MA[2])
    g_concrete(cnf, sB, 1, 6, 11, 12, MB[11], MB[2])
    g_concrete(cnf, sA, 3, 4, 9, 14, MA[1], MA[6])
    g_concrete(cnf, sB, 3, 4, 9, 14, MB[1], MB[6])
    for lo, hi in [(1, 9), (3, 11), (4, 12), (6, 14)]:
        cnf.eq_vec(cnf.xor_vec(sA[lo], sA[hi]), cnf.xor_vec(sB[lo], sB[hi]))
    return cnf, dict(MA=MA, MB=MB, midA=midA, midB=midB)


def solve_full(kissat_bin, workers=8, tlim=180):
    with tempfile.TemporaryDirectory(prefix="b3_r2r3_") as td:
        cnf1, h = build_stage1()
        p1 = os.path.join(td, "stage1.cnf")
        cnf1.write_dimacs(p1)
        print(f"[Stage 1] {cnf1.nv} vars, {len(cnf1.cl)} clauses (workers={workers})")

        def run_s1(seed):
            t0 = time.time()
            try:
                r = subprocess.run([kissat_bin, "--sat", f"--seed={seed}", p1],
                                   capture_output=True, text=True, timeout=tlim)
                return seed, r.returncode, time.time() - t0, (r.stdout if r.returncode == 10 else "")
            except subprocess.TimeoutExpired:
                return seed, -1, time.time() - t0, ""

        vals1 = None
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
            futs = [ex.submit(run_s1, s) for s in range(1, workers + 1)]
            for f in concurrent.futures.as_completed(futs):
                seed, rc, dt, out = f.result()
                if rc == 10:
                    print(f"[Stage 1] SAT (seed {seed}) in {dt:.2f}s")
                    vals1 = sc.parse_model(out)
                    break
        if vals1 is None:
            raise RuntimeError("Stage 1 timed out")

        # Stage 2: R3_Diag G_4 + G_6 -> y[0,2,5,7] = 0 (256 free bits)
        cnf2 = sc.CNF()
        sA, sB, free_mid = {}, {}, {}
        for idx in (2, 7, 10, 15):
            sA[idx] = cnf2.const_vec(sc.read_vec(h["midA"][idx], vals1))
            sB[idx] = cnf2.const_vec(sc.read_vec(h["midB"][idx], vals1))
        for idx in (0, 5, 8, 13):
            v = cnf2.vec(); free_mid[idx] = v; sA[idx] = list(v); sB[idx] = list(v)
        m0, m4, m5, m8 = cnf2.vec(), cnf2.vec(), cnf2.vec(), cnf2.vec()
        g_concrete(cnf2, sA, 0, 5, 10, 15, m4, m0)
        g_concrete(cnf2, sB, 0, 5, 10, 15, m4, m0)
        g_concrete(cnf2, sA, 2, 7, 8, 13, m5, m8)
        g_concrete(cnf2, sB, 2, 7, 8, 13, m5, m8)
        for lo, hi in [(0, 8), (2, 10), (5, 13), (7, 15)]:
            cnf2.eq_vec(cnf2.xor_vec(sA[lo], sA[hi]), cnf2.xor_vec(sB[lo], sB[hi]))
        p2 = os.path.join(td, "stage2.cnf")
        cnf2.write_dimacs(p2)
        t0 = time.time()
        r2 = subprocess.run([kissat_bin, "--sat", p2], capture_output=True, text=True, timeout=60)
        if r2.returncode != 10:
            raise RuntimeError(f"Stage 2 rc={r2.returncode}")
        print(f"[Stage 2] SAT in {time.time()-t0:.2f}s")
        vals2 = sc.parse_model(r2.stdout)

        mA = [sc.read_vec(h["MA"][i], vals1) for i in range(16)]
        mB = [sc.read_vec(h["MB"][i], vals1) for i in range(16)]
        mA[0] = mB[0] = sc.read_vec(m0, vals2); mA[4] = mB[4] = sc.read_vec(m4, vals2)
        mA[5] = mB[5] = sc.read_vec(m5, vals2); mA[8] = mB[8] = sc.read_vec(m8, vals2)
        midR3 = [0] * 16
        for idx in (1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 14, 15):
            midR3[idx] = sc.read_vec(h["midA"][idx], vals1)
        for idx in (0, 5, 8, 13):
            midR3[idx] = sc.read_vec(free_mid[idx], vals2)
        sch3 = b3.round_sched("blake3", 3)
        sR2_orig = list(midR3)
        for a, b, c, d, mi, mj in b3.G_COL:
            inv_g_py(sR2_orig, a, b, c, d, mA[sch3[mi]], mA[sch3[mj]])

        # Stage 3: tune free m[7, 9, 10, 12] -> exact 2-word Goldzweig ΔS_R1 = {0, 10}
        cnf3 = sc.CNF()
        m7, m9, m10, m12 = cnf3.vec(), cnf3.vec(), cnf3.vec(), cnf3.vec()
        M3A = [cnf3.const_vec(mA[i]) for i in range(16)]
        M3B = [cnf3.const_vec(mB[i]) for i in range(16)]
        M3A[7] = M3B[7] = m7; M3A[9] = M3B[9] = m9; M3A[10] = M3B[10] = m10; M3A[12] = M3B[12] = m12
        sR2v = {i: (cnf3.const_vec(sR2_orig[i]) if i in (2, 3, 6, 7, 10, 11, 14, 15) else cnf3.vec()) for i in range(16)}
        t3 = {i: list(sR2v[i]) for i in (0, 4, 8, 12, 1, 5, 9, 13)}
        g_concrete(cnf3, t3, 0, 4, 8, 12, M3A[10], M3A[7])
        g_concrete(cnf3, t3, 1, 5, 9, 13, M3A[12], M3A[9])
        for i in (0, 4, 8, 12, 1, 5, 9, 13):
            cnf3.eq_vec(t3[i], cnf3.const_vec(midR3[i]))
        midR2A = {i: cnf3.vec() for i in range(16)}
        midR2B = {i: (cnf3.vec() if i == 2 else list(midR2A[i])) for i in range(16)}
        tA, tB = {i: list(midR2A[i]) for i in range(16)}, {i: list(midR2B[i]) for i in range(16)}
        g_concrete(cnf3, tA, 0, 5, 10, 15, M3A[6], M3A[5])
        g_concrete(cnf3, tA, 1, 6, 11, 12, M3A[9], M3A[0])
        g_concrete(cnf3, tA, 2, 7, 8, 13, M3A[11], M3A[15])
        g_concrete(cnf3, tB, 2, 7, 8, 13, M3B[11], M3B[15])
        for i in (0, 5, 10, 15, 1, 6, 11, 12, 2, 7, 8, 13):
            cnf3.eq_vec(tA[i], sR2v[i])
        for i in (2, 7, 8, 13):
            cnf3.eq_vec(tB[i], sR2v[i])
        g2A = {2: cnf3.vec(), 6: cnf3.vec(), 10: cnf3.vec(), 14: cnf3.vec()}
        g2B = {2: list(g2A[2]), 6: list(g2A[6]), 10: cnf3.vec(), 14: list(g2A[14])}
        g_concrete(cnf3, g2A, 2, 6, 10, 14, M3A[13], M3A[2])
        g_concrete(cnf3, g2B, 2, 6, 10, 14, M3B[13], M3B[2])
        for i in (2, 6, 10, 14):
            cnf3.eq_vec(g2A[i], midR2A[i]); cnf3.eq_vec(g2B[i], midR2B[i])
        p3 = os.path.join(td, "stage3.cnf")
        cnf3.write_dimacs(p3)
        t0 = time.time()
        r3 = subprocess.run([kissat_bin, "--sat", p3], capture_output=True, text=True, timeout=60)
        if r3.returncode != 10:
            raise RuntimeError(f"Stage 3 rc={r3.returncode}")
        print(f"[Stage 3] SAT in {time.time()-t0:.2f}s")
        vals3 = sc.parse_model(r3.stdout)
        mA[7] = mB[7] = sc.read_vec(m7, vals3); mA[9] = mB[9] = sc.read_vec(m9, vals3)
        mA[10] = mB[10] = sc.read_vec(m10, vals3); mA[12] = mB[12] = sc.read_vec(m12, vals3)

        S_R2 = list(midR3)
        for a, b, c, d, mi, mj in b3.G_COL:
            inv_g_py(S_R2, a, b, c, d, mA[sch3[mi]], mA[sch3[mj]])
        sch2 = b3.round_sched("blake3", 2)
        sR1A, sR1B = list(S_R2), list(S_R2)
        for a, b, c, d, mi, mj in reversed(b3.G_DIAG):
            inv_g_py(sR1A, a, b, c, d, mA[sch2[mi]], mA[sch2[mj]])
            inv_g_py(sR1B, a, b, c, d, mB[sch2[mi]], mB[sch2[mj]])
        for a, b, c, d, mi, mj in reversed(b3.G_COL):
            inv_g_py(sR1A, a, b, c, d, mA[sch2[mi]], mA[sch2[mj]])
            inv_g_py(sR1B, a, b, c, d, mB[sch2[mi]], mB[sch2[mj]])
        res = verify_r2r3_witness(sR1A, sR1B, mA, mB)
        assert res["active_dm"] == [2, 3, 11, 13] and res["active_dS_R1"] == [0, 10]
        assert res["r2_full512_eq"] and res["r3_folded256_eq"] and not res["r3_full512_eq"]
        print("[VERIFIED]", res)
        return sR1A, sR1B, mA, mB, res


def self_test():
    w = VERIFIED_WITNESS
    res = verify_r2r3_witness(w["sR1A"], w["sR1B"], w["mA"], w["mB"])
    assert res["active_dm"] == [2, 3, 11, 13], res
    assert res["active_dS_R1"] == [0, 10], res
    assert res["r2_full512_eq"] is True, res
    assert res["r3_full512_eq"] is False, res
    assert res["r3_folded256_eq"] is True, res
    # Verify Stage 1 CNF builder succeeds cleanly
    cnf1, _ = build_stage1()
    assert cnf1.nv > 9000 and len(cnf1.cl) > 35000
    print("[self-test] blake3_r2r3_decoupled_solver.py OK "
          f"(R2 full512=True, R3 folded256=True, dS_R1={res['active_dS_R1']}, dm={res['active_dm']})")


def main():
    ap = argparse.ArgumentParser(description="Reverse 3-stage BLAKE3 R2(Goldzweig {0,10}) + R3(Folded) solver")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--solve", action="store_true")
    ap.add_argument("--solver", default=None, help="Path to kissat binary (always use kissat, not cadical --sat)")
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--tlim", type=int, default=180)
    args = ap.parse_args()
    if args.self_test or not args.solve:
        self_test()
    if args.solve:
        kbin = sc.find_bin(args.solver, ["kissat"])
        if not kbin:
            raise SystemExit("kissat binary required (pass --solver /path/to/kissat)")
        solve_full(kbin, workers=args.workers, tlim=args.tlim)


if __name__ == "__main__":
    main()
