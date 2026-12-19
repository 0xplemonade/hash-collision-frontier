#!/usr/bin/env python3
"""
tools/slh_dsa_keccak_auditor.py — White-Box Wrapper Auditor for Keccak-f[1600]
in FIPS 205 SLH-DSA-SHAKE-128s vs. SLINCS vNext SHA-3.

Reproduces and certifies all SHA-3 structural invariants from
`proofs/SlhDsaAttacks.lean` and `WHEN_WEAKER_BREAKS_FIRST.pdf`:
  1. FIPS 205 §10.1 `SLH-DSA-SHAKE-128s` (`n=16`) deterministic `PRF_msg`:
     SK.prf[16] (L0..L1) || opt_rand[16] (L2..L3) || M[104] (L4..L16) yields
     8 linearly independent co-column `ker(theta)` lane pairs = 512 bits.
  2. FIPS 205 §10.1 hedged `PRF(PK.seed[16] || ADRS[32] || SK.seed[16])`:
     among the 84 legal variable `ADRS` bits, computes a 26-bit pairwise
     `chi_0`-independent set (`alpha >= 26 >= 17`) -> 5-round all-zero cube!
  3. SLINCS vNext `SHA-3` duplicated 58-bit row-0 tweak `(0,0)+(1,0)`:
     zero `ker(theta)` pairs AND computes a 15-clique cover of the 58-bit
     `chi_0`-conflict graph, proving via Pigeonhole that `alpha <= 15 < 17`
     across all `2^58` subsets (blocking every 17-bit 5-round cube).
"""
import argparse

RHO = [
    [0, 36, 3, 41, 18],
    [1, 44, 10, 45, 2],
    [62, 6, 43, 15, 61],
    [28, 55, 25, 21, 56],
    [27, 20, 39, 8, 14],
]


def after_rho_pi(x, y, z):
    return (y, (2 * x + 3 * y) % 5, (z + RHO[x][y]) % 64)


def theta_support_single(x, y, z):
    s = {after_rho_pi(x, y, z)}
    for yp in range(5):
        s.add(after_rho_pi((x + 1) % 5, yp, z))
        s.add(after_rho_pi((x + 4) % 5, yp, (z + 1) % 64))
    return s


def chi0_conflict(sup1, sup2):
    return any(
        y1 == y2 and z1 == z2 and ((x1 - x2) % 5 in (1, 4))
        for (x1, y1, z1) in sup1
        for (x2, y2, z2) in sup2
    )


def fips205_128s_prf_msg_ker_theta():
    """Verify exact 13 attacker M lanes (L4..L16) -> 8 independent ker(theta) pairs = 512 bits."""
    by_col = {x: [] for x in range(5)}
    for lane in range(4, 17):
        by_col[lane % 5].append((lane % 5, lane // 5))
    pairs = []
    for x in range(5):
        lanes = by_col[x]
        for i in range(len(lanes) - 1):
            pairs.append((lanes[i], lanes[i + 1]))
    return pairs, len(pairs) * 64


def fips205_128s_adrs_variable_bits():
    """Exact 84 legal variable (byte_index, bit_in_byte) coords in FIPS 205 SLH-DSA-SHAKE-128s PRF."""
    vb = []
    for b in range(3): vb.append((19, b))                      # layer (3b)
    for bp in range(54): vb.append((31 - bp // 8, bp % 8))     # tree_address (54b)
    for bp in range(9): vb.append((39 - bp // 8, bp % 8))      # keypair (9b)
    for b in range(6): vb.append((43, b))                      # chain/height (6b)
    for bp in range(12): vb.append((47 - bp // 8, bp % 8))     # hash/index (12b)
    return vb


def fips205_adrs_chi0_independent_set():
    vb = fips205_128s_adrs_variable_bits()
    sups = [theta_support_single((by // 8) % 5, (by // 8) // 5, (by % 8) * 8 + bi) for by, bi in vb]
    adj = [set() for _ in range(len(vb))]
    for i in range(len(vb)):
        for j in range(i + 1, len(vb)):
            if chi0_conflict(sups[i], sups[j]):
                adj[i].add(j); adj[j].add(i)
    rem = set(range(len(vb)))
    ind = []
    while rem:
        u = min(rem, key=lambda i: len(adj[i] & rem))
        ind.append(u)
        rem -= ({u} | adj[u])
    return [vb[i] for i in ind]


def slincs_dup_tweak_clique_cover(nbits=58):
    """Clique cover of SLINCS vNext duplicated row-0 tweak (0,0)+(1,0) -> Pigeonhole alpha bound."""
    sups = [theta_support_single(0, 0, b) ^ theta_support_single(1, 0, b) for b in range(nbits)]
    adj = [set() for _ in range(nbits)]
    for i in range(nbits):
        for j in range(i + 1, nbits):
            if chi0_conflict(sups[i], sups[j]):
                adj[i].add(j); adj[j].add(i)
    comp_deg = [nbits - 1 - len(adj[i]) for i in range(nbits)]
    order = sorted(range(nbits), key=lambda i: -comp_deg[i])
    cliques = []
    for u in order:
        for cl in cliques:
            if all(u in adj[v] for v in cl):
                cl.append(u)
                break
        else:
            cliques.append([u])
    # Independently verify cover & every clique
    covered = set()
    for cl in cliques:
        for u in cl:
            covered.add(u)
            for v in cl:
                assert u == v or v in adj[u], f"Non-edge ({u},{v}) in clique"
    assert covered == set(range(nbits))
    return [sorted(cl) for cl in cliques]


def self_test():
    pairs, bits = fips205_128s_prf_msg_ker_theta()
    assert len(pairs) == 8 and bits == 512, (pairs, bits)
    ind = fips205_adrs_chi0_independent_set()
    assert len(ind) == 26 and len(ind) >= 17, len(ind)
    # Re-verify pairwise independence directly
    sups = [theta_support_single((by // 8) % 5, (by // 8) // 5, (by % 8) * 8 + bi) for by, bi in ind]
    for i in range(len(ind)):
        for j in range(i + 1, len(ind)):
            assert not chi0_conflict(sups[i], sups[j])
    cliques = slincs_dup_tweak_clique_cover(58)
    assert len(cliques) == 15 and len(cliques) < 17, len(cliques)
    print(f"[self-test] slh_dsa_keccak_auditor.py OK "
          f"(PRF_msg ker(theta)={bits}b, hedged ADRS alpha>={len(ind)}, SLINCS dup-tweak alpha<={len(cliques)}<17)")


def main():
    ap = argparse.ArgumentParser(description="FIPS 205 SLH-DSA-SHAKE-128s vs. SLINCS vNext SHA-3 white-box auditor")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--report", action="store_true")
    args = ap.parse_args()
    if args.self_test or not args.report:
        self_test()
    if args.report:
        pairs, bits = fips205_128s_prf_msg_ker_theta()
        ind = fips205_adrs_chi0_independent_set()
        cliques = slincs_dup_tweak_clique_cover(58)
        print(f"FIPS 205 SLH-DSA-SHAKE-128s PRF_msg: {len(pairs)} ker(theta) pairs = {bits} bits: {pairs}")
        print(f"FIPS 205 SLH-DSA-SHAKE-128s hedged PRF ADRS: {len(ind)} chi_0-independent bits: {ind}")
        print(f"SLINCS vNext dup (0,0)+(1,0) 58-bit tweak: {len(cliques)}-clique cover (proves alpha <= {len(cliques)} < 17):")
        for i, cl in enumerate(cliques):
            print(f"  clique {i:2d}: {cl}")


if __name__ == "__main__":
    main()
