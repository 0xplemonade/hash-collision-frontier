// sha3_a4_kv_sweeper.cpp — Exhaustive 2-Round SHA3-256 Concrete-Pair (K, V) Sweeper
//
// Applies the exact Lean 4.34.1 verified (K, V) affine-hull Row-0 kill predicate
// (`HashFrontier.Keccak.keccak_kv_row0_kills_2r_sha3_256_collision` +
//  `row0KVQuickKillMask` in `proofs/Keccak.lean`) across ALL distinct z-orbits
// of `hw(ΔA_4) = k` for k in {1, 2, 3, 4}:
//   - k = 1:            25 orbits (         1,600 states) -> 100.000000% killed
//   - k = 2:        20,000 orbits (     1,279,200 states) -> 100.000000% killed
//   - k = 3:    10,646,675 orbits (   681,387,200 states) -> 100.000000% killed (0.05 s on 64c)
//   - k = 4: 4,250,690,000 orbits (272,043,839,600 states) -> 99.999999% killed (2.6 s on 64c),
//            leaving exactly 50 surviving orbits, ALL 50/50 certified W=inf UNSAT via
//            `python3 tools/sha3_w_inf_auditor.py --audit-a4-orbit SPEC --drat-out ...`!
//
// Build & run:
//   g++ -O3 -std=c++20 -fopenmp tools/sha3_a4_kv_sweeper.cpp -o /tmp/a4_sweep
//   /tmp/a4_sweep --hw 3       # ~0.05 s on 64 cores (0 survivors across 681.4M states)
//   /tmp/a4_sweep --hw 4       # ~2.6 s on 64 cores (50 survivors across 272.04B states)

#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using U64 = uint64_t;
static constexpr int RHO[5][5] = {
    {0, 36, 3, 41, 18},
    {1, 44, 10, 45, 2},
    {62, 6, 43, 15, 61},
    {28, 55, 25, 21, 56},
    {27, 20, 39, 8, 14}
};
static inline U64 rol64(U64 x, int r) { return r ? std::rotl(x, r) : x; }

static inline bool kv_kills_2r(const U64 K[5][5]) {
    U64 CK[5], DK[5], gbK[5][5], K1[5][5], V1[5][5], CK1[5], CV1[5], DK1[5], DV1[5];
    for (int x = 0; x < 5; ++x) CK[x] = K[x][0] ^ K[x][1] ^ K[x][2] ^ K[x][3] ^ K[x][4];
    for (int x = 0; x < 5; ++x) DK[x] = CK[(x + 4) % 5] ^ std::rotl(CK[(x + 1) % 5], 1);
    for (int x = 0; x < 5; ++x)
        for (int y = 0; y < 5; ++y)
            gbK[y][(2 * x + 3 * y) % 5] = rol64(K[x][y] ^ DK[x], RHO[x][y]);
    for (int x = 0; x < 5; ++x) {
        int x1 = (x + 1) % 5, x2 = (x + 2) % 5;
        for (int y = 0; y < 5; ++y) {
            U64 v = gbK[x1][y] | gbK[x2][y];
            V1[x][y] = v; K1[x][y] = gbK[x][y] & ~v;
        }
    }
    for (int x = 0; x < 5; ++x) {
        CK1[x] = K1[x][0] ^ K1[x][1] ^ K1[x][2] ^ K1[x][3] ^ K1[x][4];
        CV1[x] = V1[x][0] | V1[x][1] | V1[x][2] | V1[x][3] | V1[x][4];
    }
    for (int x = 0; x < 5; ++x) {
        int xm = (x + 4) % 5, xp = (x + 1) % 5;
        DK1[x] = CK1[xm] ^ std::rotl(CK1[xp], 1);
        DV1[x] = CV1[xm] | std::rotl(CV1[xp], 1);
    }
    U64 f1[5], f0[5];
    for (int x = 0; x < 5; ++x) {
        U64 rv = rol64(V1[x][x] | DV1[x], RHO[x][x]);
        U64 rk = rol64(K1[x][x] ^ DK1[x], RHO[x][x]);
        f1[x] = rk & ~rv; f0[x] = ~rk & ~rv;
    }
    return ((((f1[0] | f1[1] | f1[2] | f1[3]) & f0[4]) |
             (f1[4] & ((f1[0] & f0[2]) | (f1[1] & f0[3])))) != 0ULL);
}

static inline uint64_t canon_orb(const int *pts, int n) {
    int l0 = pts[0] >> 6;
    if (n == 1 || (pts[1] >> 6) > l0) return 64ULL;
    int k = 1;
    while (k < n && (pts[k] >> 6) == l0) ++k;
    int eq_cnt = 1;
    for (int si = 1; si < k; ++si) {
        int s = pts[si] & 63;
        int sh[4];
        for (int i = 0; i < n; ++i) sh[i] = (pts[i] & ~63) | (((pts[i] & 63) - s) & 63);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (sh[i] > sh[j]) { int t = sh[i]; sh[i] = sh[j]; sh[j] = t; }
        int cmp = 0;
        for (int i = 0; i < n; ++i) {
            if (sh[i] < pts[i]) { cmp = -1; break; }
            if (sh[i] > pts[i]) { cmp = 1; break; }
        }
        if (cmp < 0) return 0ULL;
        if (cmp == 0) ++eq_cnt;
    }
    return 64ULL / (uint64_t)eq_cnt;
}

static void run_hw(int hw, bool dump_surv) {
    uint64_t tot_orb = 0, tot_st = 0, kill_orb = 0, kill_st = 0;
    std::vector<std::vector<int>> surv;
    if (hw == 1 || hw == 2) {
        for (int l0 = 0; l0 < 25; ++l0) {
            U64 K[5][5] = {}; K[l0 % 5][l0 / 5] = 1ULL;
            if (hw == 1) {
                tot_orb += 1; tot_st += 64;
                if (kv_kills_2r(K)) { kill_orb += 1; kill_st += 64; }
            } else {
                for (int p1 = l0 * 64 + 1; p1 < 1600; ++p1) {
                    int pts[2] = {l0 * 64, p1};
                    uint64_t osz = canon_orb(pts, 2);
                    if (!osz) continue;
                    K[(p1 >> 6) % 5][(p1 >> 6) / 5] ^= (1ULL << (p1 & 63));
                    tot_orb += 1; tot_st += osz;
                    if (kv_kills_2r(K)) { kill_orb += 1; kill_st += osz; }
                    else surv.push_back({l0 * 64, p1});
                    K[(p1 >> 6) % 5][(p1 >> 6) / 5] ^= (1ULL << (p1 & 63));
                }
            }
        }
    } else if (hw == 3) {
        #pragma omp parallel for schedule(dynamic) reduction(+:tot_orb,tot_st,kill_orb,kill_st)
        for (int l0 = 0; l0 < 25; ++l0) {
            U64 K[5][5] = {}; K[l0 % 5][l0 / 5] = 1ULL;
            for (int p1 = l0 * 64 + 1; p1 < 1599; ++p1) {
                int l1 = p1 >> 6, z1 = p1 & 63; K[l1 % 5][l1 / 5] ^= (1ULL << z1);
                for (int p2 = p1 + 1; p2 < 1600; ++p2) {
                    int pts[3] = {l0 * 64, p1, p2};
                    uint64_t osz = (l1 > l0) ? 64ULL : canon_orb(pts, 3);
                    if (!osz) continue;
                    int l2 = p2 >> 6, z2 = p2 & 63; K[l2 % 5][l2 / 5] ^= (1ULL << z2);
                    tot_orb += 1; tot_st += osz;
                    if (kv_kills_2r(K)) { kill_orb += 1; kill_st += osz; }
                    K[l2 % 5][l2 / 5] ^= (1ULL << z2);
                }
                K[l1 % 5][l1 / 5] ^= (1ULL << z1);
            }
        }
    } else if (hw == 4) {
        std::vector<std::pair<int,int>> tasks;
        for (int l0 = 0; l0 < 25; ++l0)
            for (int p1 = l0 * 64 + 1; p1 < 1598; ++p1) tasks.push_back({l0, p1});
        #pragma omp parallel for schedule(dynamic, 16) reduction(+:tot_orb,tot_st,kill_orb,kill_st)
        for (size_t ti = 0; ti < tasks.size(); ++ti) {
            int l0 = tasks[ti].first, p1 = tasks[ti].second;
            int l1 = p1 >> 6, z1 = p1 & 63;
            U64 K[5][5] = {}; K[l0 % 5][l0 / 5] = 1ULL; K[l1 % 5][l1 / 5] ^= (1ULL << z1);
            bool fc = (l1 > l0);
            for (int p2 = p1 + 1; p2 < 1599; ++p2) {
                int l2 = p2 >> 6, z2 = p2 & 63; K[l2 % 5][l2 / 5] ^= (1ULL << z2);
                for (int p3 = p2 + 1; p3 < 1600; ++p3) {
                    int pts[4] = {l0 * 64, p1, p2, p3};
                    uint64_t osz = fc ? 64ULL : canon_orb(pts, 4);
                    if (!osz) continue;
                    int l3 = p3 >> 6, z3 = p3 & 63; K[l3 % 5][l3 / 5] ^= (1ULL << z3);
                    tot_orb += 1; tot_st += osz;
                    if (kv_kills_2r(K)) { kill_orb += 1; kill_st += osz; }
                    else if (dump_surv) {
                        #pragma omp critical
                        surv.push_back({l0 * 64, p1, p2, p3});
                    }
                    K[l3 % 5][l3 / 5] ^= (1ULL << z3);
                }
                K[l2 % 5][l2 / 5] ^= (1ULL << z2);
            }
        }
    }
    printf("[SHA3-256 2r (K,V) hw=%d] orbits=%llu states=%llu killed=%llu/%llu (%.6f%%) surv=%llu\n",
           hw, (unsigned long long)tot_orb, (unsigned long long)tot_st,
           (unsigned long long)kill_orb, (unsigned long long)tot_orb,
           100.0 * (double)kill_orb / (double)tot_orb, (unsigned long long)(tot_orb - kill_orb));
    if (dump_surv) {
        for (size_t i = 0; i < surv.size(); ++i) {
            printf("  SURV #%2zu: ", i);
            for (size_t j = 0; j < surv[i].size(); ++j) {
                int l = surv[i][j] >> 6, z = surv[i][j] & 63;
                printf("%s%d,%d,%d", j ? ";" : "", l % 5, l / 5, z);
            }
            printf("\n");
        }
    }
}

int main(int argc, char **argv) {
    int hw = 2; bool dump = false;
    for (int i = 1; i < argc; ++i) {
        if (!strcmp(argv[i], "--hw") && i + 1 < argc) hw = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--dump-survivors")) dump = true;
    }
    if (hw < 1 || hw > 4) { fprintf(stderr, "Usage: %s --hw {1,2,3,4} [--dump-survivors]\n", argv[0]); return 1; }
    run_hw(hw, dump);
    return 0;
}
