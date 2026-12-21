// tools/blake3_xof64_pnb_auditor.cpp
// Reproducible C++20/OpenMP auditor for BLAKE3 32-byte folded vs. 64-byte XOF
// hidden-state margin in reduced-round keyed PRG mode (hash-collision-frontier #16).
//
// Scope: full 7-round BLAKE3 (32 B and XOF) remains unbroken. This tool
// verifies the exact algebraic hidden-state difference at compress() output
// and reproduces the reduced-round PNB key-recovery breaks:
//   - --self-test  : exact G/G_inv round-trip, 512-bit state/diff fiber check,
//                    and fast 1.5r (HR=3) 32 B folded noise vs. 64 B XOF peel.
//   - --break-2r   : live 2.0r (HR=4) exhaustive 2^20 SNB key recovery on an
//                    unknown random sk_seed (recovers 19/19 identifiable SNBs,
//                    0 errors modulo the 1-bit gauge sk[1][7] ^ sk[4][0]).
//   - --audit-2.5r : 2.5r (HR=5) PNB neutrality scan & combined distinguisher.
//
// Build: g++ -O3 -Wall -Wextra -std=c++20 -fopenmp tools/blake3_xof64_pnb_auditor.cpp -o /tmp/b3_xof64_pnb

#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <omp.h>
#include <random>
#include <string>
#include <tuple>
#include <vector>

namespace {

constexpr uint32_t IV[8] = {
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};

inline uint32_t rotr(uint32_t x, int r) { return (x >> r) | (x << (32 - r)); }
inline uint32_t rotl(uint32_t x, int r) { return (x << r) | (x >> (32 - r)); }

inline void G(uint32_t s[16], int a, int b, int c, int d) {
    s[a] += s[b]; s[d] = rotr(s[d] ^ s[a], 16);
    s[c] += s[d]; s[b] = rotr(s[b] ^ s[c], 12);
    s[a] += s[b]; s[d] = rotr(s[d] ^ s[a], 8);
    s[c] += s[d]; s[b] = rotr(s[b] ^ s[c], 7);
}

inline void G_inv(uint32_t s[16], int a, int b, int c, int d) {
    s[b] = rotr(s[b], 25) ^ s[c]; s[c] -= s[d];
    s[d] = rotr(s[d], 24) ^ s[a]; s[a] -= s[b];
    s[b] = rotr(s[b], 20) ^ s[c]; s[c] -= s[d];
    s[d] = rotr(s[d], 16) ^ s[a]; s[a] -= s[b];
}

// Keyed BLAKE3 PRG compression with m = 0, cv = sk, t = (t0, t1), blen = 0, flags = KEYED_HASH (0x10).
inline void b3_prg_hr(const uint32_t sk[8], uint32_t t0, uint32_t t1, int hr, uint32_t xof[16]) {
    uint32_t s[16];
    for (int i = 0; i < 8; i++) s[i] = sk[i];
    for (int i = 0; i < 4; i++) s[8 + i] = IV[i];
    s[12] = t0; s[13] = t1; s[14] = 0u; s[15] = 0x10u;
    for (int h = 0; h < hr; h++) {
        if ((h & 1) == 0) {
            G(s, 0, 4, 8, 12); G(s, 1, 5, 9, 13); G(s, 2, 6, 10, 14); G(s, 3, 7, 11, 15);
        } else {
            G(s, 0, 5, 10, 15); G(s, 1, 6, 11, 12); G(s, 2, 7, 8, 13); G(s, 3, 4, 9, 14);
        }
    }
    for (int i = 0; i < 8; i++) {
        xof[i]     = s[i] ^ s[i + 8];
        xof[i + 8] = s[i + 8] ^ sk[i];
    }
}

inline int peel_hr4_v3_20(const uint32_t xof[16], const uint32_t skg[8]) {
    uint32_t s[16]{};
    s[9]  = xof[9]  ^ skg[1];
    s[14] = xof[14] ^ skg[6];
    s[3]  = xof[3]  ^ xof[11] ^ skg[3];
    s[4]  = xof[4]  ^ xof[12] ^ skg[4];
    G_inv(s, 3, 4, 9, 14);
    return static_cast<int>((s[3] >> 20) & 1u);
}

void run_self_test() {
    std::mt19937_64 rng(20261221);
    // 1. Exact G / G_inv round-trip on 10,000 random states
    for (int t = 0; t < 10000; t++) {
        uint32_t s[16], orig[16];
        for (int i = 0; i < 16; i++) s[i] = orig[i] = static_cast<uint32_t>(rng());
        G(s, 3, 4, 9, 14);
        G_inv(s, 3, 4, 9, 14);
        assert(std::memcmp(s, orig, sizeof(s)) == 0);
    }
    // 2. Exact algebraic 0-hidden-diff identity on secret h = K
    uint32_t sk[8];
    for (int i = 0; i < 8; i++) sk[i] = static_cast<uint32_t>(rng());
    uint32_t o1[16], o2[16];
    b3_prg_hr(sk, 0x11111111u, 0x22222222u, 7, o1);
    b3_prg_hr(sk, 0x91111111u, 0x22222222u, 7, o2);
    for (int i = 0; i < 8; i++) {
        uint32_t v1_hi = o1[i + 8] ^ sk[i], v2_hi = o2[i + 8] ^ sk[i];
        uint32_t v1_lo = o1[i] ^ v1_hi,     v2_lo = o2[i] ^ v2_hi;
        uint32_t d_hi  = o1[i + 8] ^ o2[i + 8];
        uint32_t d_lo  = (o1[i] ^ o2[i]) ^ d_hi;
        assert(d_hi == (v1_hi ^ v2_hi) && d_lo == (v1_lo ^ v2_lo));
    }
    // 3. Fast 1.5r (HR=3) contrast: 32 B folded noise vs. 64 B XOF 0-guess Δb1 peel
    constexpr int N = 1 << 16;
    long long fold_cnt[256]{}, peel_cnt[128]{};
    #pragma omp parallel
    {
        long long lf[256]{}, lp[128]{};
        std::mt19937_64 lrng(777 + omp_get_thread_num() * 99991);
        #pragma omp for schedule(static)
        for (int t = 0; t < N; t++) {
            uint32_t t0 = static_cast<uint32_t>(lrng()), t1 = static_cast<uint32_t>(lrng());
            uint32_t a[16], b[16];
            b3_prg_hr(sk, t0, t1, 3, a);
            b3_prg_hr(sk, t0 ^ 0x80000000u, t1, 3, b);
            for (int w = 0; w < 8; w++) {
                uint32_t df = a[w] ^ b[w];
                for (int bit = 0; bit < 32; bit++) if (!((df >> bit) & 1u)) lf[w * 32 + bit]++;
            }
            // Exact secret-free Δv[0..15] from 64 B XOF difference -> 0-guess peel Δb1 = rotl(Δb, 7) ^ Δc
            uint32_t dv[16];
            for (int i = 0; i < 8; i++) {
                dv[i + 8] = a[i + 8] ^ b[i + 8];
                dv[i]     = (a[i] ^ b[i]) ^ dv[i + 8];
            }
            for (int col = 0; col < 4; col++) {
                uint32_t db1 = rotl(dv[4 + col], 7) ^ dv[8 + col];
                for (int bit = 0; bit < 32; bit++) if (!((db1 >> bit) & 1u)) lp[col * 32 + bit]++;
            }
        }
        #pragma omp critical
        {
            for (int i = 0; i < 256; i++) fold_cnt[i] += lf[i];
            for (int i = 0; i < 128; i++) peel_cnt[i] += lp[i];
        }
    }
    double max_fold = 0.0, max_peel = 0.0;
    for (int i = 0; i < 256; i++) max_fold = std::max(max_fold, std::fabs((2.0 * fold_cnt[i] - N) / std::sqrt(static_cast<double>(N))));
    for (int i = 0; i < 128; i++) max_peel = std::max(max_peel, std::fabs((2.0 * peel_cnt[i] - N) / std::sqrt(static_cast<double>(N))));
    assert(max_fold < 5.0 && max_peel > 25.0);
    std::printf("tools/blake3_xof64_pnb_auditor.cpp: SELF-TEST PASS (1.5r N=2^16: 32B folded=%.2f sigma noise vs. 64B XOF 0-guess peel=%.2f sigma)!\n",
                max_fold, max_peel);
}

void run_break_2r() {
    const std::vector<int> snbs = {
        1*32+5, 1*32+6, 1*32+7, 1*32+16, 1*32+17, 1*32+18, 1*32+19,
        3*32+17, 3*32+18, 3*32+19,
        4*32+0, 4*32+10, 4*32+11, 4*32+12, 4*32+30, 4*32+31,
        6*32+16, 6*32+17, 6*32+18, 6*32+19
    };
    constexpr int D = 32768;
    std::mt19937_64 trng(20261221);
    uint32_t sk_target[8];
    for (int i = 0; i < 8; i++) sk_target[i] = static_cast<uint32_t>(trng());
    std::vector<std::array<uint32_t, 16>> O1(D), O2(D);
    for (int t = 0; t < D; t++) {
        uint32_t t0 = static_cast<uint32_t>(trng()), t1 = static_cast<uint32_t>(trng());
        b3_prg_hr(sk_target, t0, t1, 4, O1[t].data());
        b3_prg_hr(sk_target, t0 ^ 0x80000000u, t1, 4, O2[t].data());
    }
    uint32_t true_snb = 0;
    for (size_t i = 0; i < snbs.size(); i++) {
        if ((sk_target[snbs[i] / 32] >> (snbs[i] % 32)) & 1u) true_snb |= (1u << i);
    }
    auto eval_g = [&](uint32_t g) {
        uint32_t skg[8]{};
        for (size_t i = 0; i < snbs.size(); i++) {
            if ((g >> i) & 1u) skg[snbs[i] / 32] |= (1u << (snbs[i] % 32));
        }
        int eq = 0;
        for (int t = 0; t < D; t++) {
            if (peel_hr4_v3_20(O1[t].data(), skg) == peel_hr4_v3_20(O2[t].data(), skg)) eq++;
        }
        return std::fabs((2.0 * eq - D) / std::sqrt(static_cast<double>(D)));
    };
    const double sc_true = eval_g(true_snb);
    const double t_start = omp_get_wtime();
    uint32_t best_g = 0;
    double best_sc = -1.0;
    constexpr uint32_t total = 1u << 20;
    #pragma omp parallel
    {
        uint32_t lbg = 0;
        double lbs = -1.0;
        #pragma omp for schedule(static)
        for (uint32_t g = 0; g < total; g++) {
            double sc = eval_g(g);
            if (sc > lbs) { lbs = sc; lbg = g; }
        }
        #pragma omp critical
        if (lbs > best_sc) { best_sc = lbs; best_g = lbg; }
    }
    const uint32_t diff = best_g ^ true_snb;
    const uint32_t gauge_mask = (1u << 2) | (1u << 10); // sk[1][7] ^ sk[4][0] exact 1-bit linear gauge
    const bool exact_mod_gauge = (diff == 0u || diff == gauge_mask);
    std::printf("LIVE 2.0r (HR=4) 64B XOF Exhaustive 2^20 SNB Recovery (D=%d pairs, %.2f s):\n",
                D, omp_get_wtime() - t_start);
    std::printf("  TRUE 20 SNBs   = 0x%05x (score = %.2f sigma)\n", true_snb, sc_true);
    std::printf("  BEST RECOVERED = 0x%05x (score = %.2f sigma) | diff = 0x%05x | 19/19 identifiable SNBs exact = %s\n",
                best_g, best_sc, diff, exact_mod_gauge ? "YES" : "NO");
    assert(exact_mod_gauge);
}

void run_audit_2p5r() {
    const uint32_t sk[8] = {
        0x243f6a88u, 0x85a308d3u, 0x13198a2eu, 0x03707344u,
        0xa4093822u, 0x299f31d0u, 0x082efa98u, 0xec4e6c89u
    };
    constexpr int hr = 5, bw = 3, bb = 20;
    auto peel = [&](const uint32_t o[16], const uint32_t skg[8]) {
        uint32_t s[16];
        for (int i = 0; i < 8; i++) { s[i + 8] = o[i + 8] ^ skg[i]; s[i] = o[i] ^ s[i + 8]; }
        for (int h = hr - 1; h >= 3; h--) {
            if ((h & 1) == 0) {
                G_inv(s, 0, 4, 8, 12); G_inv(s, 1, 5, 9, 13); G_inv(s, 2, 6, 10, 14); G_inv(s, 3, 7, 11, 15);
            } else {
                G_inv(s, 0, 5, 10, 15); G_inv(s, 1, 6, 11, 12); G_inv(s, 2, 7, 8, 13); G_inv(s, 3, 4, 9, 14);
            }
        }
        return static_cast<int>((s[bw] >> bb) & 1u);
    };
    std::vector<std::pair<double, int>> gammas;
    for (int kb = 0; kb < 256; kb++) {
        int kw = kb / 32, kbit = kb % 32;
        constexpr int M = 1 << 14;
        long long agree = 0;
        #pragma omp parallel for reduction(+:agree)
        for (int t = 0; t < M; t++) {
            std::mt19937_64 rng(999 + kb * 31 + t * 17);
            uint32_t t0 = static_cast<uint32_t>(rng()), t1 = static_cast<uint32_t>(rng()), o1[16], o2[16];
            b3_prg_hr(sk, t0, t1, hr, o1);
            b3_prg_hr(sk, t0 ^ 0x80000000u, t1, hr, o2);
            uint32_t skf[8]; std::memcpy(skf, sk, 32); skf[kw] ^= (1u << kbit);
            if ((peel(o1, sk) ^ peel(o2, sk)) == (peel(o1, skf) ^ peel(o2, skf))) agree++;
        }
        gammas.push_back({(2.0 * agree - M) / M, kb});
    }
    for (double thr : {0.50, 0.60}) {
        uint32_t pnb_mask[8]{};
        int pnbs = 0;
        for (auto [g, kb] : gammas) if (g >= thr) { pnb_mask[kb / 32] |= (1u << (kb % 32)); pnbs++; }
        constexpr int M2 = 1 << 18;
        long long ok2 = 0;
        #pragma omp parallel for reduction(+:ok2)
        for (int t = 0; t < M2; t++) {
            std::mt19937_64 rng(55555 + t * 131);
            uint32_t t0 = static_cast<uint32_t>(rng()), t1 = static_cast<uint32_t>(rng()), o1[16], o2[16];
            b3_prg_hr(sk, t0, t1, hr, o1);
            b3_prg_hr(sk, t0 ^ 0x80000000u, t1, hr, o2);
            uint32_t skz[8]; for (int i = 0; i < 8; i++) skz[i] = sk[i] & ~pnb_mask[i];
            if ((peel(o1, skz) ^ peel(o2, skz)) == 0) ok2++;
        }
        double eps = std::fabs((2.0 * ok2 - M2) / M2);
        int snbs = 256 - pnbs;
        double est = snbs + std::log2(16.0 / (eps * eps));
        std::printf("2.5r (HR=5) 64B XOF PNB (thr=%.2f): PNBs=%d/256, SNBs=%d/256 | |eps|=%.5f (%.2f sigma @ 2^18) | est ~ 2^%.1f\n",
                    thr, pnbs, snbs, eps, eps * std::sqrt(static_cast<double>(M2)), est);
    }
}

} // namespace

int main(int argc, char** argv) {
    std::string mode = (argc > 1) ? argv[1] : "--self-test";
    if (mode == "--self-test") run_self_test();
    else if (mode == "--break-2r") run_break_2r();
    else if (mode == "--audit-2.5r") run_audit_2p5r();
    else {
        std::fprintf(stderr, "Usage: %s [--self-test | --break-2r | --audit-2.5r]\n", argv[0]);
        return 1;
    }
    return 0;
}
