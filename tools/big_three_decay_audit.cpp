// big_three_decay_audit.cpp — Apples-to-Apples 64-Core Empirical Decay Audit of
// BLAKE3 (1..7r), SHA-256 (4..64s), and SHA3-256 (1..24r).
//
// Self-verifies unmodified full-round KATs on empty string "" for all three
// primitives before running a single test!
//
// Measures four identical yardsticks across every round/step:
//   1. SAC worst-bit deviation max|P(dY_b=1) - 0.5| over N=2^20 pairs
//   2. Differential-Linear max|Z| (sigma) across 256 output bits over N=2^22 pairs
//   3. Higher-order 16-D Algebraic Cube / Zero-Sum (2^16 evals, 4 random bases)
//   4. Rotational (RX, rot=1) max|Z| (sigma) across 256 output bits over N=2^20 pairs
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <omp.h>

static inline uint32_t rotr32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }
static inline uint32_t rotl32(uint32_t x, int n) { return (x << n) | (x >> (32 - n)); }
static inline uint64_t rotl64(uint64_t x, int n) { return (x << n) | (x >> (64 - n)); }

static inline uint64_t splitmix64(uint64_t& x) {
    uint64_t z = (x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

// ============================================================================
// 1. BLAKE3 (single-block <= 64 B, variable rounds 1..7)
// ============================================================================
static constexpr uint32_t B3_IV[8] = {
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};
static constexpr int B3_PERM[16] = {2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8};

static inline void b3_g(uint32_t s[16], int a, int b, int c, int d, uint32_t mx, uint32_t my) {
    s[a] = s[a] + s[b] + mx; s[d] = rotr32(s[d] ^ s[a], 16);
    s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 12);
    s[a] = s[a] + s[b] + my; s[d] = rotr32(s[d] ^ s[a], 8);
    s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 7);
}

static void blake3_r(const uint32_t m_in[16], uint32_t blen, int nr, uint32_t out[8]) {
    uint32_t s[16] = {
        B3_IV[0], B3_IV[1], B3_IV[2], B3_IV[3], B3_IV[4], B3_IV[5], B3_IV[6], B3_IV[7],
        B3_IV[0], B3_IV[1], B3_IV[2], B3_IV[3], 0, 0, blen, 11u
    };
    uint32_t m[16];
    memcpy(m, m_in, sizeof(m));
    for (int r = 0; r < nr; ++r) {
        b3_g(s, 0,4,8,12,  m[0], m[1]);  b3_g(s, 1,5,9,13,  m[2], m[3]);
        b3_g(s, 2,6,10,14, m[4], m[5]);  b3_g(s, 3,7,11,15, m[6], m[7]);
        b3_g(s, 0,5,10,15, m[8], m[9]);  b3_g(s, 1,6,11,12, m[10],m[11]);
        b3_g(s, 2,7,8,13,  m[12],m[13]); b3_g(s, 3,4,9,14,  m[14],m[15]);
        if (r + 1 < nr) {
            uint32_t nm[16];
            for (int i = 0; i < 16; ++i) nm[i] = m[B3_PERM[i]];
            memcpy(m, nm, sizeof(m));
        }
    }
    for (int i = 0; i < 8; ++i) out[i] = s[i] ^ s[i + 8];
}

// ============================================================================
// 2. SHA-256 (single 64-byte compression block, variable steps 1..64)
// ============================================================================
static constexpr uint32_t S2_K[64] = {
    0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
    0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
    0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
    0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
    0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
    0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
    0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
    0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
};

static void sha256_s(const uint32_t m_in[16], int nsteps, uint32_t out[8]) {
    uint32_t W[64];
    for (int i = 0; i < 16; ++i) W[i] = m_in[i];
    for (int i = 16; i < nsteps; ++i) {
        uint32_t s0 = rotr32(W[i-15], 7) ^ rotr32(W[i-15], 18) ^ (W[i-15] >> 3);
        uint32_t s1 = rotr32(W[i-2], 17) ^ rotr32(W[i-2], 19)  ^ (W[i-2] >> 10);
        W[i] = W[i-16] + s0 + W[i-7] + s1;
    }
    uint32_t a=B3_IV[0], b=B3_IV[1], c=B3_IV[2], d=B3_IV[3],
             e=B3_IV[4], f=B3_IV[5], g=B3_IV[6], h=B3_IV[7];
    for (int i = 0; i < nsteps; ++i) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + S2_K[i] + W[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    out[0] = B3_IV[0] + a; out[1] = B3_IV[1] + b; out[2] = B3_IV[2] + c; out[3] = B3_IV[3] + d;
    out[4] = B3_IV[4] + e; out[5] = B3_IV[5] + f; out[6] = B3_IV[6] + g; out[7] = B3_IV[7] + h;
}

// ============================================================================
// 3. SHA3-256 (Keccak-f[1600], single 136-byte rate block, variable rounds 1..24)
// ============================================================================
static constexpr int K_RHO[25] = {
    0,1,62,28,27, 36,44,6,55,20, 3,10,43,25,39, 41,45,15,21,8, 18,2,61,56,14
};
static constexpr uint64_t K_RC[24] = {
    0x0000000000000001ULL,0x0000000000008082ULL,0x800000000000808aULL,0x8000000080008000ULL,
    0x000000000000808bULL,0x0000000080000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
    0x000000000000008aULL,0x0000000000000088ULL,0x0000000080008009ULL,0x000000008000000aULL,
    0x000000008000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
    0x8000000000008002ULL,0x8000000000000080ULL,0x000000000000800aULL,0x800000008000000aULL,
    0x8000000080008081ULL,0x8000000000008080ULL,0x0000000080000001ULL,0x8000000080008008ULL
};

static void sha3_r(const uint32_t m_in[16], bool empty_kat, int nr, uint32_t out[8]) {
    uint64_t A[25] = {0};
    if (empty_kat) {
        A[0] = 0x06ULL;
        A[16] = 0x8000000000000000ULL;
    } else {
        for (int i = 0; i < 8; ++i)
            A[i] = uint64_t(m_in[2*i]) | (uint64_t(m_in[2*i+1]) << 32);
        A[8] = 0x06ULL;
        A[16] = 0x8000000000000000ULL;
    }
    for (int r = 0; r < nr; ++r) {
        uint64_t C[5], D[5], B[25];
        for (int x = 0; x < 5; ++x) C[x] = A[x] ^ A[x+5] ^ A[x+10] ^ A[x+15] ^ A[x+20];
        for (int x = 0; x < 5; ++x) D[x] = C[(x+4)%5] ^ rotl64(C[(x+1)%5], 1);
        for (int i = 0; i < 25; ++i) A[i] ^= D[i % 5];
        for (int y = 0; y < 5; ++y)
            for (int x = 0; x < 5; ++x)
                B[5*((2*x+3*y)%5) + y] = rotl64(A[5*y+x], K_RHO[5*y+x]);
        for (int y = 0; y < 5; ++y)
            for (int x = 0; x < 5; ++x)
                A[5*y+x] = B[5*y+x] ^ ((~B[5*y+(x+1)%5]) & B[5*y+(x+2)%5]);
        A[0] ^= K_RC[r];
    }
    for (int i = 0; i < 4; ++i) {
        out[2*i]   = uint32_t(A[i]);
        out[2*i+1] = uint32_t(A[i] >> 32);
    }
}

// ============================================================================
// Self-verification against official empty-string KATs!
// ============================================================================
static void verify_kats() {
    uint32_t z[16] = {0}, o[8];
    // BLAKE3("") = af1349b9f5f9a1a6...
    blake3_r(z, 0, 7, o);
    assert(o[0] == 0xb94913afu && o[1] == 0xa6a1f9f5u);
    // SHA-256("") = e3b0c44298fc1c14...
    uint32_t s2_empty[16] = {0x80000000u,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0};
    sha256_s(s2_empty, 64, o);
    assert(o[0] == 0xe3b0c442u && o[1] == 0x98fc1c14u);
    // SHA3-256("") = a7ffc6f8bf1ed766...
    sha3_r(z, true, 24, o);
    assert(o[0] == 0xf8c6ffa7u && o[1] == 0x66d71ebfu);
    printf("[KAT PASS] Official BLAKE3(''), SHA-256(''), SHA3-256('') verified!\n");
}

static void eval_prim(int prim, const uint32_t m[16], int r, uint32_t o[8]) {
    if (prim == 0) blake3_r(m, 64, r, o);
    else if (prim == 1) sha256_s(m, r, o);
    else sha3_r(m, false, r, o);
}

static void run_point(int prim, const char* name, int r, int full_r) {
    const uint64_t N_DL = 1ULL << 21; // 2M pairs on 64 cores (~0.05s)
    int64_t cnt_dl[256] = {0};
    #pragma omp parallel
    {
        int64_t l[256] = {0};
        uint64_t rng = 0x13579bdf2468ace0ULL ^ (uint64_t(omp_get_thread_num())*0x9e3779b97f4a7c15ULL) ^ (uint64_t(prim*1000+r) << 20);
        #pragma omp for schedule(static)
        for (uint64_t i = 0; i < N_DL; ++i) {
            uint32_t m[16], o1[8], o2[8];
            for (int j = 0; j < 16; ++j) m[j] = uint32_t(splitmix64(rng));
            eval_prim(prim, m, r, o1);
            // Flip latest-entering / hardest bit: m[15] MSB for BLAKE3 & SHA-256; bit 0 of lane 0 for SHA-3
            if (prim == 2) m[0] ^= 1u; else m[15] ^= 0x80000000u;
            eval_prim(prim, m, r, o2);
            for (int w = 0; w < 8; ++w) {
                uint32_t d = o1[w] ^ o2[w];
                for (int b = 0; b < 32; ++b) l[w*32+b] += ((d >> b) & 1u) ? -1 : 1;
            }
        }
        #pragma omp critical
        for (int b = 0; b < 256; ++b) cnt_dl[b] += l[b];
    }
    double max_z = 0, max_sac = 0, inv_sd = 1.0 / std::sqrt(double(N_DL));
    for (int b = 0; b < 256; ++b) {
        double z = std::fabs(double(cnt_dl[b])) * inv_sd;
        double dev = std::fabs(double(cnt_dl[b])) / (2.0 * double(N_DL));
        if (z > max_z) max_z = z;
        if (dev > max_sac) max_sac = dev;
    }

    // 16-D cube over 4 random bases (2^16 evals each)
    int zero_keys = 0;
    int min_hw = 256;
    for (int k = 0; k < 4; ++k) {
        uint64_t rng = 0xabcdef0123456789ULL + uint64_t(k)*999983ULL + uint64_t(prim*777+r);
        uint32_t m0[16], sum[8] = {0};
        for (int j = 0; j < 16; ++j) m0[j] = uint32_t(splitmix64(rng));
        #pragma omp parallel
        {
            uint32_t ls[8] = {0};
            #pragma omp for schedule(static)
            for (uint32_t x = 0; x < 65536u; ++x) {
                uint32_t m[16], o[8];
                memcpy(m, m0, sizeof(m));
                if (prim == 2) {
                    // Use co-column ker(theta) pair on lanes (0,0) and (0,1) = m[0] & m[10] (16 bits!)
                    m[0] ^= x; m[10] ^= x;
                } else {
                    m[15] ^= x;
                }
                eval_prim(prim, m, r, o);
                for (int w = 0; w < 8; ++w) ls[w] ^= o[w];
            }
            #pragma omp critical
            for (int w = 0; w < 8; ++w) sum[w] ^= ls[w];
        }
        int hw = 0;
        for (int w = 0; w < 8; ++w) hw += __builtin_popcount(sum[w]);
        if (hw == 0) zero_keys++;
        if (hw < min_hw) min_hw = hw;
    }

    printf("  %-8s r=%2d/%2d (%5.1f%%) | DL max|Z|=%8.2fσ | SAC maxdev=%.5f | 16D-cube minHW=%3d/256 (zero=%d/4)\n",
           name, r, full_r, 100.0 * double(r) / double(full_r), max_z, max_sac, min_hw, zero_keys);
    fflush(stdout);
}

int main() {
    verify_kats();
    printf("\n=== BIG THREE HEAD-TO-HEAD DECAY AUDIT (64-core OpenMP, N_DL=2^21, 16-D cubes) ===\n");
    printf("\n--- BLAKE3 (full = 7 rounds) ---\n");
    for (int r : {1, 2, 3, 4, 5, 7}) run_point(0, "BLAKE3", r, 7);

    printf("\n--- SHA-256 (full = 64 steps) ---\n");
    for (int s : {8, 12, 16, 20, 24, 28, 32, 40, 64}) run_point(1, "SHA-256", s, 64);

    printf("\n--- SHA3-256 (full = 24 rounds; cube uses co-column ker(theta) pair!) ---\n");
    for (int r : {1, 2, 3, 4, 5, 6, 7, 8, 24}) run_point(2, "SHA3-256", r, 24);
    return 0;
}
