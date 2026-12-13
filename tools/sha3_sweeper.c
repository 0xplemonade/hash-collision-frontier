/*
 * sha3_sweeper.c — Fast OpenMP Gray-Code Sweeper for sha3_bilinear_connector.py headers
 *
 * Build:
 *   cc -O3 -march=native -fopenmp -DSUBSPACE_HEADER=\"/tmp/subspace.h\" tools/sha3_sweeper.c -o /tmp/sha3_sweeper -lm
 * Run:
 *   /tmp/sha3_sweeper [log2_trials]   (default: 24 -> 16.7M pairs, ~0.25 s on 64 threads)
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdatomic.h>
#include <omp.h>

#ifndef SUBSPACE_HEADER
#define SUBSPACE_HEADER "subspace.h"
#endif
#include SUBSPACE_HEADER

static int RHO[25], PI_MAP[25];
static uint64_t RC[24];

static inline uint64_t rol64(uint64_t v, int s) { return s ? ((v << s) | (v >> (64 - s))) : v; }

static void init_keccak(void) {
    memset(RHO, 0, sizeof(RHO));
    int x = 1, y = 0;
    for (int t = 0; t < 24; t++) {
        RHO[x + 5*y] = ((t + 1) * (t + 2) / 2) % 64;
        int nx = y, ny = (2*x + 3*y) % 5; x = nx; y = ny;
    }
    for (int xx = 0; xx < 5; xx++)
        for (int yy = 0; yy < 5; yy++)
            PI_MAP[xx + 5*yy] = yy + 5*((2*xx + 3*yy) % 5);
    uint8_t r = 1;
    for (int ir = 0; ir < 24; ir++) {
        uint64_t c = 0;
        for (int j = 0; j < 7; j++) {
            if (r & 1) c ^= (1ULL << ((1 << j) - 1));
            r = (uint8_t)((r << 1) ^ ((r & 0x80) ? 0x71 : 0));
        }
        RC[ir] = c;
    }
}

static inline void keccak_round(uint64_t A[25], int ir) {
    uint64_t C[5], D[5], B[25];
    for (int x = 0; x < 5; x++) C[x] = A[x] ^ A[x+5] ^ A[x+10] ^ A[x+15] ^ A[x+20];
    for (int x = 0; x < 5; x++) D[x] = C[(x+4)%5] ^ rol64(C[(x+1)%5], 1);
    for (int x = 0; x < 5; x++) {
        uint64_t d = D[x];
        A[x] ^= d; A[x+5] ^= d; A[x+10] ^= d; A[x+15] ^= d; A[x+20] ^= d;
    }
    for (int i = 0; i < 25; i++) B[PI_MAP[i]] = rol64(A[i], RHO[i]);
    for (int y = 0; y < 25; y += 5) {
        uint64_t b0=B[y], b1=B[y+1], b2=B[y+2], b3=B[y+3], b4=B[y+4];
        A[y+0] = b0 ^ ((~b1) & b2); A[y+1] = b1 ^ ((~b2) & b3);
        A[y+2] = b2 ^ ((~b3) & b4); A[y+3] = b3 ^ ((~b4) & b0);
        A[y+4] = b4 ^ ((~b0) & b1);
    }
    A[0] ^= RC[ir];
}

static void print_hex_lanes(const uint64_t *L, int nbytes) {
    for (int i = 0; i < nbytes; i++)
        printf("%02x", (unsigned)((L[i/8] >> (8*(i%8))) & 0xFF));
}

int main(int argc, char **argv) {
    init_keccak();
    uint64_t kt[25]; memset(kt, 0, sizeof(kt));
    kt[0] = 0x06ULL; kt[16] = (0x80ULL << 56);
    for (int r = 0; r < 24; r++) keccak_round(kt, r);
    if ((kt[0] & 0xFFFFFFFFULL) != 0xf8c6ffa7ULL) { fprintf(stderr, "KAT FAIL\n"); return 1; }

    int dim = (argc > 1) ? atoi(argv[1]) : 24;
    if (dim > NBASIS) dim = NBASIS;
    uint64_t total = 1ULL << dim;
    _Atomic uint64_t n4 = 0, n5 = 0;
    _Atomic int best5 = 0;
    uint64_t first4[RATE_LANES], best5_blk[RATE_LANES];
    int have4 = 0;
    double t0 = omp_get_wtime();

    #pragma omp parallel
    {
        int tid = omp_get_thread_num(), nthr = omp_get_num_threads();
        uint64_t chunk = total / (uint64_t)nthr;
        uint64_t start = (uint64_t)tid * chunk;
        uint64_t end = (tid == nthr - 1) ? total : start + chunk;
        uint64_t g = start ^ (start >> 1);
        uint64_t cur[RATE_LANES]; memcpy(cur, M0_L, sizeof(cur));
        for (int b = 0; b < dim; b++)
            if ((g >> b) & 1)
                for (int i = 0; i < RATE_LANES; i++) cur[i] ^= BASIS[b][i];
        uint64_t l4 = 0, l5 = 0; int lb = 0;
        for (uint64_t idx = start; idx < end; idx++) {
            uint64_t A[25], Ap[25];
            for (int i = 0; i < RATE_LANES; i++) { A[i] = cur[i]; Ap[i] = cur[i] ^ DM_L[i]; }
            memset(A + RATE_LANES, 0, (25 - RATE_LANES) * sizeof(uint64_t));
            memset(Ap + RATE_LANES, 0, (25 - RATE_LANES) * sizeof(uint64_t));
            for (int r = 0; r < 4; r++) { keccak_round(A, r); keccak_round(Ap, r); }
            if (((A[0]^Ap[0]) | (A[1]^Ap[1]) | (A[2]^Ap[2]) | (A[3]^Ap[3])) == 0) {
                l4++;
                if (!have4) {
                    #pragma omp critical
                    { if (!have4) { have4 = 1; memcpy(first4, cur, sizeof(first4)); } }
                }
                keccak_round(A, 4); keccak_round(Ap, 4);
                int diff = __builtin_popcountll(A[0]^Ap[0]) + __builtin_popcountll(A[1]^Ap[1])
                         + __builtin_popcountll(A[2]^Ap[2]) + __builtin_popcountll(A[3]^Ap[3]);
                int match = 256 - diff;
                if (match > lb) {
                    lb = match;
                    #pragma omp critical
                    { if (match > atomic_load(&best5)) { atomic_store(&best5, match); memcpy(best5_blk, cur, sizeof(best5_blk)); } }
                }
                if (diff == 0) l5++;
            }
            if (idx + 1 < end) {
                uint64_t gn = (idx + 1) ^ ((idx + 1) >> 1);
                int bit = __builtin_ctzll(g ^ gn);
                for (int i = 0; i < RATE_LANES; i++) cur[i] ^= BASIS[bit][i];
                g = gn;
            }
        }
        atomic_fetch_add(&n4, l4); atomic_fetch_add(&n5, l5);
    }
    double dt = omp_get_wtime() - t0;
    uint64_t c4 = atomic_load(&n4);
    printf("[DONE %.2fs] 2^%d pairs: 4r full 256-bit cols=%llu (2^{%.3f}, %.0f/s) | 5r best match=%d/256 (5r cols=%llu)\n",
           dt, dim, (unsigned long long)c4, c4 ? log2((double)c4/(double)total) : -99.0,
           (double)c4/dt, atomic_load(&best5), (unsigned long long)atomic_load(&n5));
    if (have4) {
        uint64_t b2[RATE_LANES];
        for (int i = 0; i < RATE_LANES; i++) b2[i] = first4[i] ^ DM_L[i];
        int msg_bytes = RATE_LANES * 8 - 1;
        printf("M1 (%d B): ", msg_bytes); print_hex_lanes(first4, msg_bytes); printf("\n");
        printf("M2 (%d B): ", msg_bytes); print_hex_lanes(b2, msg_bytes); printf("\n");
    }
    return 0;
}
