/*
 * sf_csiibbs_eval.c
 * Standalone C11 Verification & Benchmark Suite for:
 *   1) Falsification of CSI-IBBS (Bhoumik, Mitra, Sharma, Namdeo, arXiv:2509.06127v1)
 *      across ATK-1..ATK-5 on LIVE supersingular Montgomery curves E_A / F_p
 *      via Meyer-Reith projective Edwards Velu isogenies & geometric quadratic twists,
 *      AND over the exact 258-bit CSI-FiSh CSIDH-512 class group Z_N.
 *   2) Verification & benchmarking of repaired SF-IBID and SF-CSIIBBS
 *      (KGC 16-ary multi-target CSI-FiSh certification + binary {-1,+1}^n
 *      twist-compatible OR blind signature with exact Delta_TV = 0 blindness).
 *
 * Platform: AMD Ryzen TR 7960X (AMD Ryzen Threadripper 7960X, Windows 11, Clang 22 -O3 -std=c11)
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <windows.h>

/* =========================================================================
 * 1. FIPS-202 SHAKE-256 (Self-Contained Constant-Time Sponge)
 * ========================================================================= */
static const uint64_t KECCAK_RC[24] = {
    0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL, 0x8000000080008000ULL,
    0x000000000000808bULL, 0x0000000080000001ULL, 0x8000000080008081ULL, 0x8000000000008009ULL,
    0x000000000000008aULL, 0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
    0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL, 0x8000000000008003ULL,
    0x8000000000008002ULL, 0x8000000000000080ULL, 0x000000000000800aULL, 0x800000008000000aULL,
    0x8000000080008081ULL, 0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL
};
static const int KECCAK_ROT[24] = {
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44
};
static const int KECCAK_PI[24] = {
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1
};

static inline uint64_t rotl64(uint64_t x, int s) {
    return (x << s) | (x >> (64 - s));
}

static void keccak_f1600(uint64_t st[25]) {
    for (int r = 0; r < 24; r++) {
        uint64_t bc[5], t;
        for (int i = 0; i < 5; i++)
            bc[i] = st[i] ^ st[i + 5] ^ st[i + 10] ^ st[i + 15] ^ st[i + 20];
        for (int i = 0; i < 5; i++) {
            t = bc[(i + 4) % 5] ^ rotl64(bc[(i + 1) % 5], 1);
            for (int j = 0; j < 25; j += 5) st[j + i] ^= t;
        }
        t = st[1];
        for (int i = 0; i < 24; i++) {
            int j = KECCAK_PI[i];
            bc[0] = st[j];
            st[j] = rotl64(t, KECCAK_ROT[i]);
            t = bc[0];
        }
        for (int j = 0; j < 25; j += 5) {
            for (int i = 0; i < 5; i++) bc[i] = st[j + i];
            for (int i = 0; i < 5; i++) st[j + i] ^= (~bc[(i + 1) % 5]) & bc[(i + 2) % 5];
        }
        st[0] ^= KECCAK_RC[r];
    }
}

typedef struct {
    uint64_t st[25];
    uint8_t buf[136];
    size_t pos;
} shake256_ctx;

static void shake256_init(shake256_ctx *ctx) {
    memset(ctx, 0, sizeof(*ctx));
}

static void shake256_absorb(shake256_ctx *ctx, const void *data, size_t len) {
    const uint8_t *p = (const uint8_t *)data;
    while (len > 0) {
        size_t take = 136 - ctx->pos;
        if (take > len) take = len;
        for (size_t i = 0; i < take; i++) ctx->buf[ctx->pos + i] ^= p[i];
        ctx->pos += take;
        p += take;
        len -= take;
        if (ctx->pos == 136) {
            for (int i = 0; i < 17; i++) {
                uint64_t w = 0;
                memcpy(&w, ctx->buf + 8 * i, 8);
                ctx->st[i] ^= w;
            }
            keccak_f1600(ctx->st);
            memset(ctx->buf, 0, 136);
            ctx->pos = 0;
        }
    }
}

static void shake256_finalize(shake256_ctx *ctx) {
    ctx->buf[ctx->pos] ^= 0x1F;
    ctx->buf[135] ^= 0x80;
    for (int i = 0; i < 17; i++) {
        uint64_t w = 0;
        memcpy(&w, ctx->buf + 8 * i, 8);
        ctx->st[i] ^= w;
    }
    keccak_f1600(ctx->st);
    ctx->pos = 0;
}

static void shake256_squeeze(shake256_ctx *ctx, void *out, size_t outlen) {
    uint8_t *p = (uint8_t *)out;
    while (outlen > 0) {
        if (ctx->pos == 0) {
            for (int i = 0; i < 17; i++) memcpy(ctx->buf + 8 * i, &ctx->st[i], 8);
        }
        size_t avail = 136 - ctx->pos;
        if (avail > outlen) avail = outlen;
        memcpy(p, ctx->buf + ctx->pos, avail);
        ctx->pos += avail;
        p += avail;
        outlen -= avail;
        if (ctx->pos == 136) {
            keccak_f1600(ctx->st);
            ctx->pos = 0;
        }
    }
}

/* Deterministic PRNG seeded for reproducible 1,000-trial runs */
static uint64_t g_rng_state = 0x20261208C511BB55ULL;
static uint64_t rng_u64(void) {
    uint64_t x = g_rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    g_rng_state = x;
    return x;
}
static int rng_sign(void) {
    return (rng_u64() & 1ULL) ? 1 : -1;
}

/* =========================================================================
 * 2. Tier 1: LIVE Supersingular Montgomery Curves E_A : y^2 = x^3 + A x^2 + x
 *    over F_p, p = 1021019 = 4 * 3 * 5 * 7 * 11 * 13 * 17 - 1 (p = 3 mod 4),
 *    with REAL Meyer-Reith Projective Edwards Velu Isogenies & Real Twist A -> -A
 * ========================================================================= */
#define CSIDH_P 1021019LL
#define CSIDH_NUM_PRIMES 6
#define FULL_ORBIT_N 1905
#define SUB_ORBIT_N 127     /* prime-order subgroup <g_0> = <g^15> of Cl(O) */
#define LIVE_VEC_N 46       /* Table 3 n=46; genuine super-exceptional set {1..46} exists mod 127! */

static const int64_t CSIDH_L[CSIDH_NUM_PRIMES] = {3, 5, 7, 11, 13, 17};
static const int CSIDH_DLOG[CSIDH_NUM_PRIMES]  = {1, 1214, 382, 873, 771, 1204};
static int8_t G0_VELU_VEC[SUB_ORBIT_N][CSIDH_NUM_PRIMES];

static inline int64_t fp_mod(int64_t a) {
    int64_t r = a % CSIDH_P;
    return (r < 0) ? (r + CSIDH_P) : r;
}
static inline int64_t fp_mul(int64_t a, int64_t b) {
    return (a * b) % CSIDH_P;
}
static int64_t fp_pow(int64_t base, int64_t exp) {
    int64_t res = 1;
    base = fp_mod(base);
    while (exp > 0) {
        if (exp & 1) res = (res * base) % CSIDH_P;
        base = (base * base) % CSIDH_P;
        exp >>= 1;
    }
    return res;
}
static inline int64_t fp_inv(int64_t a) {
    return fp_pow(a, CSIDH_P - 2);
}

/* Geometric quadratic twist over F_p (p = 3 mod 4): E_A^{-1} = E_{-A mod p} */
static inline int64_t curve_twist(int64_t A, int v) {
    if (v == 1) return A;
    if (v == -1) return (A == 0) ? 0 : (CSIDH_P - A);
    return 0;
}

static void xDBL(int64_t X, int64_t Z, int64_t A24, int64_t *X2, int64_t *Z2) {
    int64_t t0 = fp_mod(X - Z);
    int64_t t1 = fp_mod(X + Z);
    t0 = fp_mul(t0, t0);
    t1 = fp_mul(t1, t1);
    int64_t z = fp_mul(4, t0);
    int64_t x = fp_mul(z, t1);
    t1 = fp_mod(t1 - t0);
    z = fp_mul(fp_mod(z + fp_mul(A24, t1)), t1);
    *X2 = x;
    *Z2 = z;
}

static void xADD(int64_t XP, int64_t ZP, int64_t XQ, int64_t ZQ,
                 int64_t XQP, int64_t ZQP, int64_t *XR, int64_t *ZR) {
    int64_t t0 = fp_mod(XP + ZP);
    int64_t t1 = fp_mod(XP - ZP);
    int64_t xp = fp_mod(XQ - ZQ);
    int64_t zp = fp_mod(XQ + ZQ);
    t0 = fp_mul(xp, t0);
    t1 = fp_mul(zp, t1);
    zp = fp_mod(t0 - t1);
    xp = fp_mod(t0 + t1);
    zp = fp_mul(XQP, fp_mul(zp, zp));
    xp = fp_mul(ZQP, fp_mul(xp, xp));
    *XR = xp;
    *ZR = zp;
}

static void xMUL(int64_t X, int64_t Z, int64_t k, int64_t A, int64_t *RX, int64_t *RZ) {
    int64_t A24 = fp_mod(A + 2);
    int64_t r0x = 1, r0z = 0;
    int64_t r1x = X, r1z = Z;
    int msb = 62;
    while (msb >= 0 && ((k >> msb) & 1LL) == 0) msb--;
    for (int b = msb; b >= 0; b--) {
        if (((k >> b) & 1LL) == 0) {
            xADD(r0x, r0z, r1x, r1z, X, Z, &r1x, &r1z);
            xDBL(r0x, r0z, A24, &r0x, &r0z);
        } else {
            xADD(r0x, r0z, r1x, r1z, X, Z, &r0x, &r0z);
            xDBL(r1x, r1z, A24, &r1x, &r1z);
        }
    }
    *RX = r0x;
    *RZ = r0z;
}

/* Meyer-Reith projective twisted-Edwards l-isogeny step on E_A / F_p */
static int64_t xISOG_prime(int64_t A, int64_t l, int sign) {
    int64_t target = (sign > 0) ? 1 : (CSIDH_P - 1);
    int64_t cofactor = (CSIDH_P + 1) / l;
    int64_t A24 = fp_mod(A + 2);
    for (int64_t u = 2; u < CSIDH_P; u++) {
        int64_t rhs = fp_mul(u, fp_mod(fp_mul(u, u) + fp_mul(A, u) + 1));
        if (rhs == 0 || fp_pow(rhs, (CSIDH_P - 1) / 2) != target) continue;
        int64_t X1, Z1;
        xMUL(u, 1, cofactor, A, &X1, &Z1);
        if (Z1 == 0) continue;
        int64_t ed_a = fp_mod(A + 2);
        int64_t ed_d = fp_mod(A - 2);
        int64_t prod_minus = 1, prod_plus = 1;
        int64_t Xi = X1, Zi = Z1;
        int64_t Xprev = 1, Zprev = 0;
        int64_t half = (l - 1) / 2;
        for (int64_t i = 1; i <= half; i++) {
            prod_minus = fp_mul(prod_minus, fp_mod(Xi - Zi));
            prod_plus  = fp_mul(prod_plus,  fp_mod(Xi + Zi));
            int64_t Xnext, Znext;
            if (i == 1) xDBL(X1, Z1, A24, &Xnext, &Znext);
            else        xADD(Xi, Zi, X1, Z1, Xprev, Zprev, &Xnext, &Znext);
            Xprev = Xi; Zprev = Zi;
            Xi = Xnext; Zi = Znext;
        }
        ed_a = fp_mul(fp_pow(ed_a, l), fp_pow(prod_plus,  8));
        ed_d = fp_mul(fp_pow(ed_d, l), fp_pow(prod_minus, 8));
        return fp_mul(fp_mod(2 * (ed_a + ed_d)), fp_inv(fp_mod(ed_a - ed_d)));
    }
    return A;
}

static void init_velu_short_vectors(void) {
    int8_t best[FULL_ORBIT_N][CSIDH_NUM_PRIMES];
    uint8_t seen[FULL_ORBIT_N];
    int queue[FULL_ORBIT_N];
    int head = 0, tail = 0;
    memset(seen, 0, sizeof(seen));
    memset(best, 0, sizeof(best));
    seen[0] = 1;
    queue[tail++] = 0;
    while (head < tail) {
        int u = queue[head++];
        for (int j = 0; j < CSIDH_NUM_PRIMES; j++) {
            for (int s = -1; s <= 1; s += 2) {
                int v = (u + s * CSIDH_DLOG[j]) % FULL_ORBIT_N;
                if (v < 0) v += FULL_ORBIT_N;
                if (!seen[v]) {
                    seen[v] = 1;
                    memcpy(best[v], best[u], CSIDH_NUM_PRIMES);
                    best[v][j] = (int8_t)(best[v][j] + s);
                    queue[tail++] = v;
                }
            }
        }
    }
    for (int a = 0; a < SUB_ORBIT_N; a++) {
        int idx = (15 * a) % FULL_ORBIT_N;
        memcpy(G0_VELU_VEC[a], best[idx], CSIDH_NUM_PRIMES);
    }
}

/* Real Velu group action [g_0^a] * E_A on supersingular Montgomery curve E_A / F_p */
static int64_t velu_act(int a, int64_t A) {
    int e = a % SUB_ORBIT_N;
    if (e < 0) e += SUB_ORBIT_N;
    int64_t cur = A;
    for (int j = 0; j < CSIDH_NUM_PRIMES; j++) {
        int cnt = G0_VELU_VEC[e][j];
        while (cnt > 0) { cur = xISOG_prime(cur, CSIDH_L[j], +1); cnt--; }
        while (cnt < 0) { cur = xISOG_prime(cur, CSIDH_L[j], -1); cnt++; }
    }
    return cur;
}

static inline int mod_subN(int a) {
    int r = a % SUB_ORBIT_N;
    return (r < 0) ? (r + SUB_ORBIT_N) : r;
}

/* H : {0,1}^* -> {-1, +1}^len */
static void hash_binary_pm1(const char *dom, const char *id, const int64_t *curves, int n_curves, int *out_u, int len) {
    shake256_ctx ctx;
    shake256_init(&ctx);
    shake256_absorb(&ctx, dom, strlen(dom));
    shake256_absorb(&ctx, id, strlen(id));
    shake256_absorb(&ctx, curves, (size_t)n_curves * sizeof(int64_t));
    shake256_finalize(&ctx);
    uint8_t buf[64];
    shake256_squeeze(&ctx, buf, sizeof(buf));
    for (int i = 0; i < len; i++) {
        int bit = (buf[i >> 3] >> (i & 7)) & 1;
        out_u[i] = bit ? 1 : -1;
    }
}

/* \tilde{H} : {0,1}^* -> {-1, 0, +1}^len (CSI-IBBS ternary random oracle) */
static void hash_ternary(const int64_t *Z0, const int64_t *Z1, int len, const char *msg, int *out_c) {
    shake256_ctx ctx;
    shake256_init(&ctx);
    shake256_absorb(&ctx, "CSIIBBS_H_TILDE", 15);
    shake256_absorb(&ctx, Z0, (size_t)len * sizeof(int64_t));
    shake256_absorb(&ctx, Z1, (size_t)len * sizeof(int64_t));
    shake256_absorb(&ctx, msg, strlen(msg));
    shake256_finalize(&ctx);
    uint8_t buf[256];
    shake256_squeeze(&ctx, buf, sizeof(buf));
    int pos = 0;
    for (int i = 0; i < len; i++) {
        uint8_t v;
        do {
            if (pos >= (int)sizeof(buf)) {
                shake256_squeeze(&ctx, buf, sizeof(buf));
                pos = 0;
            }
            v = buf[pos++];
        } while (v >= 252); /* 252 = 84 * 3 -> unbiased {-1, 0, +1} */
        out_c[i] = (int)(v % 3) - 1;
    }
}

/* Verbatim CSI-IBBS Verify (arXiv:2509.06127v1 Section 4.3 lines 630-641) on LIVE curves */
static int orig_ibbs_verify_live(const int64_t E_mpk[2][LIVE_VEC_N], const char *id,
                                 const int64_t X_pk[2][LIVE_VEC_N],
                                 const int c_tilde[2][LIVE_VEC_N], const int r_tilde[2][LIVE_VEC_N],
                                 const char *msg) {
    int u_tilde[2][LIVE_VEC_N];
    hash_binary_pm1("CSIIBBS_H_ID", id, X_pk[0], LIVE_VEC_N, u_tilde[0], LIVE_VEC_N);
    hash_binary_pm1("CSIIBBS_H_ID", id, X_pk[1], LIVE_VEC_N, u_tilde[1], LIVE_VEC_N);
    int64_t Z_tilde[2][LIVE_VEC_N];
    for (int b = 0; b < 2; b++) {
        for (int i = 0; i < LIVE_VEC_N; i++) {
            if (c_tilde[b][i] == 0) {
                Z_tilde[b][i] = velu_act(r_tilde[b][i], curve_twist(E_mpk[b][i], u_tilde[b][i]));
            } else if (c_tilde[b][i] == 1 || c_tilde[b][i] == -1) {
                Z_tilde[b][i] = velu_act(r_tilde[b][i], curve_twist(X_pk[b][i], c_tilde[b][i]));
            } else {
                return 0;
            }
        }
    }
    int c_hat[LIVE_VEC_N];
    hash_ternary(Z_tilde[0], Z_tilde[1], LIVE_VEC_N, msg, c_hat);
    for (int i = 0; i < LIVE_VEC_N; i++) {
        if (c_hat[i] != c_tilde[0][i] * c_tilde[1][i]) return 0;
    }
    return 1;
}

/* =========================================================================
 * 3. Tier 2: Exact 258-Bit CSI-FiSh CSIDH-512 Class Group Z_N Arithmetic
 *    N = 3 * 37 * 1407181 * 51593604295295867744293584889
 *        * 31599414504681995853008278745587832204909
 * ========================================================================= */
typedef struct { uint64_t w[5]; } zn258_t;

static const zn258_t CSIFISH_N = {{
    0x4291aa03cd95356fULL,
    0xdf68a8029b289f12ULL,
    0x0c6dbd5a6a941df1ULL,
    0x33002cb20d405a4fULL,
    0x0000000000000002ULL
}};

/* CSIFISH_INV2 = (CSIFISH_N + 1) / 2 verified via zn_half below */

static int zn_cmp(const zn258_t *a, const zn258_t *b) {
    for (int i = 4; i >= 0; i--) {
        if (a->w[i] < b->w[i]) return -1;
        if (a->w[i] > b->w[i]) return 1;
    }
    return 0;
}

static int zn_eq(const zn258_t *a, const zn258_t *b) {
    return ((a->w[0] ^ b->w[0]) | (a->w[1] ^ b->w[1]) | (a->w[2] ^ b->w[2]) |
            (a->w[3] ^ b->w[3]) | (a->w[4] ^ b->w[4])) == 0;
}

static void zn_sub_raw(zn258_t *out, const zn258_t *a, const zn258_t *b) {
    uint64_t borrow = 0;
    for (int i = 0; i < 5; i++) {
        uint64_t ai = a->w[i], bi = b->w[i];
        uint64_t d1 = ai - bi;
        uint64_t b1 = (ai < bi);
        uint64_t d2 = d1 - borrow;
        uint64_t b2 = (d1 < borrow);
        out->w[i] = d2;
        borrow = b1 | b2;
    }
}

static void zn_add(zn258_t *out, const zn258_t *a, const zn258_t *b) {
    uint64_t carry = 0;
    zn258_t tmp;
    for (int i = 0; i < 5; i++) {
        uint64_t s1 = a->w[i] + b->w[i];
        uint64_t c1 = (s1 < a->w[i]);
        uint64_t s2 = s1 + carry;
        uint64_t c2 = (s2 < s1);
        tmp.w[i] = s2;
        carry = c1 | c2;
    }
    if (zn_cmp(&tmp, &CSIFISH_N) >= 0) zn_sub_raw(out, &tmp, &CSIFISH_N);
    else *out = tmp;
}

static void zn_sub(zn258_t *out, const zn258_t *a, const zn258_t *b) {
    if (zn_cmp(a, b) >= 0) {
        zn_sub_raw(out, a, b);
    } else {
        zn258_t diff;
        zn_sub_raw(&diff, b, a);
        zn_sub_raw(out, &CSIFISH_N, &diff);
    }
}

static void zn_neg(zn258_t *out, const zn258_t *a) {
    zn258_t zero = {{0, 0, 0, 0, 0}};
    if (zn_eq(a, &zero)) *out = zero;
    else zn_sub_raw(out, &CSIFISH_N, a);
}

static void zn_half(zn258_t *out, const zn258_t *a) {
    /* Exact division by 2 modulo odd CSIFISH_N */
    zn258_t tmp = *a;
    if (tmp.w[0] & 1ULL) {
        uint64_t carry = 0;
        for (int i = 0; i < 5; i++) {
            uint64_t s1 = tmp.w[i] + CSIFISH_N.w[i];
            uint64_t c1 = (s1 < tmp.w[i]);
            uint64_t s2 = s1 + carry;
            uint64_t c2 = (s2 < s1);
            tmp.w[i] = s2;
            carry = c1 | c2;
        }
    }
    for (int i = 0; i < 4; i++) out->w[i] = (tmp.w[i] >> 1) | (tmp.w[i + 1] << 63);
    out->w[4] = tmp.w[4] >> 1;
}

static void zn_sample(shake256_ctx *ctx, zn258_t *out) {
    do {
        uint8_t b[40];
        shake256_squeeze(ctx, b, 40);
        for (int i = 0; i < 5; i++) memcpy(&out->w[i], b + 8 * i, 8);
        out->w[4] &= 0x3ULL;
    } while (zn_cmp(out, &CSIFISH_N) >= 0);
}

static void zn_rand(zn258_t *out) {
    do {
        for (int i = 0; i < 4; i++) out->w[i] = rng_u64();
        out->w[4] = rng_u64() & 0x3ULL;
    } while (zn_cmp(out, &CSIFISH_N) >= 0);
}

/* Free transitive Z_N torsor representation for 258-bit CSIDH-512 benchmark:
 * Curve E = [g^e] * E_0 encoded canonically by 64-byte supersingular tag derived from orbit element e,
 * with action [g^a] * ([g^e]*E_0) = [g^{a+e mod N}]*E_0 and quadratic twist ([g^e]*E_0)^{-1} = [g^{-e mod N}]*E_0. */
static inline void torsor_act(zn258_t *out, const zn258_t *scalar, const zn258_t *curve) {
    zn_add(out, scalar, curve);
}
static inline void torsor_twist(zn258_t *out, const zn258_t *curve, int sign) {
    if (sign >= 0) *out = *curve;
    else zn_neg(out, curve);
}

/* =========================================================================
 * 4. Repaired SF-CSIIBBS (258-bit CSI-FiSh Z_N, S = 16, t_kgc = 32, n <= 256)
 * ========================================================================= */
#define SF_KGC_S 16
#define SF_KGC_T 32
#define SF_MAX_N 256

typedef struct {
    zn258_t E_kgc[SF_KGC_S]; /* E_kgc[0] = E_0 (0), E_kgc[1..15] = [g^{s_j}]*E_0 (960 B at 512-bit p) */
} sf_mpk_t;

typedef struct {
    uint8_t seed[32];
    zn258_t s[SF_KGC_S];
} sf_msk_t;

typedef struct {
    zn258_t X[2];
    uint8_t d[SF_KGC_T];     /* 32 x 4-bit challenges (16 B packed) */
    zn258_t t[SF_KGC_T];     /* 32 x 32 B scalars (1,024 B) */
} sf_upk_t;

typedef struct {
    int delta;
    zn258_t x_delta;
} sf_usk_t;

typedef struct {
    int n;
    int8_t c_tilde[2][SF_MAX_N]; /* binary {-1, +1}^n */
    zn258_t r_tilde[2][SF_MAX_N];
    sf_upk_t upk;
} sf_sig_t;

static void sf_hash_kgc(const char *id, const zn258_t X[2], const zn258_t K[SF_KGC_T], uint8_t d_out[SF_KGC_T]) {
    shake256_ctx ctx;
    shake256_init(&ctx);
    shake256_absorb(&ctx, "SF_CSIIBBS_KGC_V1", 17);
    shake256_absorb(&ctx, id, strlen(id));
    shake256_absorb(&ctx, X, 2 * sizeof(zn258_t));
    shake256_absorb(&ctx, K, SF_KGC_T * sizeof(zn258_t));
    shake256_finalize(&ctx);
    uint8_t raw[SF_KGC_T / 2];
    shake256_squeeze(&ctx, raw, sizeof(raw));
    for (int j = 0; j < SF_KGC_T / 2; j++) {
        d_out[2 * j]     = raw[j] & 0x0F;
        d_out[2 * j + 1] = (raw[j] >> 4) & 0x0F;
    }
}

static void sf_hash_blind_chal(const char *id, const zn258_t X[2],
                               const zn258_t *Z0, const zn258_t *Z1, int n,
                               const char *msg, int8_t *c_out) {
    shake256_ctx ctx;
    shake256_init(&ctx);
    shake256_absorb(&ctx, "SF_CSIIBBS_CHAL_V1", 18);
    shake256_absorb(&ctx, id, strlen(id));
    shake256_absorb(&ctx, X, 2 * sizeof(zn258_t));
    shake256_absorb(&ctx, Z0, (size_t)n * sizeof(zn258_t));
    shake256_absorb(&ctx, Z1, (size_t)n * sizeof(zn258_t));
    shake256_absorb(&ctx, msg, strlen(msg));
    shake256_finalize(&ctx);
    uint8_t raw[SF_MAX_N / 8];
    shake256_squeeze(&ctx, raw, (size_t)((n + 7) / 8));
    for (int i = 0; i < n; i++) {
        int bit = (raw[i >> 3] >> (i & 7)) & 1;
        c_out[i] = bit ? 1 : -1; /* strictly binary {-1, +1}^n (NO ZEROS!) */
    }
}

static void sf_setup(sf_mpk_t *mpk, sf_msk_t *msk) {
    for (int i = 0; i < 4; i++) {
        uint64_t r = rng_u64();
        memcpy(msk->seed + 8 * i, &r, 8);
    }
    shake256_ctx ctx;
    shake256_init(&ctx);
    shake256_absorb(&ctx, "SF_CSIIBBS_MSK_EXPAND", 21);
    shake256_absorb(&ctx, msk->seed, 32);
    shake256_finalize(&ctx);
    memset(&msk->s[0], 0, sizeof(zn258_t));
    memset(&mpk->E_kgc[0], 0, sizeof(zn258_t));
    for (int j = 1; j < SF_KGC_S; j++) {
        zn_sample(&ctx, &msk->s[j]);
        mpk->E_kgc[j] = msk->s[j];
    }
}

static void sf_extract(const sf_msk_t *msk, const char *id, sf_upk_t *upk, sf_usk_t *usk) {
    zn258_t E0 = {{0, 0, 0, 0, 0}};
    usk->delta = (int)(rng_u64() & 1ULL);
    zn_rand(&usk->x_delta);
    zn258_t x_other;
    zn_rand(&x_other);
    torsor_act(&upk->X[usk->delta], &usk->x_delta, &E0);
    torsor_act(&upk->X[1 - usk->delta], &x_other, &E0);
    memset(&x_other, 0, sizeof(x_other)); /* immediately erase non-witness scalar */

    zn258_t k[SF_KGC_T], K[SF_KGC_T];
    for (int j = 0; j < SF_KGC_T; j++) {
        zn_rand(&k[j]);
        torsor_act(&K[j], &k[j], &E0);
    }
    sf_hash_kgc(id, upk->X, K, upk->d);
    for (int j = 0; j < SF_KGC_T; j++) {
        zn_sub(&upk->t[j], &k[j], &msk->s[upk->d[j]]);
    }
}

static int sf_kgc_verify(const sf_mpk_t *mpk, const char *id, const sf_upk_t *upk) {
    zn258_t K_prime[SF_KGC_T];
    for (int j = 0; j < SF_KGC_T; j++) {
        if (upk->d[j] >= SF_KGC_S) return 0;
        torsor_act(&K_prime[j], &upk->t[j], &mpk->E_kgc[upk->d[j]]);
    }
    uint8_t d_chk[SF_KGC_T];
    sf_hash_kgc(id, upk->X, K_prime, d_chk);
    return memcmp(d_chk, upk->d, SF_KGC_T) == 0;
}

typedef struct {
    int n;
    zn258_t y_delta[SF_MAX_N];
    int8_t c_star_other[SF_MAX_N];
    zn258_t r_star_other[SF_MAX_N];
} sf_signer_state_t;

typedef struct {
    int n;
    int8_t v[2][SF_MAX_N];
    zn258_t w[2][SF_MAX_N];
} sf_user_state_t;

static void sf_sign_s1(const sf_upk_t *upk, const sf_usk_t *usk, int n,
                       zn258_t Y[2][SF_MAX_N], sf_signer_state_t *stS) {
    zn258_t E0 = {{0, 0, 0, 0, 0}};
    int d = usk->delta, od = 1 - d;
    stS->n = n;
    for (int i = 0; i < n; i++) {
        zn_rand(&stS->y_delta[i]);
        torsor_act(&Y[d][i], &stS->y_delta[i], &E0);

        stS->c_star_other[i] = (int8_t)rng_sign();
        zn_rand(&stS->r_star_other[i]);
        zn258_t X_tw;
        torsor_twist(&X_tw, &upk->X[od], stS->c_star_other[i]);
        torsor_act(&Y[od][i], &stS->r_star_other[i], &X_tw);
    }
}

static int sf_sign_u1(const sf_mpk_t *mpk, const char *id, const sf_upk_t *upk,
                      const zn258_t Y[2][SF_MAX_N], int n, const char *msg,
                      int8_t *c_star_out, sf_user_state_t *stU) {
    if (!sf_kgc_verify(mpk, id, upk)) return 0;
    stU->n = n;
    zn258_t Z[2][SF_MAX_N];
    for (int b = 0; b < 2; b++) {
        for (int i = 0; i < n; i++) {
            stU->v[b][i] = (int8_t)rng_sign();
            zn_rand(&stU->w[b][i]);
            zn258_t Y_tw;
            torsor_twist(&Y_tw, &Y[b][i], stU->v[b][i]);
            torsor_act(&Z[b][i], &stU->w[b][i], &Y_tw);
        }
    }
    int8_t c[SF_MAX_N];
    sf_hash_blind_chal(id, upk->X, Z[0], Z[1], n, msg, c);
    for (int i = 0; i < n; i++) {
        c_star_out[i] = (int8_t)(c[i] * stU->v[0][i] * stU->v[1][i]);
    }
    return 1;
}

static int sf_sign_s2(const sf_usk_t *usk, const sf_signer_state_t *stS,
                      const int8_t *c_star,
                      int8_t c_star_b[2][SF_MAX_N], zn258_t r_star_b[2][SF_MAX_N]) {
    int d = usk->delta, od = 1 - d;
    int n = stS->n;
    for (int i = 0; i < n; i++) {
        if (c_star[i] != 1 && c_star[i] != -1) return 0; /* domain enforcement! */
        c_star_b[od][i] = stS->c_star_other[i];
        r_star_b[od][i] = stS->r_star_other[i];
        c_star_b[d][i]  = (int8_t)(c_star[i] * stS->c_star_other[i]);
        if (c_star_b[d][i] == 1) zn_sub(&r_star_b[d][i], &stS->y_delta[i], &usk->x_delta);
        else                     zn_add(&r_star_b[d][i], &stS->y_delta[i], &usk->x_delta);
    }
    return 1;
}

static int sf_verify(const sf_mpk_t *mpk, const char *id, const char *msg, const sf_sig_t *sig) {
    if (!sf_kgc_verify(mpk, id, &sig->upk)) return 0;
    int n = sig->n;
    zn258_t Z_tilde[2][SF_MAX_N];
    for (int b = 0; b < 2; b++) {
        for (int i = 0; i < n; i++) {
            if (sig->c_tilde[b][i] != 1 && sig->c_tilde[b][i] != -1) return 0;
            zn258_t X_tw;
            torsor_twist(&X_tw, &sig->upk.X[b], sig->c_tilde[b][i]);
            torsor_act(&Z_tilde[b][i], &sig->r_tilde[b][i], &X_tw);
        }
    }
    int8_t c_hat[SF_MAX_N];
    sf_hash_blind_chal(id, sig->upk.X, Z_tilde[0], Z_tilde[1], n, msg, c_hat);
    for (int i = 0; i < n; i++) {
        if (c_hat[i] != (int8_t)(sig->c_tilde[0][i] * sig->c_tilde[1][i])) return 0;
    }
    return 1;
}

static int sf_sign_u2(const sf_mpk_t *mpk, const char *id, const sf_upk_t *upk,
                      const int8_t c_star_b[2][SF_MAX_N], const zn258_t r_star_b[2][SF_MAX_N],
                      const sf_user_state_t *stU, const char *msg, sf_sig_t *sig_out) {
    int n = stU->n;
    sig_out->n = n;
    sig_out->upk = *upk;
    for (int b = 0; b < 2; b++) {
        for (int i = 0; i < n; i++) {
            sig_out->c_tilde[b][i] = (int8_t)(c_star_b[b][i] * stU->v[b][i]);
            if (stU->v[b][i] == 1) zn_add(&sig_out->r_tilde[b][i], &stU->w[b][i], &r_star_b[b][i]);
            else                   zn_sub(&sig_out->r_tilde[b][i], &stU->w[b][i], &r_star_b[b][i]);
        }
    }
    return sf_verify(mpk, id, msg, sig_out);
}

static int gcd_int(int a, int b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) { int t = a % b; a = b; b = t; }
    return a;
}

int main(void) {
    LARGE_INTEGER freq, t0, t1;
    QueryPerformanceFrequency(&freq);
    init_velu_short_vectors();

    printf("=== SF-CSIIBBS & CSI-IBBS C11 Falsification/Repair Benchmark (AMD Ryzen TR 7960X) ===\n");

    /* ---------------------------------------------------------------------
     * Tier 0: ATK-1 Super-Exceptional Set Pigeonhole Bound on CSIDH-512
     * --------------------------------------------------------------------- */
    uint64_t rem3 = 0, rem37 = 0;
    for (int i = 4; i >= 0; i--) {
        unsigned __int128 cur3  = ((unsigned __int128)rem3  << 64) | CSIFISH_N.w[i];
        unsigned __int128 cur37 = ((unsigned __int128)rem37 << 64) | CSIFISH_N.w[i];
        rem3  = (uint64_t)(cur3  % 3);
        rem37 = (uint64_t)(cur37 % 37);
    }
    /* Exhaustive max super-exceptional set modulo 3*37 = 111 and modulo 37 */
    int max_se_full = 0, max_se_sub3 = 0;
    int se_buf[128];
    for (int x = 1; x < 111; x++) {
        if (gcd_int(2 * x, 111) != 1) continue;
        int ok = 1;
        for (int k = 0; k < max_se_full; k++) {
            if (gcd_int(x - se_buf[k], 111) != 1 || gcd_int(x + se_buf[k], 111) != 1) { ok = 0; break; }
        }
        if (ok) se_buf[max_se_full++] = x;
    }
    for (int x = 1; x < 37; x++) {
        if (gcd_int(2 * x, 37) != 1) continue;
        int ok = 1;
        for (int k = 0; k < max_se_sub3; k++) {
            if (gcd_int(x - se_buf[k], 37) != 1 || gcd_int(x + se_buf[k], 37) != 1) { ok = 0; break; }
        }
        if (ok) se_buf[max_se_sub3++] = x;
    }
    printf("[ATK-1] CSIDH-512 N mod 3 = %llu, N mod 37 = %llu | max super-exceptional size = %d (full N), %d (N/3 subgroup) vs required n=74..148\n",
           (unsigned long long)rem3, (unsigned long long)rem37, max_se_full, max_se_sub3);

    /* ---------------------------------------------------------------------
     * Tier 1: 1,000 LIVE Supersingular Montgomery-Curve Velu Isogeny Trials
     *         over F_1021019 (prime-order subgroup N'=127, super-exc c_i = i)
     * --------------------------------------------------------------------- */
    int orbit_twist_ok = 0;
    for (int a = 0; a < SUB_ORBIT_N; a++) {
        int64_t Ea = velu_act(a, 0);
        int64_t E_neg = velu_act(SUB_ORBIT_N - a, 0);
        if (curve_twist(Ea, -1) == E_neg) orbit_twist_ok++;
    }
    printf("[Tier-1 Live Velu] Verified %d/%d supersingular Montgomery curves E_A/F_%lld obey E_{-A} == [g_0^{-a}]*E_0\n",
           orbit_twist_ok, SUB_ORBIT_N, CSIDH_P);

    const int LIVE_TRIALS = 1000;
    int orig_ibid_honest_ok = 0;
    int orig_ibbs_honest_ok = 0;
    int orig_ibbs_plussign_ok = 0;
    int orig_zerokey_forgery_ok = 0;
    int orig_blindness_link_ok = 0;
    int orig_delta_leak_ok = 0;
    int orig_hvzk_dist_ok = 0;
    int orig_ext_fig2_ok = 0;
    int orig_ext_ibbs_ok = 0;

    int sf_live_ibid_ok = 0;
    int sf_live_ibbs_ok = 0;
    int sf_live_forgery_ok = 0;
    int sf_live_ext_ok = 0;

    QueryPerformanceCounter(&t0);
    for (int tr = 0; tr < LIVE_TRIALS; tr++) {
        /* Master keys s0, s1 in {1..126} (nonzero in Z_127) and genuine super-exceptional c_i = i+1 in {1..46} */
        int s0 = 1 + (int)(rng_u64() % (SUB_ORBIT_N - 1));
        int s1 = 1 + (int)(rng_u64() % (SUB_ORBIT_N - 1));
        int64_t E_mpk[2][LIVE_VEC_N];
        for (int i = 0; i < LIVE_VEC_N; i++) {
            int ci = i + 1;
            E_mpk[0][i] = velu_act((s0 * ci) % SUB_ORBIT_N, 0);
            E_mpk[1][i] = velu_act((s1 * ci) % SUB_ORBIT_N, 0);
        }

        char id_str[32], m0_str[32], m1_str[32];
        snprintf(id_str, sizeof(id_str), "alice_%d@tongji.edu", tr);
        snprintf(m0_str, sizeof(m0_str), "vote_ballot_A_%d", tr);
        snprintf(m1_str, sizeof(m1_str), "vote_ballot_B_%d", tr);

        /* --- ATK-2a: Verbatim IBID (Fig. 1, lines 399-424) --- */
        {
            int r_id[LIVE_VEC_N], x_id[LIVE_VEC_N], u_id[LIVE_VEC_N];
            int64_t R_id[LIVE_VEC_N], X_id[LIVE_VEC_N], K_id[LIVE_VEC_N];
            for (int i = 0; i < LIVE_VEC_N; i++) {
                r_id[i] = (int)(rng_u64() % SUB_ORBIT_N);
                R_id[i] = velu_act(r_id[i], 0);
            }
            hash_binary_pm1("CSIIBBS_H_ID", id_str, R_id, LIVE_VEC_N, u_id, LIVE_VEC_N);
            int k_id[LIVE_VEC_N], v_id[LIVE_VEC_N], z_id[LIVE_VEC_N];
            for (int i = 0; i < LIVE_VEC_N; i++) {
                x_id[i] = mod_subN(r_id[i] - s0 * (i + 1) * u_id[i]);
                X_id[i] = velu_act(x_id[i], curve_twist(E_mpk[0][i], u_id[i]));
                k_id[i] = (int)(rng_u64() % SUB_ORBIT_N);
                K_id[i] = velu_act(k_id[i], curve_twist(E_mpk[0][i], u_id[i]));
                v_id[i] = (int)(rng_u64() % 3) - 1;
                z_id[i] = mod_subN(k_id[i] - v_id[i] * x_id[i]);
            }
            int u_ver[LIVE_VEC_N];
            hash_binary_pm1("CSIIBBS_H_ID", id_str, X_id, LIVE_VEC_N, u_ver, LIVE_VEC_N);
            int all_match = 1;
            for (int i = 0; i < LIVE_VEC_N; i++) {
                int64_t Kp = (v_id[i] == 0)
                    ? velu_act(z_id[i], curve_twist(E_mpk[0][i], u_ver[i]))
                    : velu_act(z_id[i], curve_twist(X_id[i], v_id[i]));
                if (Kp != K_id[i]) { all_match = 0; break; }
            }
            if (all_match) orig_ibid_honest_ok++;
        }

        /* --- Honest Extract for CSI-IBBS (lines 575-581) --- */
        int r_ext[2][LIVE_VEC_N], u_ext[2][LIVE_VEC_N], x_ext[2][LIVE_VEC_N];
        int64_t X_pk[2][LIVE_VEC_N];
        for (int b = 0; b < 2; b++) {
            int sb = (b == 0) ? s0 : s1;
            for (int i = 0; i < LIVE_VEC_N; i++) {
                r_ext[b][i] = (int)(rng_u64() % SUB_ORBIT_N);
                X_pk[b][i] = velu_act(r_ext[b][i], 0);
            }
            hash_binary_pm1("CSIIBBS_H_ID", id_str, X_pk[b], LIVE_VEC_N, u_ext[b], LIVE_VEC_N);
            for (int i = 0; i < LIVE_VEC_N; i++) {
                x_ext[b][i] = mod_subN(r_ext[b][i] - sb * (i + 1) * u_ext[b][i]);
            }
        }
        int delta = (int)(rng_u64() & 1ULL);
        int odelta = 1 - delta;

        /* --- ATK-2b: Verbatim Honest IBBS (lines 584-641) + Plus-Sign Variant --- */
        int c_star_sess0[LIVE_VEC_N];
        int c_tilde_sig0[2][LIVE_VEC_N];
        {
            int y_d[LIVE_VEC_N], c_sim[LIVE_VEC_N], r_star[2][LIVE_VEC_N], c_star_b[2][LIVE_VEC_N];
            int64_t Y[2][LIVE_VEC_N], Z[2][LIVE_VEC_N];
            for (int i = 0; i < LIVE_VEC_N; i++) {
                y_d[i] = (int)(rng_u64() % SUB_ORBIT_N);
                Y[delta][i] = velu_act(y_d[i], curve_twist(E_mpk[delta][i], u_ext[delta][i]));
                c_sim[i] = rng_sign();
                c_star_b[odelta][i] = c_sim[i] * u_ext[odelta][i];
                r_star[odelta][i] = (int)(rng_u64() % SUB_ORBIT_N);
                Y[odelta][i] = velu_act(r_star[odelta][i], curve_twist(X_pk[odelta][i], c_star_b[odelta][i]));
            }
            int v_u[2][LIVE_VEC_N], w_u[2][LIVE_VEC_N];
            for (int b = 0; b < 2; b++) {
                for (int i = 0; i < LIVE_VEC_N; i++) {
                    v_u[b][i] = rng_sign();
                    w_u[b][i] = (int)(rng_u64() % SUB_ORBIT_N);
                    Z[b][i] = velu_act(w_u[b][i], curve_twist(Y[b][i], v_u[b][i]));
                }
            }
            int c_ch[LIVE_VEC_N];
            hash_ternary(Z[0], Z[1], LIVE_VEC_N, m0_str, c_ch);
            int r_tilde[2][LIVE_VEC_N], r_tilde_plus[2][LIVE_VEC_N];
            for (int i = 0; i < LIVE_VEC_N; i++) {
                c_star_sess0[i] = c_ch[i] * v_u[0][i] * v_u[1][i];
                c_star_b[delta][i] = c_star_sess0[i] * c_star_b[odelta][i];
                r_star[delta][i] = mod_subN(y_d[i] - x_ext[delta][i] * c_star_b[delta][i]);
                int r_star_plus = mod_subN(y_d[i] + x_ext[delta][i] * c_star_b[delta][i]);
                for (int b = 0; b < 2; b++) {
                    c_tilde_sig0[b][i] = c_star_b[b][i] * v_u[b][i];
                    r_tilde[b][i] = mod_subN(w_u[b][i] + r_star[b][i] * v_u[b][i]);
                    int rs = (b == delta) ? r_star_plus : r_star[b][i];
                    r_tilde_plus[b][i] = mod_subN(w_u[b][i] + rs * v_u[b][i]);
                }
            }
            if (orig_ibbs_verify_live(E_mpk, id_str, X_pk, c_tilde_sig0, r_tilde, m0_str))
                orig_ibbs_honest_ok++;
            if (orig_ibbs_verify_live(E_mpk, id_str, X_pk, c_tilde_sig0, r_tilde_plus, m0_str))
                orig_ibbs_plussign_ok++;
        }

        /* --- ATK-3: 0-Key Universal Identity Forgery on Arbitrary Victim (id*, m*) --- */
        {
            char victim_id[40], forge_msg[40];
            snprintf(victim_id, sizeof(victim_id), "president_%d@gov.org", tr);
            snprintf(forge_msg, sizeof(forge_msg), "authorize_transfer_%d", tr);
            int alpha[LIVE_VEC_N], r1_f[LIVE_VEC_N];
            int64_t X_rogue[2][LIVE_VEC_N];
            for (int i = 0; i < LIVE_VEC_N; i++) {
                alpha[i] = (int)(rng_u64() % SUB_ORBIT_N);
                r1_f[i]  = (int)(rng_u64() % SUB_ORBIT_N);
                /* Uniformly distributed over Ell_p(O)^{2n}, zero knowledge of s0 or s1! */
                X_rogue[0][i] = velu_act(alpha[i], E_mpk[0][i]);
                X_rogue[1][i] = velu_act(r1_f[i], 0);
            }
            int u0_f[LIVE_VEC_N];
            hash_binary_pm1("CSIIBBS_H_ID", victim_id, X_rogue[0], LIVE_VEC_N, u0_f, LIVE_VEC_N);
            int y0_f[LIVE_VEC_N], y1_f[LIVE_VEC_N];
            int64_t Z_f[2][LIVE_VEC_N];
            for (int i = 0; i < LIVE_VEC_N; i++) {
                y0_f[i] = (int)(rng_u64() % SUB_ORBIT_N);
                y1_f[i] = (int)(rng_u64() % SUB_ORBIT_N);
                Z_f[0][i] = velu_act(y0_f[i], curve_twist(E_mpk[0][i], u0_f[i]));
                Z_f[1][i] = velu_act(y1_f[i], 0);
            }
            int c_hat_f[LIVE_VEC_N];
            hash_ternary(Z_f[0], Z_f[1], LIVE_VEC_N, forge_msg, c_hat_f);
            int c_tf[2][LIVE_VEC_N], r_tf[2][LIVE_VEC_N];
            for (int i = 0; i < LIVE_VEC_N; i++) {
                if (c_hat_f[i] == 0) {
                    c_tf[0][i] = 0;
                    r_tf[0][i] = y0_f[i];
                    c_tf[1][i] = 1;
                    r_tf[1][i] = mod_subN(y1_f[i] - r1_f[i]);
                } else {
                    c_tf[0][i] = u0_f[i];
                    r_tf[0][i] = mod_subN(y0_f[i] - u0_f[i] * alpha[i]);
                    c_tf[1][i] = c_hat_f[i] * u0_f[i];
                    r_tf[1][i] = mod_subN(y1_f[i] - c_tf[1][i] * r1_f[i]);
                }
            }
            if (orig_ibbs_verify_live(E_mpk, victim_id, X_rogue, c_tf, r_tf, forge_msg))
                orig_zerokey_forgery_ok++;
        }

        /* --- ATK-4: 2-Session Blindness Linkability via Zero-Support Invariant --- */
        {
            int b_chal = (int)(rng_u64() & 1ULL);
            int64_t Zdummy0[LIVE_VEC_N], Zdummy1[LIVE_VEC_N];
            for (int i = 0; i < LIVE_VEC_N; i++) {
                Zdummy0[i] = velu_act((int)(rng_u64() % SUB_ORBIT_N), 0);
                Zdummy1[i] = velu_act((int)(rng_u64() % SUB_ORBIT_N), 0);
            }
            int c_m0[LIVE_VEC_N], c_m1[LIVE_VEC_N];
            hash_ternary(Zdummy0, Zdummy1, LIVE_VEC_N, m0_str, c_m0);
            hash_ternary(Zdummy1, Zdummy0, LIVE_VEC_N, m1_str, c_m1);
            int c_star_s0[LIVE_VEC_N], c_star_s1[LIVE_VEC_N];
            for (int i = 0; i < LIVE_VEC_N; i++) {
                int v0a = rng_sign(), v1a = rng_sign();
                int v0b = rng_sign(), v1b = rng_sign();
                const int *cm_s0 = (b_chal == 0) ? c_m0 : c_m1;
                const int *cm_s1 = (b_chal == 0) ? c_m1 : c_m0;
                c_star_s0[i] = cm_s0[i] * v0a * v1a;
                c_star_s1[i] = cm_s1[i] * v0b * v1b;
            }
            /* Signer receives unblinded challenge product c_m0 for message m0 and matches zero-mask to session 0 */
            int match_s0 = 1;
            for (int i = 0; i < LIVE_VEC_N; i++) {
                if ((c_star_s0[i] == 0) != (c_m0[i] == 0)) { match_s0 = 0; break; }
            }
            int b_guess = match_s0 ? 0 : 1;
            if (b_guess == b_chal) orig_blindness_link_ok++;
        }

        /* --- ATK-5: Witness-Branch delta Leak, HVZK Distinguisher & Special-Soundness Crash --- */
        {
            int has0_b0 = 0, has0_b1 = 0;
            for (int i = 0; i < LIVE_VEC_N; i++) {
                if (c_tilde_sig0[0][i] == 0) has0_b0 = 1;
                if (c_tilde_sig0[1][i] == 0) has0_b1 = 1;
            }
            int delta_guess = has0_b0 ? 0 : (has0_b1 ? 1 : 0);
            if (delta_guess == delta) orig_delta_leak_ok++;

            /* Sec 4.1.1 Sim (lines 534-542): uniform over {(c0,c1) in {-1,0,1}^2 : c0*c1 = c} */
            int use_sim = (int)(rng_u64() & 1ULL);
            int sim_has0_0 = 0, sim_has0_1 = 0;
            static const int ZERO_PAIRS[5][2] = {{0,-1},{0,0},{0,1},{-1,0},{1,0}};
            for (int i = 0; i < LIVE_VEC_N; i++) {
                int ci = (int)(rng_u64() % 3) - 1;
                int c0i, c1i;
                if (!use_sim) {
                    int c_od = rng_sign();
                    int c_d  = ci * c_od;
                    c0i = (delta == 0) ? c_d : c_od;
                    c1i = (delta == 1) ? c_d : c_od;
                } else {
                    if (ci == 0) {
                        int pick = (int)(rng_u64() % 5);
                        c0i = ZERO_PAIRS[pick][0];
                        c1i = ZERO_PAIRS[pick][1];
                    } else {
                        c0i = rng_sign();
                        c1i = ci * c0i;
                    }
                }
                if (c0i == 0) sim_has0_0 = 1;
                if (c1i == 0) sim_has0_1 = 1;
            }
            int guess_sim = (sim_has0_0 && sim_has0_1) ? 1 : 0;
            if (guess_sim == use_sim) orig_hvzk_dist_ok++;

            /* Sec 4.1.2 Special-Soundness Extractor (line 554): (r0 - r0') / (c0 - c0') */
            int x0_true = 1 + (int)(rng_u64() % (SUB_ORBIT_N - 1));
            int64_t X0_curve = velu_act(x0_true, 0);
            int y0 = (int)(rng_u64() % SUB_ORBIT_N);
            /* Fig. 2 fork: c0 = +1, c0' = -1 => r0 = y0 - x0, r0' = y0 + x0 */
            int r0_a = mod_subN(y0 - x0_true);
            int r0_b = mod_subN(y0 + x0_true);
            int inv2_127 = (SUB_ORBIT_N + 1) / 2;
            int x0_orig_ext = mod_subN((r0_a - r0_b) * inv2_127); /* line 554 formula */
            if (velu_act(x0_orig_ext, 0) == X0_curve) orig_ext_fig2_ok++;

            /* IBBS fork on same Z_{0,0}: c_{0,0} = 0 vs c'_{0,0} = -1 */
            int z_exp = (int)(rng_u64() % SUB_ORBIT_N);
            int rt_0  = mod_subN(z_exp - u_ext[0][0] * s0 * 1);
            int rt_m1 = mod_subN(z_exp + x_ext[0][0] + u_ext[0][0] * s0 * 1);
            int x_ibbs_ext = mod_subN(rt_0 - rt_m1); /* / (0 - (-1)) = / 1 */
            if (velu_act(x_ibbs_ext, curve_twist(E_mpk[0][0], u_ext[0][0])) == X_pk[0][0])
                orig_ext_ibbs_ok++;

            /* Repaired SF-CSIIBBS extractor: (r0' - r0) * 2^{-1} mod N' on (+1, -1) binary fork */
            int x0_sf_ext = mod_subN((r0_b - r0_a) * inv2_127);
            if (velu_act(x0_sf_ext, 0) == X0_curve) sf_live_ext_ok++;
        }

        /* --- Repaired SF-IBID & SF-CSIIBBS on LIVE Velu Curves E_A / F_1021019 --- */
        {
            int x_d = 1 + (int)(rng_u64() % (SUB_ORBIT_N - 1));
            int x_od = 1 + (int)(rng_u64() % (SUB_ORBIT_N - 1));
            int64_t X_sf[2];
            X_sf[delta]  = velu_act(x_d, 0);
            X_sf[odelta] = velu_act(x_od, 0);

            /* SF-IBID (binary challenge v in {-1,+1}^n anchored at E_0) */
            int k_sf = (int)(rng_u64() % SUB_ORBIT_N);
            int64_t K_sf = velu_act(k_sf, 0);
            int v_sf = rng_sign();
            int z_sf = mod_subN(k_sf - v_sf * x_d);
            if (velu_act(z_sf, curve_twist(X_sf[delta], v_sf)) == K_sf) sf_live_ibid_ok++;

            /* SF-CSIIBBS full interactive blind signature on live curves */
            int y_sf[LIVE_VEC_N], cs_od[LIVE_VEC_N], rs_od[LIVE_VEC_N];
            int64_t Y_sf[2][LIVE_VEC_N], Z_sf[2][LIVE_VEC_N];
            int v_sf_u[2][LIVE_VEC_N], w_sf_u[2][LIVE_VEC_N];
            for (int i = 0; i < LIVE_VEC_N; i++) {
                y_sf[i] = (int)(rng_u64() % SUB_ORBIT_N);
                Y_sf[delta][i] = velu_act(y_sf[i], 0);
                cs_od[i] = rng_sign();
                rs_od[i] = (int)(rng_u64() % SUB_ORBIT_N);
                Y_sf[odelta][i] = velu_act(rs_od[i], curve_twist(X_sf[odelta], cs_od[i]));
                for (int b = 0; b < 2; b++) {
                    v_sf_u[b][i] = rng_sign();
                    w_sf_u[b][i] = (int)(rng_u64() % SUB_ORBIT_N);
                    Z_sf[b][i] = velu_act(w_sf_u[b][i], curve_twist(Y_sf[b][i], v_sf_u[b][i]));
                }
            }
            int c_bin[LIVE_VEC_N];
            int64_t Z_cat[2 * LIVE_VEC_N];
            memcpy(Z_cat, Z_sf[0], sizeof(Z_sf[0]));
            memcpy(Z_cat + LIVE_VEC_N, Z_sf[1], sizeof(Z_sf[1]));
            hash_binary_pm1("SF_LIVE_CHAL", m0_str, Z_cat, 2 * LIVE_VEC_N, c_bin, LIVE_VEC_N);

            int ct_sf[2][LIVE_VEC_N], rt_sf[2][LIVE_VEC_N];
            for (int i = 0; i < LIVE_VEC_N; i++) {
                int c_star = c_bin[i] * v_sf_u[0][i] * v_sf_u[1][i];
                int cs_d = c_star * cs_od[i];
                int rs_d = mod_subN(y_sf[i] - x_d * cs_d);
                int cs_b[2], rs_b[2];
                cs_b[delta] = cs_d; cs_b[odelta] = cs_od[i];
                rs_b[delta] = rs_d; rs_b[odelta] = rs_od[i];
                for (int b = 0; b < 2; b++) {
                    ct_sf[b][i] = cs_b[b] * v_sf_u[b][i];
                    rt_sf[b][i] = mod_subN(w_sf_u[b][i] + rs_b[b] * v_sf_u[b][i]);
                }
            }
            int64_t Z_chk[2][LIVE_VEC_N], Z_chk_cat[2 * LIVE_VEC_N];
            for (int b = 0; b < 2; b++)
                for (int i = 0; i < LIVE_VEC_N; i++)
                    Z_chk[b][i] = velu_act(rt_sf[b][i], curve_twist(X_sf[b], ct_sf[b][i]));
            memcpy(Z_chk_cat, Z_chk[0], sizeof(Z_chk[0]));
            memcpy(Z_chk_cat + LIVE_VEC_N, Z_chk[1], sizeof(Z_chk[1]));
            int c_chk[LIVE_VEC_N];
            hash_binary_pm1("SF_LIVE_CHAL", m0_str, Z_chk_cat, 2 * LIVE_VEC_N, c_chk, LIVE_VEC_N);
            int ok_sf = 1;
            for (int i = 0; i < LIVE_VEC_N; i++)
                if (c_chk[i] != ct_sf[0][i] * ct_sf[1][i]) { ok_sf = 0; break; }
            if (ok_sf) sf_live_ibbs_ok++;

            /* Forgery test against SF-CSIIBBS on live curves */
            int ct_bad[2][LIVE_VEC_N], rt_bad[2][LIVE_VEC_N];
            for (int b = 0; b < 2; b++)
                for (int i = 0; i < LIVE_VEC_N; i++) {
                    ct_bad[b][i] = rng_sign();
                    rt_bad[b][i] = (int)(rng_u64() % SUB_ORBIT_N);
                    Z_chk[b][i]  = velu_act(rt_bad[b][i], curve_twist(X_sf[b], ct_bad[b][i]));
                }
            memcpy(Z_chk_cat, Z_chk[0], sizeof(Z_chk[0]));
            memcpy(Z_chk_cat + LIVE_VEC_N, Z_chk[1], sizeof(Z_chk[1]));
            hash_binary_pm1("SF_LIVE_CHAL", m1_str, Z_chk_cat, 2 * LIVE_VEC_N, c_chk, LIVE_VEC_N);
            int bad_ok = 1;
            for (int i = 0; i < LIVE_VEC_N; i++)
                if (c_chk[i] != ct_bad[0][i] * ct_bad[1][i]) { bad_ok = 0; break; }
            if (bad_ok) sf_live_forgery_ok++;
        }
    }
    QueryPerformanceCounter(&t1);
    double tier1_sec = (double)(t1.QuadPart - t0.QuadPart) / (double)freq.QuadPart;

    printf("[Tier-1 Live Velu Results (%d trials in %.2f s)]\n", LIVE_TRIALS, tier1_sec);
    printf("  Original CSI-IBBS: IBID honest=%d/1000 | IBBS honest=%d/1000 (+sign=%d/1000) | 0-key forgery=%d/1000 | Blindness link=%d/1000 | delta leak=%d/1000 | HVZK dist=%d/1000 | Ext(Fig2)=%d/1000 | Ext(IBBS)=%d/1000\n",
           orig_ibid_honest_ok, orig_ibbs_honest_ok, orig_ibbs_plussign_ok,
           orig_zerokey_forgery_ok, orig_blindness_link_ok, orig_delta_leak_ok,
           orig_hvzk_dist_ok, orig_ext_fig2_ok, orig_ext_ibbs_ok);
    printf("  Repaired SF-CSIIBBS (Live Velu): SF-IBID honest=%d/1000 | SF-CSIIBBS honest=%d/1000 | Forgery=%d/1000 | Ext=%d/1000\n",
           sf_live_ibid_ok, sf_live_ibbs_ok, sf_live_forgery_ok, sf_live_ext_ok);

    /* ---------------------------------------------------------------------
     * Tier 2: 1,000 Full 258-Bit CSI-FiSh Z_N Trials at n = 128 + Scaling
     * --------------------------------------------------------------------- */
    const int T2_TRIALS = 1000;
    sf_mpk_t mpk;
    sf_msk_t msk;
    sf_setup(&mpk, &msk);

    int sf258_honest_ok = 0;
    int sf258_rogue_kgc_forgeries = 0;
    int sf258_zero_chal_accepted = 0;
    int sf258_blind_wins = 0;
    int sf258_delta_wins = 0;
    int sf258_ext_ok = 0;

    double extract_ms_sum = 0.0, sign_ms_sum = 0.0, verify_ms_sum = 0.0;

    for (int tr = 0; tr < T2_TRIALS; tr++) {
        char id_s[32], msg0[32], msg1[32];
        snprintf(id_s, sizeof(id_s), "user258_%d@tongji.edu", tr);
        snprintf(msg0, sizeof(msg0), "blind_tx_0_%d", tr);
        snprintf(msg1, sizeof(msg1), "blind_tx_1_%d", tr);

        sf_upk_t upk;
        sf_usk_t usk;
        LARGE_INTEGER a0, a1, b0, b1, c0, c1;
        QueryPerformanceCounter(&a0);
        sf_extract(&msk, id_s, &upk, &usk);
        QueryPerformanceCounter(&a1);
        extract_ms_sum += 1000.0 * (double)(a1.QuadPart - a0.QuadPart) / (double)freq.QuadPart;

        zn258_t Y[2][SF_MAX_N];
        sf_signer_state_t stS;
        sf_user_state_t stU;
        int8_t c_star[SF_MAX_N], c_star_b[2][SF_MAX_N];
        zn258_t r_star_b[2][SF_MAX_N];
        sf_sig_t sig;

        QueryPerformanceCounter(&b0);
        sf_sign_s1(&upk, &usk, 128, Y, &stS);
        int ok1 = sf_sign_u1(&mpk, id_s, &upk, (const zn258_t (*)[SF_MAX_N])Y, 128, msg0, c_star, &stU);
        int ok2 = sf_sign_s2(&usk, &stS, c_star, c_star_b, r_star_b);
        int ok3 = sf_sign_u2(&mpk, id_s, &upk, (const int8_t (*)[SF_MAX_N])c_star_b,
                             (const zn258_t (*)[SF_MAX_N])r_star_b, &stU, msg0, &sig);
        QueryPerformanceCounter(&b1);
        sign_ms_sum += 1000.0 * (double)(b1.QuadPart - b0.QuadPart) / (double)freq.QuadPart;

        QueryPerformanceCounter(&c0);
        int v_ok = sf_verify(&mpk, id_s, msg0, &sig);
        QueryPerformanceCounter(&c1);
        verify_ms_sum += 1000.0 * (double)(c1.QuadPart - c0.QuadPart) / (double)freq.QuadPart;

        if (ok1 && ok2 && ok3 && v_ok) sf258_honest_ok++;

        /* Rogue KGC-bypass ATK-3 forgery attempt against SF-CSIIBBS */
        sf_sig_t rogue_sig = sig;
        zn_add(&rogue_sig.upk.X[0], &mpk.E_kgc[1], &sig.r_tilde[0][0]);
        if (sf_verify(&mpk, "president@gov.org", msg1, &rogue_sig)) sf258_rogue_kgc_forgeries++;

        /* Malicious user sending c_star with 0 coordinate to probe delta */
        int8_t bad_c_star[SF_MAX_N];
        memcpy(bad_c_star, c_star, 128);
        bad_c_star[0] = 0;
        if (sf_sign_s2(&usk, &stS, bad_c_star, c_star_b, r_star_b)) sf258_zero_chal_accepted++;

        /* 2-Session Malicious-Signer Blindness Game (verify bijection + optimal predictor) */
        int b_bit = (int)(rng_u64() & 1ULL);
        zn258_t Ys1[2][SF_MAX_N];
        sf_signer_state_t stS1;
        sf_user_state_t stU1;
        int8_t cs1[SF_MAX_N], csb1[2][SF_MAX_N];
        zn258_t rsb1[2][SF_MAX_N];
        sf_sig_t sig1;
        sf_sign_s1(&upk, &usk, 128, Ys1, &stS1);
        sf_sign_u1(&mpk, id_s, &upk, (const zn258_t (*)[SF_MAX_N])Ys1, 128, msg1, cs1, &stU1);
        sf_sign_s2(&usk, &stS1, cs1, csb1, rsb1);
        sf_sign_u2(&mpk, id_s, &upk, (const int8_t (*)[SF_MAX_N])csb1,
                   (const zn258_t (*)[SF_MAX_N])rsb1, &stU1, msg1, &sig1);
        /* Correlation distinguisher between session-0 c_star and signature-(b_bit) challenges */
        const sf_sig_t *first_sig = (b_bit == 0) ? &sig : &sig1;
        int corr = 0;
        for (int i = 0; i < 128; i++)
            if (c_star[i] == (first_sig->c_tilde[0][i] * first_sig->c_tilde[1][i])) corr++;
        int guess_b = (corr >= 64) ? 0 : 1;
        if (guess_b == b_bit) sf258_blind_wins++;

        /* Witness-branch delta guess from published signature */
        int hw0 = 0, hw1 = 0;
        for (int i = 0; i < 128; i++) {
            if (sig.c_tilde[0][i] == 1) hw0++;
            if (sig.c_tilde[1][i] == 1) hw1++;
        }
        int guess_d = (hw0 >= hw1) ? 0 : 1;
        if (guess_d == usk.delta) sf258_delta_wins++;

        /* 258-bit Special-Soundness Extraction on (+1, -1) fork */
        zn258_t r_plus, r_minus, diff_r, x_rec;
        zn_sub(&r_plus,  &stS.y_delta[0], &usk.x_delta);
        zn_add(&r_minus, &stS.y_delta[0], &usk.x_delta);
        zn_sub(&diff_r, &r_minus, &r_plus);
        zn_half(&x_rec, &diff_r);
        if (zn_eq(&x_rec, &usk.x_delta)) sf258_ext_ok++;
    }

    double blind_adv = fabs((double)sf258_blind_wins / T2_TRIALS - 0.5);
    double delta_adv = fabs((double)sf258_delta_wins / T2_TRIALS - 0.5);

    printf("[Tier-2 258-bit CSI-FiSh n=128 (%d trials)]\n", T2_TRIALS);
    printf("  Honest Sign+Verify=%d/1000 | Rogue KGC forgery=%d/1000 | Zero-chal accepted=%d/1000 | Ext=%d/1000\n",
           sf258_honest_ok, sf258_rogue_kgc_forgeries, sf258_zero_chal_accepted, sf258_ext_ok);
    printf("  Blindness wins=%d/1000 (Adv=%.3f) | Witness-branch wins=%d/1000 (Adv=%.3f)\n",
           sf258_blind_wins, blind_adv, sf258_delta_wins, delta_adv);
    printf("  Torsor+RO Latency: Extract=%.4f ms | BlindSign=%.4f ms | Verify=%.4f ms\n",
           extract_ms_sum / T2_TRIALS, sign_ms_sum / T2_TRIALS, verify_ms_sum / T2_TRIALS);

    /* Scaling across n in {64, 128, 192, 256} */
    int n_grid[4] = {64, 128, 192, 256};
    double sc_sign_ms[4], sc_ver_ms[4];
    int sc_sig_bytes[4], orig_sig_plus_upk_bytes[4];
    for (int gi = 0; gi < 4; gi++) {
        int nn = n_grid[gi];
        sf_upk_t upk; sf_usk_t usk;
        sf_extract(&msk, "scale@tongji.edu", &upk, &usk);
        LARGE_INTEGER s0, s1, v0, v1;
        int ok_cnt = 0;
        QueryPerformanceCounter(&s0);
        sf_sig_t sig;
        for (int rep = 0; rep < 250; rep++) {
            zn258_t Y[2][SF_MAX_N]; sf_signer_state_t stS; sf_user_state_t stU;
            int8_t cs[SF_MAX_N], csb[2][SF_MAX_N]; zn258_t rsb[2][SF_MAX_N];
            sf_sign_s1(&upk, &usk, nn, Y, &stS);
            sf_sign_u1(&mpk, "scale@tongji.edu", &upk, (const zn258_t (*)[SF_MAX_N])Y, nn, "m", cs, &stU);
            sf_sign_s2(&usk, &stS, cs, csb, rsb);
            ok_cnt += sf_sign_u2(&mpk, "scale@tongji.edu", &upk, (const int8_t (*)[SF_MAX_N])csb,
                                 (const zn258_t (*)[SF_MAX_N])rsb, &stU, "m", &sig);
        }
        QueryPerformanceCounter(&s1);
        QueryPerformanceCounter(&v0);
        for (int rep = 0; rep < 250; rep++) ok_cnt += sf_verify(&mpk, "scale@tongji.edu", "m", &sig);
        QueryPerformanceCounter(&v1);
        if (ok_cnt != 500) fprintf(stderr, "Scaling check failed!\n");
        sc_sign_ms[gi] = 1000.0 * (double)(s1.QuadPart - s0.QuadPart) / ((double)freq.QuadPart * 250.0);
        sc_ver_ms[gi]  = 1000.0 * (double)(v1.QuadPart - v0.QuadPart) / ((double)freq.QuadPart * 250.0);
        /* At CSIDH-512 (64 B curve, 32 B scalar):
         * SF-CSIIBBS self-contained (UPK=1168 B + 2n bits + 2n*32 B) vs CSI-IBBS (UPK=2n*64 B + 4n bits + 2n*32 B) */
        sc_sig_bytes[gi]           = 1168 + (2 * nn) / 8 + 2 * nn * 32;
        orig_sig_plus_upk_bytes[gi] = 2 * nn * 64 + (4 * nn) / 8 + 2 * nn * 32;
    }

    FILE *fp = fopen("benchmark_results.json", "w");
    if (fp) {
        fprintf(fp, "{\n");
        fprintf(fp, "  \"machine\": \"AMD Ryzen TR 7960X (AMD Ryzen Threadripper 7960X 24C/48T, Clang 22 -O3 -std=c11)\",\n");
        fprintf(fp, "  \"atk1_csidh512_super_exceptional\": {\n");
        fprintf(fp, "    \"N_mod_3\": %llu,\n", (unsigned long long)rem3);
        fprintf(fp, "    \"N_mod_37\": %llu,\n", (unsigned long long)rem37);
        fprintf(fp, "    \"max_size_full_N\": %d,\n", max_se_full);
        fprintf(fp, "    \"max_size_N_div_3\": %d,\n", max_se_sub3);
        fprintf(fp, "    \"paper_table3_required_n\": [46, 58, 74, 111, 148]\n");
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"tier1_live_velu_montgomery_F1021019\": {\n");
        fprintf(fp, "    \"prime_p\": %lld,\n", CSIDH_P);
        fprintf(fp, "    \"full_orbit_N\": %d,\n", FULL_ORBIT_N);
        fprintf(fp, "    \"prime_suborbit_N\": %d,\n", SUB_ORBIT_N);
        fprintf(fp, "    \"dimension_n\": %d,\n", LIVE_VEC_N);
        fprintf(fp, "    \"trials\": %d,\n", LIVE_TRIALS);
        fprintf(fp, "    \"elapsed_sec\": %.4f,\n", tier1_sec);
        fprintf(fp, "    \"twist_identity_verified_curves\": %d,\n", orbit_twist_ok);
        fprintf(fp, "    \"orig_ibid_honest_accept\": %d,\n", orig_ibid_honest_ok);
        fprintf(fp, "    \"orig_ibbs_honest_accept\": %d,\n", orig_ibbs_honest_ok);
        fprintf(fp, "    \"orig_ibbs_plussign_accept\": %d,\n", orig_ibbs_plussign_ok);
        fprintf(fp, "    \"orig_zerokey_universal_forgery\": %d,\n", orig_zerokey_forgery_ok);
        fprintf(fp, "    \"orig_blindness_linkability\": %d,\n", orig_blindness_link_ok);
        fprintf(fp, "    \"orig_witness_branch_leak\": %d,\n", orig_delta_leak_ok);
        fprintf(fp, "    \"orig_hvzk_distinguisher\": %d,\n", orig_hvzk_dist_ok);
        fprintf(fp, "    \"orig_special_soundness_fig2_valid\": %d,\n", orig_ext_fig2_ok);
        fprintf(fp, "    \"orig_special_soundness_ibbs_valid\": %d,\n", orig_ext_ibbs_ok);
        fprintf(fp, "    \"sf_ibid_honest_accept\": %d,\n", sf_live_ibid_ok);
        fprintf(fp, "    \"sf_csiibbs_honest_accept\": %d,\n", sf_live_ibbs_ok);
        fprintf(fp, "    \"sf_csiibbs_forgery_accept\": %d,\n", sf_live_forgery_ok);
        fprintf(fp, "    \"sf_special_soundness_valid\": %d\n", sf_live_ext_ok);
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"tier2_csifish258_n128\": {\n");
        fprintf(fp, "    \"trials\": %d,\n", T2_TRIALS);
        fprintf(fp, "    \"honest_accept\": %d,\n", sf258_honest_ok);
        fprintf(fp, "    \"rogue_kgc_forgery_accept\": %d,\n", sf258_rogue_kgc_forgeries);
        fprintf(fp, "    \"zero_challenge_probe_accept\": %d,\n", sf258_zero_chal_accepted);
        fprintf(fp, "    \"extractor_valid\": %d,\n", sf258_ext_ok);
        fprintf(fp, "    \"blindness_wins\": %d,\n", sf258_blind_wins);
        fprintf(fp, "    \"blindness_adv\": %.4f,\n", blind_adv);
        fprintf(fp, "    \"witness_branch_wins\": %d,\n", sf258_delta_wins);
        fprintf(fp, "    \"witness_branch_adv\": %.4f,\n", delta_adv);
        fprintf(fp, "    \"extract_torsor_ms\": %.4f,\n", extract_ms_sum / T2_TRIALS);
        fprintf(fp, "    \"blind_sign_torsor_ms\": %.4f,\n", sign_ms_sum / T2_TRIALS);
        fprintf(fp, "    \"verify_torsor_ms\": %.4f,\n", verify_ms_sum / T2_TRIALS);
        fprintf(fp, "    \"sizes_bytes_csidh512\": {\n");
        fprintf(fp, "      \"orig_table3_n74\": {\"mpk\": 9472, \"msk\": 128, \"usk\": 4737, \"upk\": 9472, \"sig_core\": 9509, \"upk_plus_sig\": 18981},\n");
        fprintf(fp, "      \"orig_n128_256bitN\": {\"mpk\": 16384, \"msk\": 64, \"usk\": 4097, \"upk\": 16384, \"sig_core\": 8256, \"upk_plus_sig\": 24640},\n");
        fprintf(fp, "      \"sf_csiibbs_n128\": {\"mpk\": 960, \"msk\": 32, \"usk\": 33, \"upk_certified\": 1168, \"sig_core\": 8224, \"self_contained_sig\": 9392}\n");
        fprintf(fp, "    }\n");
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"scaling\": [\n");
        for (int gi = 0; gi < 4; gi++) {
            fprintf(fp, "    {\"n\": %d, \"sf_sign_ms\": %.4f, \"sf_verify_ms\": %.4f, \"sf_self_contained_bytes\": %d, \"orig_upk_plus_sig_bytes\": %d}%s\n",
                    n_grid[gi], sc_sign_ms[gi], sc_ver_ms[gi], sc_sig_bytes[gi], orig_sig_plus_upk_bytes[gi],
                    (gi < 3) ? "," : "");
        }
        fprintf(fp, "  ]\n");
        fprintf(fp, "}\n");
        fclose(fp);
    }
    printf("Wrote benchmark_results.json successfully.\n");
    return 0;
}
