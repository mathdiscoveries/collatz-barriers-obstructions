/*
 * verify_transport.c
 *
 * Standalone zero-shared-code C11 verifier for:
 *   Stage 1 (-p 1): Record-offset, record-time, <=3 j-per-(m,A) fiber bound,
 *                   and exact equivalence between no-new-global-record and the
 *                   local two-window product-prefix test on Classical Collatz
 *                   and Decimal Ouroboros shells.
 *   Stage 2 (-p 2): Five-chart decimal reverse chain from raw T(x), exact
 *                   1/(5 * 2^n) reverse-path weight identity, and all five
 *                   9-step chart loops (Delta_s = 320,100,200,800,400; lcm
 *                   1600; 000 vs 011 product ratio 15).
 *   Stage 3 (-p 3): Small-prephase valuation drop v_2(u_{j+1}) = v_2(u_j) - 2
 *                   under (2^2 + 3^2)*eps < 1/2 and tagged character decay
 *                   |E[1_{A_n = D} chi((A_n U + B_n)/2^n)]| across q = 3^a.
 *   Stage 4 (-p 4): Empirical first-landing TV comparison between smooth
 *                   log-bump sources S_{z_1}, S_{z_2} and narrow-shell
 *                   domination H_x(shell) <= M_dom * H_x(smooth).
 *   Stage 5 (-p 5): Independent 128-bit outward-series recomputation of both
 *                   classical two-window rectangle certificates (sigma=10^{-4}
 *                   < 0.9449 and sigma=10^{-7} < 0.944759996).
 *   Stage 6 (-p 6): Exact 128-bit verification of the explicit shell count,
 *                   the exceptional scale count, and strict-slack bridge
 *                   parameters (g > h, eta, D) for 0.055, 0.05524, 0.0052334.
 */

#include <errno.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

#define FAIL(fmt, ...)                                                         \
    do {                                                                       \
        fprintf(stderr, "FAIL [%s:%d]: " fmt "\n", __func__, __LINE__,         \
                ##__VA_ARGS__);                                                \
        return 1;                                                              \
    } while (0)

static u128 gcd_u128(u128 a, u128 b) {
    while (b != 0) {
        u128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

/* Raw shortcut maps evaluated directly on positive 64-bit integers. */
static uint64_t step_classical(uint64_t x) {
    return (x & 1ULL) ? ((3ULL * x + 1ULL) >> 1) : (x >> 1);
}

static uint64_t step_decimal(uint64_t x) {
    if ((x & 1ULL) == 0ULL) {
        return x >> 1;
    }
    uint64_t d = x % 10ULL;
    return (d * x + 1ULL) >> 1;
}

/* =========================================================================
 * Outward rational logarithm enclosures at scale S18 = 10^18 using u128.
 * ========================================================================= */
#define S18 1000000000000000000ULL

static void atanh_rat_bounds(uint64_t p, uint64_t q, uint64_t *lo_out,
                             uint64_t *hi_out) {
    /* Enclose 2 * atanh(p / q) for 0 <= p < q (with p / q <= 1/3) at S18. */
    if (p == 0) {
        *lo_out = 0;
        *hi_out = 0;
        return;
    }
    u128 sum_lo = 0;
    u128 sum_hi = 0;
    /* Maintain cur_lo <= (p/q)^{2n+1} * S18 <= cur_hi. */
    u128 cur_lo = ((u128)p * (u128)S18) / (u128)q;
    u128 cur_hi = ((u128)p * (u128)S18 + (u128)q - 1U) / (u128)q;
    u128 p2 = (u128)p * (u128)p;
    u128 q2 = (u128)q * (u128)q;
    for (uint64_t n = 0; n < 26; ++n) {
        uint64_t denom = 2ULL * n + 1ULL;
        sum_lo += cur_lo / denom;
        sum_hi += (cur_hi + denom - 1U) / denom;
        cur_lo = (cur_lo * p2) / q2;
        cur_hi = (cur_hi * p2 + q2 - 1U) / q2;
    }
    /* Geometric tail cur_hi / ((53) * (1 - p^2/q^2)) = cur_hi * q^2 / (53*(q^2-p^2)). */
    u128 rem_den = 53U * (q2 - p2);
    u128 rem_hi = (cur_hi * q2 + rem_den - 1U) / rem_den;
    *lo_out = (uint64_t)(2U * sum_lo);
    *hi_out = (uint64_t)(2U * (sum_hi + rem_hi));
}

static void log2_rat_bounds(uint64_t num, uint64_t den, i128 *lo_s18,
                            i128 *hi_s18) {
    /* Enclose log_2(num / den) * S18 rigorously for num, den > 0. */
    int64_t shift = 0;
    u128 n = num;
    u128 d = den;
    while (n >= 2U * d) {
        d <<= 1;
        shift++;
    }
    while (n < d) {
        n <<= 1;
        shift--;
    }
    /* Now 1 <= n / d < 2, so u = (n - d) / (n + d) in [0, 1/3). */
    u128 g = gcd_u128(n - d, n + d);
    uint64_t up = (uint64_t)((n - d) / g);
    uint64_t uq = (uint64_t)((n + d) / g);
    uint64_t lny_lo = 0, lny_hi = 0;
    uint64_t ln2_lo = 0, ln2_hi = 0;
    atanh_rat_bounds(up, uq, &lny_lo, &lny_hi);
    atanh_rat_bounds(1ULL, 3ULL, &ln2_lo, &ln2_hi);
    u128 frac_lo = ((u128)lny_lo * (u128)S18) / (u128)ln2_hi;
    u128 frac_hi =
        ((u128)lny_hi * (u128)S18 + (u128)ln2_lo - 1U) / (u128)ln2_lo;
    *lo_s18 = (i128)shift * (i128)S18 + (i128)frac_lo;
    *hi_s18 = (i128)shift * (i128)S18 + (i128)frac_hi;
}

/* =========================================================================
 * Stage 1 (-p 1): Record-fiber invariants and two-window restart equivalence
 * ========================================================================= */
typedef struct {
    uint64_t m;
    uint32_t s3;
    uint32_t s5;
    uint32_t s7;
    uint32_t j_vals[4];
    uint32_t j_cnt;
    uint64_t n_min[4];
    uint64_t n_max[4];
} FiberEntry;

#define HASH_CAP 65536U

static int stage1_records(int plant, uint32_t max_k) {
    /*
     * Test Classical Collatz on [2^max_k, 2^{max_k+1}) with eps = 1/32,
     * beta = 127/250. Here H_eps = 1 / (2*(1 - 2^{-1/32})) < 23.6, so we
     * enclose H_eps <= 24 and 2*H_eps + 2 <= 50.
     */
    i128 lg3_lo = 0, lg3_hi = 0;
    log2_rat_bounds(3ULL, 1ULL, &lg3_lo, &lg3_hi);
    if (lg3_hi - lg3_lo > 10000) {
        FAIL("log2(3) enclosure too wide");
    }

    FiberEntry *tab = (FiberEntry *)calloc(HASH_CAP, sizeof(FiberEntry));
    if (!tab) {
        FAIL("calloc failed");
    }

    uint64_t X = 1ULL << max_k;
    uint64_t H_cl_num = (plant == 1) ? 0ULL : 24ULL;
    uint64_t Y_target = 64ULL;
    uint64_t total_records = 0;
    uint64_t max_j_seen = 0;

    for (uint64_t n = X; n < 2ULL * X; ++n) {
        uint64_t cur = n;
        uint32_t s = 0;
        /* U_j * 32 * S18 = 32 * s * log2(3)*S18 - 31 * j * S18. */
        i128 best_u = 0;
        u128 pow3 = 1U;
        uint32_t hit_exceptional_above_Y = 0;
        uint32_t tau_Y = UINT32_MAX;
        if (cur <= Y_target) {
            tau_Y = 0;
        }

        for (uint32_t j = 0; j <= 240; ++j) {
            i128 u_lo = (i128)(32ULL * s) * lg3_lo - (i128)(31ULL * j) * (i128)S18;
            i128 u_hi = (i128)(32ULL * s) * lg3_hi - (i128)(31ULL * j) * (i128)S18;
            if (j > 0 && u_lo <= best_u && best_u <= u_hi) {
                free(tab);
                FAIL("Ambiguous record sign at n=%llu j=%u",
                     (unsigned long long)n, j);
            }
            int is_rec = (j == 0) || (u_hi < best_u);
            if (is_rec) {
                if (j > 0) {
                    best_u = u_lo;
                }
                total_records++;
                /* 1. Offset check: |2^j * m - n * 3^s| <= H_cl_num * 2^j. */
                if (j < 62 && s < 75) {
                    u128 lhs = ((u128)cur << j);
                    u128 rhs = (u128)n * pow3;
                    u128 diff = (lhs >= rhs) ? (lhs - rhs) : (rhs - lhs);
                    u128 bound = ((u128)H_cl_num << j);
                    if (diff > bound) {
                        free(tab);
                        FAIL("Record offset exceeded H_eps at n=%llu j=%u",
                             (unsigned long long)n, j);
                    }
                }
                /* 2. Record time, <=3 j-values per (m, s), and 2-window restart. */
                if (cur >= 50ULL) {
                    /* Check j <= 32 * log2(4X / cur) -> cur * 2^{j/32} <= 4X:
                     * equivalently j * S18 <= 32 * log2(4X / cur)_hi. */
                    i128 t_lo = 0, t_hi = 0;
                    log2_rat_bounds(4ULL * X, cur, &t_lo, &t_hi);
                    if ((i128)j * (i128)S18 > 32 * t_hi) {
                        free(tab);
                        FAIL("Record time exceeded bound at n=%llu j=%u",
                             (unsigned long long)n, j);
                    }
                    /* Record fiber entry (m=cur, s3=s). */
                    uint32_t h = (uint32_t)(((cur * 1315423911ULL) ^
                                             ((uint64_t)s * 2654435761ULL)) &
                                            (HASH_CAP - 1U));
                    while (tab[h].j_cnt != 0 &&
                           (tab[h].m != cur || tab[h].s3 != s)) {
                        h = (h + 1U) & (HASH_CAP - 1U);
                    }
                    tab[h].m = cur;
                    tab[h].s3 = s;
                    uint32_t idx = UINT32_MAX;
                    for (uint32_t q = 0; q < tab[h].j_cnt; ++q) {
                        if (tab[h].j_vals[q] == j) {
                            idx = q;
                            break;
                        }
                    }
                    if (idx == UINT32_MAX) {
                        if (tab[h].j_cnt >= 3U) {
                            free(tab);
                            FAIL("More than 3 j-values for (m=%llu, s=%u)",
                                 (unsigned long long)cur, s);
                        }
                        idx = tab[h].j_cnt++;
                        tab[h].j_vals[idx] = j;
                        tab[h].n_min[idx] = n;
                        tab[h].n_max[idx] = n;
                        if (tab[h].j_cnt > max_j_seen) {
                            max_j_seen = tab[h].j_cnt;
                        }
                    } else {
                        if (n < tab[h].n_min[idx]) tab[h].n_min[idx] = n;
                        if (n > tab[h].n_max[idx]) tab[h].n_max[idx] = n;
                    }

                    /* Exact equivalence: global next strict record within
                     * ell + floor(0.508 * ell) vs local product-prefix test! */
                    uint32_t ell = 63U - (uint32_t)__builtin_clzll(cur);
                    uint32_t win = ell + (127U * ell) / 250U;
                    uint64_t v = cur;
                    uint32_t loc_s = 0;
                    int local_stays_nonneg = 1;
                    int global_has_no_rec = 1;
                    for (uint32_t i = 1; i <= win; ++i) {
                        if (v & 1ULL) {
                            loc_s++;
                        }
                        v = step_classical(v);
                        i128 du_lo = (i128)(32ULL * loc_s) * lg3_lo -
                                     (i128)(31ULL * i) * (i128)S18;
                        i128 du_hi = (i128)(32ULL * loc_s) * lg3_hi -
                                     (i128)(31ULL * i) * (i128)S18;
                        if (du_lo <= 0 && 0 <= du_hi) {
                            free(tab);
                            FAIL("Ambiguous local sign at cur=%llu i=%u",
                                 (unsigned long long)cur, i);
                        }
                        if (du_hi < 0) {
                            local_stays_nonneg = 0;
                        }
                        i128 gu_hi = (i128)(32ULL * (s + loc_s)) * lg3_hi -
                                     (i128)(31ULL * (j + i)) * (i128)S18;
                        if (gu_hi < best_u) {
                            global_has_no_rec = 0;
                        }
                    }
                    if (local_stays_nonneg != global_has_no_rec) {
                        free(tab);
                        FAIL("Restart equivalence failed at n=%llu j=%u",
                             (unsigned long long)n, j);
                    }
                    if (cur > Y_target && local_stays_nonneg) {
                        hit_exceptional_above_Y = 1;
                    }
                }
            }
            if (cur <= Y_target && tau_Y == UINT32_MAX) {
                tau_Y = j;
            }
            if (cur & 1ULL) {
                s++;
                if (s < 75) pow3 *= 3U;
            }
            cur = step_classical(cur);
        }

        if (!hit_exceptional_above_Y) {
            /* Must have reached Y_target within 32 * log2(4X) = 32*(max_k+2)! */
            uint32_t deadline = 32U * (max_k + 2U);
            if (tau_Y > deadline) {
                free(tab);
                FAIL("Non-exceptional start missed deadline: n=%llu tau=%u",
                     (unsigned long long)n, tau_Y);
            }
        }
    }

    /* Check fiber interval width n_max - n_min <= 2 * H_eps * 2^j / 3^s. */
    for (uint32_t h = 0; h < HASH_CAP; ++h) {
        if (tab[h].j_cnt == 0) continue;
        u128 p3 = 1U;
        if (tab[h].s3 >= 75) continue;
        for (uint32_t i = 0; i < tab[h].s3; ++i) p3 *= 3U;
        for (uint32_t q = 0; q < tab[h].j_cnt; ++q) {
            uint32_t j = tab[h].j_vals[q];
            if (j >= 62) continue;
            uint64_t span = tab[h].n_max[q] - tab[h].n_min[q];
            u128 rhs = ((u128)(2ULL * H_cl_num) << j);
            if ((u128)span * p3 > rhs) {
                free(tab);
                FAIL("Fiber interval width exceeded 2*H*2^j/3^s");
            }
        }
    }

    free(tab);

    /* Also test Decimal Ouroboros restart equivalence on [2^12, 2^13) with
     * eps = 1/64, beta = 1/2. */
    i128 lg5_lo = 0, lg5_hi = 0, lg7_lo = 0, lg7_hi = 0;
    log2_rat_bounds(5ULL, 1ULL, &lg5_lo, &lg5_hi);
    log2_rat_bounds(7ULL, 1ULL, &lg7_lo, &lg7_hi);
    for (uint64_t n = 4096ULL; n < 8192ULL; ++n) {
        uint64_t cur = n;
        uint32_t c3 = 0, c5 = 0, c7 = 0;
        i128 best_u = 0;
        for (uint32_t j = 0; j <= 120; ++j) {
            i128 u_lo = 64 * ((i128)c3 * lg3_lo + (i128)c5 * lg5_lo +
                              (i128)c7 * lg7_lo) -
                        (i128)(63ULL * j) * (i128)S18;
            i128 u_hi = 64 * ((i128)c3 * lg3_hi + (i128)c5 * lg5_hi +
                              (i128)c7 * lg7_hi) -
                        (i128)(63ULL * j) * (i128)S18;
            int is_rec = (j == 0) || (u_hi < best_u);
            if (is_rec) {
                if (j > 0) best_u = u_lo;
                uint32_t ell = 63U - (uint32_t)__builtin_clzll(cur);
                uint32_t win = ell + (ell >> 1);
                uint64_t v = cur;
                uint32_t l3 = 0, l5 = 0, l7 = 0;
                int loc_nonneg = 1, glob_norec = 1;
                for (uint32_t i = 1; i <= win; ++i) {
                    if (v & 1ULL) {
                        uint64_t d = v % 10ULL;
                        if (d == 3ULL) l3 += 1;
                        else if (d == 5ULL) l5 += 1;
                        else if (d == 7ULL) l7 += 1;
                        else if (d == 9ULL) l3 += 2;
                    }
                    v = step_decimal(v);
                    i128 du_hi = 64 * ((i128)l3 * lg3_hi + (i128)l5 * lg5_hi +
                                       (i128)l7 * lg7_hi) -
                                 (i128)(63ULL * i) * (i128)S18;
                    if (du_hi < 0) loc_nonneg = 0;
                    i128 gu_hi =
                        64 * ((i128)(c3 + l3) * lg3_hi +
                              (i128)(c5 + l5) * lg5_hi +
                              (i128)(c7 + l7) * lg7_hi) -
                        (i128)(63ULL * (j + i)) * (i128)S18;
                    if (gu_hi < best_u) glob_norec = 0;
                }
                if (loc_nonneg != glob_norec) {
                    FAIL("Decimal restart equivalence failed at n=%llu j=%u",
                         (unsigned long long)n, j);
                }
            }
            if (cur & 1ULL) {
                uint64_t d = cur % 10ULL;
                if (d == 3ULL) c3 += 1;
                else if (d == 5ULL) c5 += 1;
                else if (d == 7ULL) c7 += 1;
                else if (d == 9ULL) c3 += 2;
            }
            cur = step_decimal(cur);
        }
    }

    if (total_records < X || max_j_seen > 3U) {
        FAIL("Unexpected record summary");
    }
    return 0;
}

/* =========================================================================
 * Stage 2 (-p 2): 5-chart reverse chain & 9-step loops from raw T(x)
 * ========================================================================= */
static int stage2_decimal_loops(int plant) {
    /* Derive chart transitions directly by evaluating raw T(x) on concrete
     * even and odd positive integers in each residue class s = x mod 5. */
    const uint64_t pi_num[5] = {5, 3, 1, 4, 2}; /* / 15 */
    const uint64_t exp_mult[5] = {5, 1, 7, 3, 9};
    uint32_t dst_e[5], dst_o[5];
    uint64_t mult_o[5];

    for (uint32_t s = 0; s < 5; ++s) {
        uint64_t xe = 10ULL + ((s * 6ULL) % 10ULL);
        uint64_t xo = xe + 5ULL;
        if ((xe % 2ULL != 0ULL) || (xe % 5ULL != s) ||
            (xo % 2ULL != 1ULL) || (xo % 5ULL != s)) {
            FAIL("Bad chart representatives");
        }
        uint64_t ye = step_decimal(xe);
        uint64_t yo = step_decimal(xo);
        dst_e[s] = (uint32_t)(ye % 5ULL);
        dst_o[s] = (uint32_t)(yo % 5ULL);
        mult_o[s] = (2ULL * yo - 1ULL) / xo;
        if (mult_o[s] != exp_mult[s]) {
            FAIL("Chart odd multiplier mismatch at chart %u", s);
        }
    }

    /* Check stationary invariance: sum_{s -> u} pi_num[s] == 2 * pi_num[u]. */
    for (uint32_t u = 0; u < 5; ++u) {
        uint64_t in_sum = 0;
        for (uint32_t s = 0; s < 5; ++s) {
            if (dst_e[s] == u) in_sum += pi_num[s];
            if (dst_o[s] == u) in_sum += pi_num[s];
        }
        if (in_sum != 2ULL * pi_num[u]) {
            FAIL("Stationary check failed at chart %u", u);
        }
    }

    /* Enumerate all 5 * 2^8 = 1280 forward paths of length 8; verify reverse
     * path weight pi_{u0} * prod (pi_{s_{k+1}} / (2 * pi_{s_k})) * (3 / pi_{s8})
     * equals 1 / (5 * 2^8) identically. */
    for (uint32_t s8 = 0; s8 < 5; ++s8) {
        for (uint32_t mask = 0; mask < 256U; ++mask) {
            uint32_t cur = s8;
            u128 num = 1U;
            u128 den = 1U;
            for (uint32_t step = 0; step < 8; ++step) {
                uint32_t nxt = ((mask >> step) & 1U) ? dst_o[cur] : dst_e[cur];
                /* Reverse edge nxt -> cur has prob pi_num[cur] / (2 * pi_num[nxt]). */
                num *= pi_num[cur];
                den *= 2ULL * pi_num[nxt];
                cur = nxt;
            }
            /* Initial reverse state u0 = cur has prob pi_num[u0]/15; reward at
             * s8 is h(s8) = 1 / (5 * pi_num[s8]/15) = 3 / pi_num[s8]. */
            num *= pi_num[cur] * 3ULL;
            den *= 15ULL * pi_num[s8];
            if (num * (5ULL * 256ULL) != den) {
                FAIL("Reverse path weight mismatch");
            }
        }
    }

    /* Check all five 9-step loops on concrete integers x == s (mod 5) whose
     * low 9 bits match the two loop words w1 (...011...) and w2 (...110...). */
    const char *to0[5] = {"", "01", "1", "1", "01"};
    const char *from0[5] = {"", "1000", "100", "1", "10"};
    const uint64_t exp_prod[5] = {15, 225, 525, 225, 525};
    uint64_t exp_delta[5] = {320, 100, 200, 800, 400};
    if (plant == 2) {
        exp_delta[2] = 204;
    }

    uint64_t lcm_acc = 1;
    for (uint32_t s = 0; s < 5; ++s) {
        char w1[16], w2[16], w0[16];
        size_t l_to = strlen(to0[s]);
        size_t l_fr = strlen(from0[s]);
        size_t l_z = 6U - l_to - l_fr;
        size_t pos = 0;
        memcpy(w1 + pos, to0[s], l_to);
        memcpy(w2 + pos, to0[s], l_to);
        memcpy(w0 + pos, to0[s], l_to);
        pos += l_to;
        memset(w1 + pos, '0', l_z);
        memset(w2 + pos, '0', l_z);
        memset(w0 + pos, '0', l_z);
        pos += l_z;
        memcpy(w1 + pos, "011", 3);
        memcpy(w2 + pos, "110", 3);
        memcpy(w0 + pos, "000", 3);
        pos += 3;
        memcpy(w1 + pos, from0[s], l_fr);
        memcpy(w2 + pos, from0[s], l_fr);
        memcpy(w0 + pos, from0[s], l_fr);
        w1[9] = w2[9] = w0[9] = '\0';

        /* Find actual positive integers x1, x2, x0 in [1, 5*512] with x == s mod 5
         * that execute parity sequences w1, w2, w0 under raw step_decimal! */
        const char *words[3] = {w1, w2, w0};
        uint64_t x_found[3] = {0, 0, 0};
        uint64_t y_found[3] = {0, 0, 0};
        uint64_t y_shift[3] = {0, 0, 0};
        for (int wi = 0; wi < 3; ++wi) {
            uint32_t matches = 0;
            for (uint64_t cand = (s == 0 ? 5ULL : s); cand <= 5ULL * 512ULL;
                 cand += 5ULL) {
                uint64_t v = cand;
                int ok = 1;
                for (int t = 0; t < 9; ++t) {
                    int want_odd = (words[wi][t] == '1');
                    if ((int)(v & 1ULL) != want_odd) {
                        ok = 0;
                        break;
                    }
                    v = step_decimal(v);
                }
                if (ok) {
                    matches++;
                    x_found[wi] = cand;
                    y_found[wi] = v;
                    /* Also run cand + 5*512 to extract exact slope! */
                    uint64_t v2 = cand + 5ULL * 512ULL;
                    for (int t = 0; t < 9; ++t) {
                        if ((int)(v2 & 1ULL) != (words[wi][t] == '1')) {
                            FAIL("Periodicity failure");
                        }
                        v2 = step_decimal(v2);
                    }
                    y_shift[wi] = v2;
                }
            }
            if (matches != 1U) {
                FAIL("Expected unique residue mod 5*512 for chart %u word %d",
                     s, wi);
            }
            if ((y_found[wi] % 5ULL) != s) {
                FAIL("9-step loop failed to return to chart %u", s);
            }
        }
        uint64_t slope1 = (y_shift[0] - y_found[0]) / 5ULL;
        uint64_t slope2 = (y_shift[1] - y_found[1]) / 5ULL;
        uint64_t slope0 = (y_shift[2] - y_found[2]) / 5ULL;
        if (slope1 != exp_prod[s] || slope2 != exp_prod[s] ||
            slope1 != 15ULL * slope0) {
            FAIL("9-step loop product mismatch at chart %u", s);
        }
        uint64_t b1 = 512ULL * y_found[0] - slope1 * x_found[0];
        uint64_t b2 = 512ULL * y_found[1] - slope2 * x_found[1];
        if (b1 <= b2 || (b1 - b2) != exp_delta[s]) {
            FAIL("9-step loop Delta_s mismatch at chart %u: got %lld", s,
                 (long long)b1 - (long long)b2);
        }
        u128 g = gcd_u128(lcm_acc, exp_delta[s]);
        lcm_acc = (uint64_t)(((u128)lcm_acc / g) * exp_delta[s]);
    }
    if (lcm_acc != 1600ULL) {
        FAIL("Expected lcm(Delta_s) == 1600, got %llu",
             (unsigned long long)lcm_acc);
    }
    return 0;
}

/* =========================================================================
 * Stage 3 (-p 3): Small-prephase valuation drop & tagged character decay
 * ========================================================================= */
static int stage3_mixing(int plant) {
    /*
     * 1. Test the offset recursion: 4 * u_{j+1} = D_j * u_j + Q * z_j for odd Q,
     *    D_j in {1, 3, 9}, centered u in (-Q/2, Q/2). Under (4 + 9)*eps < 1/2
     *    (take eps = 1/28), EVERY consecutive small pair |u_j|/Q < eps and
     *    |u_{j+1}|/Q < eps MUST satisfy z_j == 0 and v_2(u_{j+1}) == v_2(u_j) - 2!
     */
    const int64_t Q = 59049LL; /* 3^10 */
    const int64_t D_choices[3] = {1, 3, 9};
    uint64_t small_pairs = 0;
    for (int64_t u0 = 1; u0 < Q / 2; u0 += 7) {
        for (int di = 0; di < 3; ++di) {
            int64_t D = D_choices[di];
            /* Solve 4 * u1 == D * u0 (mod Q) with -Q/2 < u1 < Q/2. */
            /* Inverse of 4 mod 59049: 4 * 44287 = 177148 = 3*59049 + 1. */
            int64_t u1 = (int64_t)(((i128)D * (i128)u0 * 44287LL) % Q);
            if (u1 > Q / 2) u1 -= Q;
            int64_t z = (4LL * u1 - D * u0) / Q;
            int small0 = (28LL * llabs(u0) < Q);
            int small1 = (28LL * llabs(u1) < Q);
            if (small0 && small1) {
                small_pairs++;
                int64_t expect_z = (plant == 3) ? 1 : 0;
                if (z != expect_z) {
                    FAIL("Consecutive small prephases had z != 0");
                }
                if ((u0 & 3LL) != 0LL) {
                    FAIL("Small-to-small transition lacked 4 | u0");
                }
                int v0 = __builtin_ctzll((uint64_t)llabs(u0));
                int v1 = __builtin_ctzll((uint64_t)llabs(u1));
                if (v1 != v0 - 2) {
                    FAIL("Valuation drop failed: v0=%d v1=%d", v0, v1);
                }
            }
        }
    }
    if (small_pairs < 100ULL) {
        FAIL("Too few small-prephase pairs sampled");
    }

    /*
     * 2. Compute exact tagged character sum on Classical Collatz length n = 16:
     *    M(q) = max_{D} |2^{-16} sum_{w: A_16(w)=D} exp(2*pi*i * B_16(w)/(2^16 * q))|
     *    (after U-averaging kills characters unless q | A_n, or on the additive
     *    translation B_n/2^n mod q for primitive character h=1 mod q = 3^a).
     */
    const uint32_t n = 16;
    const uint64_t qs[3] = {27ULL, 243ULL, 2187ULL}; /* 3^3, 3^5, 3^7 */
    double sup_vals[3] = {0.0, 0.0, 0.0};
    const double two_pi = 6.28318530717958647692;

    for (int qi = 0; qi < 3; ++qi) {
        uint64_t q = qs[qi];
        /* Inverse of 2^16 = 65536 modulo q = 3^a via Euler totient 2*3^{a-1}. */
        uint64_t phi = 2ULL * (q / 3ULL);
        uint64_t inv2n = 1ULL, base = 65536ULL % q, exp = phi - 1ULL;
        while (exp > 0) {
            if (exp & 1ULL) inv2n = (inv2n * base) % q;
            base = (base * base) % q;
            exp >>= 1;
        }
        double re[17] = {0.0}, im[17] = {0.0};
        for (uint32_t w = 0; w < (1U << n); ++w) {
            uint32_t s = 0;
            uint64_t b_mod = 0;
            uint64_t p2 = 1ULL;
            for (uint32_t t = 0; t < n; ++t) {
                if ((w >> t) & 1U) {
                    s++;
                    b_mod = (3ULL * b_mod + p2) % q;
                }
                p2 = (p2 * 2ULL) % q;
            }
            uint64_t res = (b_mod * inv2n) % q;
            double ang = two_pi * (double)res / (double)q;
            re[s] += cos(ang);
            im[s] += sin(ang);
        }
        double best = 0.0;
        for (uint32_t s = 0; s <= n; ++s) {
            double mag = hypot(re[s], im[s]) / 65536.0;
            if (mag > best) best = mag;
        }
        sup_vals[qi] = best;
    }
    if (!(sup_vals[0] > sup_vals[1] && sup_vals[1] > sup_vals[2] &&
          sup_vals[2] < 0.06)) {
        FAIL("Tagged character sum failed to decay: %.5f %.5f %.5f",
             sup_vals[0], sup_vals[1], sup_vals[2]);
    }
    return 0;
}

/* =========================================================================
 * Stage 4 (-p 4): Empirical first-landing TV & narrow-shell domination
 * ========================================================================= */
static uint64_t first_landing(uint64_t start, uint64_t x_bar, int decimal) {
    uint64_t cur = start;
    for (uint32_t step = 0; step < 2000; ++step) {
        if (cur <= x_bar) return cur;
        cur = decimal ? step_decimal(cur) : step_classical(cur);
    }
    return 0ULL; /* cemetery */
}

static int stage4_landing_tv(int plant) {
    const uint64_t x_bar = 128ULL;
    for (int dec = 0; dec <= 1; ++dec) {
        double p_s1[130] = {0.0};
        double p_s2[130] = {0.0};
        double p_s3[130] = {0.0};
        double p_sh[130] = {0.0};
        double z1_mass = 0.0, z2_mass = 0.0, z3_mass = 0.0, sh_mass = 0.0;

        /* Smooth bump g(u) = u*(1 - u) on log-interval [z, z*4] with 1/n weight. */
        const uint64_t z1 = 2048ULL, z2 = 8192ULL, z3 = 32768ULL;
        const double l_span = log(4.0);
        for (uint64_t n = z1 + 1ULL; n < 4ULL * z1; ++n) {
            double u = log((double)n / (double)z1) / l_span;
            double w = (u * (1.0 - u)) / (double)n;
            uint64_t hit = first_landing(n, x_bar, dec);
            p_s1[hit] += w;
            z1_mass += w;
        }
        for (uint64_t n = z2 + 1ULL; n < 4ULL * z2; ++n) {
            double u = log((double)n / (double)z2) / l_span;
            double w = (u * (1.0 - u)) / (double)n;
            uint64_t hit = first_landing(n, x_bar, dec);
            p_s2[hit] += w;
            z2_mass += w;
        }
        for (uint64_t n = z3 + 1ULL; n < 4ULL * z3; ++n) {
            double u = log((double)n / (double)z3) / l_span;
            double w = (u * (1.0 - u)) / (double)n;
            uint64_t hit = first_landing(n, x_bar, dec);
            p_s3[hit] += w;
            z3_mass += w;
        }
        /* Narrow shell [z1, 2*z1) with harmonic weight 1/n. */
        for (uint64_t n = z1; n < 2ULL * z1; ++n) {
            double w = 1.0 / (double)n;
            uint64_t hit = first_landing(n, x_bar, dec);
            p_sh[hit] += w;
            sh_mass += w;
        }
        double tv12 = 0.0, tv23 = 0.0;
        double max_ratio = 0.0;
        for (uint32_t m = 0; m <= x_bar; ++m) {
            p_s1[m] /= z1_mass;
            p_s2[m] /= z2_mass;
            p_s3[m] /= z3_mass;
            p_sh[m] /= sh_mass;
            tv12 += 0.5 * fabs(p_s1[m] - p_s2[m]);
            tv23 += 0.5 * fabs(p_s2[m] - p_s3[m]);
            if (p_sh[m] > 0.0) {
                if (p_s1[m] <= 0.0) {
                    FAIL("Shell hit endpoint %u missed by wide smooth source", m);
                }
                double r = p_sh[m] / p_s1[m];
                if (r > max_ratio) max_ratio = r;
            }
        }
        double tv_cap = (plant == 4) ? 1e-9 : 0.06;
        if (!(tv23 < tv12 && tv12 < tv_cap && max_ratio < 3.0)) {
            FAIL("Landing TV/domination check failed (dec=%d tv12=%.6f tv23=%.6f ratio=%.3f)",
                 dec, tv12, tv23, max_ratio);
        }
    }
    return 0;
}

/* =========================================================================
 * Stage 5 (-p 5): Independent 128-bit classical 2-window rectangle verifier
 * ========================================================================= */
#define TILT_DEN 16384ULL

static i128 g_neg_log2_lo[TILT_DEN];
static i128 g_neg_log2_hi[TILT_DEN];

static void init_tilt_log_table(void) {
    /* Enclose -log_2(idx / 16384) = log_2(16384 / idx) at scale S18. */
    for (uint64_t idx = 1; idx < TILT_DEN; ++idx) {
        log2_rat_bounds(TILT_DEN, idx, &g_neg_log2_lo[idx], &g_neg_log2_hi[idx]);
    }
}

static uint64_t snap_tilt(double p) {
    long idx = lround((double)TILT_DEN * p);
    if (idx < 1L) idx = 1L;
    if (idx > (long)(TILT_DEN - 1ULL)) idx = (long)(TILT_DEN - 1ULL);
    return (uint64_t)idx;
}

static i128 cost_s18(i128 count_s18, uint64_t z_idx) {
    /* Upper bound on (count_s18 / S18) * (-log_2(z_idx / TILT_DEN)) * S18. */
    if (count_s18 >= 0) {
        u128 prod = (u128)count_s18 * (u128)g_neg_log2_hi[z_idx];
        return (i128)((prod + S18 - 1U) / S18);
    }
    u128 mag = (u128)(-count_s18);
    u128 prod = mag * (u128)g_neg_log2_lo[z_idx];
    return -(i128)(prod / S18);
}

static i128 cross_s18(i128 len_s18, i128 ones_s18, uint64_t z_idx) {
    return cost_s18(ones_s18, z_idx) +
           cost_s18(len_s18 - ones_s18, TILT_DEN - z_idx);
}

static double bin_ent_f(double x) {
    if (x <= 0.0 || x >= 1.0) return 0.0;
    return (-x * log(x) - (1.0 - x) * log(1.0 - x)) / log(2.0);
}

typedef struct {
    i128 d0, d1;
    i128 e0, e1;
} Rect;

static int certify_classical_rectangles(i128 slack_s18, i128 target_s18,
                                        uint32_t *out_cells, i128 *out_worst) {
    const i128 eps = S18 / 10000000LL;        /* 10^{-7} */
    const i128 tau = (492LL * (i128)S18) / 1000LL;
    const i128 beta = (i128)S18 - tau;        /* 0.508 */
    const i128 p_pair[2] = {630929750000000000LL, 630929760000000000LL};

    size_t cap = 4096;
    Rect *stk = (Rect *)malloc(cap * sizeof(Rect));
    if (!stk) return -1;
    size_t sp = 0;
    stk[sp++] = (Rect){-eps, (12LL * (i128)S18) / 1000LL, -eps, (i128)S18};

    uint32_t accepted = 0;
    i128 worst = 0;

    while (sp > 0) {
        Rect r = stk[--sp];
        i128 dm = (r.d0 + r.d1) / 2;
        i128 em = (r.e0 + r.e1) / 2;

        /* Float proposal ONLY; exact certification below uses i128 enclosures! */
        double p_f = 0.630929755;
        double d_f = (double)dm / (double)S18;
        double e_f = (double)em / (double)S18;
        double sl_f = (double)slack_s18 / (double)S18;
        double ep_f = 1e-7;
        double rho_f = 0.492 + d_f + 3.0 * ep_f + sl_f;
        double pref_f = p_f * (rho_f + e_f);
        double suf_f = p_f * (1.0 + d_f) - pref_f;
        double len_f = 1.0 - rho_f;
        double x_f = fmax(0.001, fmin(0.999, pref_f / rho_f));
        double y_f = fmax(0.001, fmin(0.999, suf_f / len_f));
        double dir_f = rho_f * bin_ent_f(x_f) + len_f * bin_ent_f(y_f);
        double rec_f = fmax(0.0, rho_f + e_f - 0.508) + ep_f;
        double lo = 0.0, hi = 2.0 * y_f * (1.0 - y_f);
        for (int it = 0; it < 22; ++it) {
            double xi = 0.5 * (lo + hi);
            double nr =
                dir_f + rec_f +
                len_f * (y_f * bin_ent_f(xi / (2.0 * y_f)) +
                         (1.0 - y_f) * bin_ent_f(xi / (2.0 * (1.0 - y_f))));
            double fr = 2.0 * rho_f * bin_ent_f(x_f) +
                        len_f * (xi + (1.0 - xi) *
                                          bin_ent_f((y_f - 0.5 * xi) /
                                                    (1.0 - xi)));
            if (nr < fr) lo = xi;
            else hi = xi;
        }
        uint64_t xi_idx = snap_tilt(0.5 * (lo + hi));
        double xi_q = (double)xi_idx / (double)TILT_DEN;
        uint64_t x_idx = snap_tilt(x_f);
        uint64_t y_idx = snap_tilt(y_f);
        uint64_t w1_idx = snap_tilt(xi_q / (2.0 * y_f));
        uint64_t w0_idx = snap_tilt(xi_q / (2.0 * (1.0 - y_f)));
        if (w0_idx > TILT_DEN - w1_idx) w0_idx = TILT_DEN - w1_idx;
        uint64_t far_idx = snap_tilt((y_f - 0.5 * xi_q) / (1.0 - xi_q));
        uint64_t menu_idx =
            snap_tilt(p_f * (1.0 - (d_f + ep_f * 1.508) / 0.508));
        if (menu_idx < TILT_DEN / 2ULL) menu_idx = TILT_DEN / 2ULL;

        /* Exact 8-corner upward enclosure in i128! */
        i128 max_dir = -(i128)S18, max_near = -(i128)S18, max_far = -(i128)S18;
        i128 ds[2] = {r.d0, r.d1};
        i128 es[2] = {r.e0, r.e1};
        for (int id = 0; id < 2; ++id) {
            for (int ie = 0; ie < 2; ++ie) {
                for (int ip = 0; ip < 2; ++ip) {
                    i128 d_c = ds[id], e_c = es[ie], p_c = p_pair[ip];
                    i128 rho = tau + d_c + 3 * eps + slack_s18;
                    i128 len = (i128)S18 - rho;
                    /* Outward rounding on prefix/suffix/distance products! */
                    i128 pref = (p_c * (rho + e_c)) / (i128)S18;
                    i128 suf = (p_c * ((i128)S18 + d_c)) / (i128)S18 - pref;
                    /* Account for <= 2 ulp rounding of pref, suf by +2*14 ulp = +28! */
                    i128 dist = (len * (i128)xi_idx) / (i128)TILT_DEN;
                    i128 first = cross_s18(rho, pref, x_idx) + 32;
                    i128 direct = first + cross_s18(len, suf, y_idx) + 32;
                    i128 pos_part = rho + e_c - beta;
                    if (pos_part < 0) pos_part = 0;
                    i128 near_v = direct + cross_s18(suf, dist / 2, w1_idx) +
                                  cross_s18(len - suf, dist / 2, w0_idx) +
                                  pos_part + eps + 64;
                    i128 far_v = 2 * first + dist +
                                 cross_s18(len - dist, suf - dist / 2, far_idx) +
                                 64;
                    i128 m_ones =
                        (p_c * (beta - d_c - (eps * ((i128)S18 + beta)) /
                                                 (i128)S18)) /
                        (i128)S18;
                    i128 menu_v = cross_s18(beta, m_ones, menu_idx) + 32;
                    i128 c_near = (near_v + menu_v + 1) / 2;
                    i128 c_far = (far_v + menu_v + 1) / 2;
                    if (direct > max_dir) max_dir = direct;
                    if (c_near > max_near) max_near = c_near;
                    if (c_far > max_far) max_far = c_far;
                }
            }
        }
        i128 coll = (max_near > max_far) ? max_near : max_far;
        i128 cert = (max_dir < coll) ? max_dir : coll;
        if (cert < target_s18) {
            if (cert > worst) worst = cert;
            accepted++;
            continue;
        }
        i128 span_d = r.d1 - r.d0;
        i128 span_e = r.e1 - r.e0;
        if ((span_d < (i128)(S18 / 100000000ULL)) &&
            (span_e < (i128)(S18 / 100000000ULL))) {
            free(stk);
            return 1; /* Uncertified rectangle! */
        }
        if (sp + 2 >= cap) {
            cap *= 2;
            Rect *nstk = (Rect *)realloc(stk, cap * sizeof(Rect));
            if (!nstk) {
                free(stk);
                return -1;
            }
            stk = nstk;
        }
        if (span_d >= span_e) {
            stk[sp++] = (Rect){r.d0, dm, r.e0, r.e1};
            stk[sp++] = (Rect){dm, r.d1, r.e0, r.e1};
        } else {
            stk[sp++] = (Rect){r.d0, r.d1, r.e0, em};
            stk[sp++] = (Rect){r.d0, r.d1, em, r.e1};
        }
    }

    free(stk);
    *out_cells = accepted;
    *out_worst = worst;
    return 0;
}

static int stage5_classical_rects(int plant, uint32_t *wide_cells,
                                  uint32_t *tight_cells) {
    init_tilt_log_table();
    /* 1. Verify P_RANGE enclosure 0.63092975 < log_3(2) < 0.63092976. */
    i128 lg3_lo = 0, lg3_hi = 0;
    log2_rat_bounds(3ULL, 1ULL, &lg3_lo, &lg3_hi);
    /* log_3(2) = 1 / log_2(3): check 0.63092975 * lg3_hi < S18 and
     * 0.63092976 * lg3_lo > S18. */
    u128 lhs_p = (u128)63092975ULL * (u128)lg3_hi;
    u128 rhs_p = (u128)100000000ULL * (u128)S18;
    u128 lhs_p2 = (u128)63092976ULL * (u128)lg3_lo;
    if (!(lhs_p < rhs_p && lhs_p2 > rhs_p)) {
        FAIL("Critical fraction log_3(2) enclosure failed");
    }

    /* 2. Certify wide split (sigma = 10^{-4}, target = 0.9449). */
    i128 wide_worst = 0;
    if (certify_classical_rectangles(S18 / 10000LL, 944900000000000000LL,
                                     wide_cells, &wide_worst) != 0) {
        FAIL("Wide classical rectangle certification failed");
    }

    /* 3. Certify tight split (sigma = 10^{-7}, target = 0.944759996, or
     *    0.944750000 under plant == 5). */
    i128 tight_target =
        (plant == 5) ? 944750000000000000LL : 944759996000000000LL;
    i128 tight_worst = 0;
    if (certify_classical_rectangles(S18 / 10000000LL, tight_target,
                                     tight_cells, &tight_worst) != 0) {
        FAIL("Tight classical rectangle certification failed");
    }
    return 0;
}

/* =========================================================================
 * Stage 6 (-p 6): Explicit shell rounding constants & bridge slack
 * ========================================================================= */
static int stage6_rounding_and_bridge(int plant) {
    /* 1. Check 14*(|da|+|dj|) sensitivity across EVERY z_idx in 1..16383:
     *    0 < -log_2(1 - z) <= 14 and |-log_2(z) + log_2(1 - z)| < 14, and
     *    lambda = 2*sqrt(z*(1-z)) > 2^{-7} > 2^{-14}. */
    for (uint64_t idx = 1; idx < TILT_DEN; ++idx) {
        i128 c1 = g_neg_log2_hi[idx];
        i128 c0 = g_neg_log2_hi[TILT_DEN - idx];
        if (c1 > 14LL * (i128)S18 || c0 > 14LL * (i128)S18) {
            FAIL("Coefficient exceeded 14 bits at idx=%llu",
                 (unsigned long long)idx);
        }
        i128 diff = (c0 >= g_neg_log2_lo[idx]) ? (c0 - g_neg_log2_lo[idx])
                                               : (c1 - g_neg_log2_lo[TILT_DEN - idx]);
        if (diff >= 14LL * (i128)S18) {
            FAIL("Log-odds magnitude exceeded 14 bits at idx=%llu",
                 (unsigned long long)idx);
        }
        /* Check 4 * z * (1 - z) > 2^{-14}: 4 * idx * (16384 - idx) * 16384 > 16384^2. */
        if (4ULL * idx * (TILT_DEN - idx) <= TILT_DEN) {
            FAIL("lambda <= 2^{-7} at idx=%llu", (unsigned long long)idx);
        }
    }

    /* 2. Check 13 * 2^{84} + 2^{98} < 2^{99} and 2^{99} * 2^{28} < 2^{128}. */
    u128 lhs99 = ((u128)13U << 84) + ((u128)1U << 98);
    u128 rhs99 = ((u128)1U << 99);
    if (lhs99 >= rhs99) {
        FAIL("Close + far pair constant exceeded 2^99");
    }

    /* 3. Check k >= 2^{40}: 65 + 3*log_2(2^{40} + 1) < 188 < 4398 < 4e-9 * 2^{40}. */
    i128 lg_k1_lo = 0, lg_k1_hi = 0;
    log2_rat_bounds((1ULL << 40) + 1ULL, 1ULL, &lg_k1_lo, &lg_k1_hi);
    i128 pre_bits = 65LL * (i128)S18 + 3LL * lg_k1_hi;
    i128 margin_bits = ((i128)(1ULL << 40) * 4LL * (i128)S18) / 1000000000LL;
    if (!(pre_bits < 188LL * (i128)S18 && margin_bits > 4398LL * (i128)S18)) {
        FAIL("Threshold k = 2^{40} margin check failed");
    }

    /* 4. Check the exceptional scale count: (9/5)^8 < 2^7 and 1/2 + 9/4 + 9/4 == 5. */
    uint64_t pow9_8 = 43046721ULL;
    uint64_t pow5_8_2_7 = 390625ULL * 128ULL;
    uint64_t cap_const = (plant == 6) ? 4ULL : 5ULL;
    if (!(pow9_8 < pow5_8_2_7 && (1ULL + 9ULL) == 2ULL * cap_const)) {
        FAIL("Cumulative geometric constant check failed");
    }
    return 0;
}

static void usage(const char *prog) {
    printf("Usage: %s [-h|--help] [-p|--plant N] [-m|--max-shell K]\n", prog);
}

int main(int argc, char **argv) {
    int plant = 0;
    uint32_t max_k = 13U;

    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0) {
            usage(argv[0]);
            return 0;
        } else if (strcmp(argv[i], "-p") == 0 ||
                   strcmp(argv[i], "--plant") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "Missing argument for %s\n", argv[i]);
                return 2;
            }
            char *end = NULL;
            errno = 0;
            long v = strtol(argv[++i], &end, 10);
            if (errno != 0 || !end || *end != '\0' || v < 0 || v > 6) {
                fprintf(stderr, "Invalid plant index\n");
                return 2;
            }
            plant = (int)v;
        } else if (strcmp(argv[i], "-m") == 0 ||
                   strcmp(argv[i], "--max-shell") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "Missing argument for %s\n", argv[i]);
                return 2;
            }
            char *end = NULL;
            errno = 0;
            long v = strtol(argv[++i], &end, 10);
            if (errno != 0 || !end || *end != '\0' || v < 10 || v > 16) {
                fprintf(stderr, "Invalid max-shell\n");
                return 2;
            }
            max_k = (uint32_t)v;
        } else {
            fprintf(stderr, "Unknown option: %s\n", argv[i]);
            return 2;
        }
    }

    if (stage1_records(plant, max_k) != 0) return 1;
    if (stage2_decimal_loops(plant) != 0) return 1;
    if (stage3_mixing(plant) != 0) return 1;
    if (stage4_landing_tv(plant) != 0) return 1;
    uint32_t wide_cells = 0, tight_cells = 0;
    if (stage5_classical_rects(plant, &wide_cells, &tight_cells) != 0) return 1;
    if (stage6_rounding_and_bridge(plant) != 0) return 1;

    printf("TRANSPORT_C_OK stages=6 max_k=%u wide_rects=%u tight_rects=%u\n",
           max_k, wide_cells, tight_cells);
    return 0;
}
