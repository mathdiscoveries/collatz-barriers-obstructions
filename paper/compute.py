"""Hermetic exact-arithmetic verifier and emitter for Paper 4 (Draft 4).

Reproduces every computed constant, 5-chart transport loop, degree-3 Poisson
telescoping hierarchy, decimal t = 27/250 Perron and B = 290 bound, two-window
bridge slacks, classical 14-bit shell rounding and K = 2^40 absorption, sparse
escaping spine, Q = 3^14 reserve constants and 25-row cap-24 135/139 ceiling,
decimal 93/80 escape first moment, conditioning dimension walls and copy-count
ceilings, Fejer pi^2 < 10 bound, avoid-five AF SRS faithfulness on z = 1..500,
240-cell bounded SAT grid tally, and live Lean 4 CollatzBarriers metadata.
"""

# Standard Library
from fractions import Fraction
import json
import math
from pathlib import Path
import re

# First Party
from ouropen_emit import Emitter

MULTIPLIERS = (5, 1, 7, 3, 9)
PI_WEIGHTS = (5, 3, 1, 4, 2)
PI_DEN = sum(PI_WEIGHTS)
PI_VEC = tuple(Fraction(w, PI_DEN) for w in PI_WEIGHTS)

CEILING_WITNESS = (
    2489245248, 2732141315, 3156226213, 4551601967, 4880169976,
    5356368171, 6187787408, 6511643008, 6920463943, 7443163808,
    7721210423, 8037786797, 8377901860, 8597110039, 8828443573,
    9052993516, 9213356026, 9373720131, 9520525281, 9631225012,
    9733229485, 9823489062, 9893738773, 9955393695, 10000000000,
)

GRID_ROWS_4A = (
    'UUUU UUUU UUTT UTT- TT--', 'UUUU UUU- UTT- TTT- T---',
    'UUUU UUUU UUTT TTT- TT--', 'UUUU UUU- UTT- TTT- T---',
    'UUUU UUUU UUUU U--- T---', 'UUUU UU-- UT-- ---- ----',
)
GRID_ROWS_4C = (
    'UUUU UUUU UUTT TTT- TT--', 'UUUU UUU- UTT- TTT- T---',
    'UUUU UUUU UUTT TTT- TT--', 'UUUU UUU- UTT- TTT- T---',
    'UUUU UUUU UUUU U--- T---', 'UUUU UU-- UU-- ---- ----',
)


def ln_bounds(x: Fraction, terms: int = 35) -> tuple[Fraction, Fraction]:
    """Exact rational (lo, hi) enclosure of ln(x) for rational x > 0."""
    k = 0
    y = Fraction(x)
    while y >= 2:
        y /= 2
        k += 1
    while y < 1:
        y *= 2
        k -= 1

    def atanh_series(u: Fraction) -> tuple[Fraction, Fraction]:
        u2 = u * u
        pw = u
        acc = Fraction(0)
        for n in range(terms):
            acc += pw / (2 * n + 1)
            pw *= u2
        rem = pw / ((2 * terms + 1) * (1 - u2))
        return 2 * acc, 2 * (acc + rem)

    ln2_lo, ln2_hi = atanh_series(Fraction(1, 3))
    u = (y - 1) / (y + 1)
    if u == 0:
        lny_lo = lny_hi = Fraction(0)
    else:
        a_lo, a_hi = atanh_series(abs(u))
        if u > 0:
            lny_lo, lny_hi = a_lo, a_hi
        else:
            lny_lo, lny_hi = -a_hi, -a_lo
    if k >= 0:
        return k * ln2_lo + lny_lo, k * ln2_hi + lny_hi
    return k * ln2_hi + lny_lo, k * ln2_lo + lny_hi


def log2_bounds(x: Fraction, terms: int = 35) -> tuple[Fraction, Fraction]:
    """Exact rational (lo, hi) enclosure of log_2(x) for rational x > 0."""
    ln2_lo, ln2_hi = ln_bounds(Fraction(2), terms=terms)
    lnx_lo, lnx_hi = ln_bounds(x, terms=terms)
    lo = lnx_lo / (ln2_hi if lnx_lo >= 0 else ln2_lo)
    hi = lnx_hi / (ln2_lo if lnx_hi >= 0 else ln2_hi)
    return lo, hi


def solve_5x5_poisson(p_mat: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
    """Solve (I - P)u = rhs in exact Fraction with u[0] = 0."""
    aug = []
    for i in range(1, 5):
        row = [
            (Fraction(1) if i == j else Fraction(0)) - p_mat[i][j]
            for j in range(1, 5)
        ]
        row.append(rhs[i])
        aug.append(row)
    for col in range(4):
        piv = next(r for r in range(col, 4) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for c in range(col, 5):
            aug[col][c] /= pv
        for r in range(4):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for c in range(col, 5):
                    aug[r][c] -= fac * aug[col][c]
    return [Fraction(0)] + [aug[i][4] for i in range(4)]


def compute_transport(e: Emitter) -> None:
    """Verify and emit Theorem 1 & Propositions 2-4 exact values."""
    fwd_edges = []
    for s, d in enumerate(MULTIPLIERS):
        fwd_edges.append((s, (3 * s) % 5, 0, 1, 0))
        fwd_edges.append((s, (3 * (d * s + 1)) % 5, 1, d, 1))

    pi_ok = True
    for dst in range(5):
        inflow = sum(
            PI_VEC[src] * Fraction(1, 2)
            for src, d_to, _, _, _ in fwd_edges if d_to == dst
        )
        if inflow != PI_VEC[dst]:
            pi_ok = False
    e.check('decimal_stationary_balance', pi_ok)

    rev_edges: dict[int, list[tuple[int, int, int, int, Fraction]]] = {u: [] for u in range(5)}
    for src, dst, bit, mult, add_c in fwd_edges:
        prob = PI_VEC[src] / (2 * PI_VEC[dst])
        rev_edges[dst].append((src, bit, mult, add_c, prob))
    rev_stoch = all(sum(ed[4] for ed in rev_edges[u]) == 1 for u in range(5))
    e.check('decimal_reverse_stochastic', rev_stoch)

    def walk_rev(cur: int, depth: int, prob: Fraction) -> tuple[int, bool]:
        if depth == 0:
            reward = Fraction(1, 5) / PI_VEC[cur]
            return 1, (prob * reward == Fraction(1, 5 * (1 << 4)))
        cnt = 0
        ok = True
        for prev, _, _, _, ep in rev_edges[cur]:
            c_sub, ok_sub = walk_rev(prev, depth - 1, prob * ep)
            cnt += c_sub
            ok = ok and ok_sub
        return cnt, ok

    total_paths = 0
    all_mass_ok = True
    for u in range(5):
        c_u, ok_u = walk_rev(u, 4, PI_VEC[u])
        total_paths += c_u
        all_mass_ok = all_mass_ok and ok_u
    e.check('rev_paths_4step_exact', all_mass_ok and total_paths == 5 * (1 << 4))

    connectors = {
        0: ('', ''),
        1: ('01', '1000'),
        2: ('1', '100'),
        3: ('1', '1'),
        4: ('01', '10'),
    }

    def affine_word(s0: int, word: str) -> tuple[int, int, int]:
        s = s0
        a_num, b_num = 1, 0
        for j, ch in enumerate(word):
            if ch == '0':
                s = (3 * s) % 5
            else:
                d = MULTIPLIERS[s]
                s = (3 * (d * s + 1)) % 5
                a_num *= d
                b_num = d * b_num + (1 << j)
        return s, a_num, b_num

    deltas = []
    ratios_ok = True
    for s in range(5):
        to0, from0 = connectors[s]
        pad = '0' * (9 - len(to0) - len(from0) - 3)
        sa, pa, ba = affine_word(s, to0 + pad + '011' + from0)
        sb, pb, bb = affine_word(s, to0 + pad + '110' + from0)
        s0_end, p0, _ = affine_word(s, to0 + pad + '000' + from0)
        if not (sa == sb == s0_end == s and pa == pb == 15 * p0):
            ratios_ok = False
        deltas.append(ba - bb)
    lcm_delta = math.lcm(*deltas)
    e.check('loops_9step_exact', ratios_ok and lcm_delta == 1600)

    # Exact degree-3 symbolic Poisson telescoping
    l2, l3, l5, l7 = Fraction(7, 10), Fraction(11, 10), Fraction(8, 5), Fraction(2, 1)
    log_m = {1: Fraction(0), 3: l3, 5: l5, 7: l7, 9: 2 * l3}
    p_ops = [[[Fraction(0)] * 5 for _ in range(5)] for _ in range(5)]
    for u in range(5):
        for prev, _, mult, _, prob in rev_edges[u]:
            xi = l2 - log_m[mult]
            for ell in range(5):
                p_ops[ell][u][prev] += prob * (xi ** ell) / math.factorial(ell)

    def matvec(mat: list[list[Fraction]], vec: list[Fraction]) -> list[Fraction]:
        return [sum(mat[i][j] * vec[j] for j in range(5)) for i in range(5)]

    ones = [Fraction(1)] * 5
    mu_sym = sum(PI_VEC[u] * matvec(p_ops[1], ones)[u] for u in range(5))
    h_vec = [Fraction(1, 5) / PI_VEC[s] for s in range(5)]
    u_vecs = [
        solve_5x5_poisson(
            p_ops[0],
            [h_vec[i] - matvec(p_ops[1], ones)[i] / mu_sym for i in range(5)],
        )
    ]
    for j in range(1, 4):
        raw = [Fraction(0)] * 5
        for ell in range(1, j + 1):
            term = matvec(p_ops[ell], u_vecs[j - ell])
            for i in range(5):
                raw[i] += term[i]
        p_jp1 = matvec(p_ops[j + 1], ones)
        for i in range(5):
            raw[i] -= p_jp1[i] / mu_sym
        c_shift = -sum(PI_VEC[i] * raw[i] for i in range(5)) / mu_sym
        u_vecs[j - 1] = [val + c_shift for val in u_vecs[j - 1]]
        p1_ones = matvec(p_ops[1], ones)
        adj = [raw[i] + c_shift * p1_ones[i] for i in range(5)]
        u_vecs.append(solve_5x5_poisson(p_ops[0], adj))

    def f_poly(w: Fraction, deriv: int = 0) -> Fraction:
        if deriv == 0:
            return 3 - 5 * w + 7 * (w ** 2) - 2 * (w ** 3)
        if deriv == 1:
            return -5 + 14 * w - 6 * (w ** 2)
        if deriv == 2:
            return 14 - 12 * w
        return Fraction(-12)

    def j_poly(w: Fraction) -> Fraction:
        return -(
            3 * w - Fraction(5, 2) * (w ** 2)
            + Fraction(7, 3) * (w ** 3) - Fraction(1, 2) * (w ** 4)
        ) / mu_sym

    poisson_ok = True
    for u in range(5):
        for w_val in (Fraction(0), Fraction(2), Fraction(-3, 2)):
            def eval_g(st: int, wv: Fraction) -> Fraction:
                return j_poly(wv) + sum(u_vecs[j][st] * f_poly(wv, j) for j in range(4))
            lhs = eval_g(u, w_val)
            rhs = sum(
                prob * eval_g(prev, w_val + l2 - log_m[mult])
                for prev, _, mult, _, prob in rev_edges[u]
            )
            if lhs - rhs != h_vec[u] * f_poly(w_val, 0):
                poisson_ok = False
    e.check('poisson_deg3_zero_residual', poisson_ok)

    # Decimal pressure certificate t = 27/250 and B = 290
    h_scale = 10 ** 10
    v_col = (10000000000, 8404487576, 9658108510, 9646266837, 9458029208)
    k_ceil = (11040214744, 9278734765, 11448783658, 10447631737, 11763781559)
    ceil_ok = all(
        (1 << 27) * ((kd - 1) ** 250) < (h_scale ** 250) * (d ** 27) <= (1 << 27) * (kd ** 250)
        for d, kd in zip(MULTIPLIERS, k_ceil)
    )
    e.check('perron_250th_power_ceilings', ceil_ok)
    k1 = k_ceil[1]
    ratios = []
    for s in range(5):
        e_s = (3 * s) % 5
        o_s = (3 * (MULTIPLIERS[s] * s + 1)) % 5
        num = k1 * v_col[e_s] + k_ceil[s] * v_col[o_s]
        den = 2 * h_scale * v_col[s]
        ratios.append(Fraction(num, den))
    r_max = max(ratios)
    r_num = r_max.numerator
    r_den = r_max.denominator
    e.check('perron_r_max_lt_bound', r_max < Fraction(9964211, 10 ** 7))
    w_r = 1 - r_max
    ln_r_lo = w_r + (w_r ** 2) / 2 + (w_r ** 3) / 3
    ln2_hi_29 = (
        2 * sum(Fraction(1, (2 * i + 1) * (3 ** (2 * i + 1))) for i in range(14))
        + Fraction(9, 4 * 29 * (3 ** 29))
    )
    sigma10_rat_lo = ln_r_lo / ln2_hi_29
    e.check('sigma10_gt_00517263', sigma10_rat_lo > Fraction(517263, 10 ** 8))
    b_poly = next(b_cand for b_cand in range(1, 600) if (r_max ** (2 * b_cand)) * 8 < 1)
    e.check('perron_r580_times_8_lt_1', (r_max ** (2 * b_poly)) * 8 < 1 and b_poly == 290)
    b_raw_hi = Fraction(3, 2) / sigma10_rat_lo
    b_raw_cut = Fraction(2899879, 10 ** 4)
    e.check('polylog_raw_outward', b_raw_hi < b_raw_cut < b_poly)

    # Exact prime rates, drift mu, and clock 1/|mu|
    nu3 = (PI_VEC[3] + 2 * PI_VEC[4]) / 2
    nu5 = PI_VEC[0] / 2
    nu7 = PI_VEC[2] / 2
    e.check('decimal_prime_rates', (nu3, nu5, nu7) == (Fraction(4, 15), Fraction(1, 6), Fraction(1, 30)))
    mu_arg = Fraction((3 ** 8) * (5 ** 5) * 7, 1 << 30)
    ln_lo, ln_hi = ln_bounds(mu_arg, terms=35)
    mu_lo, mu_hi = ln_lo / 30, ln_hi / 30
    clk_lo, clk_hi = -1 / mu_lo, -1 / mu_hi
    e.check('decimal_drift_enclosure', Fraction(-67080580, 10 ** 9) < mu_lo < mu_hi < Fraction(-67080579, 10 ** 9))
    e.check('decimal_clock_enclosure', Fraction(14907444, 10 ** 6) < clk_lo < clk_hi < Fraction(14907445, 10 ** 6))

    e.emit('loop_lcm', lcm_delta, note='lcm of the five 9-step loop additive deltas')
    e.emit('perron_r_num', r_num, note='Exact numerator of certified t=27/250 Perron ratio R')
    e.emit('perron_r_den', r_den, note='Exact denominator of certified t=27/250 Perron ratio R')
    e.emit('perron_r_upper', float(Fraction(9964211, 10 ** 7)), fmt='.7f', note='Certified upper bound on R')
    e.emit('sigma10_lb', float(Fraction(517263, 10 ** 8)), fmt='.8f', note='Certified lower bound on sigma_10')
    e.emit('one_win_dec_exp', float(1 - Fraction(517263, 10 ** 8)), fmt='.8f', note='Upper bound on 1 - sigma_10, exactly 1 - sigma10_lb')
    e.emit('polylog_exp', b_poly, note='Certified polylogarithmic descent exponent B = 290')
    e.emit('polylog_raw', float(b_raw_cut), fmt='.4f', note='Outward-rounded upper bound on 3/(2 sigma_10) from certified R')
    e.emit('drift_mu_11', float(mu_lo), fmt='.11f', note='Decimal mean log-slope mu to 11 decimals')
    e.emit('clock_factor_5', int(clk_lo * 100000) / 100000, fmt='.5f', note='Decimal first-passage clock factor 1/|mu| truncated to 5 decimals')
    e.emit('clock_factor_7', int(clk_lo * 10 ** 7) / 10 ** 7, fmt='.7f', note='Decimal first-passage clock factor 1/|mu| truncated to 7 decimals')
    for idx, dv in enumerate(deltas):
        e.emit(f'loop_delta_{idx}', dv, note=f'9-step additive delta for chart {idx}')
    for idx, vv in enumerate(v_col):
        e.emit(f'perron_v_{idx}', vv, note=f'Perron test vector entry v_{idx}')


def compute_bridge_and_rounding(e: Emitter) -> None:
    """Verify and emit Theorem 5 & Proposition 6 exact values."""
    bridges = [
        ('wide', Fraction(55, 1000), Fraction(551, 10000), 1),
        ('tight', Fraction(5524, 10 ** 5), Fraction(55240004, 10 ** 9), 1),
        ('dec', Fraction(52334, 10 ** 7), Fraction(523343, 10 ** 8), 3),
    ]
    d_orders = {}
    for name, h_val, g_val, r_primes in bridges:
        eta = (g_val - h_val) / (2 * r_primes)
        d_ord = int(h_val / eta) + 1
        e.check(f'bridge_slack_{name}', 0 < r_primes * eta < g_val - h_val and eta * d_ord > h_val)
        d_orders[name] = d_ord

    e.check('deadline_absorption_classical', 10 ** 7 > 1 + Fraction(508, 1000))
    e.check('deadline_absorption_decimal', 10 ** 9 > 1 + Fraction(1, 2))

    # 14-bit tilts & classical rounding arithmetic
    z_min = Fraction(1, 1 << 14)
    z_max = Fraction((1 << 14) - 1, 1 << 14)
    e.check('tilt_14bit_exact', 1 / (1 - z_max) == (1 << 14) and (1 - z_min) / z_min == (1 << 14) - 1)
    e.check('rounding_13_284_298', 13 * (1 << 84) + (1 << 98) < (1 << 99))
    e.check('rounding_299_228_lt_2128', (1 << (99 + 28)) < (1 << (2 * 64)))

    k_abs = 1 << 40
    pref_ub = 65 + 3 * k_abs.bit_length()
    headroom = Fraction(4, 10 ** 9) * k_abs
    e.check('k_2_40_absorption', pref_ub == 188 and Fraction(pref_ub) < headroom)
    e.check('headroom_bracket', Fraction(439804, 100) < headroom < Fraction(439805, 100))

    band_rat = Fraction(150801, 49597)
    b_all = Fraction(94995558, 10 ** 8)
    a_tight = Fraction(94476, 10 ** 5)
    a_wide = Fraction(945, 1000)
    e.check('band_ratio_bounds', Fraction(3040526, 1000000) < band_rat < Fraction(3040527, 1000000) and band_rat < Fraction(3041, 1000))
    e.check('band_product_bounds', Fraction(3041, 1000) * b_all < Fraction(306, 100) * a_tight < Fraction(306, 100) * a_wide)

    ratio_9_5 = Fraction(9, 5)
    nine8 = ratio_9_5.numerator ** 8
    five8_two7 = (ratio_9_5.denominator ** 8) * (1 << 7)
    cum_fac = Fraction(1, 2) + Fraction(9, 4) + Fraction(9, 4)
    e.check('nine8_lt_five8_two7', nine8 < five8_two7)
    e.check('cum_factor_eq_5', cum_fac == 5)

    e.emit('bridge_d_wide', d_orders['wide'], note='Scale-tower decay order D for classical wide h=0.055')
    e.emit('bridge_d_tight', d_orders['tight'], note='Scale-tower decay order D for classical tight h=0.05524')
    e.emit('bridge_d_dec', d_orders['dec'], note='Scale-tower decay order D for decimal h=0.0052334')
    e.emit('pref_bound', pref_ub, note='Upper bound 65 + 3*41 = 188 at K = 2^40')
    headroom_val = float(Fraction(439804, 100))
    e.emit('headroom_lo', headroom_val, tex=f'{headroom_val:,.2f}'.replace(',', '{,}'), note='Lower bound on 4e-9 * 2^40')
    e.emit('band_ratio_dec', float(band_rat), fmt='.6f', note='Upper-rounded 6-digit bound for 150801/49597 = 3.04052664... < 3.040527')
    e.emit('nine_pow_8', nine8, note='9^8')
    e.emit('five8_two7', five8_two7, note='5^8 * 2^7')
    e.emit('cum_factor', int(cum_fac), note='Cumulative constant 1/2 + 9/4 + 9/4 = 5')


def compute_wall_and_reserves(e: Emitter) -> None:
    """Verify and emit Theorems 7-8, 11 & Lemmas 9-10 exact values."""
    # 1. Exhaustive odd mod-210 check
    odd_hits = 0
    for r in range(1, 210, 2):
        if ((3 * r + 1) // 2) % 3 == 0:
            odd_hits += 1
        d = r % 10
        if ((d * r + 1) // 2) % 105 == 0:
            odd_hits += 1
    e.check('no_odd_mod210_hits', odd_hits == 0)

    # 2. Sparse escaping spine
    t = 2
    spine = []
    spine_ok = True
    for _ in range(40):
        s_j = 1680 * t + 1365
        if not (s_j % 105 == 0 and s_j % 16 == 5 and s_j % 20 == 5):
            spine_ok = False
        if not ((3 * s_j + 1) % 4 == 0 and (3 * s_j + 1) // 4 < s_j):
            spine_ok = False
        x1 = (5 * s_j + 1) // 2
        x2 = (3 * x1 + 1) // 2
        if not (x1 % 10 == 3 and x2 % 4 == 0 and x2 // 4 == (15 * s_j + 5) // 16 < s_j):
            spine_ok = False
        spine.append(s_j)
        t = (3 * t) // 2
    for a, b in zip(spine, spine[1:]):
        if not (5 * b >= 6 * a and 2 * b <= 3 * a + 1):
            spine_ok = False
    e.check('sparse_spine_40_terms', spine_ok)
    tail_const = int(Fraction(1, 1 - Fraction(5, 6)))
    e.check('spine_tail_const_eq_6', tail_const == 6)

    # 3. Classical 7/8 height-reserve certificate arithmetic
    states_14 = len(CEILING_WITNESS) * 2 * (3 ** 13)
    w0_14 = 1344442
    mstar_14 = 4671
    s_scale = 1 << 29
    gamma_14 = Fraction(13 * w0_14, 18 * s_scale)
    eps_14 = Fraction(mstar_14, 42 * s_scale)
    e.check('reserve_7_8_gamma_bracket', (2261 * gamma_14) ** 8 > 5 ** 7 and (2260 * gamma_14) ** 8 < 5 ** 7)
    e.check('reserve_7_8_tail_and_contr', (1 << 8) > (3 ** 5) and (3 ** 4) * (10 ** 4) < (9 ** 4) * (1 << 7))

    # 4. Exact 25-row cap-24 height ceiling at s = 135/139
    p_c, q_c = 135, 139
    scale_c = 1 << 40
    pref_c = Fraction(1065294582659, scale_c)
    rat_c = Fraction(560831714488, scale_c)
    e.check('ceiling_pref_rat_bounds', (pref_c ** q_c) * (3 ** (q_c - p_c)) >= 1 and (rat_c ** q_c) * (2 ** p_c) >= 1)
    contr = 1 - Fraction(7, 10 ** 7)
    max_row_rat = Fraction(0)
    rows_ok = True
    for h, w_h in enumerate(CEILING_WITNESS):
        first_v = max(1, (7 - h + 3) // 4)
        first_cap = max(1, (24 + 7 - h + 3) // 4)
        row = sum((rat_c ** v) * CEILING_WITNESS[h + 4 * v - 7] for v in range(first_v, first_cap))
        row += (rat_c ** first_cap) * CEILING_WITNESS[24] / (1 - rat_c)
        row *= pref_c
        if row > contr * w_h:
            rows_ok = False
        max_row_rat = max(max_row_rat, row / w_h)
    e.check('cap24_ceiling_25_rows', rows_ok)

    # 5. Decimal escape first-moment bound 93/80
    dec_first_mom = Fraction(16, 15) * (1 + Fraction(1, 16) + Fraction(7, 512) * 2)
    e.check('decimal_escape_93_80', dec_first_mom == Fraction(93, 80))

    e.emit('odd_mod210_hits', odd_hits, note='Count of odd residues mod 210 mapping to 0 mod 105')
    e.emit('spine_s0', spine[0], note='First term s_0 of sparse escaping spine')
    e.emit('spine_s1', spine[1], note='Second term s_1 of sparse escaping spine')
    e.emit('spine_s2', spine[2], note='Third term s_2 of sparse escaping spine')
    e.emit('spine_terms_checked', len(spine), note='Number of spine terms verified')
    e.emit('spine_tail_const', tail_const, note='Geometric tail constant 1/(1 - 5/6) = 6')
    e.emit('states_14', states_14, note='State count 25 * 2 * 3^13 at Q = 3^14')
    e.emit('gamma_num', gamma_14.numerator, note='Numerator of classical 7/8 reserve gamma')
    e.emit('gamma_den', gamma_14.denominator, note='Denominator of classical 7/8 reserve gamma')
    e.emit('eps_num', eps_14.numerator, note='Numerator of classical 7/8 reserve surplus eps')
    e.emit('eps_den', eps_14.denominator, note='Denominator of classical 7/8 reserve surplus eps')
    e.emit('cap24_rows', len(CEILING_WITNESS), note='Row count of cap-24 height-ceiling witness')
    e.emit('cap24_ceil_8', float(Fraction(p_c, q_c)), fmt='.8f', note='135/139 to 8 decimals')
    e.emit('dec_mom_num', dec_first_mom.numerator, note='Numerator of decimal escape first-moment lower bound')
    e.emit('dec_mom_den', dec_first_mom.denominator, note='Denominator of decimal escape first-moment lower bound')


def compute_obstructions(e: Emitter) -> None:
    """Verify and emit Theorems 12, 14 & Proposition 13 exact values."""
    ln2_lo, ln2_hi = ln_bounds(Fraction(2), terms=35)
    ln3_lo, ln3_hi = ln_bounds(Fraction(3), terms=35)
    p_lo = ln2_lo / ln3_hi
    p_hi = ln2_hi / ln3_lo

    def h2_bounds(pv: Fraction) -> tuple[Fraction, Fraction]:
        l1_lo, l1_hi = log2_bounds(pv, terms=35)
        l2_lo, l2_hi = log2_bounds(1 - pv, terms=35)
        return (-pv * l1_hi - (1 - pv) * l2_hi, -pv * l1_lo - (1 - pv) * l2_lo)

    h_lo = h2_bounds(p_hi)[0]
    h_hi = h2_bounds(p_lo)[1]
    e.check('h2_log3_2_enclosure', Fraction(949955527, 10 ** 9) < h_lo < h_hi < Fraction(949955528, 10 ** 9))
    e.check('h2_half_enclosure', Fraction(47497776, 10 ** 8) < h_lo / 2 < h_hi / 2 < Fraction(47497777, 10 ** 8))
    sigma_col_lo = 1 - h_hi
    p1_gain_lo = Fraction(5524, 10 ** 5) - (1 - h_lo)
    p1_gain_hi = Fraction(5524, 10 ** 5) - (1 - h_hi)
    e.check('paper1_two_window_gain', Fraction(51955, 10 ** 7) < p1_gain_lo < p1_gain_hi < Fraction(5196, 10 ** 6))

    # Higher-moment Holder witness (1 fiber of size 8 and 511 fibers of size 1)
    fibers = [8] + [1] * 511
    c2_ex = sum(c ** 2 for c in fibers)
    c3_ex = sum(c ** 3 for c in fibers)
    e.check('holder_c3_beats_c2', (64 * c3_ex) ** 2 < (8 * c2_ex) ** 3 and 64 * c3_ex < 64 ** 3 < (8 * c2_ex) * 64)

    # Conditioning budgets & copy-count ceilings
    delta_6 = Fraction(1318, 10000)
    eta_05 = Fraction(5, 100)
    d_req_1 = h_lo + eta_05 / delta_6
    h_0548 = Fraction(548647, 10 ** 7)
    d_req_2 = h_lo + (2 * h_0548 - (1 - h_lo)) / delta_6
    e.check('cond_budget_d1', d_req_1 > Fraction(13293, 10000))
    e.check('cond_budget_d2', d_req_2 > Fraction(14027, 10000))

    log2_3_lo, _ = log2_bounds(Fraction(3), terms=35)
    q_ceil_vals = {}
    for q_cp, exp_lim, exp_save in (
        (4, Fraction(1790523, 10 ** 7), Fraction(89606, 10 ** 7)),
        (6, Fraction(1318399, 10 ** 7), Fraction(65979, 10 ** 7)),
        (8, Fraction(1043301, 10 ** 7), Fraction(52212, 10 ** 7)),
    ):
        lim_hi = 1 / (q_cp + log2_3_lo)
        save_hi = (1 - h_lo) / (q_cp + log2_3_lo)
        e.check(f'copy_ceiling_q{q_cp}', exp_lim - Fraction(1, 10 ** 7) < lim_hi < exp_lim and exp_save - Fraction(1, 10 ** 7) < save_hi < exp_save)
        q_ceil_vals[q_cp] = exp_save

    fejer_sq = Fraction(22, 7) ** 2
    e.check('fejer_22_7_sq_lt_10', fejer_sq < 10)

    # Avoid-five 12-rule SRS AF exact faithfulness on z = 1..500
    rules = [
        ('ad', 'd'), ('bbbd', 'ggd'), ('aabbd', 'd'),
        ('ae', 'ea'), ('af', 'eb'), ('ag', 'fa'),
        ('be', 'fb'), ('bf', 'ga'), ('bg', 'gb'),
        ('ce', 'cb'), ('cf', 'caa'), ('cg', 'cab'),
    ]

    def decode_str(s: str) -> int:
        val = 1
        for ch in s[1:-1]:
            if ch == 'a':
                val = 2 * val
            elif ch == 'b':
                val = 2 * val + 1
            elif ch == 'e':
                val = 3 * val
            elif ch == 'f':
                val = 3 * val + 1
            elif ch == 'g':
                val = 3 * val + 2
        return val

    def encode_bin(z: int) -> str:
        return 'c' + ''.join('a' if b == '0' else 'b' for b in bin(z)[3:]) + 'd'

    def af_map(z: int):
        if z == 0:
            return 0
        if z % 2 == 0:
            return z // 2
        if z % 8 == 7:
            return (9 * z + 1) // 8
        if z % 16 == 3:
            return (z - 3) // 16
        return None

    faithful_ok = True
    replayed_z = 0
    for z in range(1, 501):
        replayed_z += 1
        s = encode_bin(z)
        if decode_str(s) != z:
            faithful_ok = False
        cur_z = z
        while True:
            fired = False
            for idx, (lhs, rhs) in enumerate(rules):
                pos = s.find(lhs)
                if pos != -1:
                    s = s[:pos] + rhs + s[pos + len(lhs):]
                    new_z = decode_str(s)
                    if idx < 3:
                        if new_z != af_map(cur_z):
                            faithful_ok = False
                        cur_z = new_z
                    else:
                        if new_z != cur_z:
                            faithful_ok = False
                    fired = True
                    break
            if not fired:
                break
        if cur_z not in (3, 7) and af_map(cur_z) is not None:
            faithful_ok = False
    e.check('af_srs_faithful_1_500', faithful_ok)

    def count_grid(rows: tuple[str, ...]) -> tuple[int, int, int, int]:
        flat = ''.join(r.replace(' ', '') for r in rows)
        return len(flat), flat.count('U'), flat.count('T'), flat.count('-')

    n4a_tot, u4a, t4a, x4a = count_grid(GRID_ROWS_4A)
    n4c_tot, u4c, t4c, x4c = count_grid(GRID_ROWS_4C)
    e.check('af_grid_exact_tallies', (n4a_tot, u4a, t4a, x4a) == (120, 57, 27, 36) and (n4c_tot, u4c, t4c, x4c) == (120, 57, 27, 36))

    e.emit('h2_log3_2_7', float(h_lo), fmt='.7f', note='Classical one-window entropy H_2(log_3 2) to 7 decimals')
    e.emit('h2_half_8', float(h_lo / 2), fmt='.8f', note='Unrestricted Cauchy-Schwarz floor H/2 to 8 decimals')
    e.emit('p1_two_win_gain', float(Fraction(51955, 10 ** 7)), fmt='.7f', note='Certified lower bound on Paper 1 two-window extra gain over 1 - H')
    e.emit('holder_c2', c2_ex, note='C_2 in third-moment improvement witness')
    e.emit('holder_c3', c3_ex, note='C_3 in third-moment improvement witness')
    e.emit('d_req_1', float(Fraction(13293, 10000)), fmt='.4f', note='Impossible conditioning dimension floor at eta=0.05')
    e.emit('d_req_2', float(Fraction(14027, 10000)), fmt='.4f', note='Impossible conditioning dimension floor for second h=0.0548647')
    e.emit('q4_ceil', float(q_ceil_vals[4]), fmt='.7f', note='Copy-count extra-saving ceiling at q=4')
    e.emit('q6_ceil', float(q_ceil_vals[6]), fmt='.7f', note='Copy-count extra-saving ceiling at q=6')
    e.emit('q8_ceil', float(q_ceil_vals[8]), fmt='.7f', note='Copy-count extra-saving ceiling at q=8')
    e.emit('fejer_sq_num', fejer_sq.numerator, note='Numerator of (22/7)^2 = 484/49')
    e.emit('fejer_sq_den', fejer_sq.denominator, note='Denominator of (22/7)^2 = 484/49')
    e.emit('af_rules_count', len(rules), note='Number of rules in avoid-five SRS AF')
    e.emit('af_replay_max', replayed_z, note='Exhaustive z upper bound replayed in compute.py')
    e.emit('grid_cells_per_sys', n4a_tot, note='Grid cells per system (4a or 4c)')
    e.emit('grid_unsat_per_sys', u4a, note='Solver-reported UNSAT cells per system (4a or 4c)')
    e.emit('grid_to_per_sys', t4a, note='Timeout cells per system (4a or 4c)')
    e.emit('grid_unrun_per_sys', x4a, note='Unrun cells per system (4a or 4c)')
    e.emit('grid_cells_total', n4a_tot + n4c_tot, note='Combined grid cells across 4a and 4c')
    e.emit('grid_unsat_total', u4a + u4c, note='Combined solver-reported UNSAT cells across 4a and 4c (no refutation logged or checked)')
    e.emit('grid_to_total', t4a + t4c, note='Combined timeout cells across 4a and 4c')
    e.emit('grid_unrun_total', x4a + x4c, note='Combined unrun cells across 4a and 4c')


def compute_lean_counts(e: Emitter) -> None:
    """Derive exact Lean 4 package counts from mounted read-only lean/ dir."""
    here = Path(__file__).resolve().parent
    lean_dir = here / 'lean'
    comp = json.loads((lean_dir / 'comparator.json').read_text(encoding='utf-8'))
    roles_data = json.loads((here / 'inputs' / 'lean' / 'comparator-roles.json').read_text(encoding='utf-8'))
    receipt = json.loads((lean_dir / 'CollatzBarriers' / 'receipt.json').read_text(encoding='utf-8'))
    fidelity = json.loads((lean_dir / 'CollatzBarriers' / 'fidelity.json').read_text(encoding='utf-8'))
    sanity_txt = (lean_dir / 'CollatzBarriers' / 'Sanity.lean').read_text(encoding='utf-8')

    cmp_names = set(comp['theorem_names'])
    cmp_count = len(comp['theorem_names'])
    roles_map = roles_data['roles']
    cmp_core = sum(1 for r in roles_map.values() if r == 'core')
    cmp_aux = sum(1 for r in roles_map.values() if r == 'aux')
    cmp_numeric = sum(1 for r in roles_map.values() if r == 'numeric')
    verify_decls = int(receipt['declarations_verified'])
    lean_files = sorted(p for p in lean_dir.rglob('*.lean') if '.lake' not in p.parts)
    sanity_checks = len(re.findall(r'^\s*(?:theorem|example)\s+', sanity_txt, re.M))

    fid_claims = fidelity['claims']
    fid_lean_decls = {
        c['lean_theorem'] for c in fid_claims if c.get('counts_as_lean')
    }
    fid_is_main_decls = {
        c['lean_theorem']
        for c in fid_claims
        if c.get('counts_as_lean') and c.get('is_main')
    }
    outside_barriers = sum(
        1 for c in fid_claims if not c.get('counts_as_lean')
    )

    # Paper 4 seven-main-theorem classification and 18-numbered-result accounting.
    # Unconditional main theorems (3 of 7): Thm 7 (full dynamical finite attractor),
    # Thm 8 (sparse spine, orbit agreement, and separate comparison map), and
    # Thm 12 (full finite-fiber Holder barrier + q = 3 witness). Conditional pure-kernel
    # main theorem (1 of 7): Thm 1 (thm1_complete_transport C78: Parts (a) and (c)
    # unconditional; Part (b) conditional only on one-sided (T)) -> 4/7 main theorems
    # in Lean 4 (3 unconditional + 1 conditional on (T)). Supporting auxiliaries (4):
    # Prop 2, Lems 9-10, Prop 13. Closed numerical checks (3): Props 3, 4 (compared)
    # and Prop 6 (library-only in Verify.lean). Section 3 extracted results (4):
    # Lems 19-21 and Prop 22. Three compound main theorems (Thms 5, 11, 14) remain
    # written across barriers U2-U5 (with (T) in U1 tracked as Thm 1's explicit
    # conditional hypothesis).
    pre = 'CollatzBarriers.'
    main_thm_lean_decls = {
        pre + n for n in (
            'passage_exponent_gt_one_finite_attractor',
            'spineS_properties',
            'sparse_spine_edit_orbit_agreement',
            'comparison_map_escaping_tail_le_six',
            'holder_fiber_moment_barrier_and_counterexample',
        )
    }
    aux_names = (
        'record_time_geometric_offset_bound',
        'no_odd_predecessor_mul_105',
        'exponent_one_tail_sum_le_six',
        'cauchy_schwarz_exponent_half_floor',
    )
    numeric_s1_cmp_names = (
        'decimal_perron_rows_and_scaled_log_R_bounds',
        'decimal_reverse_kernel_stationary',
    )
    extra_cmp_names = (
        'decimal_reverse_path_mass_exact',
        'decimal_unconditional_perron_deadline_wall',
        'signed_shell_exceptional_count_and_record_stopping',
        'thm1a_end_to_end_finite_scale_bound',
        'thm1b_complete_conditional_transport',
        'thm1c_decimal_polylog_trajectory_and_clock',
        'two_window_A12_concrete_record_step',
        'thm5a_concrete_T3_T10_two_window_transfer',
        'thm5b_classical_shell_and_cumulative_reduction',
        'classical_reserve_first_entry_and_dyadic_moment_iff',
        'decimal_reserve_finite_attractor_iff',
        'decimal_tree_count_from_row_inequalities',
        'thm1a_resolvent_finite_scale_bound',
        'thm1b_positive_shell_conditional_transport',
        'thm1c_unconditional_decimal_polylog_clock',
        'thm1_complete_transport',
        'thm5b_concrete_slice_to_cumulative_composition',
    )
    numeric_lib_numbered_names = ('classical_shell_rounding_certificates',)
    lib_extra_names = (
        'decimal_stationary_rates_and_log_R_bounds',
        'classical_sigma_star_numeric_bounds',
        'decimal_barrier_t27_250_nat_ok',
        'decimal_53_pair_homogenization',
        'classical_reserve_gamma_bracket',
        'bridge_parameter_slacks_and_deadline',
        'classical_14bit_tilt_bounds',
        'classical_cumulative_factor_lt_five',
        'reserve_step_and_decimal_93_80',
        'classical_entropy_conditioning_copy_constants',
        'decimal_perron_tilt_to_words_and_deadline_wall',
        'resolvent_test_vector_of_spectral_contraction',
        'thm1b_signed_resolvent_conditional_transport',
        'decimal_mod_residue_maximal_azuma',
        'logb_3_2_bounds',
        'classical_high_product_tail_bound',
        'classical_one_window_badshell_bound',
    )
    s3_lean_names = (
        'classical_prefactor_absorbed_beyond_2_pow_40',
        'sparse_spine_diagonal_jump',
        'unrestricted_oscillation_gap',
        'rational_shift_overlap_domination',
    )
    verify_txt = (lean_dir / 'CollatzBarriers' / 'Verify.lean').read_text(encoding='utf-8')
    def_count = len(fidelity.get('domain_model_checks') or [])
    public_theorems = verify_decls - def_count
    lib_only_decls = public_theorems - cmp_count
    lib_ok = all(
        n in verify_txt and n not in cmp_names and pre + n not in cmp_names
        for n in numeric_lib_numbered_names + lib_extra_names
    )
    s3_ok = all(pre + n in cmp_names for n in s3_lean_names)
    aux_num_ok = all(
        pre + n in cmp_names and pre + n in fid_lean_decls
        for n in aux_names + numeric_s1_cmp_names + extra_cmp_names
    )

    main_thm_uncond = 3
    main_thm_cond = 1
    main_thm_lean = main_thm_uncond + main_thm_cond
    outside_main = 3
    main_thm_total = main_thm_lean + outside_main
    main_aux = len(aux_names)
    main_numeric = len(numeric_s1_cmp_names) + len(numeric_lib_numbered_names)
    s1_cmp = main_thm_lean + main_aux + len(numeric_s1_cmp_names)
    s1_lean = s1_cmp + len(numeric_lib_numbered_names)
    s3_lean = len(s3_lean_names)
    main_lean_cmp = s1_cmp + s3_lean
    main_lean_total = s1_lean + s3_lean
    main_total = main_lean_total + outside_main

    e.check('lean_roles_match_compared', set(roles_map) == cmp_names and cmp_count == 79 and (cmp_core, cmp_aux, cmp_numeric) == (63, 12, 4))
    e.check('lean_main_split_matches_fidelity', fid_lean_decls == cmp_names and fid_is_main_decls == main_thm_lean_decls and aux_num_ok)
    e.check('lean_main_library_lemma', lib_ok and lib_only_decls == 20 and public_theorems == 99 and def_count == 77)
    e.check('lean_s3_compared_theorems', s3_ok)
    e.check('lean_main_split_total', main_thm_uncond == 3 and main_thm_lean == 4 and main_thm_total == 7 and main_lean_cmp == 14 and main_lean_total == 15 and main_total == 18)
    e.check('lean_cmp_partition', len(fid_is_main_decls) == 5 and len(fid_lean_decls) == cmp_count)
    e.check('lean_receipt_pass', receipt.get('status') == 'PASS' and verify_decls == 176 and sanity_checks == 219 and len(lean_files) == 21)
    e.check('lean_barriers_count', outside_barriers == 5)

    e.emit('cmp_theorems', cmp_count, note='Compared pure-kernel declarations registered in Challenge.lean / comparator.json')
    e.emit('cmp_core', cmp_core, note='Compared structural core declarations in strict role partition')
    e.emit('cmp_aux', cmp_aux, note='Compared auxiliary declarations in strict role partition')
    e.emit('cmp_numeric', cmp_numeric, note='Compared numbered numeric declarations in strict role partition')
    e.emit('lib_only_decls', lib_only_decls, note='Library-only proved declarations verified in Verify.lean outside comparator.json')
    e.emit('public_theorems', public_theorems, note='Total public pure-kernel Lean 4 theorem declarations (compared + library-only)')
    e.emit('verify_decls', verify_decls, note='Total audited declarations (theorems + definitions/inductives) in CollatzBarriers/Verify.lean')
    e.emit('lean_total_files', len(lean_files), note='Total .lean files in lean/ including Challenge and Solution')
    e.emit('sanity_checks', sanity_checks, note='Kernel-checked Sanity.lean affirmative/negative/nonvacuous theorems')
    e.emit('outside_barriers_count', outside_barriers, note='Outside-Lean boundary groups documented in BARRIERS.md (U1-U5)')
    e.emit('claim_main_thm_uncond', main_thm_uncond, note='Unconditional main theorems proved in Lean 4 (Thms 7, 8, 12)')
    e.emit('claim_main_thm_lean', main_thm_lean, note='Main theorems proved in Lean 4 (3 unconditional: Thms 7, 8, 12; 1 conditional on (T): Thm 1)')
    e.emit('claim_main_thm_total', main_thm_total, note='Total main theorems in Paper 4 (Thms 1, 5, 7, 8, 11, 12, 14)')
    e.emit('outside_main_count', outside_main, note='Compound main theorems remaining written (Thms 5, 11, 14)')
    e.emit('claim_s3_lean', s3_lean, note='Section 3 numbered finite-step results proved in Lean 4 (Lems 19-21, Prop 22)')
    e.emit('claim_main_cmp', main_lean_cmp, note='All numbered results proved directly as compared Lean 4 theorems (10 in Sec 1 + 4 in Sec 3)')
    e.emit('claim_main_lean', main_lean_total, note='All numbered results proved in Lean 4 (14 compared + Prop. 6 library-only; Thm 1 conditional on (T))')
    e.emit('claim_main_aux', main_aux, note='Section 1 auxiliary lemmas proved in Lean 4 (Prop. 2, Lems 9, 10, Prop 13)')
    e.emit('claim_main_numeric', main_numeric, note='Section 1 closed numerical checks proved in Lean 4 (Props 3, 4, 6)')
    e.emit('claim_main_total', main_total, note='Total numbered results (15 Lean + 3 written compound main theorems)')

def run_section1_box() -> None:
    """Run the Section 1 code box line for line (its text is printed verbatim
    in the manuscript box and pinned in recompute.py SECTION1_BOX)."""
    from fractions import Fraction as F
    pi = [F(w,15) for w in (5,3,1,4,2)]; d = (5,1,7,3,9)
    for u in range(5):
      assert pi[u] == sum(pi[s]/2 for s in range(5)
        for v in ((3*s)%5,(3*(d[s]*s+1))%5) if v==u)
    t = 2; S = []
    for _ in range(8):
      S.append(1680*t+1365); t = (3*t)//2
    assert all(s%105==0 and s%16==5 and s%20==5 for s in S)
    print("spine:", S[:3], all(5*b>=6*a for a,b in zip(S,S[1:])))


def main() -> None:
    e = Emitter()
    run_section1_box()
    compute_transport(e)
    compute_bridge_and_rounding(e)
    compute_wall_and_reserves(e)
    compute_obstructions(e)
    compute_lean_counts(e)
    e.save()


if __name__ == '__main__':
    main()
