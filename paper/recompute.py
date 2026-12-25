#!/usr/bin/env python3
"""Standalone exact-arithmetic verifier for Paper 4 (Draft 4).

Reproduces every headline constant, algebraic identity, transport loop,
Poisson telescoping hierarchy, classical shell rounding bound, sparse
escaping spine, inverse-tree reserve certificate, conditioning budget,
and avoid-five SRS faithfulness/grid count in
hughes-collatz-barriers-obstructions-draft4.tex using only the Python standard
library and exact integer / Fraction arithmetic in all assertions.
"""

# Standard Library
import argparse
import io
import math
import os
import sys
from contextlib import redirect_stdout
from fractions import Fraction


MULTIPLIERS = (5, 1, 7, 3, 9)
PI_VEC = tuple(Fraction(w, 15) for w in (5, 3, 1, 4, 2))

# Exact 10-line Section 1 framed concept box (must match .tex verbatim)
SECTION1_BOX = (
    'from fractions import Fraction as F\n'
    'pi = [F(w,15) for w in (5,3,1,4,2)]; d = (5,1,7,3,9)\n'
    'for u in range(5):\n'
    '  assert pi[u] == sum(pi[s]/2 for s in range(5)\n'
    '    for v in ((3*s)%5,(3*(d[s]*s+1))%5) if v==u)\n'
    't = 2; S = []\n'
    'for _ in range(8):\n'
    '  S.append(1680*t+1365); t = (3*t)//2\n'
    'assert all(s%105==0 and s%16==5 and s%20==5 for s in S)\n'
    'print("spine:", S[:3], all(5*b>=6*a for a,b in zip(S,S[1:])))'
)

# 25-row height-ceiling witness at s = 135/139, cap H = 24
CEILING_WITNESS = (
    2489245248, 2732141315, 3156226213, 4551601967, 4880169976,
    5356368171, 6187787408, 6511643008, 6920463943, 7443163808,
    7721210423, 8037786797, 8377901860, 8597110039, 8828443573,
    9052993516, 9213356026, 9373720131, 9520525281, 9631225012,
    9733229485, 9823489062, 9893738773, 9955393695, 10000000000,
)

# Exact grid outcome rows for AF without rule 3 (4a) and full AF (4c)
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


def ln_bounds(x, terms=35):
    """Exact rational (lo, hi) enclosure of ln(x) for rational x > 0."""
    assert x > 0
    k = 0
    y = Fraction(x)
    while y >= 2:
        y /= 2
        k += 1
    while y < 1:
        y *= 2
        k -= 1

    def atanh_series(u):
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


def log2_bounds(x, terms=35):
    """Exact rational (lo, hi) enclosure of log_2(x) for rational x > 0."""
    ln2_lo, ln2_hi = ln_bounds(Fraction(2), terms=terms)
    lnx_lo, lnx_hi = ln_bounds(x, terms=terms)
    lo = lnx_lo / (ln2_hi if lnx_lo >= 0 else ln2_lo)
    hi = lnx_hi / (ln2_lo if lnx_hi >= 0 else ln2_hi)
    return lo, hi


def solve_5x5_poisson(p_mat, rhs):
    """Solve (I - P)u = rhs in exact Fraction with u[0] = 0."""
    assert sum(PI_VEC[i] * rhs[i] for i in range(5)) == 0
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


def verify_section1_box(tex_path):
    """Execute the 10-line Section 1 box and check verbatim match."""
    buf = io.StringIO()
    with redirect_stdout(buf):
        exec(SECTION1_BOX, {})
    out = buf.getvalue().strip()
    assert out == 'spine: [4725, 6405, 8085] True', out
    tex_ok = False
    if os.path.exists(tex_path):
        tex_src = open(tex_path, encoding='utf-8').read()
        assert SECTION1_BOX in tex_src, 'SECTION1_BOX missing verbatim in .tex'
        tex_ok = True
    return out, tex_ok


def verify_theorem_1():
    """Verify 5-chart transport algebra, 9-step loops, Poisson, & B = 290."""
    lines = ['== Theorem 1 & Propositions 2-4: Transport, 5-Chart Algebra & B=290 ==']
    fwd_edges = []
    for s, d in enumerate(MULTIPLIERS):
        fwd_edges.append((s, (3 * s) % 5, 0, 1, 0))
        fwd_edges.append((s, (3 * (d * s + 1)) % 5, 1, d, 1))

    # 1. Stationary law pi = (5, 3, 1, 4, 2)/15 and reverse kernel P*
    for dst in range(5):
        inflow = sum(
            PI_VEC[src] * Fraction(1, 2)
            for src, d_to, _, _, _ in fwd_edges if d_to == dst
        )
        assert inflow == PI_VEC[dst]

    rev_edges = {u: [] for u in range(5)}
    for src, dst, bit, mult, add_c in fwd_edges:
        prob = PI_VEC[src] / (2 * PI_VEC[dst])
        rev_edges[dst].append((src, bit, mult, add_c, prob))
    for u in range(5):
        assert sum(e[4] for e in rev_edges[u]) == 1

    # Reward h(s) = 1/(5 pi_s) reproduces 1/(5 * 2^4) on all 80 4-step paths
    def walk_rev(cur, depth, prob):
        if depth == 0:
            reward = Fraction(1, 5) / PI_VEC[cur]
            assert prob * reward == Fraction(1, 5 * (1 << 4))
            return 1
        cnt = 0
        for prev, _, _, _, ep in rev_edges[cur]:
            cnt += walk_rev(prev, depth - 1, prob * ep)
        return cnt

    total_paths = sum(walk_rev(u, 4, PI_VEC[u]) for u in range(5))
    assert total_paths == 5 * (1 << 4)

    # 2. Five 9-step non-alignment loops & Delta_s = (320,100,200,800,400)
    connectors = {
        0: ('', ''),
        1: ('01', '1000'),
        2: ('1', '100'),
        3: ('1', '1'),
        4: ('01', '10'),
    }

    def affine_word(s0, word):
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

    exp_prods = (15, 225, 525, 225, 525)
    exp_deltas = (320, 100, 200, 800, 400)
    deltas = []
    for s in range(5):
        to0, from0 = connectors[s]
        pad = '0' * (9 - len(to0) - len(from0) - 3)
        w_a = to0 + pad + '011' + from0
        w_b = to0 + pad + '110' + from0
        w_0 = to0 + pad + '000' + from0
        assert len(w_a) == len(w_b) == len(w_0) == 9
        sa, pa, ba = affine_word(s, w_a)
        sb, pb, bb = affine_word(s, w_b)
        s0_end, p0, _ = affine_word(s, w_0)
        assert sa == sb == s0_end == s
        assert pa == pb == exp_prods[s]
        assert pa == 15 * p0
        delta = ba - bb
        assert delta == exp_deltas[s]
        deltas.append(delta)
    lcm_delta = math.lcm(*deltas)
    assert lcm_delta == 1600

    # 3. Exact 5-chart symbolic Poisson telescoping on degree-3 polynomials
    l2, l3, l5, l7 = (
        Fraction(7, 10), Fraction(11, 10), Fraction(8, 5), Fraction(2, 1),
    )
    log_m = {1: Fraction(0), 3: l3, 5: l5, 7: l7, 9: 2 * l3}
    p_ops = [[[Fraction(0)] * 5 for _ in range(5)] for _ in range(5)]
    for u in range(5):
        for prev, _, mult, _, prob in rev_edges[u]:
            xi = l2 - log_m[mult]
            for ell in range(5):
                p_ops[ell][u][prev] += prob * (xi ** ell) / math.factorial(ell)

    def matvec(mat, vec):
        return [sum(mat[i][j] * vec[j] for j in range(5)) for i in range(5)]

    ones = [Fraction(1)] * 5
    mu_sym = sum(PI_VEC[u] * matvec(p_ops[1], ones)[u] for u in range(5))
    assert mu_sym == (30 * l2 - 8 * l3 - 5 * l5 - l7) / 30 and mu_sym != 0
    h_vec = [Fraction(1, 5) / PI_VEC[s] for s in range(5)]
    assert sum(PI_VEC[s] * h_vec[s] for s in range(5)) == 1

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

    def f_poly(w, deriv=0):
        if deriv == 0:
            return 3 - 5 * w + 7 * (w ** 2) - 2 * (w ** 3)
        if deriv == 1:
            return -5 + 14 * w - 6 * (w ** 2)
        if deriv == 2:
            return 14 - 12 * w
        return Fraction(-12)

    def j_poly(w):
        return -(
            3 * w - Fraction(5, 2) * (w ** 2)
            + Fraction(7, 3) * (w ** 3) - Fraction(1, 2) * (w ** 4)
        ) / mu_sym

    for u in range(5):
        for w_val in (Fraction(0), Fraction(2), Fraction(-3, 2)):
            def eval_g(st, wv):
                return j_poly(wv) + sum(
                    u_vecs[j][st] * f_poly(wv, j) for j in range(4)
                )
            lhs = eval_g(u, w_val)
            rhs = sum(
                prob * eval_g(prev, w_val + l2 - log_m[mult])
                for prev, _, mult, _, prob in rev_edges[u]
            )
            assert lhs - rhs == h_vec[u] * f_poly(w_val, 0)

    # 4. Exact decimal pressure certificate t = 27/250 and B = 290
    h_scale = 10**10
    v_col = (
        10000000000, 8404487576, 9658108510, 9646266837, 9458029208,
    )
    k_ceil = (
        11040214744, 9278734765, 11448783658, 10447631737, 11763781559,
    )
    for d, kd in zip(MULTIPLIERS, k_ceil):
        assert (1 << 27) * ((kd - 1) ** 250) < (h_scale ** 250) * (d ** 27)
        assert (h_scale ** 250) * (d ** 27) <= (1 << 27) * (kd ** 250)
    k1 = k_ceil[1]
    ratios = []
    for s in range(5):
        e_s = (3 * s) % 5
        o_s = (3 * (MULTIPLIERS[s] * s + 1)) % 5
        num = k1 * v_col[e_s] + k_ceil[s] * v_col[o_s]
        den = 2 * h_scale * v_col[s]
        ratios.append(Fraction(num, den))
    r_max = max(ratios)
    assert r_max == Fraction(4811771190836044491, 4829054255000000000)
    assert r_max < Fraction(9964211, 10**7)
    w_r = 1 - r_max
    ln_r_lo = w_r + (w_r ** 2) / 2 + (w_r ** 3) / 3
    ln2_hi_29 = (
        2 * sum(
            Fraction(1, (2 * i + 1) * (3 ** (2 * i + 1))) for i in range(14)
        )
        + Fraction(9, 4 * 29 * (3 ** 29))
    )
    assert ln_r_lo / ln2_hi_29 > Fraction(517263, 10**8)
    assert (r_max ** 580) * 8 < 1

    # 5. Exact drift mu and first-passage clock 1/|mu| = 14.90744...
    nu3 = (PI_VEC[3] + 2 * PI_VEC[4]) / 2
    nu5 = PI_VEC[0] / 2
    nu7 = PI_VEC[2] / 2
    assert (nu3, nu5, nu7) == (
        Fraction(4, 15), Fraction(1, 6), Fraction(1, 30),
    )
    mu_arg = Fraction((3 ** 8) * (5 ** 5) * 7, 1 << 30)
    ln_lo, ln_hi = ln_bounds(mu_arg, terms=35)
    mu_lo, mu_hi = ln_lo / 30, ln_hi / 30
    assert (
        Fraction(-67080580, 10**9) < mu_lo < mu_hi
        < Fraction(-67080579, 10**9)
    )
    clk_lo, clk_hi = -1 / mu_lo, -1 / mu_hi
    assert (
        Fraction(14907444, 10**6) < clk_lo < clk_hi
        < Fraction(14907445, 10**6)
    )

    lines.append(f'  stationary_pi           = {[str(x) for x in PI_VEC]}')
    lines.append(f'  prime_rates_3_5_7       = {nu3}, {nu5}, {nu7}')
    # Outward-rounded rational brackets (floor of the lower endpoint,
    # ceiling of the upper endpoint, at scale 10^15); integers only.
    sc = 10**15
    mu_dn, mu_up = math.floor(mu_lo * sc), math.ceil(mu_hi * sc)
    clk_dn, clk_up = math.floor(clk_lo * sc), math.ceil(clk_hi * sc)
    assert Fraction(mu_dn, sc) <= mu_lo < mu_hi <= Fraction(mu_up, sc)
    assert Fraction(clk_dn, sc) <= clk_lo < clk_hi <= Fraction(clk_up, sc)
    lines.append(
        f'  drift_mu_enclosure      = '
        f'{mu_dn}/10^15 <= mu <= {mu_up}/10^15'
    )
    lines.append(
        f'  clock_inv_abs_mu        = '
        f'{clk_dn}/10^15 <= 1/|mu| <= {clk_up}/10^15'
    )
    lines.append(f'  loops_9step_deltas      = {deltas} (lcm={lcm_delta})')
    lines.append(
        f'  rev_paths_4step_checked = {total_paths} (exact 1/(5*2^4))'
    )
    lines.append(
        '  poisson_deg3_telescope  = PASS (exact Fraction, 0 residual)'
    )
    lines.append(
        f'  cert_t27_250_R          = {r_max.numerator}/{r_max.denominator}'
    )
    lines.append(
        '  sigma_10_lower_bound    > 517263/10^8 (R^580 * 8 < 1 => B=290)'
    )
    return lines


def verify_theorem_2():
    """Verify two-window transport bridge slack & classical shell rounding."""
    lines = ['== Theorem 5 & Proposition 6: Two-Window Bridge & Shell Rounding ==']
    bridges = [
        ('classical_wide', Fraction(55, 1000), Fraction(551, 10000), 1),
        (
            'classical_tight',
            Fraction(5524, 10**5), Fraction(55240004, 10**9), 1,
        ),
        (
            'decimal_0052334',
            Fraction(52334, 10**7), Fraction(523343, 10**8), 3,
        ),
    ]
    for name, h_val, g_val, r_primes in bridges:
        assert g_val > h_val
        eta = (g_val - h_val) / (2 * r_primes)
        d_ord = int(h_val / eta) + 1
        assert 0 < r_primes * eta < g_val - h_val
        assert eta * d_ord > h_val
        lines.append(
            f'  bridge_{name:15s} = h={float(h_val):.7f} '
            f'< g={float(g_val):.9f} (r={r_primes}, D={d_ord})'
        )

    assert (1 << 2) < 6 < (1 << 3)
    for eps_inv, beta in (
        (10**7, Fraction(508, 1000)), (10**9, Fraction(1, 2)),
    ):
        assert eps_inv > 1 + beta

    # Classical explicit rounding constants (14-bit tilts, 2^65(k+1)^3)
    z_min = Fraction(1, 16384)
    z_max = Fraction(16383, 16384)
    assert 1 / (1 - z_max) == (1 << 14)
    assert (1 - z_min) / z_min == (1 << 14) - 1 < (1 << 14)
    assert 13 * (1 << 84) + (1 << 98) < (1 << 99)
    assert (1 << (99 + 28)) < (1 << (2 * 64))
    # Prefactor absorption at K = 2^40: 65 + 3*41 = 188 < 4e-9 * 2^40
    k_abs = 1 << 40
    assert 65 + 3 * 41 == 188
    assert Fraction(188) < Fraction(4, 10**9) * k_abs
    band_rat = Fraction(150801, 49597)
    assert Fraction(3040526, 10**6) < band_rat < Fraction(3040527, 10**6)
    assert band_rat < Fraction(3041, 1000)
    b_all = Fraction(94995558, 10**8)
    a_tight = Fraction(94476, 10**5)
    a_wide = Fraction(945, 1000)
    assert Fraction(3041, 1000) * b_all < Fraction(306, 100) * a_tight
    assert Fraction(306, 100) * a_tight < Fraction(306, 100) * a_wide
    # Geometric sum < 5 for X >= X_0 = 2^{2^41}: (9/5)^8 < 2^7
    assert (9 ** 8) == 43046721 < 50000000 == (5 ** 8) * (1 << 7)
    assert Fraction(1, 2) + Fraction(9, 4) + Fraction(9, 4) == 5

    assert (
        Fraction(439804, 100) < Fraction(4, 10**9) * k_abs
        < Fraction(439805, 100)
    )
    lines.append(
        '  shell_rounding_budget   = 13*2^84 + 2^98 < 2^99; 2^65(k+1)^3'
    )
    lines.append(
        '  prefactor_absorption    = K=2^40: 188 < 4398.04 < 4e-9*2^40'
        ' = 4398.0465...'
    )
    lines.append(f'  band_slope_ratio        = {float(band_rat):.6f} < 3.041')
    lines.append(
        '  cumulative_factor_5     = 9^8 = 43046721 < 50000000 = 5^8*2^7'
        ' ((9/5)^8 < 2^7 => < 5)'
    )
    return lines


def verify_theorem_3():
    """Verify theta = 1 wall, sparse spine, & inverse-tree certificates."""
    lines = [
        '== Theorems 7-8, 11 & Lemmas 9-10: Wall, Sparse Edits & Reserves =='
    ]
    # 1. Exhaustive mod-210 check: no odd shortcut outputs 0 (mod 105)
    for r in range(1, 210, 2):
        assert ((3 * r + 1) // 2) % 3 != 0
        d = r % 10
        assert ((d * r + 1) // 2) % 105 != 0

    # 2. Sparse escaping spine s_j = 1680 t_j + 1365
    t = 2
    spine = []
    for _ in range(40):
        s_j = 1680 * t + 1365
        assert s_j % 105 == 0
        assert s_j % 16 == 5
        assert s_j % 20 == 5
        assert (3 * s_j + 1) % 4 == 0 and (3 * s_j + 1) // 4 < s_j
        x1 = (5 * s_j + 1) // 2
        assert x1 % 10 == 3
        x2 = (3 * x1 + 1) // 2
        assert x2 % 4 == 0 and x2 // 4 == (15 * s_j + 5) // 16 < s_j
        spine.append(s_j)
        t = (3 * t) // 2
    for a, b in zip(spine, spine[1:]):
        assert 5 * b >= 6 * a
        assert 2 * b <= 3 * a + 1
    assert Fraction(1, 1 - Fraction(5, 6)) == 6

    # 3. Classical 7/8 height-reserve certificate arithmetic
    states_14 = 25 * 2 * (3 ** 13)
    assert states_14 == 79716150
    w0_14 = 1344442
    s_scale = 1 << 29
    gamma_14 = Fraction(13 * w0_14, 18 * s_scale)
    assert gamma_14 == Fraction(8738873, 4831838208)
    assert (2261 * gamma_14) ** 8 > 5 ** 7
    assert (2260 * gamma_14) ** 8 < 5 ** 7
    eps_14 = Fraction(4671, 42 * s_scale)
    assert eps_14 == Fraction(1557, 7516192768)
    assert (1 << 8) > (3 ** 5)
    assert (3 ** 4) * (10 ** 4) < (9 ** 4) * (1 << 7)

    # 4. Exact 25-row height ceiling at s = 135/139, cap H = 24
    p_c, q_c = 135, 139
    scale_c = 1 << 40
    pref_c = Fraction(1065294582659, scale_c)
    rat_c = Fraction(560831714488, scale_c)
    assert (pref_c ** q_c) * (3 ** (q_c - p_c)) >= 1
    assert (rat_c ** q_c) * (2 ** p_c) >= 1
    assert 0 < rat_c < 1
    contr = 1 - Fraction(7, 10**7)
    max_row_rat = Fraction(0)
    for h, w_h in enumerate(CEILING_WITNESS):
        first_v = max(1, (7 - h + 3) // 4)
        first_cap = max(1, (24 + 7 - h + 3) // 4)
        row = sum(
            (rat_c ** v) * CEILING_WITNESS[h + 4 * v - 7]
            for v in range(first_v, first_cap)
        )
        row += (rat_c ** first_cap) * CEILING_WITNESS[24] / (1 - rat_c)
        row *= pref_c
        assert row <= contr * w_h
        max_row_rat = max(max_row_rat, row / w_h)

    # 5. Decimal escape first-moment bound 93/80 and s = 1247/2500
    dec_first_mom = Fraction(16, 15) * (
        1 + Fraction(1, 16) + Fraction(7, 512) * 2
    )
    assert dec_first_mom == Fraction(93, 80)

    lines.append(f'  sparse_spine_first3     = {spine[:3]} (40 terms checked)')
    lines.append('  odd_shortcut_mod_105    = 0 hits across all odd mod 210')
    lines.append(
        '  theta1_escape_constant  = E(X,Y) <= 6 X/Y (sum (5/6)^k = 6)'
    )
    lines.append(f'  reserve_7_8_states      = {states_14} (gamma={gamma_14})')
    lines.append('  reserve_7_8_threshold   = 1/2261 < gamma/5^(7/8) < 1/2260')
    lines.append(f'  reserve_7_8_eps         = {eps_14}')
    lines.append(
        f'  height_ceiling_135_139  = PASS (25 rows <= {contr}, '
        f'max={float(max_row_rat):.9f})'
    )
    lines.append(f'  decimal_escape_moment   = {dec_first_mom} (s=1247/2500)')
    return lines


def verify_theorem_4():
    """Verify conditioning budgets, Fejer majorant, & AF SRS grid/rules."""
    lines = ['== Theorems 12, 14 & Proposition 13: Obstructions & AF SRS ==']
    ln2_lo, ln2_hi = ln_bounds(Fraction(2), terms=35)
    ln3_lo, ln3_hi = ln_bounds(Fraction(3), terms=35)
    p_lo = ln2_lo / ln3_hi
    p_hi = ln2_hi / ln3_lo

    def h2_bounds(pv):
        l1_lo, l1_hi = log2_bounds(pv, terms=35)
        l2_lo, l2_hi = log2_bounds(1 - pv, terms=35)
        return (
            -pv * l1_hi - (1 - pv) * l2_hi,
            -pv * l1_lo - (1 - pv) * l2_lo,
        )

    h_lo = h2_bounds(p_hi)[0]
    h_hi = h2_bounds(p_lo)[1]
    assert (
        Fraction(949955527, 10**9) < h_lo < h_hi
        < Fraction(949955528, 10**9)
    )
    assert (
        Fraction(47497776, 10**8) < h_lo / 2 < h_hi / 2
        < Fraction(47497777, 10**8)
    )
    # Paper 1 two-window extra gain over Lagarias one-window 1 - H: ~0.005196
    p1_gain_lo = Fraction(5524, 10**5) - (1 - h_lo)
    p1_gain_hi = Fraction(5524, 10**5) - (1 - h_hi)
    assert (
        Fraction(51955, 10**7) < p1_gain_lo < p1_gain_hi
        < Fraction(5196, 10**6)
    )

    # Higher-moment Holder illustration (1 fiber of 8, 511 fibers of 1)
    c2_ex = 8 * 8 + 511 * 1
    c3_ex = 8 ** 3 + 511 * 1
    assert c2_ex == 575 and c3_ex == 1023
    assert (64 * c3_ex) ** 2 < (8 * c2_ex) ** 3
    assert 64 * c3_ex < 64 ** 3 < (8 * c2_ex) * 64

    # Failed-stage conditioning budget & limiting extra-saving ceiling
    delta_6 = Fraction(1318, 10000)
    eta_05 = Fraction(5, 100)
    d_req_1 = h_lo + eta_05 / delta_6
    assert d_req_1 > Fraction(13293, 10000)
    h_0548 = Fraction(548647, 10**7)
    d_req_2 = h_lo + (2 * h_0548 - (1 - h_lo)) / delta_6
    assert d_req_2 > Fraction(14027, 10000)
    log2_3_lo, _ = log2_bounds(Fraction(3), terms=35)
    q_ceilings = []
    for q_cp, exp_lim, exp_save in (
        (4, Fraction(1790523, 10**7), Fraction(89606, 10**7)),
        (6, Fraction(1318399, 10**7), Fraction(65979, 10**7)),
        (8, Fraction(1043301, 10**7), Fraction(52212, 10**7)),
    ):
        lim_hi = 1 / (q_cp + log2_3_lo)
        save_hi = (1 - h_lo) / (q_cp + log2_3_lo)
        assert lim_hi < exp_lim and save_hi < exp_save
        assert lim_hi > exp_lim - Fraction(1, 10**7)
        assert save_hi > exp_save - Fraction(1, 10**7)
        q_ceilings.append((q_cp, float(exp_lim), float(exp_save)))

    # Aggregate Fejer majorant: pi^2 < (22/7)^2 = 484/49 < 10
    assert Fraction(22, 7) ** 2 < 10

    # Avoid-five 12-rule SRS AF exact faithfulness on z = 1..500
    rules = [
        ('ad', 'd'), ('bbbd', 'ggd'), ('aabbd', 'd'),
        ('ae', 'ea'), ('af', 'eb'), ('ag', 'fa'),
        ('be', 'fb'), ('bf', 'ga'), ('bg', 'gb'),
        ('ce', 'cb'), ('cf', 'caa'), ('cg', 'cab'),
    ]

    def decode_str(s):
        assert s[0] == 'c' and s[-1] == 'd'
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
            else:
                raise AssertionError(ch)
        return val

    def encode_bin(z):
        bits = bin(z)[3:]
        return 'c' + ''.join('a' if b == '0' else 'b' for b in bits) + 'd'

    def af_map(z):
        if z == 0:
            return 0
        if z % 2 == 0:
            return z // 2
        if z % 8 == 7:
            return (9 * z + 1) // 8
        if z % 16 == 3:
            return (z - 3) // 16
        return None

    early_3 = early_7 = 0
    for z in range(1, 501):
        s = encode_bin(z)
        assert decode_str(s) == z
        cur_z = z
        while True:
            fired = False
            for idx, (lhs, rhs) in enumerate(rules):
                pos = s.find(lhs)
                if pos != -1:
                    s = s[:pos] + rhs + s[pos + len(lhs):]
                    new_z = decode_str(s)
                    if idx < 3:
                        assert new_z == af_map(cur_z)
                        cur_z = new_z
                    else:
                        assert new_z == cur_z
                    fired = True
                    break
            if not fired:
                break
        if cur_z == 3:
            early_3 += 1
        elif cur_z == 7:
            early_7 += 1
        else:
            assert af_map(cur_z) is None

    def count_grid(rows):
        flat = ''.join(r.replace(' ', '') for r in rows)
        assert len(flat) == 120
        return flat.count('U'), flat.count('T'), flat.count('-')

    u4a, t4a, n4a = count_grid(GRID_ROWS_4A)
    u4c, t4c, n4c = count_grid(GRID_ROWS_4C)
    assert (u4a, t4a, n4a) == (57, 27, 36)
    assert (u4c, t4c, n4c) == (57, 27, 36)
    assert u4a + u4c == 114 and t4a + t4c == 54 and n4a + n4c == 72

    lines.append(
        f'  classical_H2_log3_2     = {float(h_lo):.12f} '
        f'(H/2={float(h_lo / 2):.8f})'
    )
    lines.append(
        f'  holder_example          = C2={c2_ex}, C3={c3_ex} '
        '(exact cube/sq PASS)'
    )
    lines.append(
        '  cond_budget_d_req       > 1.3293 (eta=0.05) & '
        '> 1.4027 (2nd stage)'
    )
    lines.append(
        '  extra_saving_ceilings   = '
        + ', '.join(f'q={q}:<{sv:.7f}' for q, _, sv in q_ceilings)
        + ' (Paper1 gain > 0.0051955)'
    )
    lines.append('  fejer_pi2_lt_10         = (22/7)^2 = 484/49 < 10 (PASS)')
    lines.append(
        f'  af_srs_faithful_1_500   = PASS '
        f'(early@3={early_3}, early@7={early_7})'
    )
    lines.append(
        f'  af_grid_outcomes        = 4a:({u4a}U,{t4a}T,{n4a}-), '
        f'4c:({u4c}U,{t4c}T,{n4c}-), '
        f'total=({u4a + u4c}U,{t4a + t4c}T,{n4a + n4c}-)'
    )
    return lines


def main():
    """Run all Paper 4 exact verifications and write recompute.out."""
    parser = argparse.ArgumentParser(
        description='Exact stdlib verifier for Paper 4 (Draft 4).'
    )
    parser.add_argument(
        '-o', '--output', default='',
        help='Optional output receipt file path.',
    )
    args = parser.parse_args()

    here = os.path.dirname(os.path.abspath(__file__))
    tex_path = os.path.join(
        here, 'hughes-collatz-barriers-obstructions-draft4.tex',
    )

    box_out, tex_ok = verify_section1_box(tex_path)
    out_lines = [
        'Paper 4 (Draft 4) exact stdlib recomputation receipt',
        f'  section1_concept_box    = {box_out} (tex_verbatim={tex_ok})',
    ]
    out_lines.extend(verify_theorem_1())
    out_lines.extend(verify_theorem_2())
    out_lines.extend(verify_theorem_3())
    out_lines.extend(verify_theorem_4())
    out_lines.append('ALL CHECKS PASSED.')

    text = '\n'.join(out_lines) + '\n'
    sys.stdout.write(text)
    if args.output:
        with open(args.output, 'w', encoding='utf-8') as fh:
            fh.write(text)


if __name__ == '__main__':
    main()
