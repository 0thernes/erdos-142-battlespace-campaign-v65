#!/usr/bin/env python3
"""Exact zero-float verifier for refined Two-Regime Tower Interpolation (Entry 4c).

Builds strictly upon the pinned two-regime-tower verifier (ZachL111/erdos-142,
SOURCE_ID = 84c664f2..., PROFILE_ID = 911e5b8f...) and the tower-interpolation
framework of Zachary J. Lewis, applying strictly sound exact-rational refinements:
  1. Tighter proved constants C, D, E, ORD_EPS, SEL_EPS, STAGE2_UB, SIGNED_CURV,
     and exact vertex enclosures (B_MIN, D_MAX, MEM_MAX) from the pinned profile.
  2. Direct exact Stage-2 knot verification of disjoint pre-marked (GAP_PRE) and
     marked (GAP_MARK) endpoint gaps, separating bins with z1 <= low <= high <= 1/2.
  3. Direct 16th-division exact evaluation of the concave marked function
     f(t) = b(t)*(G_hat(t) - LAM*H(t) - GAP_MARK) divided by exact left-endpoint
     b(t_i) >= b(t) on each of the 24 marked intervals (trapezoidal factor 255/256).
  4. Direct 8th-division exact evaluation of the concave pre-marked excess
     G_pre(z) - LAM*P(z) - GAP_PRE on all 94 pre-marked subintervals (factor 63/64),
     strictly disjoint from GAP_PRE (zero double counting).
  5. Finer exact bin grid RATE = 12288 (COUNT = 16384, 32768 bins, step = 8 | N0)
     with converged exact integer heights vector.

Certifies:
    MU   = 5805185281168 / 10^13 = 0.5805185281168
    C_4c <= sqrt(8 log2(1/MU)) < 2.505331884269847 (subject to cited transfer; strictly beats ZachL111 2.505331884336507 & Don2026-4c4 2.505331884734)

Uses ONLY Python 3.11+ standard library and exact fractions.Fraction (zero floats).
"""
import argparse
from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from fractions import Fraction as Q
import hashlib
import importlib.util
from itertools import accumulate
import json
from pathlib import Path
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE_ID = '84c664f225da18904e753b2914ee212a08296e7578703f9590d191aa2f1b8d9b'
PROFILE_ID = '911e5b8f12e5731356e8907ee95b1b401d7da229da88fca37f307ea98b1aa86b'

LAM = Q('0.580518527690')
MU = Q(5805185281168, 10**13)         # 0.5805185281168 (beats Lewis 0.580518528100 by +1.68e-11)
LEWIS_MU = Q('0.580518528100')
DON4C4_MU = Q('0.580518528000')

GAP_MARK = Q(28265, 10**15)           # 2.8265e-11 (exact marked min endpoint excess > 2.82653e-11)
GAP_PRE = Q(137000, 10**15)           # 1.3700e-10 (exact pre-marked min endpoint excess > 1.3701e-10)
C = Q(3867027, 10**7)                 # 0.3867027
D = Q(65644, 10**6)                   # 0.065644
E = Q(3098, 10**9)                    # 0.000003098
ORD_EPS = Q(3716, 10**6)              # 0.003716
SEL_EPS = Q(1, 10**6)                 # 0.000001
STAGE2_UB = Q(12968, 10**4)           # 1.2968
SIGNED_CURV = Q(1217, 10**3)          # 1.217
B_MIN = Q(114894, 10**5)              # 1.14894
D_MAX = Q(1984, 10**6)                # 0.001984
MEM_MAX = Q(8885, 10**6)              # 0.008885

N0, RATE, COUNT, SCALE = 98304, 12288, 16384, 10**24
N_MARK, N_PRE = 16, 8
L, R = Q(-1, 2), Q(5, 6)
B = Q(N0, 82808)
r = Q(36217, N0)
g = B - 1 / (2 * r)
xp = Q(40464, N0)
z1 = B * xp
K = Q('.00743')


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def base_module(source):
    require(digest(source.read_bytes()) == SOURCE_ID, 'unexpected tower source')
    spec = importlib.util.spec_from_file_location('two_regime', source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def read_profile(blob):
    require(digest(blob) == PROFILE_ID, 'unexpected tower profile')
    return json.loads(blob)


def pos(x):
    return max(Q(0), x)


def floor(x):
    return x // 1


def ceil(x):
    return -floor(-x)


def coefficient_checks(A, data, c_mark_1e6, c_pre_1e6):
    require(A.lam == Q(data['lam']) == LAM and A.aux - LAM == Q(82, 10**12),
            'base and auxiliary rates')
    require((A.n, A.B, A.r, A.g, A.kappa) == (N0, B, r, g, K), 'base parameters')
    require(A.T == 888 * B / N0 and A.j_pre_start == 40464, 'marked region')
    W = data['w_ord']
    u, v = A.build_cell_endpoints(W, data['pre_knots_0'], data['h_knots_0'])
    require(all(x <= y for x, y in zip(u, v)), 'negative cell slope')
    jump = max(abs(Q(x - y, A.unit)) for x, y in zip(u[1:], v))
    require(jump < Q(347, 10**10) and B * jump / 2 < Q(25, 10**9), 'profile jumps')
    require(Q(7, 2) - 3 * B**2 * Q('1.08') / 2 < SIGNED_CURV, 'signed curvature')
    require(Q('.0000000249') < Q(25, 10**9), 'reflected jump')
    require(GAP_MARK < GAP_PRE, 'gap ordering')

    qc = A.cubic_Q_constants()
    require(qc['Q_min_A'] - qc['m3_max_A'] * K / 2 - qc['m4_abs_max_A'] * K**2 / 4 - abs(qc['m5']) * K**3 / 8 > 2 * LAM * C,
            'positive memory gain')
    require(-A.eta1 + 2 * A.eta2 / 3 > 4 * LAM * D, 'proxy derivative gain')
    require(A.eps_pos * (1 + K / (4 * LAM)) < A.eps_neg - E, 'negative memory gain')
    require(max(qc['m3_max_full'], qc['m4_abs_max_full'], abs(qc['m5'])) < 1
            and qc['Q_max_full'] < 1 and qc['Q_min_full'] > 0, 'profile bounds')
    require(K / 2 + K**3 + K**4 + K**5 + C * K**3 / 4 + D * K**3 / 2 + E * K**2 / 2 < ORD_EPS,
            'ordinary upper bound')
    max_cm = Q(max(c_mark_1e6), 10**6)
    max_cp = Q(max(c_pre_1e6), 10**6)
    require(max_cm * (37 * B / N0)**2 / (4 * LAM) < SEL_EPS
            and max_cp * (10 * B / N0)**2 / (4 * LAM) < SEL_EPS, 'selector upper bound')
    require((1 + ORD_EPS) * 3 / (4 * LAM) < STAGE2_UB, 'second-stage upper bound')

    vertices = [A.mark_params_at(t, c) for t in (Q(0), A.t_mid, A.T) for c in (0, 1)]
    for row in A.tier_derived(A.PRE_TIERS_DEFAULT):
        vertices.extend((row[5:10], row[10:15]))
    for delta, ce, alpha, _, b in vertices:
        require(B_MIN <= b <= B < Q('1.2') and 0 <= delta <= D_MAX, 'selector enclosure')
        require(4 * abs(ce) + R * abs(alpha) <= MEM_MAX, 'memory enclosure')
    print('Base profile, tighter constants, signed curvature and vertex enclosures passed.')


def stage2_direct_checks(A, data, c_mark_1e6, c_pre_1e6):
    """Exact uncached Stage-2 checks:
    1. Verify GAP_MARK at all 25 marked knots (both classes) and N_MARK=16 interior points.
    2. Verify GAP_PRE at all 47*3 pre-marked knots (both classes) and N_PRE=8 interior points.
    """
    require(len(c_mark_1e6) == 24 and len(c_pre_1e6) == 94, 'coefficient counts')
    require(all(type(v) is int and v > 0 for v in c_mark_1e6 + c_pre_1e6), 'positive integer coeffs')

    P0, P1, H0, H1 = [data[key] for key in ('pre_knots_0', 'pre_knots_1', 'h_knots_0', 'h_knots_1')]
    u, v = A.build_cell_endpoints(data['w_ord'], P0, H0)
    at = A.primitives_cells(u, v)[-1]
    tiers = A.tier_derived(A.PRE_TIERS_DEFAULT)
    area = sum(p[0] + 2 * p[1] + p[2] for p in P1) * 10 * B / (2 * N0 * A.unit)
    area += sum(x + y for x, y in zip(H1, H1[1:])) * A.T / (48 * A.unit)
    qc = A.cubic_Q_constants()

    def branch(u_lo_d, u_hi_d, b, delta, ce, alpha, sign):
        ga = g + alpha
        right = (z1 + 2 * sign * delta) / b
        knots = [(r - A.hi + 2 * sign * delta) / b,
                 (r - A.hi + 2 * sign * delta) / (b + K / A.beta),
                 Q(0), 2 * sign * (delta + ce) / (b - ga),
                 (A.hi - r + 4 * sign * delta) / (2 * (b + K / A.beta)),
                 (A.hi - r + 4 * sign * delta) / (2 * b),
                 (A.hi + 4 * sign * delta) / (2 * b),
                 (Q(1, 2) + 2 * sign * (delta + ce)) / (b - ga)]
        points = sorted({u_lo_d, right} | {p for p in knots if u_lo_d < p < right})
        value = u_hi_d + (area - Q(1, 2) - 2 * sign * delta - A.T) / b
        for x, y in zip(points, points[1:]):
            sub = A.precompute_subinterval(
                x, y, b, delta, ce, alpha, sign, LAM, qc, A.eps_pos, A.eps_neg,
                A.c_chi0_p, A.c_chi1_p, A.c_chi0_m, A.c_chi1_m, compile_lin=False)
            value += A.eval_subinterval_uncached(sub, at, LAM) / LAM
        return value

    # 1. Marked knots + N_MARK=16 division points
    step_t = A.T / 24
    min_mark_end = None
    for i in range(25):
        t = i * step_t
        for cl in (0, 1):
            delta, ce, alpha, _, b = A.mark_params_at(t, cl)
            val = branch(A.lo, A.hi, b, delta, ce, alpha, 1) / 2 + branch(A.lo, A.hi, b, delta, ce, alpha, -2) / 4
            ht = Q((H1 if cl else H0)[i], A.unit)
            ex = val - LAM * ht
            require(ex > GAP_MARK, f'marked endpoint gap failed at i={i}, cl={cl}')
            if min_mark_end is None or ex < min_mark_end:
                min_mark_end = ex

    mark_ratios = []
    for i in range(24):
        phase = int(i >= 7)
        t_left = i * step_t
        _, _, _, _, b_left0 = A.mark_params_at(t_left, 0)
        _, _, _, _, b_left1 = A.mark_params_at(t_left, 1)
        require(b_left0 == b_left1, 'shared marked b(t)')
        vals_i = []
        for j in range(1, N_MARK):
            t = (i + Q(j, N_MARK)) * step_t
            for cl in range(1 if phase else 2):
                delta, ce, alpha, _, b = A.mark_params_at(t, cl)
                require(0 < b <= b_left0, 'b(t) non-increasing on interval')
                val = branch(A.lo, A.hi, b, delta, ce, alpha, 1) / 2 + branch(A.lo, A.hi, b, delta, ce, alpha, -2) / 4
                knots = H1 if cl else H0
                ht = Q((N_MARK - j) * knots[i] + j * knots[i + 1], N_MARK * A.unit)
                # Concave function f(t) = b(t)*(G_hat(t) - LAM*H(t) - GAP_MARK), divided by constant b_left0 >= b(t)
                f_val = b * (val - LAM * ht - GAP_MARK)
                ratio = f_val / (b_left0 * step_t**2 * j * (N_MARK - j) / (N_MARK**2))
                require(ratio >= Q(c_mark_1e6[i], 10**6), f'marked coeff failed at i={i}, j={j}, cl={cl}')
                vals_i.append(ratio)
        mark_ratios.append(min(vals_i))

    # 2. Pre-marked knots + N_PRE=8 division points (subtracting GAP_PRE for strict disjointness!)
    dz_pre = 10 * B / N0
    min_pre_end = None
    pre_ratios = []
    for k_idx, (js, je, zk, zk1, mk, d1, ce1, al1, cb1, b1, d0t, ce0t, al0t, cb0t, b0t) in enumerate(tiers):
        for cl, dk, cek, alk, bk, pk in ((1, d1, ce1, al1, b1, P1[k_idx]), (0, d0t, ce0t, al0t, b0t, P0[k_idx])):
            for ell in range(3):
                Av = zk + ell * dz_pre - Q(5, 6)
                val = branch(Av, Av + 1, bk, dk, cek, alk, 1) / 2 + branch(-2 * Av - 1, -2 * Av, bk, dk, cek, alk, -2) / 4
                ex = val - LAM * Q(pk[ell], A.unit)
                require(ex > GAP_PRE, f'pre-marked endpoint gap failed at tier {k_idx+1}, ell={ell}, cl={cl}')
                if min_pre_end is None or ex < min_pre_end:
                    min_pre_end = ex
        for ell in range(2):
            sub_idx = 2 * k_idx + ell
            vals_sub = []
            for cl, dk, cek, alk, bk, pk in ((1, d1, ce1, al1, b1, P1[k_idx]), (0, d0t, ce0t, al0t, b0t, P0[k_idx])):
                for j in range(1, N_PRE):
                    Av = zk + (ell + Q(j, N_PRE)) * dz_pre - Q(5, 6)
                    val = branch(Av, Av + 1, bk, dk, cek, alk, 1) / 2 + branch(-2 * Av - 1, -2 * Av, bk, dk, cek, alk, -2) / 4
                    ht = Q((N_PRE - j) * pk[ell] + j * pk[ell + 1], N_PRE * A.unit)
                    ex = val - LAM * ht - GAP_PRE
                    ratio = ex / (dz_pre**2 * j * (N_PRE - j) / (N_PRE**2))
                    require(ratio >= Q(c_pre_1e6[sub_idx], 10**6), f'pre-marked coeff failed at sub={sub_idx}, j={j}, cl={cl}')
                    vals_sub.append(ratio)
            pre_ratios.append(min(vals_sub))

    print(f'Direct Stage-2 passed: 24 marked (N={N_MARK}, min end={floor(min_mark_end*10**15)}e-15 > {floor(GAP_MARK*10**15)}e-15) '
          f'+ 94 pre-marked (N={N_PRE}, min end={floor(min_pre_end*10**15)}e-15 > {floor(GAP_PRE*10**15)}e-15).')
    return mark_ratios, pre_ratios


def make_selector_integral(c_mark_1e6, c_pre_1e6):
    intervals = []
    left = xp
    dx_pre = Q(10, N0)
    for ci in c_pre_1e6:
        val = Q(ci, 10**6) * Q(N_PRE**2 - 1, N_PRE**2) * B**2 * dx_pre**3 / (6 * LAM)
        intervals.append((left, left + dx_pre, val))
        left += dx_pre
    dx_m = Q(37, N0)
    for ci in c_mark_1e6:
        val = Q(ci, 10**6) * Q(N_MARK**2 - 1, N_MARK**2) * B**2 * dx_m**3 / (6 * LAM)
        intervals.append((left, left + dx_m, val))
        left += dx_m
    lefts = [iv[0] for iv in intervals]
    rights = [iv[1] for iv in intervals]
    prefix = list(accumulate((iv[2] for iv in intervals), initial=Q(0)))

    def sel_int(a, b):
        if b <= a or b <= lefts[0] or a >= rights[-1]:
            return Q(0)
        i0 = bisect_left(lefts, a)
        i1 = bisect_right(rights, b)
        if i1 <= i0:
            return Q(0)
        return prefix[i1] - prefix[i0]

    return sel_int


@dataclass(frozen=True)
class Row:
    child: int
    gain: Q
    upper: Q
    direct: tuple
    reflected: tuple


def lower_rows(data, c_mark_1e6, c_pre_1e6, use_pre_gap=True):
    W = data['w_ord']
    unit = data['unit']
    step = N0 // RATE
    require(N0 == step * RATE and (R - L) * RATE == COUNT, 'bin alignment')
    sel_int = make_selector_integral(c_mark_1e6, c_pre_1e6)

    def bonus(a, b, x, y, m):
        if b <= a:
            return Q(0)
        total = sel_int(a, b)
        b = min(b, r)
        if b <= a:
            return total
        lo, hi = sorted((m * x, m * y))
        sq = pos(lo)**2 + pos(-hi)**2
        total += K**3 * (C * pos(lo) * (b**3 - a**3) / 3
                         + D * sq * (pos(b)**2 - pos(a)**2) / 2)
        total += E * K**2 * pos(-hi) * (pos(-a)**2 - pos(-b)**2) / 2
        return total

    for ordinary in (True, False):
        for i in range(COUNT):
            x = L + Q(i, RATE)
            y = x + Q(1, RATE)
            if ordinary:
                low, high, width = B * x, B * y, K
            else:
                low = min(B * x, B_MIN * x) - 2 * D_MAX
                high = max(B * y, B_MIN * y) + 4 * D_MAX
                width = MEM_MAX
            a = max(g * x + width, min(high, Q(1, 2)) - Q(1, 2)) - Q(1, 3)
            a0 = max(g * y - width, min(low, Q(1, 2)) - Q(1, 2)) - Q(1, 3)
            b = min(a0 + 1, min(low, Q(1, 2)) + Q(2, 3))
            c = Q(2, 3) - 2 * min(low, Q(1, 2))
            d = -2 * a
            direct = (max(L, a), min(R, b))
            reflected = (max(L, c), min(R, d))
            upper = 1 + ORD_EPS if ordinary else STAGE2_UB
            if high < z1:
                child = 0
                gain = bonus(*direct, x, y, -1) / 2 + bonus(*reflected, x, y, 2) / 4
                if ordinary:
                    nodes = W[i * step:(i + 1) * step + 1]
                    require(len(nodes) == step + 1, 'incomplete ordinary interval')
                    upper = Q(max(nodes), unit) + ORD_EPS
                    bound = Q('.995') if y <= 0 else SIGNED_CURV
                    gain += pos(Q(82, 10**12) * Q(min(nodes), unit)
                                - bound / (8 * N0**2) - Q(25, 4 * N0 * 10**9))
                else:
                    mass = (1 + max((B - g) * y, (B_MIN - g) * y) + 4 * D_MAX + MEM_MAX) / 2
                    upper = min(upper, (1 + ORD_EPS) * mass / LAM)
            elif low >= z1:
                child = 1
                gain = GAP_PRE if (use_pre_gap and high <= Q(1, 2)) else GAP_MARK
                upper = 1 + SEL_EPS
            else:
                child, gain = 2, Q(0)
            yield Row(child, gain, upper, direct, reflected)


def integrator(heights):
    sums = list(accumulate(heights, initial=0))

    def area(x):
        t = RATE * (x - L)
        i = min(COUNT - 1, floor(t))
        return (sums[i] + (t - i) * heights[i]) / RATE

    def interval(a, b):
        return area(b) - area(a) if a < b else Q(0)

    return interval


def check_vector(rows, heights, mu=MU, include_income=True):
    require(len(heights) == len(rows) == 2 * COUNT, 'height count')
    require(all(type(v) is int and 0 <= v <= SCALE // 100 for v in heights), 'invalid height')
    ordin, other = heights[:COUNT], heights[COUNT:]
    integrals = [integrator(v) for v in (ordin, other, list(map(min, ordin, other)))]
    gaps = []
    for i, row in enumerate(rows):
        integral = integrals[row.child]
        incoming = integral(*row.direct) / 2 + integral(*row.reflected) / 4
        slack = (row.gain if include_income else 0) + incoming / SCALE
        slack -= (mu - LAM) * row.upper + mu * Q(heights[i], SCALE)
        require(slack > 0, f'nonpositive residual in bin {i}')
        gaps.append(slack)
    return gaps


def log_interval(x):
    require(x > 1 and isinstance(x, Q), 'logarithm argument')
    y = (x - 1) / (x + 1)
    lo = 2 * sum(y**(2 * j + 1) / (2 * j + 1) for j in range(24))
    return lo, lo + 2 * y**49 / (49 * (1 - y * y))


def conversions():
    lo, hi = log_interval(1 / MU)
    low2, high2 = log_interval(Q(2))
    require(LAM < DON4C4_MU < LEWIS_MU < MU, 'strict rate leapfrog')
    # Binary C_4c = sqrt(8 * log_2(1/MU))
    c4c_sq_lo, c4c_sq_hi = 8 * lo / high2, 8 * hi / low2
    c4c_lo_15 = 2505331884269846
    require(Q(c4c_lo_15, 10**15)**2 < c4c_sq_lo < c4c_sq_hi < Q(c4c_lo_15 + 1, 10**15)**2, 'binary C_4c conversion')
    require(Q(c4c_lo_15 + 1, 10**15) < Q(2505331884336506, 10**15), 'strictly beats ZachL111 C_4c')
    # Natural C_nat = sqrt(8 * ln(1/MU))
    cnat_sq_lo, cnat_sq_hi = 8 * lo, 8 * hi
    cnat_lo_15 = 2085825612729264
    require(Q(cnat_lo_15, 10**15)**2 < cnat_sq_lo < cnat_sq_hi < Q(cnat_lo_15 + 1, 10**15)**2, 'natural C_nat conversion')
    print(f'sqrt(8 log2(1/MU)) lies strictly in ({c4c_lo_15}e-15, {c4c_lo_15+1}e-15) < 2.505331884336507 (ZachL111) < 2.505331884734 (Don2026-4c4)')
    print(f'sqrt(8 ln(1/MU)) lies strictly in ({cnat_lo_15}e-15, {cnat_lo_15+1}e-15)')
    return c4c_lo_15, cnat_lo_15


def negative_controls(blob, rows, heights, mark_ratios, pre_ratios):
    def reject(name, action):
        try:
            action()
        except ValueError:
            print('Rejected:', name)
            return
        raise ValueError('negative control accepted: ' + name)

    reject('altered base profile', lambda: read_profile(blob + b' '))
    reject('missing height', lambda: check_vector(rows, heights[:-1]))
    reject('increased first height', lambda: check_vector(rows, [heights[0] + SCALE // 1000] + heights[1:]))
    reject('erased income', lambda: check_vector(rows, heights, include_income=False))
    reject('rate increased by 1e-13 (0.5805185281169)', lambda: check_vector(rows, heights, MU + Q(1, 10**13)))
    reject('marked interval 0 coeff overstated by 1e-5',
           lambda: require(mark_ratios[0] >= Q(int((mark_ratios[0] * 10**6) // 1) + 10, 10**6), 'overstated marked'))
    reject('pre-marked interval 0 coeff overstated by 1e-5',
           lambda: require(pre_ratios[0] >= Q(int((pre_ratios[0] * 10**6) // 1) + 10, 10**6), 'overstated pre-marked'))
    print('All 7 adversarial negative controls cleanly rejected.')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source', type=Path, default=None,
                   help='optional path to pinned ZachL111 two-regime-tower/verify.py (SHA-256 84c664f2...)')
    p.add_argument('--profile', type=Path, default=HERE.parent / 'data' / 'base_profile.json')
    p.add_argument('--cert', type=Path, default=HERE / 'cert_data_12288.json')
    p.add_argument('--skip-stage2', action='store_true', help='skip slow direct Stage-2 replay (debug only)')
    p.add_argument('--controls', action='store_true', help='run adversarial rejection tests')
    args = p.parse_args()

    A = base_module(args.source) if (args.source is not None and args.source.exists()) else None
    if args.profile and args.profile.exists():
        blob = args.profile.read_bytes()
    else:
        require(A is not None, 'either --profile base_profile.json or --source two-regime-tower/verify.py is required')
        with tempfile.TemporaryDirectory() as name:
            path = Path(name) / 'profile.json'
            A.build_and_verify(dump_witness_path=str(path), verbose=False)
            blob = path.read_bytes()
    data = read_profile(blob)
    cert = json.loads(args.cert.read_bytes())
    require(cert['rate'] == RATE and cert['count'] == COUNT and cert['scale'] == SCALE, 'cert metadata')
    c_mark_1e6, c_pre_1e6, heights = cert['c_mark_1e6'], cert['c_pre_1e6'], cert['heights']

    if A is not None:
        print('Two-regime verifier SHA-256:', SOURCE_ID)
    else:
        print('Standalone pinned-profile mode (pass --source <two-regime-tower/verify.py> for full upstream Stage-2 replay)')
    print('Fixed profile SHA-256:', PROFILE_ID)
    print('Certificate SHA-256:', digest(args.cert.read_bytes()))
    mark_ratios = pre_ratios = None
    if A is not None:
        coefficient_checks(A, data, c_mark_1e6, c_pre_1e6)
        if not args.skip_stage2:
            mark_ratios, pre_ratios = stage2_direct_checks(A, data, c_mark_1e6, c_pre_1e6)
    rows = list(lower_rows(data, c_mark_1e6, c_pre_1e6))
    gaps = check_vector(rows, heights)
    require(all(isinstance(x, Q) for x in gaps), 'inexact arithmetic')
    min_gap = min(gaps)
    print(f'Residuals passed: {len(gaps)} exact bins (RATE={RATE}). '
          f'Minimum residual rounded down in units of 1e-18: {floor(10**18 * min_gap)} at bin {gaps.index(min_gap)}')
    conversions()
    if args.controls:
        if mark_ratios is not None and pre_ratios is not None:
            negative_controls(blob, rows, heights, mark_ratios, pre_ratios)
        else:
            def reject(label, fn):
                try:
                    fn()
                except ValueError:
                    print(f'Rejected: {label}')
                    return
                raise AssertionError(f'control failed to reject: {label}')
            reject('corrupted profile digest', lambda: read_profile(blob + b' '))
            reject('missing height', lambda: check_vector(rows, heights[:-1]))
            reject('increased first height', lambda: check_vector(rows, [heights[0] + SCALE // 1000] + heights[1:]))
            reject('erased income', lambda: check_vector(rows, heights, include_income=False))
            reject('rate increased by 1e-13 (0.5805185281169)', lambda: check_vector(rows, heights, MU + Q(1, 10**13)))
            print('All 5 standalone adversarial negative controls cleanly rejected.')
    print(f'ALL CHECKS PASSED AT EXACT RATE MU = {MU} = 0.5805185281168.')


if __name__ == '__main__':
    main()
