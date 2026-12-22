#!/usr/bin/env python3
"""Exact zero-float verifier for refined Conditional Columns LP optimization (Target B / M01).

Preserves EVERY SINGLE analytic inequality and constant of Zachary J. Lewis's
`ZachL111/erdos-142/conditional-columns/verify.py` verbatim (parameters, support,
columns, final_label, labels, interval), while optimizing the continuous parameters
(s, j, lw, uw, rho, t, sigma, x2, l2, flag) and expanding the scale discretization
from 13 to 82 active scales with globally LP-optimized (m_k, u_k, q_k).

Scope & attribution:
  - Improves the scalar/LP optimization certificate under Lewis's conditional-columns
    analytic inequality framework from A = 1.7109 (limit = 10000/37109 ≈ 0.2694764073)
    to A = 1.710815 (limit = 200000/742163 ≈ 0.2694825800), capturing >96% of the
    remaining gap to the continuum LP optimum A* ≈ 1.7108118 of this system.
  - Explicitly NOT a standalone refereed proof of integer r_3(N): the underlying
    analytic estimates justifying the gains belong to Lewis's conditional-columns paper.

Requires Python 3.9+ stdlib only (exact fractions.Fraction, zero floats).
Run without -O (checks use explicit require() + assertions).
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from math import lcm
from pathlib import Path
import sys

if sys.flags.optimize:
    raise SystemExit("Run without -O.")

HERE = Path(__file__).resolve().parent


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def pos(x):
    return max(x, Q(0))


def display(x):
    """Truncate to 12 decimal places for display only."""
    n = abs(x.numerator) * 10**12 // x.denominator
    return ("-" if x < 0 else "") + f"{n // 10**12}.{n % 10**12:012d}"


class Certificate:
    def __init__(self, data: dict):
        self.A = Q(data['A'])
        self.t = Q(data['t'])
        self.s = Q(data['s'])
        self.nu = Q(data['nu'])
        self.cap = Q(data['cap'])
        self.sigma = Q(data['sigma'])
        self.Bmin = Q(data['Bmin'])
        self.epsJ = Q(data['epsJ'])
        self.a = self.A / 3
        self.P = 3 * self.A / 2
        self.Xi = self.A + self.s
        self.H = self.A + self.s / 2
        self.Ht = self.A + self.a / 2
        self.c = Q(data['c'])
        self.w = Q(data['w'])
        self.clip = Q(data['clip'])
        self.x2 = Q(data['x2'])
        self.l2 = Q(data['l2'])
        self.flag = Q(data['flag'])
        self.j = Q(data['j'])
        self.lw = Q(data['lw'])
        self.uw = Q(data['uw'])
        self.rho = Q(data['rho'])
        self.margin = Q(3, 10**7)  # 0.0000003 > 0 (actual min excess ~ 0.0000003959)

        self.experiments = []
        for gap_s, mass_s, u_s, q_s in data['rows']:
            gap, mass, u, q = map(Q, (gap_s, mass_s, u_s, q_s))
            b = self.s - gap
            x1 = (1 - q) * b / (1 - u - q * b / self.x2)
            lm, z = 2 * b / self.P, self.l2 * b / self.x2
            L = 2 * u + (1 - q) * lm + q * z
            G = 3 * u + 2 * q * z
            self.experiments.append((b, mass, u, q, lm, x1, L, G))
        self.scales = [e[0] for e in self.experiments] + [self.s]
        self.r = 1 - self.c - self.w - sum(e[1] for e in self.experiments)

        # C
        self.lc = 2 * self.s / self.P
        self.rc = self.Xi / self.s
        self.ccost = (self.rc + 1) * (1 - 1 / (2 * self.rc))
        self.tc = self.lc**2 / ((self.ccost + self.lc) * (2 - self.lc))
        self.ac = self.lc - (2 - self.lc) * self.tc
        self.slope_bonus = self.lc * self.j / self.P
        self.offset_bonus = self.slope_bonus * self.j / 2
        self.max_bonus = self.slope_bonus - self.offset_bonus / (2 * self.P - 2 * self.Bmin)
        self.knot = self.P - self.j / 4

        # W
        self.xw = self.s / (1 - self.uw)
        self.Lw, self.Gw = self.lw + 2 * self.uw, 3 * self.uw
        self.tw = self.rho / (1 - self.rho)
        self.aw = (self.Lw - self.uw - 4 * self.rho / 3) / (1 - self.rho)
        self.Bc = 3 * (self.H + self.s / (2 * self.rho)) / 2
        self.Bt = self.t + 3 * self.Ht

        self.Y = (sum(m * (1 - L) for b, m, u, q, lm, x1, L, G in self.experiments)
                  - self.w * self.Lw / (1 - self.rho)
                  - self.c * (1 + self.tc) * self.max_bonus)
        self.base = (1 - self.r) * self.H + self.r * self.Ht - 2 * self.t
        self.E = (self.A + self.clip - self.sigma * self.Bmin) / (Q(2, 3) - self.sigma)
        self.Bw = 2 * self.s / self.lw

    def parameters(self):
        require(len(self.experiments) >= 1 and min(self.c, self.w, self.r) > 0, "positive masses")
        require(self.scales[0] - self.s / 2 > self.nu
                and all(i < j for i, j in zip(self.scales, self.scales[1:])), "scales min & strictly increasing")
        eps = Q(1, 10**11)
        require(max(e[5] for e in self.experiments) + self.nu + 3 * eps < self.A - 20 * eps, "max x1")
        require(1 < self.t < self.A < 2 and 3 - self.t < 2 and 2 < self.Bmin < 2 * self.A - self.t, "A, t, Bmin")
        require(0 < self.nu < self.cap < (self.Bmin - self.t) / 2 and Q(1, 2) < self.sigma < Q(2, 3), "nu, cap, sigma")
        require(2 * self.nu < self.epsJ < self.Bmin - self.t and 0 < self.a < self.s, "epsJ, a, s")
        eta, rank, outer, B0 = 4 * eps, self.A - 20 * eps, self.A - 10 * eps, self.Bmin + eps
        require(0 < eps < eta / 2 and self.t < Q("1.64") < rank < outer < self.A, "rank, outer")
        require(self.Bmin < B0 < 2 * outer - self.t and self.A - rank + 3 * eps < self.cap - self.nu, "B0, cap-nu")
        require((B0 - self.t) / 2 > self.nu + 10 * eps
                and max(self.x2, self.xw, self.s, self.a) + self.nu + 3 * eps < rank, "scale rank")
        for scale in self.scales + [self.a]:
            xi = self.A + scale - 2 * eta
            h = xi - scale / 2
            require(self.nu < scale / 2 and scale + self.nu < 1, "scale bounds")
            require((self.A + scale) / 2 + self.nu < Q("1.5") < self.A, "scale 1.5")
            require(xi > self.t + 2 * self.epsJ + eps + self.nu and xi > Q("2.14"), "xi bounds")
            require(xi - h / Q("1.99") > h / 2 + self.nu, "xi-h/1.99")
        require(0 < self.l2 < min(1, self.Bmin / self.t) and 2 * self.x2 - self.l2 * self.t - 2 * self.nu > 0, "x2, l2")
        for b, mass, u, q, lm, x1, L, G in self.experiments:
            require(mass > 0 and 0 < q < 1 and 0 < u < 1, "exp basic")
            require(1 - u == (1 - q) * b / x1 + q * b / self.x2, "exp x1 identity")
            require(b < min(x1, self.x2) <= max(x1, self.x2) < 1 - self.nu, "exp x1, x2 bounds")
            require(0 < lm < lm * x1 / b < 1 and 0 < G < L < 1, "exp lm, G, L")
            require(0 < 1 - L + G < 1 and L - u > 0, "exp L-G")
        require(self.s < self.xw < 1 - self.nu, "xw bounds")
        require(1 / self.rc < self.lc < (self.rc + 1) / (2 * self.rc)
                and 0 < self.flag < self.Xi - 2 * eta < self.Xi < 4 * self.s, "C bounds")
        kappa = 1 - 1 / (2 * self.rc)
        depth = self.lc / (kappa + self.lc / (self.rc + 1))
        gain = self.lc * depth / (self.rc + 1)
        require(gain == self.lc - kappa * depth == (2 - self.lc) * self.tc, "kernel band identity")
        for v in (0, depth / (self.rc + 1)):
            require(((2 * self.rc * self.lc - self.rc - 1) * v + (1 - self.lc) * depth) / (self.rc - 1) >= gain,
                    "kernel band endpoints")
        require(0 < self.lw < self.lw * self.xw / self.s < 1 and 0 < self.Gw < self.Lw < 1, "W bounds")
        require(0 < self.rho < self.rho + (1 - self.rho) / 500 < Q(1, 9) < self.Lw - self.Gw, "inverse half-orders")
        require(min(self.ac, self.aw, self.tc, self.tw) > 0, "positive coefficients")
        require(Q("1.3") + self.nu + Q(".1") < Q("1.64"), "1.64")
        require(Q("2.02") < Q("2.05") < Q("2.09") < Q("2.14") < self.A + self.a, "A+a")
        print(f"Masked estimates: {len(self.experiments)} active scales, final mass r = {display(self.r)}")
        print("Packing, scales, columns and mixed interpolation passed.")

    def support(self):
        require(0 < 23 * Q(1, 10**11) < self.clip, "clip")
        require(0 < self.j < 2 * (self.P - self.Bmin) and 0 < self.max_bonus < 1 - self.lc, "j, max_bonus")
        require(self.Bmin < self.knot < self.P
                and self.slope_bonus * (2 * self.P - 2 * self.knot) == self.offset_bonus, "knot")
        require(2 * self.P * self.slope_bonus == 2 * self.lc * self.j
                and 2 * self.P * self.offset_bonus == self.lc * self.j * self.j, "quadratic support identity")
        require((1 + self.tc) * (1 - self.lc - self.max_bonus) + 2 * self.tc / 3 > 0, "support positivity")
        print("Conditional column support passed. Maximum weight", display(self.max_bonus))

    def columns(self):
        cutoff = -self.ccost / (self.lc + self.ccost)
        k = 2 * self.tc / self.lc
        for difference, extra_gain in ((cutoff, Q(1)), (Q(1), Q(0))):
            b = (self.rc + 1) * (self.lc * difference + 2 * extra_gain) / (2 * self.lc + self.ccost * (2 - self.lc))
            alpha = (difference + (1 - 1 / (2 * self.rc)) * b) / 2
            value = (self.tc * difference + k * extra_gain) / (1 + self.tc)
            require(b >= 0 and alpha >= 0, "cone1 nonneg")
            require(self.lc * b / (self.rc + 1) == value == self.lc * alpha - (1 - 1 / (2 * self.rc)) * b + extra_gain,
                    "cone1 eq")
            require(difference - (2 - self.lc) * alpha + extra_gain == value, "cone1 diff")
        for difference, extra_gain in ((cutoff, Q(1)), (Q(-1), Q(0))):
            b = (self.rc + 1) * extra_gain / (self.lc + self.ccost)
            require(self.lc * b / (self.rc + 1) == extra_gain - (1 - 1 / (2 * self.rc)) * b, "cone2 eq")
            require(self.lc * b / (self.rc + 1) >= (self.tc * difference + k * extra_gain) / (1 + self.tc), "cone2 ge")
        print("Column balance on both cones passed.")

    def high(self, d):
        y = self.Y * d + self.w * pos(d - self.Xi) / (1 - self.rho)
        y += self.c * (1 - self.lc) * ((1 + self.tc) * min(self.flag, d) + 2 * self.tc / self.lc * pos(d - self.flag))
        for b, m, u, q, lm, x1, L, G in self.experiments:
            y -= m * min(self.H, pos(d - self.A - b))
        return self.base + y

    def final_label(self):
        omitted = self.Y + self.c * (1 + self.tc) * (1 - self.lc) + self.w / (1 - self.rho)
        tail = self.Y + self.c * 2 * self.tc / self.lc * (1 - self.lc) + self.w / (1 - self.rho)
        f = self.r / 3 - 2 * self.w * self.tw / 3
        cover = self.c * self.ac + self.w * self.aw - self.r / 2 + sum(e[1] * e[6] for e in self.experiments)
        require(omitted > 0 and tail > 0 and f > 0 and cover > 0, "final label signs")
        require(self.Bt < self.Bc and self.Ht + self.a == self.P, "Bt < Bc and Ht + a == P")
        ends = {Q(0), self.flag, self.Xi}
        for b in self.scales[:-1]:
            ends.update((self.A + b, self.A + b + self.H))
        require(self.high(max(ends) + 1) - self.high(max(ends)) == tail, "high tail slope")
        value, arg = min((self.high(d), d) for d in ends)
        require(value > self.margin > 0, "high excess > margin")
        print(f"Final label passed ({len(ends)} knots): min high excess = {display(value)} at d = {display(arg)}, f = {display(f)}")
        print("Base, Y, Bt, Bc:", *(display(x) for x in (self.base, self.Y, self.Bt, self.Bc)))
        return value

    def by_label(self, i):
        upper = self.experiments[i:]
        earlier = self.experiments[:i]
        h = self.A + self.scales[i - 1] - self.s / 2 if i else self.H
        linear = self.c * (1 + self.tc / 3) + self.w * (1 + self.tw / 3) + sum(e[1] for e in upper)
        cost = (self.c * (1 + self.tc) + self.w * (1 + self.tw)) * self.s + sum(e[1] * e[0] for e in upper)
        cost -= h * sum(e[1] for e in earlier)
        slope = self.c * (1 + self.tc) + self.w * (1 + self.tw) * (1 - self.uw) + sum(e[1] * (1 - e[2]) for e in upper)
        cover = self.c * self.ac + self.w * self.aw + sum(e[1] * (e[6] - e[2]) for e in upper)
        cover += sum(e[1] * e[6] for e in earlier)
        pivot = self.c * (1 + self.tc) * self.lc + sum(e[1] * (1 - e[3]) * e[4] for e in upper)
        coeff = sum(e[1] * (1 - e[6]) for e in earlier)
        return h, linear, cost, slope, cover, pivot, coeff

    def low(self, i, B, g, d):
        h, linear, cost, slope, cover, pivot, coeff = self.by_label(i)
        value = linear * B - cost - slope * g + cover * pos(3 * self.A + 3 * g - 2 * B) - pivot * pos(B - self.P)
        value += 2 * self.c * (1 + self.tc) * self.slope_bonus * pos(self.knot - B)
        value -= self.w * (1 + self.tw) * pos(self.lw * B - 2 * self.s)
        value += self.r * (self.Ht - pos(self.P + g - B)) - 2 * self.t + coeff * d
        for b, m, u, q, lm, x1, L, G in self.experiments[:i]:
            value -= m * min(h, pos(d - self.A - b))
        return value

    def capped(self, B):
        return min(self.clip + self.sigma * (B - self.Bmin), pos(2 * B / 3 - self.A))

    def labels(self):
        require(self.Bmin < self.knot < self.P < self.Bw < self.E and self.Xi < self.Bmin, "knot ordering")
        count = 0
        least = []
        for i in range(len(self.scales)):
            h, linear, cost, slope, cover, pivot, coeff = self.by_label(i)
            require(0 < slope and 0 < 3 * cover - slope - self.r, f"label {i} slope/cover")
            ends = [self.A + b + h for b in self.scales[:i]]
            require(all(self.E < z for z in ends), f"label {i} ends > E")
            values = [(self.low(i, B, self.capped(B), d), B, d)
                      for B in (self.Bmin, self.knot, self.P, self.Bw, self.E)
                      for d in ((0, B) if i else (0,))]
            ray = linear - slope * self.sigma - pivot - self.w * (1 + self.tw) * self.lw
            require(self.low(i, self.E + 1, self.capped(self.E + 1), 0)
                    - self.low(i, self.E, self.capped(self.E), 0) == ray, f"label {i} ray")
            require(ray > 0 and ray + coeff > 0, f"label {i} ray positivity")
            values.extend((self.low(i, B, self.capped(B), B), B, B) for B in ends)
            count += len(values)
            value, B_min, d_min = min(values)
            require(value > self.margin > 0, f"label {i} excess <= margin")
            least.append(value)
        print(f"All {len(self.scales)} labels passed ({count} exact knot tests). Least low excess = {display(min(least))}")
        return min(least), count

    def interval(self):
        R0, R, lo, hi = map(Q, ("1.2", "1.7", "1.6", "1.61"))
        require(1 - self.A / 2 < self.nu < Q(1, 2) and 1 < R0 < R < self.A and R + self.nu < 2, "interval R, nu")
        eta = 1 - 1 / self.t
        c0, c1 = 2 + eta / 8, 64 / eta
        require(2 < c0 < 3 < c1, "c0, c1")
        require(1 + eta / 4 < self.t < R and 3 - (1 + eta / 4) / self.t > 2 + 3 * eta / 4, "eta/t")
        require(3 * (1 - c0 / c1) > c0 and 1 - c0 / c1 > 1 - 3 * eta / 64, "c0/c1")
        require((2 + 3 * eta / 4) * (1 - 3 * eta / 64) - c0 == eta * (136 - 9 * eta) / 256 > 0, "interval transfer")
        v, dr, d, eps = Q(1), Q(".15"), Q("1.3"), Q(".01")
        require(v + 2 * self.nu < lo < hi < R and 0 < eps < dr and self.nu < dr, "lo, hi")
        require(v + dr < lo - 2 * self.nu and v + dr < d < lo - self.nu, "d")
        require(v + 3 * dr + 3 * eps == Q("1.48") < R and 2 + self.A + Q(1, 4) < 6, "3*dr")
        limit = 1 / (2 + self.A)
        lewis = Q(10000, 37109)
        require(limit > lewis > Q(125, 464), "strictly beats ZachL111 10000/37109")
        print(f"Interval transfer passed. Exact threshold = {limit} = {display(limit)} > 10000/37109 = {display(lewis)}")
        print(f"Strict improvement over ZachL111 (10000/37109): +{limit - lewis} (+{display(limit - lewis)})")
        return limit

    def controls(self, raw_data):
        # 1. Structural negative controls (matching conditional-columns/verify.py)
        require(self.Y < 0, "control Y < 0")
        require(self.Y + self.c * 2 * self.tc / self.lc * (1 - self.lc) < 0, "control Y+c*... < 0")
        require(self.r / 4 < 2 * self.w * self.tw / 3, "control r/4 < 2*w*tw/3")
        require(self.rho + (1 - self.rho) / 300 > Q(1, 9), "control rho+1/300 > 1/9")
        no_bonus = self.low(0, self.Bmin, 0, 0) - 2 * self.c * (1 + self.tc) * self.slope_bonus * (self.knot - self.Bmin)
        require(no_bonus < 0, "control no_bonus < 0")
        old = (self.A + self.cap - self.sigma * self.Bmin) / (Q(2, 3) - self.sigma)
        require(self.low(0, old, 2 * old / 3 - self.A, 0) < 0, "control old E < 0")
        i_last = len(self.experiments)
        h_last = self.by_label(i_last)[0]
        require(self.low(i_last, self.P, 0, h_last + self.A + self.scales[i_last - 1]) < 0, "control last label < 0")
        require(2 * (self.x2 - Q(".000002")) - self.l2 * self.t < 2 * self.nu, "control x2 tight")

        # 2. Adversarial mutation rejection controls
        def reject(name, mut):
            d2 = json.loads(json.dumps(raw_data))
            mut(d2)
            try:
                c2 = Certificate(d2)
                c2.parameters(); c2.support(); c2.columns(); c2.final_label(); c2.labels(); c2.interval()
            except ValueError:
                print("Rejected:", name)
                return
            raise ValueError("negative control accepted: " + name)

        reject("A lowered by 1e-5 without re-solving", lambda d: d.__setitem__('A', str(Q(d['A']) - Q(1, 10**5))))
        reject("c increased by 1e-4 (breaks r/balance)", lambda d: d.__setitem__('c', str(Q(d['c']) + Q(1, 10**4))))
        reject("rho raised above Bc=Bt barrier", lambda d: d.__setitem__('rho', str(Q(d['rho']) + Q(1, 10**5))))
        reject("first experiment u overstated above G<L", lambda d: d['rows'][0].__setitem__(2, str(Q(d['rows'][0][2]) + Q(1, 100))))
        print("All 12 structural & adversarial negative controls passed.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--witness', type=Path, default=HERE / 'witness_1_710815_K82.json')
    p.add_argument('--controls', action='store_true')
    args = p.parse_args()
    blob = args.witness.read_bytes()
    print("Witness file:", args.witness.name)
    print("Witness SHA-256:", hashlib.sha256(blob).hexdigest())
    raw = json.loads(blob)
    cert = Certificate(raw)
    cert.parameters()
    cert.support()
    cert.columns()
    cert.final_label()
    cert.labels()
    cert.interval()
    if args.controls:
        cert.controls(raw)
    print(f"ALL EXACT FRACTION CHECKS PASSED AT A = {cert.A} (limit = {1 / (2 + cert.A)}).")


if __name__ == '__main__':
    main()
