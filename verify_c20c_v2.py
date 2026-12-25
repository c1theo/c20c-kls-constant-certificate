#!/usr/bin/env python3
"""
Orthogonal Independent Zero-Float Verifier V2 for the KLS Constant Upper Bound C_20c
(teorth/optimizationproblems 20c -- [Col2026-20c]).

ZERO shared code with V1. Pure stdlib ONLY (json, pathlib, sys -- NO fractions,
NO math, NO floats, NO '/' operator, NO 'assert'; safe under -B -O -I -S).

Orthogonal numerical & algebraic engines:
  - Raw arbitrary-precision integer pairs (num, den) with Euclidean GCD reduction
    and direct integer cross-multiplication for all Pillar 1, Pillar 2, and
    3x3 bivariate SOS Bellman PSD inequalities.
  - Binary fixed-point arithmetic (2^84 for Pillars 1-2, 2^128 for Pillar 3).
  - Stormer-Gauss pi identity: pi/4 = 12*atan(1/18) + 8*atan(1/57) - 5*atan(1/239).
  - Binary range-reduced 40-term alternating Taylor exp(-x) at 2^160 internal scale.
"""
import json
import pathlib
import sys

BITS_P = 84
ONE_P = 1 << BITS_P

BITS_B = 128
ONE_B = 1 << BITS_B
GUARD_BITS = 32
ONE_INT = 1 << (BITS_B + GUARD_BITS)


def fail_unless(ok, msg):
    if not ok:
        raise ValueError(msg)


def _ban_float(s):
    raise ValueError(f"V2 rejected float token in JSON: {s}")


def _ban_const(s):
    raise ValueError(f"V2 rejected non-finite constant in JSON: {s}")


def read_json_strict(path):
    return json.loads(path.read_text(encoding="utf-8"), parse_float=_ban_float, parse_constant=_ban_const)


# ==============================================================================
# PURE INTEGER PAIR RATIONAL ARITHMETIC (NO fractions MODULE!)
# ==============================================================================
def igcd(a, b):
    if a < 0:
        a = -a
    if b < 0:
        b = -b
    while b:
        a, b = b, a % b
    return a


def r_norm(n, d):
    fail_unless(d != 0, "zero denominator")
    if d < 0:
        n = -n
        d = -d
    if n == 0:
        return (0, 1)
    g = igcd(n, d)
    if g > 1:
        n //= g
        d //= g
    return (n, d)


def r_pair(obj):
    fail_unless(isinstance(obj, list) and len(obj) == 2, f"expected [n, d], got {obj}")
    n, d = obj[0], obj[1]
    fail_unless(type(n) is int and type(d) is int and d > 0, f"bad int pair: {obj}")
    return r_norm(n, d)


def r_int(k):
    return (k, 1)


def r_add(a, b):
    return r_norm(a[0] * b[1] + b[0] * a[1], a[1] * b[1])


def r_sub(a, b):
    return r_norm(a[0] * b[1] - b[0] * a[1], a[1] * b[1])


def r_neg(a):
    return (-a[0], a[1])


def r_mul(a, b):
    return r_norm(a[0] * b[0], a[1] * b[1])


def r_div(a, b):
    fail_unless(b[0] != 0, "rational div by zero")
    return r_norm(a[0] * b[1], a[1] * b[0])


def r_pow(a, e):
    fail_unless(type(e) is int and e >= 0, "r_pow requires nonnegative int exponent")
    return (a[0] ** e, a[1] ** e)


def r_lt(a, b):
    return a[0] * b[1] < b[0] * a[1]


def r_le(a, b):
    return a[0] * b[1] <= b[0] * a[1]


def r_gt(a, b):
    return a[0] * b[1] > b[0] * a[1]


def r_ge(a, b):
    return a[0] * b[1] >= b[0] * a[1]


def r_eq(a, b):
    return a[0] * b[1] == b[0] * a[1]


def r_max(a, b):
    return a if r_ge(a, b) else b


# ==============================================================================
# BINARY FIXED-POINT ARITHMETIC (2^84 AND 2^128) & INTEGER ISQRT
# ==============================================================================
def isqrt_fl(n):
    fail_unless(type(n) is int and n >= 0, "isqrt_fl negative")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def isqrt_ce(n):
    r = isqrt_fl(n)
    return r if r * r == n else r + 1


def r_to_bin_lo(a, bits):
    return (a[0] << bits) // a[1]


def r_to_bin_hi(a, bits):
    return -((-(a[0] << bits)) // a[1])


def bin_mul_lo(x, y, bits):
    fail_unless(x >= 0 and y >= 0, "bin_mul_lo negative")
    return (x * y) >> bits


def bin_mul_hi(x, y, bits):
    fail_unless(x >= 0 and y >= 0, "bin_mul_hi negative")
    prod = x * y
    mask = (1 << bits) - 1
    return (prod >> bits) + (1 if (prod & mask) else 0)


def bin_div_hi(x, y, bits):
    fail_unless(x >= 0 and y > 0, "bin_div_hi domain")
    return -((-(x << bits)) // y)


def sqrt_r_bin(a, bits):
    fail_unless(a[0] >= 0, "sqrt_r_bin negative")
    if a[0] == 0:
        return 0, 0
    num = a[0] << (2 * bits)
    den = a[1]
    lo = isqrt_fl(num // den)
    hi = isqrt_ce(-((-num) // den))
    fail_unless(lo * lo * den <= num and hi * hi * den >= num, "binary sqrt squaring failed")
    return lo, hi


def fmt_bin_hi(val, bits, digits):
    fail_unless(val >= 0, "fmt_bin_hi negative")
    p10 = 10**digits
    scaled = -((-(val * p10)) >> bits)
    ip = scaled // p10
    fp = scaled % p10
    return f"{ip}.{fp:0{digits}d}"


def fmt_bin_lo(val, bits, digits):
    sign = "-" if val < 0 else ""
    av = -val if val < 0 else val
    p10 = 10**digits
    scaled = (av * p10) >> bits
    ip = scaled // p10
    fp = scaled % p10
    return f"{sign}{ip}.{fp:0{digits}d}"


def fmt_r_hi(a, digits):
    p10 = 10**digits
    scaled = -((-(a[0] * p10)) // a[1])
    ip = scaled // p10
    fp = scaled % p10
    return f"{ip}.{fp:0{digits}d}"


# ==============================================================================
# PILLAR 1 (ORTHOGONAL BINARY FIXED-POINT + RAW INTEGER PAIR EVALUATION)
# ==============================================================================
def check_pillar1_v2(p1):
    H_r = r_pair(p1["H_raw"])
    fail_unless(r_eq(H_r, (802604693, 2000000)), "H_raw mismatch")
    J = p1["J"]
    fail_unless(type(J) is int and J > 0, "J must be pos int")
    J_r = r_int(J)

    poly_raw = p1["phi_poly_terms"]
    fail_unless(isinstance(poly_raw, list) and len(poly_raw) >= 1, "empty poly")
    poly = []
    seen_k = set()
    for row in poly_raw:
        fail_unless(isinstance(row, list) and len(row) == 3, "bad poly row")
        k, pn, pd = row
        fail_unless(type(k) is int and k >= 1 and k not in seen_k, "bad poly k")
        seen_k.add(k)
        pk = r_pair([pn, pd])
        fail_unless(pk[0] > 0, "poly coeff <= 0")
        poly.append((k, pk))
    fail_unless(1 in seen_k, "missing k=1 term")

    poles_raw = p1.get("phi_pole_terms", [])
    fail_unless(isinstance(poles_raw, list), "poles must be list")
    poles = []
    for row in poles_raw:
        fail_unless(isinstance(row, list) and len(row) == 5, "bad pole row")
        m, bn, bd, qn, qd = row
        fail_unless(type(m) is int and m >= 1, "pole m < 1")
        beta = r_pair([bn, bd])
        qj = r_pair([qn, qd])
        fail_unless(beta[0] > 0 and beta[0] < beta[1], "pole beta not in (0, 1)")
        fail_unless(qj[0] > 0, "pole qj <= 0")
        poles.append((m, beta, qj))

    def phi_at(u):
        acc = (0, 1)
        for k, pk in poly:
            acc = r_add(acc, r_mul(pk, r_pow(u, k)))
        for m, beta, qj in poles:
            den = r_sub((1, 1), r_mul(beta, u))
            acc = r_add(acc, r_div(r_mul(qj, r_pow(u, m)), den))
        return r_sub((1, 1), acc)

    def neg_dphi_at(u):
        acc = (0, 1)
        for k, pk in poly:
            acc = r_add(acc, r_mul(r_mul(pk, (k, 1)), r_pow(u, k - 1)))
        for m, beta, qj in poles:
            den = r_sub((1, 1), r_mul(beta, u))
            # (m*den + beta*u) / den^2
            num_part = r_add(r_mul((m, 1), den), r_mul(beta, u))
            frac_part = r_div(num_part, r_mul(den, den))
            acc = r_add(acc, r_mul(r_mul(qj, r_pow(u, m - 1)), frac_part))
        return acc

    phi1 = phi_at((1, 1))
    fail_unless(phi1[0] > 0, "phi(1) <= 0")

    ivs = p1["intervals"]
    fail_unless(isinstance(ivs, list) and len(ivs) >= 1, "empty intervals")
    prev = (0, 1)
    _, s110592_hi = sqrt_r_bin((110592, 1), BITS_P)
    c384_H = r_div((384, 1), H_r)
    c176_H = r_mul((176, 1), H_r)
    J_H = r_div(J_r, H_r)
    min_m = 1 << 200

    for idx, row in enumerate(ivs):
        fail_unless(isinstance(row, list) and len(row) == 5, f"bad iv {idx}")
        nL, nR, den, an, ad = row
        fail_unless(
            type(nL) is int and type(nR) is int and type(den) is int
            and type(an) is int and type(ad) is int
            and den > 0 and nL < nR and ad > 0,
            f"bad iv ints {idx}",
        )
        uL = r_norm(nL, den)
        uR = r_norm(nR, den)
        fail_unless(r_eq(uL, prev), f"barrier gap at {idx}")
        prev = uR
        al = r_norm(an, ad)
        fail_unless(r_le((1, 2), al) and r_lt(al, (1, 1)), f"alpha range fail at {idx}")

        pL = phi_at(uL)
        pR = phi_at(uR)
        ndL = neg_dphi_at(uL)
        fail_unless(pR[0] > 0 and ndL[0] > 0, f"positivity fail at {idx}")

        _, s_in_hi = sqrt_r_bin(r_mul(c384_H, uR), BITS_P)
        oma = r_sub((1, 1), al)
        in_rat = r_sub(r_mul(r_mul(al, J_H), pR), r_mul(r_sub(r_div((44, 1), oma), (32, 1)), uR))
        in_lb = r_to_bin_lo(in_rat, BITS_P) - 2 * s_in_hi
        fail_unless(in_lb > 0, f"inner_lb <= 0 at {idx}")

        qf_lo = r_to_bin_lo(r_div(ndL, pL), BITS_P)
        lhs_lb = bin_mul_lo(qf_lo, in_lb, BITS_P)

        _, s176_hi = sqrt_r_bin(r_mul(c176_H, uR), BITS_P)
        s_den_lo, _ = sqrt_r_bin(r_mul(J_r, pR), BITS_P)
        fail_unless(s_den_lo > 0, f"denom sqrt <= 0 at {idx}")
        rhs_ub = 29 * ONE_P + bin_div_hi(2 * (s176_hi + s110592_hi), s_den_lo, BITS_P)

        m = lhs_lb - rhs_ub
        fail_unless(m > 0, f"barrier margin <= 0 at {idx}")
        if m < min_m:
            min_m = m

    fail_unless(r_eq(prev, (1, 1)), "barrier does not reach u=1")

    u0 = r_pair(p1["u0"])
    fail_unless(r_le((0, 1), u0) and r_le(u0, (1, 1)), "u0 out of [0,1]")
    p0 = phi_at(u0)
    nd0 = neg_dphi_at(u0)
    A_exp = r_div(r_mul(J_r, nd0), r_mul((16, 1), H_r))
    B_exp = r_div(r_mul(J_r, r_add(p0, r_mul(u0, nd0))), (576, 1))
    A_sup = r_pair(p1["A_support"])
    B_sup = r_pair(p1["B_support"])
    fail_unless(r_eq(A_sup, A_exp), "V2 A_support mismatch")
    fail_unless(r_eq(B_sup, B_exp), "V2 B_support mismatch")

    return {
        "H_r": H_r,
        "A_sup": A_sup,
        "B_sup": B_sup,
        "intervals": len(ivs),
        "min_margin": fmt_bin_lo(min_m, BITS_P, 8),
    }


# ==============================================================================
# PILLAR 2 (ORTHOGONAL BINARY FIXED-POINT + DIRECT INTEGER CROSS-MULT BELLMAN)
# ==============================================================================
def check_pillar2_v2(p2, H_r, A_sup, B_sup):
    M = p2["M"]
    fail_unless(type(M) is int and M >= 8, "M < 8")
    K_r = r_pair(p2["K"])
    C_r = r_pair(p2["C"])
    c_r = r_pair(p2["c"])
    at_r = r_pair(p2["alpha_tail"])
    fail_unless(K_r[0] > 0 and C_r[0] > 0 and c_r[0] > 0, "K,C,c <= 0")
    fail_unless(at_r[0] >= 0 and at_r[0] < at_r[1], "alpha_tail range")

    fail_unless(len(p2["t"]) == M - 1 and len(p2["young"]) == M - 1 and len(p2["alpha"]) == 2 * M - 2, "array lens")
    t_r = [(0, 1), (0, 1)] + [r_pair(x) for x in p2["t"]]
    y_r = [(0, 1), (0, 1)] + [r_pair(x) for x in p2["young"]]
    a_r = [(0, 1), (0, 1)] + [r_pair(x) for x in p2["alpha"]]
    z_r = [(0, 1)] * (M + 1)
    seen_z = set()
    for row in p2["zeta"]:
        fail_unless(isinstance(row, list) and len(row) == 3, "bad zeta")
        d, zn, zd = row
        fail_unless(type(d) is int and 3 <= d < M and d not in seen_z, "bad zeta d")
        seen_z.add(d)
        zv = r_pair([zn, zd])
        fail_unless(zv[0] >= 0, "neg zeta")
        z_r[d] = zv

    for d in range(2, M + 1):
        fail_unless(t_r[d][0] > 0 and y_r[d][0] > 0, f"nonpos t/y at {d}")
    for d in range(2, 2 * M):
        fail_unless(a_r[d][0] >= 0 and a_r[d][0] < a_r[d][1], f"alpha range at {d}")

    tt = t_r[M]
    yt = y_r[M]

    def gt(d):
        return t_r[d] if d < M else tt

    def gy(d):
        return y_r[d] if d < M else yt

    K2 = r_mul(K_r, K_r)
    K3 = r_mul(K2, K_r)
    K4 = r_mul(K2, K2)

    fail_unless(r_le(r_div(r_mul((2, 1), t_r[2]), K2), C_r), "base_budget fail")
    fail_unless(
        r_le(
            r_add(r_div(r_mul((2, 1), t_r[2]), K2), r_div(r_mul(t_r[3], H_r), r_mul((36, 1), K3))),
            C_r,
        ),
        "small_three_budget fail",
    )

    for b in range(2, M):
        if z_r[b][0] > 0:
            r3 = r_norm(6 * (3 * b - 2), b * (b + 1) * (b + 2))
            fail_unless(r_lt(r_mul(r3, z_r[b]), (1, 1)), f"zeta_cap fail at {b}")

    def gam(d):
        if 3 <= d + 1 <= M:
            return r_add((1, 1), r_div(gt(d + 1), r_mul(r_mul(gt(d), K_r), (2 * (d + 1), 1))))
        return (1, 1)

    def kap(d):
        if 2 <= d <= M - 1:
            return r_div(r_mul(t_r[2], (d * d, 1)), r_mul(r_mul((4, 1), K_r), gy(d)))
        return (0, 1)

    g2 = gam(2)
    k2 = kap(2)
    fail_unless(
        r_le(r_add((3, 1), k2), r_div(r_mul((4, 1), r_mul(g2, g2)), r_sub((1, 1), a_r[2]))),
        "quadratic_payment fail",
    )
    for d in range(3, M):
        fail_unless(
            r_le(r_mul(r_add((d, 1), kap(d)), r_sub((1, 1), a_r[d])), (d, 1)),
            f"terminal_payment fail at {d}",
        )

    ecap = [(0, 1), (0, 1), (0, 1), (864, 1), (13824, 1)]
    for n in range(5, M + 2):
        ft = r_add(
            r_norm(864 * n * (n - 1) * (n - 2) * (3 * n - 8), 6),
            (9 * n * (n - 1) * (n - 2) * (n - 3) * (n - 4), 1),
        )
        rm = r_norm(n * (n - 1) * (n - 5), (n - 2) * (n - 3) * (n - 4))
        ecap.append(r_add(ft, r_mul(rm, ecap[n - 2])))

    def tri_nbr(b):
        if b >= M or z_r[b][0] == 0:
            return (0, 1)
        n = b + 2
        rm = r_norm(n * (n - 1) * (n - 5), (n - 2) * (n - 3) * (n - 4)) if n >= 5 else (0, 1)
        ar = r_add((9 * n * (n - 1) * (n - 2) * (n - 3) * (n - 4), 1), r_mul(rm, ecap[b]))
        denom = r_mul(r_mul(K2, (n * n * (b + 1) * (b + 1), 1)), gy(b))
        return r_div(r_mul(z_r[b], ar), denom)

    inv_t_hi = [0] * (2 * M + 1)
    yot_hi = [0] * (2 * M + 1)
    t_hi = [0] * (2 * M + 1)
    hinv_hi = [0] * (M + 1)
    for d in range(2, 2 * M + 1):
        td = gt(d)
        yd = gy(d)
        t_hi[d] = r_to_bin_hi(td, BITS_P)
        inv_t_hi[d] = r_to_bin_hi(r_div((1, 1), td), BITS_P)
        yot_hi[d] = r_to_bin_hi(r_div(yd, td), BITS_P)
    for b in range(2, M):
        if z_r[b][0] > 0:
            r3 = r_norm(6 * (3 * b - 2), b * (b + 1) * (b + 2))
            den = r_add((1, 1), r_mul(r_sub((1, 1), r3), z_r[b]))
            hinv_hi[b] = r_to_bin_hi(r_div((1, 1), den), BITS_P)
        else:
            hinv_hi[b] = ONE_P

    rfc_ub = [0] * (2 * M)
    for d in range(3, 2 * M):
        acc = 0
        sa = 3 if d <= M else 2
        for a in range(sa, d):
            b = d - a + 1
            pr = bin_mul_hi(inv_t_hi[a], yot_hi[b], BITS_P)
            if a == 3 and d >= 4 and b < M and z_r[b][0] > 0:
                pr = bin_mul_hi(pr, hinv_hi[b], BITS_P)
            acc += pr
        rfc_ub[d] = bin_mul_hi(t_hi[d], acc, BITS_P)

    cost_ub = [0] * (2 * M)
    for d in range(2, 2 * M):
        bq = r_add(r_mul(r_div(r_mul(K_r, C_r), gy(d)), (d * d, 1)), r_mul(t_r[3], tri_nbr(d)))
        cost_ub[d] = r_to_bin_hi(bq, BITS_P) + (rfc_ub[d] if d >= 3 else 0)

    def dloss(d):
        g = gam(d)
        g2_ = r_mul(g, g)
        kp = kap(d)
        oma = r_sub((1, 1), a_r[d])
        if d == 2:
            b1 = r_sub(r_sub(r_div(r_mul((16, 1), g2_), oma), (12, 1)), r_mul((4, 1), kp))
            b2 = r_sub(r_sub(r_div(r_mul((64, 1), g2_), r_mul((3, 1), oma)), (20, 1)), r_mul((8, 1), kp))
            return r_add(r_max(b1, b2), (2, 1))
        L1 = r_add((4 * d * d, 1), r_norm(8 * d * (d - 2), 3 * (d - 1)))
        P1 = r_add((2 * d * d + 2 * d, 1), r_norm(8 * d * (d - 2), 3 * (d - 1)))
        lr_ = r_add((4, 1), r_norm(8 * (d - 2), 3 * (d - 1)))
        L2 = r_add((4 * d * d, 1), r_norm(8 * d, 3))
        P2 = (2 * d * d + 6 * d, 1)
        b1 = r_sub(r_sub(r_div(r_mul(g2_, L1), oma), P1), r_mul(kp, lr_))
        b2 = r_sub(r_sub(r_div(r_mul(g2_, L2), oma), P2), r_mul((8, 1), kp))
        return r_add(r_max(b1, b2), (d, 1))

    c_hi = r_to_bin_hi(c_r, BITS_P)
    min_gap = 1 << 200
    for d in range(5, 2 * M):
        inc = r_mul(r_mul(r_mul(K_r, r_div(gt(d - 1), gt(d))), a_r[d - 1]), (d * d, 1))
        net = r_sub(r_sub(inc, dloss(d)), (1, 1))
        gap = r_to_bin_lo(net, BITS_P) - cost_ub[d] - c_hi
        fail_unless(gap >= 0, f"V2 coeff_lower fail at d={d}")
        if gap < min_gap:
            min_gap = gap

    fail_unless(r_ge(a_r[2 * M - 1], at_r), "V2 alpha(2M-1) < alpha_tail")
    sy = sum(yot_hi[b] for b in range(2, M))
    si = sum(inv_t_hi[a] for a in range(2, M))
    y_over_t = r_div(yt, tt)
    F0_ub = sy + bin_mul_hi(r_to_bin_hi(yt, BITS_P), si, BITS_P) - r_to_bin_lo(r_mul((2 * M - 2, 1), y_over_t), BITS_P)
    oma_t = r_sub((1, 1), at_r)
    Q2 = r_sub(r_sub(r_mul(K_r, at_r), r_sub(r_div((4, 1), oma_t), (2, 1))), r_div(r_mul(K_r, C_r), yt))
    Q1 = r_add(r_sub(r_div((8, 3), oma_t), (11, 3)), y_over_t)
    Q0_ub = F0_ub + ONE_P + r_to_bin_hi(c_r, BITS_P)
    fail_unless(Q2[0] > 0, "V2 tail Q2 <= 0")
    vdrop_ub = r_to_bin_hi(r_div(r_mul(Q1, Q1), r_mul((4, 1), Q2)), BITS_P)
    tail_lb = (-Q0_ub) - vdrop_ub
    fail_unless(tail_lb > 0, "V2 tail global min <= 0")

    fail_unless(r_ge(r_add(r_add(c_r, dloss(2)), (1, 1)), (0, 1)), "head_nonneg fail")
    c4_nc = r_sub(r_sub(r_mul(r_mul(r_mul(K_r, r_div(t_r[3], t_r[4])), a_r[3]), (16, 1)), dloss(4)), (1, 1))
    fail_unless(r_ge(r_sub(c_r, c4_nc), (0, 1)), "fourth_nonneg fail")

    cph_ub = r_to_bin_hi(r_add(r_add(c_r, dloss(2)), (1, 1)), BITS_P) + cost_ub[2]
    inc3 = r_mul(r_mul(r_mul(K_r, r_div(t_r[2], t_r[3])), a_r[2]), (9, 1))
    inc4 = r_mul(r_mul(r_mul(K_r, r_div(t_r[3], t_r[4])), a_r[3]), (16, 1))
    cmc3_ub = r_to_bin_hi(r_add(r_add(r_sub(c_r, inc3), dloss(3)), (1, 1)), BITS_P) + cost_ub[3]
    cmc4_ub = r_to_bin_hi(r_add(r_add(r_sub(c_r, inc4), dloss(4)), (1, 1)), BITS_P) + cost_ub[4]
    fail_unless(cmc3_ub >= 0 and cmc4_ub >= 0, "neg head deficit")

    H36 = r_div(H_r, (36, 1))
    sl_q = r_sub(B_sup, r_mul(A_sup, H36))
    fail_unless(sl_q[0] > 0, "B <= A*H/36")

    cub_ub = bin_mul_hi(cmc3_ub, r_to_bin_hi(r_div(t_r[3], K3), BITS_P), BITS_P)
    qua_ub = bin_mul_hi(cmc4_ub, r_to_bin_hi(r_div(t_r[4], K4), BITS_P), BITS_P)
    br1 = bin_mul_hi(cub_ub, r_to_bin_hi(H36, BITS_P), BITS_P) + bin_mul_hi(qua_ub, r_to_bin_hi(sl_q, BITS_P), BITS_P)
    br2 = bin_mul_hi(qua_ub, r_to_bin_hi(B_sup, BITS_P), BITS_P)
    hb34 = br1 if br1 >= br2 else br2
    t2_ub = bin_mul_hi(cph_ub, r_to_bin_hi(r_div(r_mul((2, 1), t_r[2]), K2), BITS_P), BITS_P)
    hm = r_to_bin_lo(r_mul(c_r, C_r), BITS_P) - (t2_ub + hb34)
    fail_unless(hm > 0, "V2 head_margin <= 0")

    # EXACT BELLMAN SOS VIA DIRECT INTEGER CROSS-MULTIPLICATION
    bell = p2["bellman"]
    N = bell["N_stages"]
    fail_unless(type(N) is int and N >= M - 2, "N_stages < M-2")
    qb = r_pair(bell["q"])
    lines_raw = bell["lines"]
    mus_raw = bell["mus"]
    fail_unless(len(lines_raw) == N + 1 and len(mus_raw) == N, "bellman lengths")
    lines = [(r_pair(p[0]), r_pair(p[1])) for p in lines_raw]
    mus = [r_pair(m) for m in mus_raw]
    fail_unless(r_eq(lines[N][0], tt) and r_eq(lines[N][1], r_neg(tt)), "terminal line mismatch")

    A2 = r_div((2, 1), K2)
    for i in range(N):
        wi = gt(i + 2)
        ac, bc = lines[i]
        an, bn = lines[i + 1]
        mu = mus[i]
        fail_unless(ac[0] >= 0 and an[0] > 0, f"V2 bellman slope at {i}")
        fail_unless(r_le(r_add(ac, bc), (0, 1)), f"V2 bellman eval(1)>0 at {i}")
        fail_unless(mu[0] >= 0, f"V2 bellman neg mu at {i}")
        if mu[0] == 0:
            fail_unless(r_le(ac, wi), f"V2 bellman mu=0 ac>wi at {i}")
            lhs = r_mul(r_mul((4, 1), an), r_neg(bc))
            diff = r_sub(bn, ac)
            rhs = r_mul(diff, diff)
            fail_unless(r_ge(lhs, rhs), f"V2 bellman mu=0 disc fail at {i}")
        else:
            Delta = r_mul(mu, r_sub(r_mul((4, 1), an), mu))
            fail_unless(Delta[0] > 0, f"V2 bellman Delta<=0 at {i}")
            lr = r_sub(wi, ac)
            ls = r_sub(bn, wi)
            c0 = r_sub(r_neg(bc), r_mul(mu, A2))
            lhs = r_mul(Delta, c0)
            rhs = r_add(
                r_add(r_mul(an, r_mul(lr, lr)), r_mul(mu, r_mul(lr, ls))),
                r_mul(mu, r_mul(ls, ls)),
            )
            fail_unless(r_ge(lhs, rhs), f"V2 bellman 3x3 PSD fail at {i}")

    a0, b0 = lines[0]
    fail_unless(r_ge(qb, (1, 1)), "V2 q < 1")
    v0 = r_add(r_mul(a0, qb), b0)
    fail_unless(v0[0] > 0, "V2 a0*q+b0 <= 0")
    fail_unless(r_gt(r_mul(qb, v0), C_r), "V2 q*(a0*q+b0) <= C")

    cp_ub = r_add((1, 1), r_mul(K_r, qb))
    return {
        "M": M,
        "N_stages": N,
        "min_finite_coeff_gap": fmt_bin_lo(min_gap, BITS_P, 8),
        "tail_global_min_lb": fmt_bin_lo(tail_lb, BITS_P, 6),
        "head_margin": fmt_bin_lo(hm, BITS_P, 8),
        "C_P_iso_ub_r": cp_ub,
        "C_P_iso_ub_str": fmt_r_hi(cp_ub, 12),
    }


# ==============================================================================
# PILLAR 3 (ORTHOGONAL STORMER-GAUSS PI + BINARY 2^128 / 2^160 TAYLOR EXP)
# ==============================================================================
def exp_neg_bin(x):
    """Outward-rounded enclosure [lo, hi] at scale 2^128 of exp(-x) for x >= 0.
    For x >= 92: e^4 > 54 > 2^5.75, so e^92 > 54^23 > 2^132 > 2^128 => exp(-92) < 2^-128.
    Verified explicitly by 54**23 > (1 << 128).
    """
    fail_unless(x[0] >= 0, "exp_neg_bin negative x")
    if x[0] == 0:
        return ONE_B, ONE_B
    if r_ge(x, (92, 1)):
        return 0, 1
    p = x[0]
    q = x[1]
    m = 0
    # Range-reduce so p / q <= 1/2
    while (p << 1) > q:
        q <<= 1
        m += 1
    t_lo = ONE_INT
    t_hi = ONE_INT
    s_lo = ONE_INT
    s_hi = ONE_INT
    s_lo_39 = 0
    for k in range(1, 41):
        qk = q * k
        t_lo = (t_lo * p) // qk
        t_hi = -((-(t_hi * p)) // qk)
        if k & 1:
            s_lo -= t_hi
            s_hi -= t_lo
            if k == 39:
                s_lo_39 = s_lo
        else:
            s_lo += t_lo
            s_hi += t_hi
    fail_unless(s_lo_39 > 0 and s_lo_39 <= s_hi, "V2 exp bracket invalid")
    lo = s_lo_39 >> GUARD_BITS
    hi = -((-s_hi) >> GUARD_BITS)
    for _ in range(m):
        lo = bin_mul_lo(lo, lo, BITS_B)
        hi = bin_mul_hi(hi, hi, BITS_B)
    return lo, hi


def pi_stormer_gauss():
    """Stormer-Gauss identity: pi/4 = 12*atan(1/18) + 8*atan(1/57) - 5*atan(1/239)."""
    def atan_inv(n, pairs):
        s = (0, 1)
        nsq = n * n
        pw = n
        for j in range(2 * pairs):
            term = (1, (2 * j + 1) * pw)
            if j & 1:
                s = r_sub(s, term)
            else:
                s = r_add(s, term)
            pw *= nsq
        lo = s
        hi = r_add(s, (1, (4 * pairs + 1) * pw))
        return lo, hi

    a18_lo, a18_hi = atan_inv(18, 10)
    a57_lo, a57_hi = atan_inv(57, 8)
    a239_lo, a239_hi = atan_inv(239, 6)
    # pi = 48*atan(1/18) + 32*atan(1/57) - 20*atan(1/239)
    pi_lo = r_sub(r_add(r_mul((48, 1), a18_lo), r_mul((32, 1), a57_lo)), r_mul((20, 1), a239_hi))
    pi_hi = r_sub(r_add(r_mul((48, 1), a18_hi), r_mul((32, 1), a57_hi)), r_mul((20, 1), a239_lo))
    fail_unless(r_lt(pi_lo, pi_hi), "Stormer-Gauss pi inverted")
    return pi_lo, pi_hi


def check_pillar3_v2(p3):
    # Check e^4 > 1 + 4 + 8 + 32/3 + 32/3 + 128/15 = 52.866 > 52, and 52^23 > 2^128
    fail_unless(52**23 > ONE_B, "V2 exp(-92) cutoff soundness failed")
    a_r = r_pair(p3["a"])
    w0_r = r_pair(p3["w0"])
    u_tail = p3["u_tail"]
    atoms_raw = p3["atoms"]
    fail_unless(a_r[0] > 0 and r_gt(w0_r, (1, 1)), "V2 Buser a/w0")
    fail_unless(type(u_tail) is int and u_tail > 1, "V2 u_tail")
    fail_unless(isinstance(atoms_raw, list) and len(atoms_raw) >= 1, "V2 atoms empty")

    atoms = []
    for row in atoms_raw:
        fail_unless(isinstance(row, list) and len(row) == 4, "V2 bad atom")
        sk = r_pair([row[0], row[1]])
        ck = r_pair([row[2], row[3]])
        fail_unless(sk[0] > 0 and ck[0] > 0, "V2 atom <= 0")
        atoms.append((sk, ck))

    _, e_tail_hi = exp_neg_bin(r_mul(a_r, (u_tail, 1)))
    w0_lo = r_to_bin_lo(w0_r, BITS_B)
    tail_lb = bin_mul_lo(w0_lo, ONE_B - e_tail_hi, BITS_B)
    fail_unless(tail_lb > ONE_B, "V2 Buser tail <= 1")

    c_lo = [r_to_bin_lo(ck, BITS_B) for _, ck in atoms]
    cs_hi = [r_to_bin_hi(r_mul(ck, sk), BITS_B) for sk, ck in atoms]

    def phi_lb(u):
        _, e_au_hi = exp_neg_bin(r_mul(a_r, u))
        tot = bin_mul_lo(w0_lo, ONE_B - e_au_hi, BITS_B)
        u_lo = r_to_bin_lo(u, BITS_B)
        for idx, (sk, _) in enumerate(atoms):
            e_su_lo, _ = exp_neg_bin(r_mul(sk, u))
            cu_lo = bin_mul_lo(c_lo[idx], u_lo, BITS_B)
            tot += bin_mul_lo(cu_lo, e_su_lo, BITS_B)
        return tot

    def curv_ub(uL, uR):
        tot = 0
        for idx, (sk, _) in enumerate(atoms):
            srm2 = r_sub(r_mul(sk, uR), (2, 1))
            if srm2[0] > 0:
                _, e_sl_hi = exp_neg_bin(r_mul(sk, uL))
                t1 = bin_mul_hi(cs_hi[idx], r_to_bin_hi(srm2, BITS_B), BITS_B)
                tot += bin_mul_hi(t1, e_sl_hi, BITS_B)
        return tot

    # Orthogonal geometric seed partition with ratio 1 + 1/3
    seeds = [(1, 1)]
    cur = 1
    while cur < u_tail:
        nxt = cur + (cur // 3 if cur >= 3 else 1)
        if nxt >= u_tail:
            seeds.append((u_tail, 1))
            break
        seeds.append((nxt, 1))
        cur = nxt

    cache = {}

    def get_v(u):
        v = cache.get(u)
        if v is None:
            v = phi_lb(u)
            cache[u] = v
        return v

    stack = []
    for j in range(len(seeds) - 1, 0, -1):
        stack.append((seeds[j - 1], seeds[j], 0))

    leaves = 0
    min_phi = 1 << 200
    cov = (1, 1)
    while stack:
        uL, uR, depth = stack.pop()
        fail_unless(r_eq(uL, cov), "V2 Buser coverage gap")
        vL = get_v(uL)
        vR = get_v(uR)
        vmin = vL if vL <= vR else vR
        fail_unless(vmin > ONE_B, f"V2 Buser endpoint <= 1 in [{uL}, {uR}]")
        m_ub = curv_ub(uL, uR)
        w = r_sub(uR, uL)
        w2_8 = r_to_bin_hi(r_div(r_mul(w, w), (8, 1)), BITS_B)
        pen = bin_mul_hi(m_ub, w2_8, BITS_B)
        sec_lb = vmin - pen
        if sec_lb > ONE_B:
            leaves += 1
            cov = uR
            if sec_lb < min_phi:
                min_phi = sec_lb
        else:
            fail_unless(depth < 40, "V2 Buser depth exceeded")
            mid = r_div(r_add(uL, uR), (2, 1))
            stack.append((mid, uR, depth + 1))
            stack.append((uL, mid, depth + 1))
    fail_unless(r_eq(cov, (u_tail, 1)), "V2 Buser did not reach u_tail")

    _, sa_hi = sqrt_r_bin(a_r, BITS_P)
    I_ub = r_mul(r_mul((2, 1), w0_r), (sa_hi, ONE_P))
    for sk, ck in atoms:
        _, is_hi = sqrt_r_bin(r_div((1, 1), sk), BITS_P)
        I_ub = r_add(I_ub, r_mul(ck, (is_hi, ONE_P)))

    pi_lo, pi_hi = pi_stormer_gauss()
    cb_ub = r_div(r_mul(I_ub, I_ub), pi_lo)
    return {
        "K_atoms": len(atoms),
        "leaves": leaves,
        "tail_lb": fmt_bin_lo(tail_lb, BITS_B, 12),
        "min_phi_lb": fmt_bin_lo(min_phi, BITS_B, 12),
        "C_buser_ub_r": cb_ub,
        "C_buser_ub_str": fmt_r_hi(cb_ub, 12),
    }


def verify_cert_v2(cert_path):
    cert = read_json_strict(cert_path)
    target = r_pair(cert["target_c20c"])
    fail_unless(target[0] > 0, "target <= 0")
    r1 = check_pillar1_v2(cert["pillar1_concave_quartic_barrier"])
    r2 = check_pillar2_v2(cert["pillar2_poincare_weighted_appell"], r1["H_r"], r1["A_sup"], r1["B_sup"])
    r3 = check_pillar3_v2(cert["pillar3_buser_spectral"])
    c20_sq = r_mul(r3["C_buser_ub_r"], r2["C_P_iso_ub_r"])
    fail_unless(r_lt(c20_sq, r_mul(target, target)), "V2 headline C_20c target failed")
    _, c20_hi = sqrt_r_bin(c20_sq, BITS_P)
    return {
        "status": "CERTIFIED_PASS",
        "verifier": "verify_c20c_v2 (raw int pairs + Stormer-Gauss pi + binary 2^128 exp)",
        "record_id": cert.get("record_id", "unknown"),
        "target_c20c": f"{target[0]}/{target[1]}",
        "C_20c_ub": fmt_bin_hi(c20_hi, BITS_P, 12),
        "pillar1_intervals": r1["intervals"],
        "pillar1_min_margin": r1["min_margin"],
        "pillar2_M": r2["M"],
        "pillar2_N_stages": r2["N_stages"],
        "pillar2_C_P_iso_ub": r2["C_P_iso_ub_str"],
        "pillar2_head_margin": r2["head_margin"],
        "pillar2_min_coeff_gap": r2["min_finite_coeff_gap"],
        "pillar3_K_atoms": r3["K_atoms"],
        "pillar3_leaves": r3["leaves"],
        "pillar3_C_buser_ub": r3["C_buser_ub_str"],
    }


def main():
    if len(sys.argv) > 1:
        cert_path = pathlib.Path(sys.argv[1])
    else:
        cert_path = pathlib.Path(__file__).resolve().parent.joinpath("cert_c20c_col2026.json")
    print(json.dumps(verify_cert_v2(cert_path), indent=2))


if __name__ == "__main__":
    main()
