#!/usr/bin/env python3
"""
Independent Zero-Float Verifier V1 for the KLS Constant Upper Bound C_20c
(teorth/optimizationproblems 20c -- [Col2026-20c]).

Pure stdlib ONLY (json, pathlib, sys, fractions). Zero floats, zero '/' (ast.Div),
zero 'assert' (safe under -B -O -I -S), strict integer-only JSON loader.
Uses Machin's pi identity and base-10 fixed-point (10^24 / 10^36) Taylor exp.

Verifies all three exact rational pillars end-to-end:
  1. Pillar 1: Concave rational-pole + polynomial cubic-to-quartic barrier
     discharging Zhao's Lean-verified ScalarVariableBarrierShape &
     RawCubicQuarticBarrier (H = 802604693/2000000) across u in [0, 1], Z in [0, 8].
  2. Pillar 2: Weighted Appell generator (finite head d = 2..2M-1 + exact infinite
     tail d >= 2M) + N-stage exact rational bivariate SOS quadratic-cap Bellman
     certificates (ExactQuadraticCapBellmanCertificates), certifying C_P^{iso}.
  3. Pillar 3: Spectral-weighted Bakry-Ledoux Buser transfer ([Iqb2026r] Prop. 4.1
     & Lemma 4.2), certifying Phi_w(u) > 1 on [1, inf) and C_buser = I(w)^2 / pi.
  4. Combined Headline Bound: C_20c <= sqrt(C_buser * C_P^{iso}) < target_c20c.
"""
import json
import pathlib
import sys
from fractions import Fraction as Q

SCALE_12 = 10**24
SCALE_B = 10**36
GUARD_B = 10**6
S_INT_B = SCALE_B * GUARD_B


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def _reject_float(token):
    raise ValueError(f"Forbidden floating-point literal in JSON certificate: {token}")


def _reject_constant(token):
    raise ValueError(f"Forbidden JSON constant in certificate: {token}")


def load_strict_json(path):
    raw = path.read_text(encoding="utf-8")
    return json.loads(raw, parse_float=_reject_float, parse_constant=_reject_constant)


def q_of(pair):
    require(isinstance(pair, list) and len(pair) == 2, f"bad rational pair: {pair}")
    n, d = pair[0], pair[1]
    require(
        type(n) is int and type(d) is int and d > 0,
        f"rational pair must be [int, pos_int]: {pair}",
    )
    return Q(n, d)


def q_div(a, b):
    require(b != 0, "rational division by zero")
    num = a.numerator * b.denominator
    den = a.denominator * b.numerator
    if den < 0:
        num = -num
        den = -den
    return Q(num, den)


def isqrt_floor(n):
    require(type(n) is int and n >= 0, "isqrt_floor negative input")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def isqrt_ceil(n):
    require(type(n) is int and n >= 0, "isqrt_ceil negative input")
    r = isqrt_floor(n)
    return r if r * r == n else r + 1


def q_to_fp_lo(x, scale):
    return (x.numerator * scale) // x.denominator


def q_to_fp_hi(x, scale):
    return -((-(x.numerator * scale)) // x.denominator)


def fp_mul_lo(a, b, scale):
    require(a >= 0 and b >= 0, "fp_mul_lo requires nonnegative inputs")
    return (a * b) // scale


def fp_mul_hi(a, b, scale):
    require(a >= 0 and b >= 0, "fp_mul_hi requires nonnegative inputs")
    return -((-(a * b)) // scale)


def fp_div_hi(a, b, scale):
    require(a >= 0 and b > 0, "fp_div_hi domain error")
    return -((-(a * scale)) // b)


def sqrt_q_enclosure(x, scale):
    require(x >= 0, "sqrt_q_enclosure negative input")
    if x == 0:
        return 0, 0
    num = x.numerator * scale * scale
    den = x.denominator
    lo = isqrt_floor(num // den)
    hi = isqrt_ceil(-((-num) // den))
    require(lo * lo * den <= num, "sqrt lower squaring check failed")
    require(hi * hi * den >= num, "sqrt upper squaring check failed")
    return lo, hi


def fmt_fp(val, scale, digits):
    sign = "-" if val < 0 else ""
    av = -val if val < 0 else val
    pow10 = 10**digits
    scaled = (av * pow10) // scale
    ip = scaled // pow10
    fp = scaled % pow10
    return f"{sign}{ip}.{fp:0{digits}d}"


def fmt_fp_hi(val, scale, digits):
    require(val >= 0, "fmt_fp_hi requires nonnegative input")
    pow10 = 10**digits
    scaled = -((-(val * pow10)) // scale)
    ip = scaled // pow10
    fp = scaled % pow10
    return f"{ip}.{fp:0{digits}d}"


def fmt_q(x, digits):
    scale = 10**digits
    return fmt_fp(q_to_fp_lo(x, scale), scale, digits)


def fmt_q_hi(x, digits):
    scale = 10**digits
    return fmt_fp_hi(q_to_fp_hi(x, scale), scale, digits)


# ==============================================================================
# PILLAR 1: CONCAVE RATIONAL-POLE + POLYNOMIAL CUBIC-TO-QUARTIC BARRIER
# ==============================================================================
def verify_pillar1(p1):
    H_raw = q_of(p1["H_raw"])
    require(
        H_raw == Q(802604693, 2000000),
        "H_raw must equal Zhao OriginalCubic4013023465 constant 802604693/2000000",
    )
    J_int = p1["J"]
    require(type(J_int) is int and J_int > 0, "J must be a positive integer")
    J_q = Q(J_int)

    terms_raw = p1["phi_poly_terms"]
    require(isinstance(terms_raw, list) and len(terms_raw) >= 1, "phi_poly_terms non-empty")
    poly_terms = []
    seen_pows = set()
    for row in terms_raw:
        require(isinstance(row, list) and len(row) == 3, "bad poly term")
        k, pn, pd = row[0], row[1], row[2]
        require(type(k) is int and k >= 1 and k not in seen_pows, f"bad poly degree {k}")
        require(type(pn) is int and type(pd) is int and pd > 0, "bad poly coeff ints")
        seen_pows.add(k)
        pk = Q(pn, pd)
        require(pk > 0, f"poly coeff must be strictly positive: p_{k}={pk}")
        poly_terms.append((k, pk))
    require(1 in seen_pows, "k=1 term must be present so phi'(0) < 0")

    poles_raw = p1.get("phi_pole_terms", [])
    require(isinstance(poles_raw, list), "phi_pole_terms must be a list")
    pole_terms = []
    for idx_p, row in enumerate(poles_raw):
        require(isinstance(row, list) and len(row) == 5, f"bad pole term {idx_p}")
        m, bn, bd, qn, qd = row[0], row[1], row[2], row[3], row[4]
        require(type(m) is int and m >= 1, f"pole exponent must be int >= 1: {m}")
        require(
            type(bn) is int and type(bd) is int and bd > 0
            and type(qn) is int and type(qd) is int and qd > 0,
            f"bad pole ints at {idx_p}",
        )
        beta = Q(bn, bd)
        qj = Q(qn, qd)
        require(Q(0) < beta < Q(1), f"pole beta out of (0, 1) at {idx_p}: {beta}")
        require(qj > 0, f"pole coeff must be > 0 at {idx_p}: {qj}")
        pole_terms.append((m, beta, qj))

    # Elementary C^infty, strict antitonicity, and strict concavity on [0, 1]:
    # Each p_k u^k (k>=1, p_k>0) and q_j u^m / (1 - beta u) = q_j sum_{n>=0} beta^n u^{m+n}
    # (m>=1, q_j>0, 0<beta<1) has strictly positive derivatives on (0, 1] and p_1 > 0 ensures
    # -phi'(0) >= p_1 > 0, while -phi'(u) is strictly increasing and phi(u) is strictly decreasing.
    def eval_phi(u):
        s = Q(0)
        for k, pk in poly_terms:
            s += pk * (u ** k)
        for m, beta, qj in pole_terms:
            s += q_div(qj * (u ** m), Q(1) - beta * u)
        return Q(1) - s

    def eval_neg_dphi(u):
        s = Q(0)
        for k, pk in poly_terms:
            s += pk * Q(k) * (u ** (k - 1))
        for m, beta, qj in pole_terms:
            den = Q(1) - beta * u
            t1 = q_div(Q(m), den)
            t2 = q_div(beta * u, den * den)
            s += qj * (u ** (m - 1)) * (t1 + t2)
        return s

    phi_1 = eval_phi(Q(1))
    require(phi_1 > 0, f"phi(1) must be strictly positive, got {phi_1}")

    intervals = p1["intervals"]
    require(isinstance(intervals, list) and len(intervals) >= 1, "empty barrier intervals")
    prev_u = Q(0)
    S = SCALE_12
    _, s110592_hi = sqrt_q_enclosure(Q(110592), S)
    c384_over_H = q_div(Q(384), H_raw)
    c176_H = Q(176) * H_raw
    J_over_H = q_div(J_q, H_raw)
    min_margin_fp = 10**60

    for idx, row in enumerate(intervals):
        require(isinstance(row, list) and len(row) == 5, f"bad barrier interval {idx}")
        nL, nR, den, a_n, a_d = row
        require(
            type(nL) is int and type(nR) is int and type(den) is int
            and type(a_n) is int and type(a_d) is int
            and den > 0 and nL < nR and a_d > 0,
            f"bad interval ints at idx={idx}",
        )
        uL = Q(nL, den)
        uR = Q(nR, den)
        require(uL == prev_u, f"gap/overlap in barrier partition at idx={idx}: {uL} != {prev_u}")
        prev_u = uR
        alpha = Q(a_n, a_d)
        require(Q(1, 2) <= alpha < Q(1), f"alpha out of [1/2, 1) at idx={idx}: {alpha}")

        phi_L = eval_phi(uL)
        phi_R = eval_phi(uR)
        neg_dphi_L = eval_neg_dphi(uL)
        require(phi_R > 0 and neg_dphi_L > 0, f"positivity failed at idx={idx}")

        _, s_inner_hi = sqrt_q_enclosure(c384_over_H * uR, S)
        inner_rat = alpha * J_over_H * phi_R - (q_div(Q(44), Q(1) - alpha) - Q(32)) * uR
        inner_lb_fp = q_to_fp_lo(inner_rat, S) - 2 * s_inner_hi
        require(inner_lb_fp > 0, f"barrier inner_lb <= 0 at idx={idx}")

        q_factor_lo = q_to_fp_lo(q_div(neg_dphi_L, phi_L), S)
        lhs_lb_fp = fp_mul_lo(q_factor_lo, inner_lb_fp, S)

        _, s176_hi = sqrt_q_enclosure(c176_H * uR, S)
        s_den_lo, _ = sqrt_q_enclosure(J_q * phi_R, S)
        require(s_den_lo > 0, f"barrier denom sqrt <= 0 at idx={idx}")
        rhs_ub_fp = 29 * S + fp_div_hi(2 * (s176_hi + s110592_hi), s_den_lo, S)

        margin_fp = lhs_lb_fp - rhs_ub_fp
        require(margin_fp > 0, f"barrier criterion failed at idx={idx}")
        if margin_fp < min_margin_fp:
            min_margin_fp = margin_fp

    require(prev_u == Q(1), f"barrier partition does not end at 1: {prev_u}")

    u0 = q_of(p1["u0"])
    require(Q(0) <= u0 <= Q(1), "u0 out of [0, 1]")
    phi_u0 = eval_phi(u0)
    neg_dphi_u0 = eval_neg_dphi(u0)
    A_expected = q_div(J_q * neg_dphi_u0, Q(16) * H_raw)
    B_expected = q_div(J_q * (phi_u0 + u0 * neg_dphi_u0), Q(576))
    A_sup = q_of(p1["A_support"])
    B_sup = q_of(p1["B_support"])
    require(A_sup == A_expected, "A_support mismatch vs exact tangent")
    require(B_sup == B_expected, "B_support mismatch vs exact tangent")

    return {
        "H_raw": H_raw,
        "J": J_int,
        "poly_terms": len(poly_terms),
        "pole_terms": len(pole_terms),
        "phi_1": fmt_q(phi_1, 8),
        "intervals": len(intervals),
        "min_margin": fmt_fp(min_margin_fp, S, 8),
        "A_support": A_sup,
        "B_support": B_sup,
    }


# ==============================================================================
# PILLAR 2: WEIGHTED APPELL GENERATOR + EXACT SOS BELLMAN VERIFIER
# ==============================================================================
def verify_pillar2(p2, H_raw, A_sup, B_sup):
    M = p2["M"]
    require(type(M) is int and M >= 8, "M must be int >= 8")
    K_q = q_of(p2["K"])
    C_q = q_of(p2["C"])
    c_q = q_of(p2["c"])
    a_tail_q = q_of(p2["alpha_tail"])
    require(K_q > 0 and C_q > 0 and c_q > 0, "K, C, c must be > 0")
    require(Q(0) <= a_tail_q < Q(1), "alpha_tail out of [0, 1)")

    t_list = p2["t"]
    y_list = p2["young"]
    a_list = p2["alpha"]
    require(isinstance(t_list, list) and len(t_list) == M - 1, f"t length must be {M - 1}")
    require(isinstance(y_list, list) and len(y_list) == M - 1, f"young length must be {M - 1}")
    require(isinstance(a_list, list) and len(a_list) == 2 * M - 2, f"alpha length must be {2 * M - 2}")

    t_q = [Q(0), Q(0)] + [q_of(x) for x in t_list]
    y_q = [Q(0), Q(0)] + [q_of(x) for x in y_list]
    a_q = [Q(0), Q(0)] + [q_of(x) for x in a_list]
    z_q = [Q(0)] * (M + 1)
    seen_z = set()
    for row in p2["zeta"]:
        require(isinstance(row, list) and len(row) == 3, "bad zeta entry")
        d, zn, zd = row
        require(
            type(d) is int and 3 <= d < M and d not in seen_z
            and type(zn) is int and type(zd) is int and zd > 0,
            f"bad zeta degree/ints: {row}",
        )
        seen_z.add(d)
        zv = Q(zn, zd)
        require(zv >= 0, f"negative zeta at d={d}")
        z_q[d] = zv

    t_tail_q = t_q[M]
    y_tail_q = y_q[M]
    for d in range(2, M + 1):
        require(t_q[d] > 0, f"t({d}) <= 0")
        require(y_q[d] > 0, f"young({d}) <= 0")
    for d in range(2, 2 * M):
        require(Q(0) <= a_q[d] < Q(1), f"alpha({d}) out of [0, 1)")

    def get_t(d):
        return t_q[d] if d < M else t_tail_q

    def get_y(d):
        return y_q[d] if d < M else y_tail_q

    def get_th(d):
        return Q(1) if 3 <= d <= M else Q(0)

    def get_la(d):
        return Q(1) if 2 <= d <= M - 1 else Q(0)

    def get_z(d):
        return z_q[d] if d < M else Q(0)

    K2 = K_q * K_q
    K3 = K2 * K_q
    K4 = K2 * K2
    require(q_div(Q(2) * t_q[2], K2) <= C_q, "base_budget failed")
    require(
        q_div(Q(2) * t_q[2], K2) + q_div(t_q[3] * H_raw, Q(36) * K3) <= C_q,
        "small_three_budget failed",
    )

    for b in range(2, M):
        zb = get_z(b)
        if zb > 0:
            r3 = Q(6 * (3 * b - 2), b * (b + 1) * (b + 2))
            require(r3 * zb < Q(1), f"zeta_cap failed at b={b}")

    def gamma_q(d):
        return Q(1) + q_div(get_th(d + 1) * get_t(d + 1), get_t(d) * Q(2) * K_q * Q(d + 1))

    def kappa_q(d):
        return q_div(get_la(d) * t_q[2] * Q(d * d), Q(4) * K_q * get_y(d))

    g2 = gamma_q(2)
    k2 = kappa_q(2)
    require(Q(3) + k2 <= q_div(Q(4) * g2 * g2, Q(1) - a_q[2]), "quadratic_payment failed at d=2")
    for d in range(3, M):
        kd = kappa_q(d)
        require((Q(d) + kd) * (Q(1) - a_q[d]) <= Q(d), f"terminal_payment failed at d={d}")

    exact_cap = [Q(0), Q(0), Q(0), Q(864), Q(13824)]
    for n in range(5, M + 2):
        f_term = (
            Q(864 * n * (n - 1) * (n - 2) * (3 * n - 8), 6)
            + Q(9 * n * (n - 1) * (n - 2) * (n - 3) * (n - 4))
        )
        rm = Q(n * (n - 1) * (n - 5), (n - 2) * (n - 3) * (n - 4))
        exact_cap.append(f_term + rm * exact_cap[n - 2])

    def triple_nbr_q(b):
        zb = get_z(b)
        if zb == 0:
            return Q(0)
        n = b + 2
        rm = Q(n * (n - 1) * (n - 5), (n - 2) * (n - 3) * (n - 4)) if n >= 5 else Q(0)
        ar = Q(9 * n * (n - 1) * (n - 2) * (n - 3) * (n - 4)) + rm * exact_cap[b]
        return q_div(zb * ar, K2 * Q(n * n) * Q((b + 1) * (b + 1)) * get_y(b))

    S = SCALE_12
    inv_t_hi = [0] * (2 * M + 1)
    yot_hi = [0] * (2 * M + 1)
    t_hi_fp = [0] * (2 * M + 1)
    harm_inv_hi = [0] * (M + 1)
    for d in range(2, 2 * M + 1):
        td = get_t(d)
        yd = get_y(d)
        t_hi_fp[d] = q_to_fp_hi(td, S)
        inv_t_hi[d] = q_to_fp_hi(q_div(Q(1), td), S)
        yot_hi[d] = q_to_fp_hi(q_div(yd, td), S)
    for b in range(2, M):
        zb = get_z(b)
        if zb > 0:
            r3 = Q(6 * (3 * b - 2), b * (b + 1) * (b + 2))
            denom = Q(1) + (Q(1) - r3) * zb
            harm_inv_hi[b] = q_to_fp_hi(q_div(Q(1), denom), S)
        else:
            harm_inv_hi[b] = S

    rfc_ub = [0] * (2 * M)
    for d in range(3, 2 * M):
        acc = 0
        start_a = 3 if d <= M else 2
        for a in range(start_a, d):
            b = d - a + 1
            prod = fp_mul_hi(inv_t_hi[a], yot_hi[b], S)
            if a == 3 and d >= 4 and b < M and z_q[b] > 0:
                prod = fp_mul_hi(prod, harm_inv_hi[b], S)
            acc += prod
        rfc_ub[d] = fp_mul_hi(t_hi_fp[d], acc, S)

    cost_ub = [0] * (2 * M)
    for d in range(2, 2 * M):
        base_q = q_div(K_q * C_q, get_y(d)) * Q(d * d) + t_q[3] * triple_nbr_q(d)
        cost_ub[d] = q_to_fp_hi(base_q, S) + (rfc_ub[d] if d >= 3 else 0)

    def deg_loss_q(d):
        ad = a_q[d]
        g = gamma_q(d)
        kap = kappa_q(d)
        oma = Q(1) - ad
        if d == 2:
            b1 = q_div(Q(16) * g * g, oma) - Q(12) - Q(4) * kap
            b2 = q_div(Q(64) * g * g, Q(3) * oma) - Q(20) - Q(8) * kap
            return (b1 if b1 >= b2 else b2) + Q(2)
        L1 = Q(4 * d * d) + Q(8 * d * (d - 2), 3 * (d - 1))
        P1 = Q(2 * d * d + 2 * d) + Q(8 * d * (d - 2), 3 * (d - 1))
        low_ref = Q(4) + Q(8 * (d - 2), 3 * (d - 1))
        L2 = Q(4 * d * d) + Q(8 * d, 3)
        P2 = Q(2 * d * d + 6 * d)
        b1 = q_div(g * g * L1, oma) - P1 - kap * low_ref
        b2 = q_div(g * g * L2, oma) - P2 - Q(8) * kap
        return (b1 if b1 >= b2 else b2) + Q(d)

    c_fp_hi = q_to_fp_hi(c_q, S)
    min_coeff_gap_fp = 10**60
    for d in range(5, 2 * M):
        inc_q = K_q * q_div(get_t(d - 1), get_t(d)) * a_q[d - 1] * Q(d * d)
        inc_minus_dl_q = inc_q - deg_loss_q(d) - Q(1)
        coeff_lb_fp = q_to_fp_lo(inc_minus_dl_q, S) - cost_ub[d]
        gap = coeff_lb_fp - c_fp_hi
        require(gap >= 0, f"coefficient_lower failed at d={d}: gap={gap}")
        if gap < min_coeff_gap_fp:
            min_coeff_gap_fp = gap

    require(a_q[2 * M - 1] >= a_tail_q, "alpha(2M-1) < alpha_tail breaks tail handoff")
    sum_yot_hi = sum(yot_hi[b] for b in range(2, M))
    sum_invt_hi = sum(inv_t_hi[a] for a in range(2, M))
    yt_over_tt_q = q_div(y_tail_q, t_tail_q)
    F0_ub_fp = (
        sum_yot_hi
        + fp_mul_hi(q_to_fp_hi(y_tail_q, S), sum_invt_hi, S)
        - q_to_fp_lo(Q(2 * M - 2) * yt_over_tt_q, S)
    )

    oma_t = Q(1) - a_tail_q
    Q2_q = K_q * a_tail_q - (q_div(Q(4), oma_t) - Q(2)) - q_div(K_q * C_q, y_tail_q)
    Q1_q = q_div(Q(8, 3), oma_t) - Q(11, 3) + yt_over_tt_q
    Q0_ub_fp = F0_ub_fp + S + q_to_fp_hi(c_q, S)
    require(Q2_q > 0, f"tail Q2 <= 0: {Q2_q}")
    vertex_drop_ub_fp = q_to_fp_hi(q_div(Q1_q * Q1_q, Q(4) * Q2_q), S)
    tail_global_min_lb_fp = (-Q0_ub_fp) - vertex_drop_ub_fp
    require(tail_global_min_lb_fp > 0, f"tail global min <= 0: {tail_global_min_lb_fp}")

    head_lb_q = c_q + deg_loss_q(2) + Q(1)
    require(head_lb_q >= 0, "head_nonneg failed")
    c4_no_cost_q = K_q * q_div(t_q[3], t_q[4]) * a_q[3] * Q(16) - deg_loss_q(4) - Q(1)
    require(c_q - c4_no_cost_q >= 0, "fourth_nonneg failed")

    c_plus_head_ub_fp = q_to_fp_hi(c_q + deg_loss_q(2) + Q(1), S) + cost_ub[2]
    inc3_q = K_q * q_div(t_q[2], t_q[3]) * a_q[2] * Q(9)
    inc4_q = K_q * q_div(t_q[3], t_q[4]) * a_q[3] * Q(16)
    c_minus_c3_ub_fp = q_to_fp_hi(c_q - inc3_q + deg_loss_q(3) + Q(1), S) + cost_ub[3]
    c_minus_c4_ub_fp = q_to_fp_hi(c_q - inc4_q + deg_loss_q(4) + Q(1), S) + cost_ub[4]
    require(c_minus_c3_ub_fp >= 0 and c_minus_c4_ub_fp >= 0, "negative head deficit")

    H_over_36 = q_div(H_raw, Q(36))
    slope_qua_q = B_sup - A_sup * H_over_36
    require(slope_qua_q > 0, "headBound monotonicity requires B > A*H/36")

    cub_ub_fp = fp_mul_hi(c_minus_c3_ub_fp, q_to_fp_hi(q_div(t_q[3], K3), S), S)
    qua_ub_fp = fp_mul_hi(c_minus_c4_ub_fp, q_to_fp_hi(q_div(t_q[4], K4), S), S)
    branch1_ub_fp = (
        fp_mul_hi(cub_ub_fp, q_to_fp_hi(H_over_36, S), S)
        + fp_mul_hi(qua_ub_fp, q_to_fp_hi(slope_qua_q, S), S)
    )
    branch2_ub_fp = fp_mul_hi(qua_ub_fp, q_to_fp_hi(B_sup, S), S)
    hb34_ub_fp = branch1_ub_fp if branch1_ub_fp >= branch2_ub_fp else branch2_ub_fp
    term2_ub_fp = fp_mul_hi(c_plus_head_ub_fp, q_to_fp_hi(q_div(Q(2) * t_q[2], K2), S), S)
    head_bound_ub_fp = term2_ub_fp + hb34_ub_fp
    rhs_budget_lb_fp = q_to_fp_lo(c_q * C_q, S)
    head_margin_fp = rhs_budget_lb_fp - head_bound_ub_fp
    require(head_margin_fp > 0, f"head_margin failed: {head_margin_fp}")

    # EXACT RATIONAL BIVARIATE SOS BELLMAN VERIFICATION
    bell = p2["bellman"]
    N_stages = bell["N_stages"]
    require(type(N_stages) is int and N_stages >= M - 2, "N_stages must be >= M - 2")
    q_bound = q_of(bell["q"])
    lines_raw = bell["lines"]
    mus_raw = bell["mus"]
    require(isinstance(lines_raw, list) and len(lines_raw) == N_stages + 1, "lines len mismatch")
    require(isinstance(mus_raw, list) and len(mus_raw) == N_stages, "mus len mismatch")

    lines = []
    for pair in lines_raw:
        require(isinstance(pair, list) and len(pair) == 2, "bad bellman line")
        lines.append((q_of(pair[0]), q_of(pair[1])))
    mus = [q_of(m) for m in mus_raw]
    require(lines[N_stages] == (t_tail_q, -t_tail_q), "terminal Bellman line must be (tTail, -tTail)")

    A2_q = q_div(Q(2), K2)
    for i in range(N_stages):
        w_i = get_t(i + 2)
        a_c, b_c = lines[i]
        a_n, b_n = lines[i + 1]
        mu_i = mus[i]
        require(a_c >= 0 and a_n > 0, f"Bellman negative slope at stage {i}")
        require(a_c + b_c <= 0, f"Bellman line({i}).eval(1) > 0")
        require(mu_i >= 0, f"Bellman negative mu at stage {i}")
        if mu_i == 0:
            require(a_c <= w_i, f"Bellman mu=0 requires a_c <= w_i at stage {i}")
            require(Q(4) * a_n * (-b_c) >= (b_n - a_c) * (b_n - a_c), f"Bellman mu=0 disc failed at {i}")
        else:
            Delta = mu_i * (Q(4) * a_n - mu_i)
            require(Delta > 0, f"Bellman PSD Delta <= 0 at stage {i}")
            lr = w_i - a_c
            ls = b_n - w_i
            c0 = -b_c - mu_i * A2_q
            require(
                Delta * c0 >= a_n * lr * lr + mu_i * lr * ls + mu_i * ls * ls,
                f"Bellman 3x3 PSD condition failed at stage {i}",
            )

    a0, b0 = lines[0]
    require(q_bound >= Q(1), "Bellman q must be >= 1")
    require(a0 * q_bound + b0 > 0, "Bellman a0*q + b0 <= 0")
    require(q_bound * (a0 * q_bound + b0) > C_q, "Bellman initial contradiction failed")

    cp_iso_ub = Q(1) + K_q * q_bound
    return {
        "M": M,
        "K": fmt_q(K_q, 8),
        "C": fmt_q(C_q, 8),
        "min_finite_coeff_gap": fmt_fp(min_coeff_gap_fp, S, 8),
        "tail_global_min_lb": fmt_fp(tail_global_min_lb_fp, S, 6),
        "head_margin": fmt_fp(head_margin_fp, S, 8),
        "N_stages": N_stages,
        "q": fmt_q(q_bound, 10),
        "C_P_iso_ub_q": cp_iso_ub,
        "C_P_iso_ub_str": fmt_q_hi(cp_iso_ub, 12),
    }


# ==============================================================================
# PILLAR 3: BAKRY-LEDOUX SPECTRAL-WEIGHTED BUSER TRANSFER (MACHIN PI + 10^36 EXP)
# ==============================================================================
def iv_exp_neg_q(x):
    require(x >= 0, "iv_exp_neg_q negative x")
    if x == 0:
        return SCALE_B, SCALE_B
    if x >= Q(90):
        return 0, 1
    p = x.numerator
    q = x.denominator
    m = 0
    while (p << 1) > q:
        q <<= 1
        m += 1
    term_lo = S_INT_B
    term_hi = S_INT_B
    sum_lo = S_INT_B
    sum_hi = S_INT_B
    sum_lo_35 = 0
    for k in range(1, 37):
        qk = q * k
        term_lo = (term_lo * p) // qk
        term_hi = -((-(term_hi * p)) // qk)
        if k & 1:
            sum_lo -= term_hi
            sum_hi -= term_lo
            if k == 35:
                sum_lo_35 = sum_lo
        else:
            sum_lo += term_lo
            sum_hi += term_hi
    require(sum_lo_35 > 0 and sum_lo_35 <= sum_hi, "exp Taylor bracket invalid")
    lo = sum_lo_35 // GUARD_B
    hi = -((-sum_hi) // GUARD_B)
    for _ in range(m):
        lo = (lo * lo) // SCALE_B
        hi = -((-(hi * hi)) // SCALE_B)
    return lo, hi


def pi_enclosure_machin():
    def arctan_inv(n, pairs):
        s = Q(0)
        n_sq = n * n
        p = n
        for j in range(2 * pairs):
            term = Q(1, (2 * j + 1) * p)
            if j & 1:
                s -= term
            else:
                s += term
            p *= n_sq
        lo = s
        hi = s + Q(1, (4 * pairs + 1) * p)
        return lo, hi

    a5_lo, a5_hi = arctan_inv(5, 16)
    a239_lo, a239_hi = arctan_inv(239, 6)
    pi_lo = Q(16) * a5_lo - Q(4) * a239_hi
    pi_hi = Q(16) * a5_hi - Q(4) * a239_lo
    require(pi_lo < pi_hi, "Machin pi enclosure inverted")
    return pi_lo, pi_hi


def verify_pillar3(p3):
    require(20**30 > SCALE_B, "exp(-90) cutoff soundness failed")
    a_q = q_of(p3["a"])
    w0_q = q_of(p3["w0"])
    u_tail = p3["u_tail"]
    atoms_raw = p3["atoms"]
    require(a_q > 0 and w0_q > 1, "Buser requires a > 0 and w0 > 1")
    require(type(u_tail) is int and u_tail > 1, "Buser u_tail must be int > 1")
    require(isinstance(atoms_raw, list) and len(atoms_raw) >= 1, "Buser atoms non-empty")

    atoms = []
    for row in atoms_raw:
        require(isinstance(row, list) and len(row) == 4, "bad Buser atom")
        require(
            type(row[0]) is int and type(row[1]) is int and row[1] > 0
            and type(row[2]) is int and type(row[3]) is int and row[3] > 0,
            "bad Buser atom ints",
        )
        sk = Q(row[0], row[1])
        ck = Q(row[2], row[3])
        require(sk > 0 and ck > 0, "Buser atom must have s_k > 0, c_k > 0")
        atoms.append((sk, ck))

    _, exp_tail_hi = iv_exp_neg_q(a_q * Q(u_tail))
    w0_lo = q_to_fp_lo(w0_q, SCALE_B)
    tail_lb = (w0_lo * (SCALE_B - exp_tail_hi)) // SCALE_B
    require(tail_lb > SCALE_B, f"Buser tail check failed: tail_lb={tail_lb}")

    c_lo = [q_to_fp_lo(ck, SCALE_B) for _, ck in atoms]
    cs_hi = [q_to_fp_hi(ck * sk, SCALE_B) for sk, ck in atoms]

    def phi_point_lb(u):
        _, e_au_hi = iv_exp_neg_q(a_q * u)
        tot = (w0_lo * (SCALE_B - e_au_hi)) // SCALE_B
        u_lo = q_to_fp_lo(u, SCALE_B)
        for idx, (sk, _) in enumerate(atoms):
            e_su_lo, _ = iv_exp_neg_q(sk * u)
            cu_lo = (c_lo[idx] * u_lo) // SCALE_B
            tot += (cu_lo * e_su_lo) // SCALE_B
        return tot

    def curvature_ub(uL, uR):
        tot = 0
        for idx, (sk, _) in enumerate(atoms):
            sr_minus_2 = sk * uR - Q(2)
            if sr_minus_2 > 0:
                _, e_sl_hi = iv_exp_neg_q(sk * uL)
                sr_hi = q_to_fp_hi(sr_minus_2, SCALE_B)
                t1 = -((-(cs_hi[idx] * sr_hi)) // SCALE_B)
                tot += -((-(t1 * e_sl_hi)) // SCALE_B)
        return tot

    seed_pts = [Q(1)]
    cur = 1
    while cur < u_tail:
        nxt = cur + (cur // 4 if cur >= 4 else 1)
        if nxt >= u_tail:
            seed_pts.append(Q(u_tail))
            break
        seed_pts.append(Q(nxt))
        cur = nxt

    point_cache = {}

    def get_phi_lb(u):
        v = point_cache.get(u)
        if v is None:
            v = phi_point_lb(u)
            point_cache[u] = v
        return v

    stack = []
    for j in range(len(seed_pts) - 1, 0, -1):
        stack.append((seed_pts[j - 1], seed_pts[j], 0))

    leaves = 0
    min_phi_lb = 10**60
    covered_right = Q(1)
    while stack:
        uL, uR, depth = stack.pop()
        require(uL == covered_right, "gap in Buser interval coverage")
        vL = get_phi_lb(uL)
        vR = get_phi_lb(uR)
        v_min = vL if vL <= vR else vR
        if v_min <= SCALE_B:
            raise ValueError(f"Buser Phi_w <= 1 at endpoint in [{uL}, {uR}]")
        M_ub = curvature_ub(uL, uR)
        width_q = uR - uL
        w_sq_over_8_hi = q_to_fp_hi(q_div(width_q * width_q, Q(8)), SCALE_B)
        pen_hi = -((-(M_ub * w_sq_over_8_hi)) // SCALE_B)
        sec_lb = v_min - pen_hi
        if sec_lb > SCALE_B:
            leaves += 1
            covered_right = uR
            if sec_lb < min_phi_lb:
                min_phi_lb = sec_lb
        else:
            require(depth < 40, f"Buser bisection exceeded max depth at [{uL}, {uR}]")
            mid = q_div(uL + uR, Q(2))
            stack.append((mid, uR, depth + 1))
            stack.append((uL, mid, depth + 1))
    require(covered_right == Q(u_tail), "Buser coverage did not reach u_tail")

    S = SCALE_12
    _, sqrt_a_hi = sqrt_q_enclosure(a_q, S)
    I_ub_q = Q(2) * w0_q * Q(sqrt_a_hi, S)
    for sk, ck in atoms:
        _, inv_sqrt_sk_hi = sqrt_q_enclosure(q_div(Q(1), sk), S)
        I_ub_q += ck * Q(inv_sqrt_sk_hi, S)

    pi_lo, pi_hi = pi_enclosure_machin()
    C_buser_ub_q = q_div(I_ub_q * I_ub_q, pi_lo)
    return {
        "K_atoms": len(atoms),
        "u_tail": u_tail,
        "leaves": leaves,
        "tail_lb": fmt_fp(tail_lb, SCALE_B, 12),
        "min_phi_lb": fmt_fp(min_phi_lb, SCALE_B, 12),
        "I_ub_str": fmt_q_hi(I_ub_q, 12),
        "pi_lo_str": fmt_q(pi_lo, 15),
        "pi_hi_str": fmt_q_hi(pi_hi, 15),
        "C_buser_ub_q": C_buser_ub_q,
        "C_buser_ub_str": fmt_q_hi(C_buser_ub_q, 12),
    }


def verify_certificate_file(cert_path):
    cert = load_strict_json(cert_path)
    target = q_of(cert["target_c20c"])
    require(target > 0, "target_c20c must be > 0")
    r1 = verify_pillar1(cert["pillar1_concave_quartic_barrier"])
    r2 = verify_pillar2(
        cert["pillar2_poincare_weighted_appell"],
        r1["H_raw"],
        r1["A_support"],
        r1["B_support"],
    )
    r3 = verify_pillar3(cert["pillar3_buser_spectral"])
    c20c_sq_ub = r3["C_buser_ub_q"] * r2["C_P_iso_ub_q"]
    require(
        c20c_sq_ub < target * target,
        f"Headline C_20c target {target} not strictly certified",
    )
    _, c20c_ub_fp = sqrt_q_enclosure(c20c_sq_ub, SCALE_12)
    return {
        "status": "CERTIFIED_PASS",
        "verifier": "verify_c20c_v1 (fractions + Machin pi + base-10 10^36 exp)",
        "record_id": cert.get("record_id", "unknown"),
        "target_c20c": f"{target.numerator}/{target.denominator}",
        "C_20c_ub": fmt_fp_hi(c20c_ub_fp, SCALE_12, 12),
        "pillar1": {k: v for k, v in r1.items() if not isinstance(v, Q)},
        "pillar1_A_support": fmt_q(r1["A_support"], 8),
        "pillar1_B_support": fmt_q(r1["B_support"], 8),
        "pillar2": {k: v for k, v in r2.items() if not isinstance(v, Q)},
        "pillar3": {k: v for k, v in r3.items() if not isinstance(v, Q)},
    }


def main():
    if len(sys.argv) > 1:
        cert_path = pathlib.Path(sys.argv[1])
    else:
        cert_path = pathlib.Path(__file__).resolve().parent.joinpath("cert_c20c_col2026.json")
    report = verify_certificate_file(cert_path)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
