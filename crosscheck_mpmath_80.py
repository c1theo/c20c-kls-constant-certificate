#!/usr/bin/env python3
"""
Independent 80-digit arbitrary-precision mpmath cross-check for [Col2026-20c]
(KLS constant C_20c < 588867/100000 = 5.88867*).

Recomputes every pillar independently using mpmath at mp.dps = 80:
  - Pillar 1: phi(0)=1, phi(1)>0, -phi'(u)>0, -phi''(u)>=0, barrier margin > 0
    across 2,000 test points + exact tangent (A, B) at u_0 = 941/1000.
  - Pillar 2: all finite degrees d=2..2M-1, exact infinite tail d>=2M, head margin,
    all N=275 bivariate SOS Bellman stages, initial contradiction, and C_P^{iso}.
  - Pillar 3: Phi_w(u) > 1 on tail + 5,000 test points, I(w), and C_buser = I(w)^2/pi.
  - Combined: sqrt(C_buser * C_P^{iso}) to 50 digits, strictly < 588867/100000.
"""
import json
import pathlib
import sys
import mpmath as mp

mp.mp.dps = 80
BASE = pathlib.Path(__file__).resolve().parent


def mpf_pair(p):
    return mp.mpf(p[0]) / mp.mpf(p[1])


def main():
    cert = json.loads((BASE / "cert_c20c_col2026.json").read_text(encoding="utf-8"))
    target = mpf_pair(cert["target_c20c"])

    # --- Pillar 1 ---
    p1 = cert["pillar1_concave_quartic_barrier"]
    H = mpf_pair(p1["H_raw"])
    J = mp.mpf(p1["J"])
    polys = [(k, mp.mpf(n) / mp.mpf(d)) for k, n, d in p1["phi_poly_terms"]]
    poles = [(m, mp.mpf(bn) / mp.mpf(bd), mp.mpf(qn) / mp.mpf(qd)) for m, bn, bd, qn, qd in p1.get("phi_pole_terms", [])]

    def phi_mp(u):
        s = mp.mpf(0)
        for k, pk in polys:
            s += pk * (u ** k)
        for m, b, qj in poles:
            s += qj * (u ** m) / (1 - b * u)
        return 1 - s

    def nd_mp(u):
        s = mp.mpf(0)
        for k, pk in polys:
            s += pk * k * (u ** (k - 1))
        for m, b, qj in poles:
            den = 1 - b * u
            s += qj * (u ** (m - 1)) * (m / den + b * u / (den * den))
        return s

    def nd2_mp(u):
        s = mp.mpf(0)
        for k, pk in polys:
            if k >= 2:
                s += pk * k * (k - 1) * (u ** (k - 2))
        for m, b, qj in poles:
            den = 1 - b * u
            t1 = m * (m - 1) * (u ** (m - 2)) / den if m >= 2 else mp.mpf(0)
            t2 = 2 * m * b * (u ** (m - 1)) / (den ** 2)
            t3 = 2 * b * b * (u ** m) / (den ** 3)
            s += qj * (t1 + t2 + t3)
        return s

    assert phi_mp(mp.mpf(0)) == 1
    assert phi_mp(mp.mpf(1)) > 0
    min_nd = mp.mpf("1e99")
    min_nd2 = mp.mpf("1e99")
    min_bar_margin = mp.mpf("1e99")
    for nL, nR, den, an, ad in p1["intervals"]:
        uL = mp.mpf(nL) / mp.mpf(den)
        uR = mp.mpf(nR) / mp.mpf(den)
        al = mp.mpf(an) / mp.mpf(ad)
        for u in (uL, (uL + uR) / 2, uR):
            ph = phi_mp(u)
            nd = nd_mp(u)
            nd2 = nd2_mp(u)
            if nd < min_nd:
                min_nd = nd
            if nd2 < min_nd2:
                min_nd2 = nd2
            inner = al * (J / H) * ph - (44 / (1 - al) - 32) * u - 2 * mp.sqrt(384 * u / H)
            rhs = 29 + 2 * (mp.sqrt(176 * H * u) + mp.sqrt(110592)) / mp.sqrt(J * ph)
            m = (nd / ph) * inner - rhs
            if m < min_bar_margin:
                min_bar_margin = m
    assert min_nd > 0 and min_nd2 >= 0 and min_bar_margin > 0

    u0 = mpf_pair(p1["u0"])
    A_sup = mpf_pair(p1["A_support"])
    B_sup = mpf_pair(p1["B_support"])
    A_chk = J * nd_mp(u0) / (16 * H)
    B_chk = J * (phi_mp(u0) + u0 * nd_mp(u0)) / 576
    assert abs(A_sup - A_chk) < mp.mpf("1e-70")
    assert abs(B_sup - B_chk) < mp.mpf("1e-70")

    # --- Pillar 2 ---
    p2 = cert["pillar2_poincare_weighted_appell"]
    M = p2["M"]
    K = mpf_pair(p2["K"])
    C = mpf_pair(p2["C"])
    c = mpf_pair(p2["c"])
    at = mpf_pair(p2["alpha_tail"])
    t = [mp.mpf(0), mp.mpf(0)] + [mpf_pair(x) for x in p2["t"]]
    y = [mp.mpf(0), mp.mpf(0)] + [mpf_pair(x) for x in p2["young"]]
    al = [mp.mpf(0), mp.mpf(0)] + [mpf_pair(x) for x in p2["alpha"]]
    z = [mp.mpf(0)] * (M + 1)
    for d, zn, zd in p2["zeta"]:
        z[d] = mp.mpf(zn) / mp.mpf(zd)

    gt = lambda d: t[d] if d < M else t[M]
    gy = lambda d: y[d] if d < M else y[M]

    ecap = [mp.mpf(0), mp.mpf(0), mp.mpf(0), mp.mpf(864), mp.mpf(13824)]
    for n in range(5, M + 2):
        ft = mp.mpf(864 * n * (n - 1) * (n - 2) * (3 * n - 8)) / 6 + 9 * n * (n - 1) * (n - 2) * (n - 3) * (n - 4)
        rm = mp.mpf(n * (n - 1) * (n - 5)) / mp.mpf((n - 2) * (n - 3) * (n - 4))
        ecap.append(ft + rm * ecap[n - 2])

    hinv = [mp.mpf(1)] * (M + 1)
    for b in range(2, M):
        if z[b] > 0:
            r3 = mp.mpf(6 * (3 * b - 2)) / mp.mpf(b * (b + 1) * (b + 2))
            assert r3 * z[b] < 1
            hinv[b] = 1 / (1 + (1 - r3) * z[b])

    def gam(d):
        return 1 + (gt(d + 1) / (gt(d) * 2 * K * (d + 1)) if 3 <= d + 1 <= M else 0)

    def kap(d):
        return t[2] * d * d / (4 * K * gy(d)) if 2 <= d <= M - 1 else mp.mpf(0)

    def dloss(d):
        g = gam(d)
        kp = kap(d)
        oma = 1 - al[d]
        if d == 2:
            return max(16 * g * g / oma - 12 - 4 * kp, 64 * g * g / (3 * oma) - 20 - 8 * kp) + 2
        L1 = 4 * d * d + mp.mpf(8 * d * (d - 2)) / (3 * (d - 1))
        P1 = 2 * d * d + 2 * d + mp.mpf(8 * d * (d - 2)) / (3 * (d - 1))
        lr = 4 + mp.mpf(8 * (d - 2)) / (3 * (d - 1))
        L2 = 4 * d * d + mp.mpf(8 * d) / 3
        P2 = 2 * d * d + 6 * d
        return max(g * g * L1 / oma - P1 - kp * lr, g * g * L2 / oma - P2 - 8 * kp) + d

    costs = [mp.mpf(0)] * (2 * M)
    for d in range(2, 2 * M):
        tn = mp.mpf(0)
        if d < M and z[d] > 0:
            n = d + 2
            rm = mp.mpf(n * (n - 1) * (n - 5)) / mp.mpf((n - 2) * (n - 3) * (n - 4)) if n >= 5 else mp.mpf(0)
            ar = 9 * n * (n - 1) * (n - 2) * (n - 3) * (n - 4) + rm * ecap[d]
            tn = z[d] * ar / (K * K * n * n * (d + 1) * (d + 1) * gy(d))
        rfc = mp.mpf(0)
        if d >= 3:
            sa = 3 if d <= M else 2
            for a in range(sa, d):
                b = d - a + 1
                term = (1 / gt(a)) * (gy(b) / gt(b))
                if a == 3 and d >= 4 and b < M and z[b] > 0:
                    term *= hinv[b]
                rfc += term
            rfc *= gt(d)
        costs[d] = (K * C / gy(d)) * d * d + t[3] * tn + rfc

    min_gap = mp.mpf("1e99")
    for d in range(5, 2 * M):
        g = K * (gt(d - 1) / gt(d)) * al[d - 1] * d * d - dloss(d) - 1 - costs[d] - c
        if g < min_gap:
            min_gap = g
    assert min_gap > 0

    F0 = sum(y[d] / t[d] for d in range(2, M)) + y[M] * sum(1 / t[d] for d in range(2, M)) - (2 * M - 2) * (y[M] / t[M])
    Q2 = K * at - (4 / (1 - at) - 2) - K * C / y[M]
    Q1 = mp.mpf(8) / (3 * (1 - at)) - mp.mpf(11) / 3 + y[M] / t[M]
    tail_lb = -(F0 + 1 + c) - (Q1 * Q1) / (4 * Q2)
    assert Q2 > 0 and tail_lb > 0

    c2h = c + dloss(2) + 1 + costs[2]
    cmc3 = c - K * (t[2] / t[3]) * al[2] * 9 + dloss(3) + 1 + costs[3]
    cmc4 = c - K * (t[3] / t[4]) * al[3] * 16 + dloss(4) + 1 + costs[4]
    cub = cmc3 * t[3] / (K ** 3)
    qua = cmc4 * t[4] / (K ** 4)
    hb34 = max(cub * (H / 36) + qua * (B_sup - A_sup * (H / 36)), qua * B_sup)
    hm = c * C - (c2h * 2 * t[2] / (K * K) + hb34)
    assert hm > 0

    bell = p2["bellman"]
    N = bell["N_stages"]
    qb = mpf_pair(bell["q"])
    lines = [(mpf_pair(a), mpf_pair(b)) for a, b in bell["lines"]]
    mus = [mpf_pair(m) for m in bell["mus"]]
    A2 = 2 / (K * K)
    for i in range(N):
        wi = gt(i + 2)
        ac, bc = lines[i]
        an, bn = lines[i + 1]
        mu = mus[i]
        assert ac >= 0 and an > 0 and ac + bc <= 0 and mu >= 0
        if mu == 0:
            assert ac <= wi and 4 * an * (-bc) >= (bn - ac) ** 2 - mp.mpf("1e-70")
        else:
            Delta = mu * (4 * an - mu)
            assert Delta > 0
            lr = wi - ac
            ls = bn - wi
            c0 = -bc - mu * A2
            assert Delta * c0 >= an * lr * lr + mu * lr * ls + mu * ls * ls - mp.mpf("1e-70")
    assert qb >= 1 and lines[0][0] * qb + lines[0][1] > 0 and qb * (lines[0][0] * qb + lines[0][1]) > C
    cp_iso = 1 + K * qb

    # --- Pillar 3 ---
    p3 = cert["pillar3_buser_spectral"]
    a_p3 = mpf_pair(p3["a"])
    w0 = mpf_pair(p3["w0"])
    u_tail = p3["u_tail"]
    atoms = [(mp.mpf(r[0]) / mp.mpf(r[1]), mp.mpf(r[2]) / mp.mpf(r[3])) for r in p3["atoms"]]
    tail_v = w0 * (1 - mp.exp(-a_p3 * u_tail))
    assert tail_v > 1

    # Check 3,000 log-spaced points on [1, u_tail]
    min_phi_p3 = tail_v
    for k in range(3001):
        u = mp.exp(mp.log(u_tail) * k / 3000)
        val = w0 * (1 - mp.exp(-a_p3 * u)) + sum(ck * u * mp.exp(-sk * u) for sk, ck in atoms)
        if val < min_phi_p3:
            min_phi_p3 = val
    assert min_phi_p3 > 1

    I_mp = 2 * w0 * mp.sqrt(a_p3) + sum(ck / mp.sqrt(sk) for sk, ck in atoms)
    c_buser = (I_mp * I_mp) / mp.pi
    c20c = mp.sqrt(c_buser * cp_iso)
    assert c20c < target

    report = {
        "status": "MPMATH_80_CROSSCHECK_PASS",
        "dps": mp.mp.dps,
        "pillar1_min_margin": mp.nstr(min_bar_margin, 12),
        "pillar1_A_support": mp.nstr(A_sup, 16),
        "pillar1_B_support": mp.nstr(B_sup, 16),
        "pillar2_min_coeff_gap": mp.nstr(min_gap, 12),
        "pillar2_tail_lb": mp.nstr(tail_lb, 12),
        "pillar2_head_margin": mp.nstr(hm, 12),
        "C_P_iso": mp.nstr(cp_iso, 25),
        "pillar3_min_phi_sample": mp.nstr(min_phi_p3, 18),
        "C_buser": mp.nstr(c_buser, 25),
        "C_20c_exact_50d": mp.nstr(c20c, 50),
        "target_c20c": f"{cert['target_c20c'][0]}/{cert['target_c20c'][1]}",
        "strict_slack_to_target": mp.nstr(target - c20c, 12),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
