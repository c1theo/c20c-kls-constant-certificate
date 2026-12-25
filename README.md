# Improved Upper Bound for the KLS Constant ($C_{20c} < 588867/100000 = 5.88867^*$)

**Author:** Theo Coleman (BespokeWorks AI Ltd)
**Date:** 25 December 2026
**Reference Tag:** `[Col2026-20c]`
**Target Constant:** $C_{20c}$ (Kannan–Lovász–Simonovits constant for isotropic log-concave probability measures, [`teorth/optimizationproblems` `constants/20c.md`](https://teorth.github.io/optimizationproblems/constants/20c.html))

---

## 1. Main Theorem & Improvement Summary

We prove the strict explicit upper bound

$$
C_{20c} \;\le\; \sqrt{C_{\mathrm{buser}} \cdot C_P^{\mathrm{iso}}} \;\le\; 5.888669050044 \;<\; \frac{588867}{100000} \;=\; 5.88867^*,
$$

together with the strict universal isotropic log-concave Poincaré bound

$$
C_P^{\mathrm{iso}} \;\le\; 13.767065778090.
$$

| Reference | $C_P^{\mathrm{iso}}$ Upper Bound | $C_{\mathrm{buser}}$ Transfer | Combined $C_{20c}$ Bound | Gain over `[Tir2026-20c-v2]` |
| --- | ---: | ---: | ---: | ---: |
| `[BK2026]` + `[K2023]` | $25$ | $\pi \approx 3.141593$ | $5\sqrt{\pi} \approx 8.86227$ | — |
| Zhao `KLS14` + `[Iqb2026r]` | $13.810833$ | $2.519472$ | $< 5.8989^*$ | — |
| Zhao `KLS14` + `[NW2026-20cJ]` | $13.810833$ | $2.5187946$ | $< 5.8980214743^*$ | — |
| `[Tir2026-20c-v2]` | $13.782703047480$ | $2.518795152417$ | $< 5892013/1000000 = 5.892013^*$ | baseline |
| **`[Col2026-20c]` (this work)** | **$13.767065778090$** | **$2.518795489169$** | **$< 588867/100000 = 5.88867^*$** | **$-0.003343$** |

---

## 2. Three-Pillar Proof Architecture & Lean-Theorem Alignment

All three pillars are encoded as exact rational/integer certificates in `cert_c20c_col2026.json` and discharge the exact hypotheses of Hongru Zhao's Lean 4.36 verified framework (`HongruZhao/KLS15`, [doi:10.5281/zenodo.23516248](https://doi.org/10.5281/zenodo.23516248)) and the spectral-weighted Bakry–Ledoux transfer of `[Iqb2026r]` (Proposition 4.1 & Lemma 4.2):

### Pillar 1 — Rational-Pole Concave Cubic-to-Quartic Barrier ($J = 93{,}400$)

To discharge `GenericVariableBarrierAssembly.ScalarVariableBarrierShape` and `RawCubicQuarticTransfer.RawCubicQuarticBarrier` with Zhao's Lean-verified cubic constant $H = 802604693/2000000$ (`OriginalCubic4013023465`), we introduce a strictly concave **polynomial + rational-pole barrier** on $u \in [0, 1]$:

$$
\phi(u) \;=\; 1 \;-\; \sum_{k \in S} p_k u^k \;-\; \sum_{j=1}^{5} \frac{q_j u^{m_j}}{1 - \beta_j u},
\qquad p_k > 0,\; 1 \in S,\; q_j > 0,\; m_j \ge 1,\; \beta_j \in (0, 1) \cap \mathbb{Q}.
$$

Because every rational-pole term has the strictly positive power-series expansion $\frac{q_j u^{m_j}}{1 - \beta_j u} = q_j \sum_{n=0}^{\infty} \beta_j^n u^{m_j + n}$ converging absolutely with all derivatives on $[0, 1]$ (since $0 < \beta_j < 1$), $\phi$ is elementarily $C^\infty([0, 1])$, satisfies $\phi(0) = 1$, $\phi(1) = 0.51625420 > 0$, $-\phi'(u) \ge p_1 > 0$ strictly increasing on $[0, 1]$, and $\phi''(u) \le 0$ (strictly concave and antitone).

- Lowering $J$ from $95{,}000$ (`[Tir2026-20c-v2]`) to **$J = 93{,}400$** with $4$ polynomial + $5$ rational-pole terms tracks the sharp saddle-node curvature near $u = 1$ closely while maintaining strict positive barrier margin ($\ge 0.00010948 > 0$) across **$991$ gap-free exact dyadic intervals** covering $[0, 1]$ for all $Z \in [0, 8]$.
- Taking the exact rational supporting tangent at $u_0 = 941/1000$ yields exact rational support $(A, B)$ with $A \approx 16.40314237$, $B \approx 274.83837409$, and quartic slope $B - A H / 36 \approx 91.988 > 0$ (strictly below `[Tir2026-20c-v2]`'s $94.920$, preserving monotonicity in both cubic and quartic head coefficients).

### Pillar 2 — $M = 260$ Weighted Appell Generator + $N = 275$-Stage Exact Rational SOS Bellman

Jointly optimizing the `RawCubicQuarticWeightedBudget.ScalarCertificate` parameters with head length $M = 260$ ($K = 12.10285160$, $C = 0.25112743$, $c = 27.660623$, $\alpha_{\mathrm{tail}} = 0.42498943$, $t_3 \approx 7.7468$, $t_4 \approx 9.6219$, $t_{260} \approx 0.673$, $y_{260} \approx 82.0$, and $21$ nonzero $\zeta_d$ harmonic weights) against the exact rational Pillar 1 tangent certifies:

- `base_budget`, `small_three_budget`, `zeta_cap`, `quadratic_payment`, `terminal_payment`, `head_nonneg`, and `fourth_nonneg` exactly in $\mathbb{Q}$.
- All $515$ finite degrees $d = 5, \dots, 519$ satisfy $\mathrm{coeff}(d) - c \ge 0.00178862 > 0$.
- The infinite tail $d \ge 520$ satisfies $\alpha_{519} \ge \alpha_{\mathrm{tail}}$, $Q_2 > 0$, and global quadratic lower bound $-(F_0 + 1 + c) - Q_1^2 / (4 Q_2) \ge 95.105837 > 0$.
- Strict head-budget margin $c C - \mathrm{headBound} \ge 0.00202893 > 0$.
- **$N = 275$ exact rational bivariate sum-of-squares quadratic-cap Bellman stages** (`ExactQuadraticCapBellmanCertificates`, terminal line $(t_{260}, -t_{260})$, exact $3 \times 3$ PSD verification for every $\mu_i > 0$ stage and exact discriminant check for every $\mu_i = 0$ stage) proving $q = 1.0548808000$ via $q(a_0 q + b_0) > C$, giving:

$$
C_P^{\mathrm{iso}} \;\le\; 1 + K q \;=\; 13.767065778090 \quad (-0.015637 \text{ below } \text{[Tir2026-20c-v2]}).
$$

### Pillar 3 — Clean-Room $K = 24$ Spectral-Weighted Bakry–Ledoux Buser Transfer

Using an independently synthesized $K = 24$ exact rational spectral-weight certificate at $a = 1/500{,}000$, $u_{\mathrm{tail}} = 8{,}800{,}000$, we certify $\Phi_w(u) \ge 1.000000108499 > 1$ for $u \ge u_{\mathrm{tail}}$ and $\Phi_w(u) \ge 1.000000000029 > 1$ across $[1, u_{\mathrm{tail}}]$ via complete gap-free adaptive secant-curvature bisection ($3{,}812$ leaves in V1; $3{,}917$ leaves in orthogonal V2), yielding

$$
I(w) \;\le\; 2.813010736679, \qquad C_{\mathrm{buser}} \;=\; \frac{I(w)^2}{\pi} \;\le\; 2.518795489169.
$$

---

## 3. Independent Dual Zero-Float Verification & Controls

Two algorithmically orthogonal, zero-float, zero-assert, pure-stdlib Python 3 verifiers (zero shared code) are provided alongside an AST auditor, an 80-digit `mpmath` cross-check, a positive-control replay of `[Tir2026-20c-v2]`, and 18 hostile planted-error negative controls:

| Component | Engine & Constraints | Result |
| --- | --- | --- |
| `audit_verifiers_ast.py` | Enforces `0` floats/complexes, `0` `/`, `0` `assert`, `0` banned imports (`math`, etc.; `fractions` also banned on V2), mandatory strict JSON `parse_float`/`parse_constant` | `AST_AUDIT_PASS` (`0` violations) |
| `verify_c20c_v1.py` (`-B -O -I -S`) | Pure stdlib (`json`, `pathlib`, `sys`, `fractions`), Machin $\pi$, base-10 $10^{24}/10^{36}$ outward fixed-point & Taylor `exp` | `CERTIFIED_PASS`: `5.888669050044 < 588867/100000` |
| `verify_c20c_v2.py` (`-B -O -I -S`) | Pure stdlib (`json`, `pathlib`, `sys` ONLY — NO `fractions`, NO `math`), raw `(num, den)` integer pairs + cross-multiplication, Störmer–Gauss $\pi$, binary $2^{84}/2^{128}/2^{160}$ fixed-point & Taylor `exp` | `CERTIFIED_PASS`: `5.888669050044 < 588867/100000` |
| Positive-control replay (`cert_c20c_tir2026_posctrl.json`) | Both V1 & V2 under `-B -O -I -S` on `[Tir2026-20c-v2]` (`5892013/1000000`) | `CERTIFIED_PASS` (`5.892012018250`) on both V1 & V2 |
| `crosscheck_mpmath_80.py` | Independent 80-digit `mpmath` recomputation of all 3 pillars | `MPMATH_80_CROSSCHECK_PASS` (`5.888669050043563...`) |
| `test_negative_controls.py` | `18` hostile planted-error mutations spanning Pillars 1, 2, Bellman SOS ($\mu=0$ & $\mu>0$), Pillar 3, JSON float injection, and overtight target | `ALL_CONTROLS_PASS` (`18/18` rejected by BOTH V1 & V2 under `-B -O -I -S`) |

### Reproduce Locally

```bash
python3 -B audit_verifiers_ast.py
python3 -B -O -I -S verify_c20c_v1.py cert_c20c_col2026.json
python3 -B -O -I -S verify_c20c_v2.py cert_c20c_col2026.json
python3 -B -O -I -S verify_c20c_v1.py cert_c20c_tir2026_posctrl.json
python3 -B -O -I -S verify_c20c_v2.py cert_c20c_tir2026_posctrl.json
python3 -B test_negative_controls.py
python3 -B crosscheck_mpmath_80.py
```

---

## 4. Artifact SHA-256 Manifest

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `audit_verifiers_ast.py` | 4,014 | `45456c1d980ada22c404ac247b7e0da6b1785be4e34eb68c906dcdb497d24956` |
| `cert_c20c_col2026.json` | 65,309 | `79c4ff48cbcc21d901b93b320913e6e6a823de572eb2d322f3bc2aa20d6458de` |
| `cert_c20c_tir2026_posctrl.json` | 64,560 | `aae107b432a8a96b50deb6328262c2c31ad1340b63a8e94126f4a252f6a14af4` |
| `crosscheck_mpmath_80.py` | 9,638 | `b4d0f298ffda0acea61bbb2a5b1b832a894eb4aef2e8536252f0f2c5718569c8` |
| `test_negative_controls.py` | 7,543 | `8a3d769c0986fd8b15f356da93343722108a0318ce9e63d9e8b7cee01f684643` |
| `verify_c20c_v1.py` | 29,677 | `cb986dd12276a17b51a8891108168353cdcdc7ef0a034a5720e76d44f651b468` |
| `verify_c20c_v2.py` | 28,903 | `fca59e9f4831f1cd8750e7d6b45a9cec2372c63103550f0812fa15a06d60d601` |

---

## 5. Scope & AI-Assistance Disclosure

- **Scope:** The exact rational verifiers certify the finite rational-pole concave barrier (Pillar 1), the $M=260$ weighted Appell finite head + exact infinite tail + $N=275$ bivariate SOS Bellman stages (Pillar 2), the $K=24$ spectral positivity & transfer constant (Pillar 3), and the combined bound $C_{20c} < 588867/100000 = 5.88867^*$. Analytic reduction theorems are inherited verbatim from Zhao's Lean 4.36 verified `KLS15` (`OriginalCubic4013023465`, `GenericVariableBarrierAssembly`, `RawCubicQuarticTransfer`, `RawCubicQuarticWeightedBudget`, `ExactQuadraticCapBellmanCertificates`, `WeightedOrbitBellmanTail`) and `[Iqb2026r]` (Proposition 4.1 & Lemma 4.2). Marked `*` pending independent third-party replay.
- **Disclosure:** Prepared with AI assistance for barrier/certificate optimization, dual verifier implementation, and documentation under the direction, review, and verification of Theo Coleman (BespokeWorks AI Ltd).
