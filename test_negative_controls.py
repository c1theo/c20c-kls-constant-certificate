#!/usr/bin/env python3
"""
Hostile Negative-Control & Positive-Control Test Suite for [Col2026-20c].

Runs BOTH independent zero-float verifiers (verify_c20c_v1.py and verify_c20c_v2.py)
under isolated bytecode-free, assertion-stripped, site-free Python subprocesses:
    python -B -O -I -S verify_c20c_v{1,2}.py <cert.json>

Verifies:
  - Positive Control 1: cert_c20c_col2026.json (< 588867/100000 = 5.88867*) PASSES V1 & V2.
  - Positive Control 2: cert_c20c_tir2026_posctrl.json (< 5892013/1000000) PASSES V1 & V2.
  - 18 Hostile Negative Controls spanning Pillar 1 (poly + rational poles + partition),
    Pillar 2 (finite degrees + tail + Bellman SOS mu=0 & mu>0 + initial contradiction),
    Pillar 3 (atoms + tail), JSON float/NaN injection, and overtight headline target:
    EVERY SINGLE ONE MUST BE REJECTED (non-zero exit) BY BOTH V1 AND V2!
"""
import copy
import json
import pathlib
import subprocess
import sys
import tempfile

BASE = pathlib.Path(__file__).resolve().parent
V1 = BASE / "verify_c20c_v1.py"
V2 = BASE / "verify_c20c_v2.py"
CERT_MAIN = BASE / "cert_c20c_col2026.json"
CERT_POS = BASE / "cert_c20c_tir2026_posctrl.json"


def run_isolated(verifier: pathlib.Path, cert_path: pathlib.Path) -> tuple[int, str, str]:
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-I", "-S", str(verifier), str(cert_path)],
        capture_output=True,
        text=True,
        timeout=60,
    )
    return proc.returncode, proc.stdout, proc.stderr


def main() -> None:
    # 1. Positive controls on BOTH V1 and V2 under -B -O -I -S
    pos_results = {}
    for label, cpath in [("Col2026-20c", CERT_MAIN), ("Tir2026-20c-v2-posctrl", CERT_POS)]:
        for vname, vpath in [("V1", V1), ("V2", V2)]:
            rc, out, err = run_isolated(vpath, cpath)
            if rc != 0:
                raise RuntimeError(f"Positive control {label} FAILED on {vname}: {err}")
            data = json.loads(out)
            if data.get("status") != "CERTIFIED_PASS":
                raise RuntimeError(f"Positive control {label} bad status on {vname}: {data}")
            pos_results[f"{label}:{vname}"] = {
                "C_20c_ub": data["C_20c_ub"],
                "target": data["target_c20c"],
            }

    # Check exact agreement between V1 and V2 C_20c_ub (to 12 decimals!)
    if pos_results["Col2026-20c:V1"]["C_20c_ub"] != pos_results["Col2026-20c:V2"]["C_20c_ub"]:
        raise RuntimeError(f"V1/V2 C_20c_ub mismatch: {pos_results}")

    base_cert = json.loads(CERT_MAIN.read_text(encoding="utf-8"))

    # Find first mu==0 stage and first mu>0 stage in Bellman for targeted SOS mutations
    mus_raw = base_cert["pillar2_poincare_weighted_appell"]["bellman"]["mus"]
    idx_mu0 = next(i for i, m in enumerate(mus_raw) if m[0] == 0)
    idx_mup = next(i for i, m in enumerate(mus_raw) if m[0] > 0)

    def m_p1_weaken_J(c):
        c["pillar1_concave_quartic_barrier"]["J"] -= 1500

    def m_p1_bad_H(c):
        c["pillar1_concave_quartic_barrier"]["H_raw"][0] -= 1

    def m_p1_gap(c):
        del c["pillar1_concave_quartic_barrier"]["intervals"][15]

    def m_p1_alpha_lt_half(c):
        c["pillar1_concave_quartic_barrier"]["intervals"][-1][3] = 4999
        c["pillar1_concave_quartic_barrier"]["intervals"][-1][4] = 10000

    def m_p1_neg_poly(c):
        c["pillar1_concave_quartic_barrier"]["phi_poly_terms"][1][1] *= -1

    def m_p1_pole_beta_ge_1(c):
        c["pillar1_concave_quartic_barrier"]["phi_pole_terms"][0][1] = c["pillar1_concave_quartic_barrier"]["phi_pole_terms"][0][2]

    def m_p1_tamper_B_support(c):
        c["pillar1_concave_quartic_barrier"]["B_support"][0] -= 1

    def m_p2_overtight_K(c):
        n, d = c["pillar2_poincare_weighted_appell"]["K"]
        c["pillar2_poincare_weighted_appell"]["K"] = [n - d // 100, d]

    def m_p2_tamper_t5(c):
        n, d = c["pillar2_poincare_weighted_appell"]["t"][3]
        c["pillar2_poincare_weighted_appell"]["t"][3] = [n + d // 10, d]

    def m_p2_break_tail_handoff(c):
        n, d = c["pillar2_poincare_weighted_appell"]["alpha"][-1]
        c["pillar2_poincare_weighted_appell"]["alpha"][-1] = [n - d // 1000, d]

    def m_p2_bellman_overtight_q(c):
        n, d = c["pillar2_poincare_weighted_appell"]["bellman"]["q"]
        c["pillar2_poincare_weighted_appell"]["bellman"]["q"] = [n - d // 1000, d]

    def m_p2_bellman_tamper_mu0(c):
        b = c["pillar2_poincare_weighted_appell"]["bellman"]["lines"][idx_mu0][1]
        b[0] += b[1] // 1000

    def m_p2_bellman_tamper_mup(c):
        b = c["pillar2_poincare_weighted_appell"]["bellman"]["lines"][idx_mup][1]
        b[0] += b[1] // 1000

    def m_p2_bellman_terminal_line(c):
        c["pillar2_poincare_weighted_appell"]["bellman"]["lines"][-1][1][0] += 1

    def m_p3_corrupt_atom(c):
        c["pillar3_buser_spectral"]["atoms"][-1][2] = (c["pillar3_buser_spectral"]["atoms"][-1][2] * 9) // 10

    def m_p3_short_u_tail(c):
        c["pillar3_buser_spectral"]["u_tail"] //= 2

    def m_overtight_target(c):
        c["target_c20c"] = [588866, 100000]

    json_cases = [
        ("NC01_p1_weaken_J", m_p1_weaken_J),
        ("NC02_p1_tampered_H_raw", m_p1_bad_H),
        ("NC03_p1_interval_gap", m_p1_gap),
        ("NC04_p1_alpha_lt_half", m_p1_alpha_lt_half),
        ("NC05_p1_negative_poly_coeff", m_p1_neg_poly),
        ("NC06_p1_pole_beta_ge_1", m_p1_pole_beta_ge_1),
        ("NC07_p1_tampered_B_support", m_p1_tamper_B_support),
        ("NC08_p2_overtight_K", m_p2_overtight_K),
        ("NC09_p2_tampered_t5", m_p2_tamper_t5),
        ("NC10_p2_tail_handoff_broken", m_p2_break_tail_handoff),
        ("NC11_p2_bellman_overtight_q", m_p2_bellman_overtight_q),
        ("NC12_p2_bellman_sos_mu0_tamper", m_p2_bellman_tamper_mu0),
        ("NC13_p2_bellman_sos_mupos_tamper", m_p2_bellman_tamper_mup),
        ("NC14_p2_bellman_terminal_line_tamper", m_p2_bellman_terminal_line),
        ("NC15_p3_corrupted_buser_atom", m_p3_corrupt_atom),
        ("NC16_p3_insufficient_u_tail", m_p3_short_u_tail),
        ("NC17_overtight_headline_target", m_overtight_target),
    ]

    refused = []
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = pathlib.Path(tmpdir)
        for name, mutator in json_cases:
            mut = copy.deepcopy(base_cert)
            mutator(mut)
            p = tmp / f"{name}.json"
            p.write_text(json.dumps(mut), encoding="utf-8")
            rc1, _, _ = run_isolated(V1, p)
            rc2, _, _ = run_isolated(V2, p)
            if rc1 == 0 or rc2 == 0:
                raise RuntimeError(f"NEGATIVE CONTROL NOT REJECTED: {name} (rc1={rc1}, rc2={rc2})")
            refused.append(name)

        # NC18: JSON float / NaN injection (must be rejected by strict JSON parser in BOTH V1 and V2!)
        raw_float = CERT_MAIN.read_text(encoding="utf-8").replace('"J":93400', '"J":93400.0', 1)
        p_fl = tmp / "NC18_json_float_injection.json"
        p_fl.write_text(raw_float, encoding="utf-8")
        rc1, _, _ = run_isolated(V1, p_fl)
        rc2, _, _ = run_isolated(V2, p_fl)
        if rc1 == 0 or rc2 == 0:
            raise RuntimeError(f"NEGATIVE CONTROL NOT REJECTED: NC18_json_float_injection (rc1={rc1}, rc2={rc2})")
        refused.append("NC18_json_float_injection")

    summary = {
        "status": "ALL_CONTROLS_PASS",
        "positive_controls": pos_results,
        "negative_controls_total": len(refused),
        "negative_controls_refused_by_both_v1_and_v2": refused,
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
