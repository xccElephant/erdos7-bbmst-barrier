#!/usr/bin/env python3
"""
Standalone verification runner and assertion checker for:
  "A Structural Barrier in the Prime-by-Prime BBMST Union-Bound Framework
   for the Erdős–Selfridge Odd Covering Conjecture (Erdős Problem #7)"

Zero external dependencies (Python 3 standard library + g++ C++17).

Usage:
  python3 scripts/verify_all.py              # compile C++17, run live, verify all assertions
  python3 scripts/verify_all.py --check-only # verify existing data/verification_results.json
"""

from __future__ import annotations

import argparse
import json
import math
import subprocess
import sys
from pathlib import Path


def assert_close(actual: float, target: float, tol: float, label: str) -> None:
    if abs(actual - target) > tol:
        raise AssertionError(
            f"[FAIL] {label}: actual={actual:.6f}, expected={target:.6f} +/- {tol:.6f}"
        )
    print(f"  [PASS] {label}: {actual:.6f} (expected {target:.6f} +/- {tol:.6f})")


def assert_gt(actual: float, threshold: float, label: str) -> None:
    if not (actual > threshold):
        raise AssertionError(
            f"[FAIL] {label}: actual={actual:.6f} is NOT > {threshold:.6f}"
        )
    print(f"  [PASS] {label}: {actual:.6f} > {threshold:.6f}")


def assert_lt(actual: float, threshold: float, label: str) -> None:
    if not (actual < threshold):
        raise AssertionError(
            f"[FAIL] {label}: actual={actual:.6f} is NOT < {threshold:.6f}"
        )
    print(f"  [PASS] {label}: {actual:.6f} < {threshold:.6f}")


def verify_json(data: dict) -> None:
    print("Checking Suite 1 (Literature Benchmarks)...")
    s1 = data["suite1_benchmarks"]
    assert data["primes_up_to_1e7"] == 664579
    assert data["smooth_states_H36000"] == 513
    assert_close(s1["div5_paper"], 0.836492, 5e-6, "Dai-Li-Li-Yi Thm 1.1 (5 | Q)")
    assert_close(s1["div9_paper"], 0.999443, 5e-6, "Dai-Li-Li-Yi Thm 1.1 (9 | Q, Table 2)")
    assert_lt(s1["div9_adjoint_opt"], 0.9990, "9 | Q adjoint-optimal delta_p")
    assert_lt(s1["v3_eq_1_equiv"], 1.0, "v_3(Q)=1 equivalence")
    assert_close(s1["m_ge_15_paper"], 0.940447, 5e-6, "Dai-Li-Li-Yi Thm 1.2 (m >= 15)")
    assert_close(s1["m_eq_13_paper"], 0.961597, 5e-6, "Dai-Li-Li-Yi Thm 1.2 (m = 13)")
    assert_close(s1["m_eq_11_paper"], 0.993768, 5e-6, "Dai-Li-Li-Yi Thm 1.2 (m = 11)")
    assert_lt(s1["odd_squarefree_opt"], 0.56, "Odd squarefree BBMST (2021)")

    gok = s1["gokalp_7ndivQ_frontier"]
    for key in ["2,1", "2,2", "2,3", "3,1", "3,2", "4,1"]:
        assert_lt(gok[key], 1.0, f"Gokalp 7 not| Q closed case (v3,v5)=({key})")
    for key in ["3,3", "4,2"]:
        assert_gt(gok[key], 1.0, f"Gokalp 7 not| Q open frontier (v3,v5)=({key})")

    print("\nChecking Suite 2 (Surviving Branches, Sec. 3 T_p, Shearer, Finite Ring)...")
    s2 = data["suite2_surviving_branches"]
    for br in ["m9", "m7", "m5", "m3"]:
        assert_gt(s2[br]["net"], 1.0, f"Surviving branch {br} remains > 1 after exact Sec. 3 T_p")
    assert_lt(s2["m9"]["sec3_exact_Tp"], 0.02, "Sec. 3 T_p saving on m=9 is < 0.02")
    assert_lt(s2["m3"]["sec3_exact_Tp"], 0.02, "Sec. 3 T_p saving on m=3 is < 0.02")
    sh3 = {entry["max_p"]: entry for entry in s2["shearer_m3"]}
    assert sh3[11]["valid"] and sh3[11]["total"] > 1.49
    assert not sh3[13]["valid"], "Shearer must fail at P0={3,5,7,11,13}"
    print(f"  [PASS] Shearer m=3 optimal valid prefix P0={{3..11}}: {sh3[11]['total']:.6f} > 1; fails at P0={{3..13}}")

    fr = s2["finite_ring_675675"]
    assert_lt(fr["bbmst_distinct"], 1.0, "Finite ring Z/675675Z greedy distinct BBMST < 1")
    assert_gt(fr["bbmst_bispels9"], 1.0, "Finite ring Z/675675Z +two 9s BBMST > 1")

    print("\nChecking Suite 3 (Realizable Non-Covering Avoid-0 Barrier)...")
    s3 = data["suite3_avoid0_barrier"]
    assert s3["disjoint_packing_verified_p_le_101"] is True
    print("  [PASS] Explicit (p-2)-tower disjoint packing verified for 5 <= p <= 101, b = 5")

    hyb = s3["hybrid_instance_opt"]
    for k_lbl in ["K6", "K8", "K12"]:
        lo, hi = hyb[k_lbl]
        assert_gt(lo, 1.0, f"Hybrid {k_lbl} rigorous lower bracket under instance-optimal delta_p in [0, 1/2]")
        assert lo <= hi

    cap_lo, cap_hi = s3["capped_linear_instance_opt"]
    assert_gt(cap_lo, 1.40, "Idealized capped-linear lower bracket under instance-optimal delta_p")
    assert cap_lo <= cap_hi

    mc = s3["explicit_Mp_hybrid_mc"]
    for sched in [
        "under_K0_opt_deltas",
        "under_K6_opt_deltas",
        "under_K8_opt_deltas",
        "under_uniform_040",
        "under_uniform_050",
        "under_d3_0_rest_035",
    ]:
        mean = mc[sched]["mean"]
        se = mc[sched]["se"]
        assert_gt(mean, 1.0, f"Explicit M_p hybrid avoid-0 ({sched}, SE={se:.4f})")

    print("\nALL VERIFICATION ASSERTIONS PASSED.")


def main() -> int:
    parser = argparse.ArgumentParser(description="Compile, run, and verify Erdős #7 BBMST barrier suite.")
    parser.add_argument("--check-only", action="store_true", help="Only validate existing data/verification_results.json.")
    parser.add_argument("--cxx", default="g++", help="C++17 compiler (default: g++).")
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    src_path = repo_root / "src" / "bbmst_barrier_verify.cpp"
    json_path = repo_root / "data" / "verification_results.json"
    bin_path = repo_root / "build_bbmst_barrier_verify"

    if not args.check_only:
        print(f"Compiling {src_path} with {args.cxx} -O3 -std=c++17...")
        subprocess.run(
            [args.cxx, "-O3", "-std=c++17", "-Wall", "-Wextra", str(src_path), "-o", str(bin_path)],
            check=True,
        )
        try:
            print(f"Running {bin_path.name} -> {json_path} ...")
            subprocess.run([str(bin_path), "--json", str(json_path)], check=True)
        finally:
            if bin_path.exists():
                bin_path.unlink()

    if not json_path.exists():
        print(f"ERROR: {json_path} does not exist.", file=sys.stderr)
        return 1

    with json_path.open("r", encoding="utf-8") as f:
        data = json.load(f)

    verify_json(data)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
