#!/usr/bin/env python3
r"""
Seeded Mathlib4 Mutation-Refusal Control Suite (M1-M6) for `mathlib4/InertiaTwoMathlib/`.

Each control mutates a single hypothesis, dimension bound, sign, or threshold constant
in a temporary copy of a Mathlib4 module and checks via `lake env lean` (using the
prebuilt `.lake` cache with zero copying) that Lean 4's kernel strictly REJECTS the
mutated theorem!
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MATHLIB_DIR = ROOT / "mathlib4"

MUTATIONS = [
    (
        "M1_TriangleSufficiency_TightenTo2",
        "InertiaTwoMathlib/SupportReduction.lean",
        "∀ (s : ℕ), s ≤ 3 → ∀ (f : Fin s ↪ Fin N),",
        "∀ (s : ℕ), s ≤ 2 → ∀ (f : Fin s ↪ Fin N),",
    ),
    (
        "M2_AdS4PoincarePatch_FlipDualSign",
        "InertiaTwoMathlib/CosmologicalConstantDichotomy.lean",
        "have hdot0 : (∑ i : Fin 5, ∑ j : Fin 5, hornDualXH i j * Y0 i j) = -(75528641 / 289000) := by",
        "have hdot0 : (∑ i : Fin 5, ∑ j : Fin 5, hornDualXH i j * Y0 i j) = (75528641 / 289000) := by",
    ),
    (
        "M3_AllLoopParityZero_WeakenHalfDeg",
        "InertiaTwoMathlib/AllLoopParityZero.lean",
        "(π.card + 2 * h = L + 1 → 2 ≤ h → ∀ μ ν : MonoBasis E h, G μ ν = 0)",
        "(π.card + 2 * h = L + 1 → 1 ≤ h → ∀ μ ν : MonoBasis E h, G μ ν = 0)",
    ),
    (
        "M4_Worldline2PM_WrongHyperplaneSign",
        "InertiaTwoMathlib/WorldlineGravityCGA.lean",
        "algebraMap ℝ (CGA d) (2 * (l0 * u0 - (∑ a : Fin d, ls a * us a) + ω))",
        "algebraMap ℝ (CGA d) (2 * (l0 * u0 + (∑ a : Fin d, ls a * us a) + ω))",
    ),
    (
        "M5_PetrovWeyl_TightenAllPetrovTo3",
        "InertiaTwoMathlib/PetrovCompleteClassification.lean",
        "∀ (s : ℕ), s ≤ 4 → ∀ (f : Fin s ↪ Fin N), IsCoposR (principalSub f G)",
        "∀ (s : ℕ), s ≤ 3 → ∀ (f : Fin s ↪ Fin N), IsCoposR (principalSub f G)",
    ),
    (
        "M6_ReggeCayleyMenger_FlipDetSign",
        "InertiaTwoMathlib/ReggeSimplexCGA.lean",
        "(reggeCayleyMengerR d t s).det = -(reggeEdgeGramR d t s).det := by",
        "(reggeCayleyMengerR d t s).det = (reggeEdgeGramR d t s).det := by",
    ),
]


def run_control(name: str, rel_file: str, target: str, replacement: str, env: dict) -> bool:
    src = MATHLIB_DIR / rel_file
    txt = src.read_text(encoding="utf-8")
    if target not in txt:
        print(f"  [ERROR] {name}: target snippet not found in {rel_file}", flush=True)
        return False
    mutated = txt.replace(target, replacement, 1)
    with tempfile.TemporaryDirectory(prefix=f"mathlib_ctrl_{name}_") as tmp:
        tmp_file = Path(tmp) / src.name
        tmp_file.write_text(mutated, encoding="utf-8")
        proc = subprocess.run(
            ["lake", "env", "lean", str(tmp_file)],
            cwd=str(MATHLIB_DIR),
            env=env,
            capture_output=True,
            text=True,
            timeout=180,
        )
        refused = proc.returncode != 0
        status = "REFUSED (PASS)" if refused else "ACCEPTED (FAIL!)"
        print(f"  [{status}] {name:38s} -> exit={proc.returncode}", flush=True)
        return refused


def main() -> None:
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.exists():
        env["PATH"] = str(elan_bin) + os.pathsep + env.get("PATH", "")

    print(f"Running {len(MUTATIONS)} Class-A seeded Mathlib4 mutation-refusal controls (M1-M{len(MUTATIONS)})...", flush=True)
    with ThreadPoolExecutor(max_workers=3) as pool:
        results = list(pool.map(lambda args: run_control(*args, env=env), MUTATIONS))
    passed = sum(1 for ok in results if ok)
    print(f"\nMathlib4 mutation control summary: {passed}/{len(MUTATIONS)} REFUSED by Lean 4 kernel.", flush=True)
    if passed != len(MUTATIONS):
        sys.exit(1)


if __name__ == "__main__":
    main()
