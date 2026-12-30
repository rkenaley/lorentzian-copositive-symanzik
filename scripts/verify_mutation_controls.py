#!/usr/bin/env python3
"""
Seeded Lean 4 Mutation-Refusal Control Suite (C1-C15) for `lean4_core/`.

Each control mutates a single hypothesis, sign, or threshold constant in a
temporary copy of `lean4_core/` and verifies that the Lean 4 kernel strictly
REJECTS the mutated file (non-zero exit code). This guards against vacuous
hypotheses, tautological proof states, or unchecked `sorry` shortcuts.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_SRC = ROOT / "lean4_core"

MUTATIONS = [
    (
        "C1_LorentzInertia_WrongFactor",
        "LorentzianSymanzik/CopositiveFeynmanLorentz.lean",
        "(2 * q2 = L1 * L1 + 4 * (L2 * L2) - M1 * M1 - 4 * Ssp) ∧",
        "(2 * q2 = L1 * L1 + 2 * (L2 * L2) - M1 * M1 - 4 * Ssp) ∧",
    ),
    (
        "C2_LorentzBipartite_SameColor",
        "LorentzianSymanzik/CopositiveFeynmanLorentz.lean",
        "(∀ i j, i < N → j < N → negEdge i j → ¬ (isSink i ↔ isSink j)) ∧",
        "(∀ i j, i < N → j < N → negEdge i j → (isSink i ↔ isSink j)) ∧",
    ),
    (
        "C3_KleinianHorn_WrongFrobSign",
        "LorentzianSymanzik/CopositiveFeynmanLorentz.lean",
        "(frobDot 5 XHorn Y22 = -78 ∧",
        "(frobDot 5 XHorn Y22 = 78 ∧",
    ),
    (
        "C4_BipartiteM6_Wrong4DGram",
        "LorentzianSymanzik/CopositiveFeynmanLorentz.lean",
        "quadForm 6 M6 v = 30 * (c0 * c0) + 162 * (c1 * c1) + 456 * (c2 * c2) + 152 * (c3 * c3) ∧",
        "quadForm 6 M6 v = 30 * (c0 * c0) + 160 * (c1 * c1) + 456 * (c2 * c2) + 152 * (c3 * c3) ∧",
    ),
    (
        "C5_TwoPath_WrongLowerBound",
        "LorentzianSymanzik/InertiaTwoCopositive.lean",
        "-- (1) M_{ik} >= s\n    s ≤ M i k ∧",
        "-- (1) M_{ik} >= s\n    2 * s ≤ M i k ∧",
    ),
    (
        "C6_Axler4x4_StrengthenBound",
        "LorentzianSymanzik/InertiaTwoCopositive.lean",
        "(s * S ≤ D ∨ s * S ≤ -D) ∧ D ≠ 0 ∧",
        "(2 * s * S ≤ D ∨ 2 * s * S ≤ -D) ∧ D ≠ 0 ∧",
    ),
    (
        "C7_Lyapunov4x4_FlipSign",
        "LorentzianSymanzik/InertiaTwoCopositive.lean",
        "d01 ≠ 0 ∧ d23 ≠ 0 ∧ 0 < d01 * d23 * (p * t - q * r) := by",
        "d01 ≠ 0 ∧ d23 ≠ 0 ∧ d01 * d23 * (p * t - q * r) < 0 := by",
    ),
    (
        "C8_AllNAssembly_WrongRank1Sign",
        "LorentzianSymanzik/InertiaTwoCopositive.lean",
        "(∀ i j, i < N → j < N → s * (v i * v j) ≤ M i j) := by",
        "(∀ i j, i < N → j < N → 2 * s * (v i * v j) ≤ M i j) := by",
    ),
    (
        "C9_Sunrise_AboveThreshold",
        "LorentzianSymanzik/TwoLoopCubicSymanzik.lean",
        "s ≤ (m1 + m2 + m3) * (m1 + m2 + m3)) := by",
        "s ≤ (m1 + m2 + m3) * (m1 + m2 + m3) + 1) := by",
    ),
    (
        "C10_2LoopAdjugateSOS_WrongSign",
        "LorentzianSymanzik/TwoLoopCubicSymanzik.lean",
        "(adjQuad = sosSum) ∧",
        "(adjQuad = -sosSum) ∧",
    ),
    (
        "C11_Kleinian2Loop_MasslessInSOS6",
        "LorentzianSymanzik/TwoLoopCubicSymanzik.lean",
        "(∀ s : Int, 0 < s → ¬ IsLevel0SOS6 6 s (pbT6 1 0)) ∧",
        "(∀ s : Int, 0 < s → IsLevel0SOS6 6 s (pbT6 1 0)) ∧",
    ),
    (
        "C12_Kleinian2Loop_AllMassiveWrongDot",
        "LorentzianSymanzik/TwoLoopCubicSymanzik.lean",
        "(frobDot3 6 (dualYPB 200 5160000 60512727273) (pbT6 100 1) = -71812800 ∧",
        "(frobDot3 6 (dualYPB 200 5160000 60512727273) (pbT6 100 1) = 71812800 ∧",
    ),
    (
        "C13_3LoopAdjugate_WrongFactor",
        "LorentzianSymanzik/ThreeLoopCauchyBinetSOS.lean",
        "(2 * adjQuad = sosSum2) ∧",
        "(3 * adjQuad = sosSum2) ∧",
    ),
    (
        "C14_3LoopBanana_AboveThreshold",
        "LorentzianSymanzik/ThreeLoopCauchyBinetSOS.lean",
        "s ≤ (m1 + m2 + m3 + m4) * (m1 + m2 + m3 + m4)) := by",
        "s ≤ (m1 + m2 + m3 + m4) * (m1 + m2 + m3 + m4) + 1) := by",
    ),
    (
        "C15_AllLoopBanana_AboveThreshold",
        "LorentzianSymanzik/ThreeLoopCauchyBinetSOS.lean",
        "s ≤ sumFin m E * sumFin m E) := by",
        "s ≤ sumFin m E * sumFin m E + 1) := by",
    ),
]


def run_control(name: str, rel_file: str, target: str, replacement: str, env: dict) -> bool:
    with tempfile.TemporaryDirectory(prefix=f"lean_ctrl_{name}_") as tmp:
        work_lean = Path(tmp) / "lean4_core"
        shutil.copytree(LEAN_SRC, work_lean, ignore=shutil.ignore_patterns(".lake"))
        if (LEAN_SRC / ".lake").exists():
            shutil.copytree(LEAN_SRC / ".lake", work_lean / ".lake")
        f = work_lean / rel_file
        txt = f.read_text(encoding="utf-8")
        if target not in txt:
            print(f"[ERROR] {name}: target snippet not found in {rel_file}")
            return False
        f.write_text(txt.replace(target, replacement, 1), encoding="utf-8")
        mod_name = "LorentzianSymanzik." + Path(rel_file).stem
        proc = subprocess.run(
            ["lake", "build", mod_name],
            cwd=str(work_lean),
            env=env,
            capture_output=True,
            text=True,
            timeout=90,
        )
        refused = proc.returncode != 0
        status = "REFUSED (PASS)" if refused else "ACCEPTED (FAIL!)"
        print(f"  [{status}] {name:38s} -> exit={proc.returncode}")
        return refused


def main() -> None:
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.exists():
        env["PATH"] = str(elan_bin) + os.pathsep + env.get("PATH", "")

    print(f"Running {len(MUTATIONS)} Class-A seeded Lean 4 mutation-refusal controls (C1-C{len(MUTATIONS)})...")
    passed = sum(1 for args in MUTATIONS if run_control(*args, env=env))
    print(f"\nMutation control summary: {passed}/{len(MUTATIONS)} REFUSED by Lean 4 kernel.")
    if passed != len(MUTATIONS):
        sys.exit(1)


if __name__ == "__main__":
    main()
