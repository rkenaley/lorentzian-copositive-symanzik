/-
  InertiaTwoMathlib.WorldlineGravityCGA
  =====================================
  Milestone 5B: 2PM Classical & Quantum Gravity — Worldline QFT (WQFT) & Heavy-Mass
  Effective Theory (HEFT) Mixed Quadratic + Linearized Symanzik Collapse via
  Conformal Geometric Algebra `Cl_{2, d+1}` in Mathlib4
  (0 `sorry`, 0 `native_decide`, standard axioms only).

  In Post-Minkowskian gravitational scattering of compact bodies / black holes
  (2PM = 1-loop in WQFT / HEFT), Feynman integrals combine:
    - `nQ` quadratic graviton / massive matter propagators `(l - x_i)^2 - m_i^2`, AND
    - `nL` linearized heavy-mass / eikonal worldline propagators `2 (u_a · l + ω_a)`.

  In Lorentzian Conformal Geometric Algebra `Cl_{2, d+1}`:
    - Quadratic propagators are CGA mass-shell spheres `X_i = cgaSphere d t_i s_i m_i` (`X_i · n_∞ = 1`).
    - Linearized worldline propagators are CGA flat hyperplanes `H_a = cgaHyperplane d u0_a us_a ω_a` (`H_a · n_∞ = 0`).

  Core Theorems:
    1. `cga_hyperplane_properties`: `H · n_∞ = 0`, `Q(H) = u_0^2 - ∑_k u_k^2`, and exact
       linearized on-shell incidence inside `CliffordAlgebra (cgaQuadForm d)`:
         `ι(P(l)) * ι(H) + ι(H) * ι(P(l)) = algebraMap ℝ _ (2 * (l_0 u_0 - ∑_k l_k u_k + ω))`.
    2. `worldline_2pm_quadForm_eq_schwinger`: The Clifford Gram matrix `worldline2PMSymanzikR`
       of `nQ` spheres + `nL` hyperplanes equals the EXACT Schwinger-parameterized 1-loop
       2PM Symanzik polynomial:
         `(α, β)^T Y_PM (α, β)
            = (∑ α_i) * (∑ α_i (m_i^2 - x_i^2) + 2 ∑ β_a ω_a)
              + (∑ α_i t_i + ∑ β_a u0_a)^2 - ∑_k (∑ α_i s_{ik} + ∑ β_a us_{ak})^2`.
    3. `worldline_2pm_symanzik_all_N_spn_and_triangle_real`:
       **2PM Worldline/HEFT Zero Horn-Gap & Triangle-Sufficiency Theorem:**
       For EVERY `nQ, nL, d ∈ ℕ` and arbitrary graviton/matter dual momenta, masses,
       black-hole 4-velocities `u_a`, and worldline offsets `ω_a`:
         - `HasInertiaTwoDecomp Y_PM` (`n_+(Y_PM) ≤ 2`),
         - Zero Horn gap: `IsCoposR Y_PM → (IsRankTwoPSDR Y_PM ∨ IsRankOneSPNR Y_PM) ∧ IsSPNR Y_PM`,
         - **2PM Triangle-Sufficiency:** `IsCoposR Y_PM ↔ ∀ s ≤ 3, ∀ f : Fin s ↪ Fin (nQ + nL), IsCoposR (principalSub f Y_PM)`.
-/

import InertiaTwoMathlib.ConformalGeometricAlgebra

open scoped Matrix BigOperators

namespace InertiaTwoMathlib

/-- CGA flat hyperplane vector `H = u + ω n_∞ = (ω, u_0, -ω, u_s) ∈ ℝ^{2, d+1}`
    representing a linearized heavy-mass / worldline / eikonal propagator
    `2 (u · l + ω) = 0`. -/
def cgaHyperplane (d : ℕ) (u0 : ℝ) (us : Fin d → ℝ) (ω : ℝ) : CGAVec d :=
  (ω, u0, -ω, us)

theorem cgaHyperplane_dot_ninf (d : ℕ) (u0 : ℝ) (us : Fin d → ℝ) (ω : ℝ) :
    cgaDot d (cgaHyperplane d u0 us ω) (cgaNinf d) = 0 := by
  simp only [cgaDot, cgaHyperplane, cgaNinf, mul_zero, Finset.sum_const_zero]
  ring

theorem cgaHyperplane_sq (d : ℕ) (u0 : ℝ) (us : Fin d → ℝ) (ω : ℝ) :
    cgaQuadForm d (cgaHyperplane d u0 us ω) = u0 ^ 2 - ∑ a : Fin d, us a ^ 2 := by
  simp only [cgaQuadForm_apply, cgaHyperplane]
  ring

/-- **Linearized Worldline On-Shell Incidence in `CliffordAlgebra (cgaQuadForm d)`:**
      `ι(P(l)) * ι(H) + ι(H) * ι(P(l)) = algebraMap ℝ _ (2 * (l_0 u_0 - ∑_k l_k u_k + ω))`. -/
theorem cga_clifford_null_hyperplane_incidence (d : ℕ)
    (l0 u0 : ℝ) (ls us : Fin d → ℝ) (ω : ℝ) :
    let ι := CliffordAlgebra.ι (cgaQuadForm d)
    ι (cgaNullPt d l0 ls) * ι (cgaHyperplane d u0 us ω) +
    ι (cgaHyperplane d u0 us ω) * ι (cgaNullPt d l0 ls) =
      algebraMap ℝ (CGA d) (2 * (l0 * u0 - (∑ a : Fin d, ls a * us a) + ω)) := by
  intro ι
  rw [CliffordAlgebra.ι_mul_ι_add_swap, cgaQuadForm_polar]
  congr 1
  simp only [cgaDot, cgaNullPt, cgaSphere, cgaHyperplane]
  ring

/-- Combined CGA vector family for `nQ` quadratic graviton/matter propagators (spheres)
    followed by `nL` linearized worldline/eikonal propagators (hyperplanes). -/
noncomputable def worldline2PMVecs {nQ nL : ℕ} (d : ℕ)
    (t : Fin nQ → ℝ) (s : Fin nQ → Fin d → ℝ) (m : Fin nQ → ℝ)
    (u0 : Fin nL → ℝ) (us : Fin nL → Fin d → ℝ) (ω : Fin nL → ℝ) :
    Fin (nQ + nL) → CGAVec d :=
  Fin.addCases (fun i => cgaSphere d (t i) (s i) (m i))
               (fun a => cgaHyperplane d (u0 a) (us a) (ω a))

/-- The exact `(nQ + nL) × (nQ + nL)` 2PM Worldline QFT / HEFT Symanzik matrix
    defined as the Clifford inner-product Gram matrix in `Cl_{2, d+1}`. -/
noncomputable def worldline2PMSymanzikR {nQ nL : ℕ} (d : ℕ)
    (t : Fin nQ → ℝ) (s : Fin nQ → Fin d → ℝ) (m : Fin nQ → ℝ)
    (u0 : Fin nL → ℝ) (us : Fin nL → Fin d → ℝ) (ω : Fin nL → ℝ) :
    Matrix (Fin (nQ + nL)) (Fin (nQ + nL)) ℝ :=
  cgaGramMatrix d (worldline2PMVecs d t s m u0 us ω)

/-- **Exact Schwinger-Parameterized 2PM Quadratic Form Identity:**
    Evaluated on Schwinger parameters `(α, β) = Fin.append α β`, `worldline2PMSymanzikR`
    equals the textbook 1-loop mixed quadratic + linearized Symanzik polynomial:
      `A * (∑_i α_i (m_i^2 - x_i^2) + 2 ∑_a β_a ω_a) + (B_0)^2 - ∑_k (B_k)^2`,
    where `A = ∑_i α_i`, `B_0 = ∑_i α_i t_i + ∑_a β_a u0_a`,
    `B_k = ∑_i α_i s_{ik} + ∑_a β_a us_{ak}`! -/
theorem worldline_2pm_quadForm_eq_schwinger {nQ nL : ℕ} (d : ℕ)
    (t : Fin nQ → ℝ) (s : Fin nQ → Fin d → ℝ) (m : Fin nQ → ℝ)
    (u0 : Fin nL → ℝ) (us : Fin nL → Fin d → ℝ) (ω : Fin nL → ℝ)
    (α : Fin nQ → ℝ) (β : Fin nL → ℝ) :
    let v : Fin (nQ + nL) → ℝ := Fin.addCases α β
    let A : ℝ := ∑ i : Fin nQ, α i
    let Rlin : ℝ := (∑ i : Fin nQ, α i * (m i ^ 2 - (t i ^ 2 - ∑ k : Fin d, s i k ^ 2))) +
                    2 * ∑ a : Fin nL, β a * ω a
    let B0 : ℝ := (∑ i : Fin nQ, α i * t i) + (∑ a : Fin nL, β a * u0 a)
    let Bk : Fin d → ℝ := fun k => (∑ i : Fin nQ, α i * s i k) + (∑ a : Fin nL, β a * us a k)
    quadFormR (worldline2PMSymanzikR d t s m u0 us ω) v =
      A * Rlin + B0 ^ 2 - ∑ k : Fin d, (Bk k) ^ 2 := by
  intro v A Rlin B0 Bk
  let V := worldline2PMVecs d t s m u0 us ω
  -- First expand `quadFormR (cgaGramMatrix d V) v` via the four coordinate sums of `V`:
  have hsq : ∀ w : Fin (nQ + nL) → ℝ,
      (∑ i : Fin (nQ + nL), ∑ j : Fin (nQ + nL), v i * (w i * w j) * v j) =
        (∑ i : Fin (nQ + nL), v i * w i) ^ 2 := by
    intro w
    have h1 : ∀ i j, v i * (w i * w j) * v j = (v i * w i) * (v j * w j) := fun i j => by ring
    simp_rw [h1]
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hgram : quadFormR (cgaGramMatrix d V) v =
      (∑ i, v i * (V i).1) ^ 2 + (∑ i, v i * (V i).2.1) ^ 2 -
      (∑ i, v i * (V i).2.2.1) ^ 2 - ∑ k : Fin d, (∑ i, v i * (V i).2.2.2 k) ^ 2 := by
    unfold quadFormR cgaGramMatrix
    simp only [Matrix.of_apply, cgaDot]
    have hsplit : ∀ i j : Fin (nQ + nL),
        v i * ((V i).1 * (V j).1 + (V i).2.1 * (V j).2.1 - (V i).2.2.1 * (V j).2.2.1 -
               ∑ k : Fin d, (V i).2.2.2 k * (V j).2.2.2 k) * v j =
        v i * ((V i).1 * (V j).1) * v j + v i * ((V i).2.1 * (V j).2.1) * v j -
        v i * ((V i).2.2.1 * (V j).2.2.1) * v j -
        ∑ k : Fin d, v i * ((V i).2.2.2 k * (V j).2.2.2 k) * v j := by
      intro i j
      rw [mul_sub, mul_sub, mul_add, sub_mul, sub_mul, add_mul, Finset.mul_sum, Finset.sum_mul]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsq, hsq, hsq]
    congr 1
    calc
      (∑ i, ∑ j, ∑ k : Fin d, v i * ((V i).2.2.2 k * (V j).2.2.2 k) * v j)
        = ∑ i, ∑ k : Fin d, ∑ j, v i * ((V i).2.2.2 k * (V j).2.2.2 k) * v j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin d, ∑ i, ∑ j, v i * ((V i).2.2.2 k * (V j).2.2.2 k) * v j :=
            Finset.sum_comm
      _ = ∑ k : Fin d, (∑ i, v i * (V i).2.2.2 k) ^ 2 :=
            Finset.sum_congr rfl fun k _ => hsq _
  change quadFormR (cgaGramMatrix d V) v = _
  rw [hgram]
  -- Evaluate the four linear forms `(V ·).1`, `(V ·).2.1`, `(V ·).2.2.1`, `(V ·).2.2.2 k`:
  have hS1 : (∑ i : Fin (nQ + nL), v i * (V i).1) = (A + Rlin) / 2 := by
    rw [Fin.sum_univ_add]
    simp only [v, V, worldline2PMVecs, Fin.addCases_left, Fin.addCases_right, cgaSphere, cgaHyperplane]
    have hL : (∑ i : Fin nQ, α i * ((1 + (m i ^ 2 - (t i ^ 2 - ∑ k : Fin d, s i k ^ 2))) / 2)) =
        (A + ∑ i : Fin nQ, α i * (m i ^ 2 - (t i ^ 2 - ∑ k : Fin d, s i k ^ 2))) / 2 := by
      dsimp only [A]
      rw [add_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hL]; dsimp only [Rlin]; ring
  have hSm : (∑ i : Fin (nQ + nL), v i * (V i).2.2.1) = (A - Rlin) / 2 := by
    rw [Fin.sum_univ_add]
    simp only [v, V, worldline2PMVecs, Fin.addCases_left, Fin.addCases_right, cgaSphere, cgaHyperplane]
    have hL : (∑ i : Fin nQ, α i * ((1 - (m i ^ 2 - (t i ^ 2 - ∑ k : Fin d, s i k ^ 2))) / 2)) =
        (A - ∑ i : Fin nQ, α i * (m i ^ 2 - (t i ^ 2 - ∑ k : Fin d, s i k ^ 2))) / 2 := by
      dsimp only [A]
      rw [sub_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hR : (∑ a : Fin nL, β a * -ω a) = -(∑ a : Fin nL, β a * ω a) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hL, hR]; dsimp only [Rlin]; ring
  have hSt : (∑ i : Fin (nQ + nL), v i * (V i).2.1) = B0 := by
    rw [Fin.sum_univ_add]
    simp only [v, V, worldline2PMVecs, Fin.addCases_left, Fin.addCases_right, cgaSphere, cgaHyperplane, B0]
  have hSs : ∀ k : Fin d, (∑ i : Fin (nQ + nL), v i * (V i).2.2.2 k) = Bk k := fun k => by
    rw [Fin.sum_univ_add]
    simp only [v, V, worldline2PMVecs, Fin.addCases_left, Fin.addCases_right, cgaSphere, cgaHyperplane, Bk]
  rw [hS1, hSm, hSt]
  simp_rw [hSs]
  ring

/-- **2PM WORLDLINE QFT / HEFT ZERO HORN-GAP & TRIANGLE-SUFFICIENCY THEOREM:**
    For EVERY `nQ, nL, d ∈ ℕ`, arbitrary quadratic graviton/matter momenta `(t, s, m)`,
    and arbitrary linearized black-hole worldlines `(u0, us, ω)` in `ℝ^{1,d}`:
      1. `worldline2PMSymanzikR` has positive inertia `n_+ ≤ 2` (`HasInertiaTwoDecomp`).
      2. Zero Horn gap: `IsCoposR Y_PM → (IsRankTwoPSDR Y_PM ∨ IsRankOneSPNR Y_PM) ∧ IsSPNR Y_PM`.
      3. **2PM Triangle-Sufficiency:** `IsCoposR Y_PM ↔ ∀ s ≤ 3, ∀ f : Fin s ↪ Fin (nQ + nL), IsCoposR (principalSub f Y_PM)`. -/
theorem worldline_2pm_symanzik_all_N_spn_and_triangle_real {nQ nL : ℕ} (d : ℕ)
    (t : Fin nQ → ℝ) (s : Fin nQ → Fin d → ℝ) (m : Fin nQ → ℝ)
    (u0 : Fin nL → ℝ) (us : Fin nL → Fin d → ℝ) (ω : Fin nL → ℝ) :
    let Y := worldline2PMSymanzikR d t s m u0 us ω
    HasInertiaTwoDecomp Y ∧
    (IsCoposR Y → (IsRankTwoPSDR Y ∨ IsRankOneSPNR Y) ∧ IsSPNR Y) ∧
    (IsCoposR Y ↔
      ∀ (k : ℕ), k ≤ 3 → ∀ (f : Fin k ↪ Fin (nQ + nL)), IsCoposR (principalSub f Y)) := by
  intro Y
  have h := clifford_sig_p2_gram_all_N_spn_and_triangle_real d (worldline2PMVecs d t s m u0 us ω)
  exact ⟨cgaGramMatrix_has_inertia_two_decomp d (worldline2PMVecs d t s m u0 us ω), h.1, h.2⟩

end InertiaTwoMathlib
