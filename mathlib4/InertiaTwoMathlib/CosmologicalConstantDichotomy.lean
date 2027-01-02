/-
  InertiaTwoMathlib.CosmologicalConstantDichotomy
  ===============================================
  Cosmological-Constant Sign Dichotomy for Constant-Curvature Lorentzian
  Chordal Symanzik Matrices over `ℝ` (0 `sorry`, standard axioms only):

  1. **De Sitter (`Λ > 0`, `dS_d ⊂ ℝ^{1,d}`):**
     For EVERY `N, d ∈ ℕ`, curvature radius `R : ℝ`, points `(X0, Xs)` on the
     de Sitter hyperboloid `(X0 i)^2 - ∑ a, (Xs i a)^2 = -R^2`, and arbitrary
     unequal masses `m : Fin N → ℝ`, the chordal Symanzik matrix
       `Y^{dS}_{ij} = (1/2) * (m_i^2 + m_j^2 - (X0_i - X0_j)^2 + ‖Xs_i - Xs_j‖^2)`
     has positive inertia `n_+(Y^{dS}) ≤ 2` and therefore ZERO Horn-matrix gap:
       `IsCoposR Y^{dS} → (IsRankTwoPSDR Y^{dS} ∨ IsRankOneSPNR Y^{dS}) ∧ IsSPNR Y^{dS}`.

  2. **Lorentzian Anti-de Sitter (`Λ < 0`, `AdS_{d+1} ⊂ ℝ^{2,d}`), Sub-Curvature Regime:**
     For equal masses `m^2 ≤ R^2` (including massless `m = 0`), points `(Xm1, X0, Xs)`
     on the AdS hyperboloid `(Xm1 i)^2 + (X0 i)^2 - ∑ a, (Xs i a)^2 = R^2` still
     satisfy `n_+(Y^{AdS}) ≤ 2` and ZERO Horn-matrix gap for all `N, d ∈ ℕ`.

  3. **Lorentzian Anti-de Sitter (`Λ < 0`, `AdS_3 ⊂ ℝ^{2,2}`), Super-Curvature Regime (`m > R`):**
     At the exact golden-ratio radius `cosh^2 ρ = φ = (1 + √5)/2`,
     `sinh^2 ρ = φ^{-1} = (√5 - 1)/2`, and super-curvature mass `m = (√5/2) R > R`
     (`R > 0`), five explicit points on the `AdS_3` hyperboloid satisfy:
       (a) Exact hyperboloid constraint `(Xm1 k)^2 + (X0 k)^2 - (Xs k 0)^2 - (Xs k 1)^2 = R^2`,
       (b) Zero embedding barycenter `∑ k, X_k = 0` (so NO single causal Poincaré
           patch `⟨N, X_k⟩ > 0` contains all 5 points under any `SO(2,2)` isometry!),
       (c) Exact Horn extreme ray identity `Y^{AdS_3} = ((5/4) R^2) • hornH5R`,
       (d) Strict membership in the exceptional gap `IsCoposR Y^{AdS_3} ∧ ¬ IsSPNR Y^{AdS_3}`,
           certified by Parrilo's Level-1 SOS identity for `H_5` and the doubly
           nonnegative Horn dual `X_H` (`⟨X_H, Y^{AdS_3}⟩ = -(25/4) R^2 < 0`).
-/

import InertiaTwoMathlib.UnifiedTheorem

open scoped Matrix BigOperators

namespace InertiaTwoMathlib

--------------------------------------------------------------------------------
-- Section 1. De Sitter (Λ > 0): Universal Zero Horn Gap
--------------------------------------------------------------------------------

/-- Constant-curvature de Sitter (`dS_d ⊂ ℝ^{1,d}`) chordal massive Symanzik matrix. -/
noncomputable def deSitterSymanzikR {N : ℕ} (d : ℕ)
    (X0 : Fin N → ℝ) (Xs : Fin N → Fin d → ℝ) (m : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  lorentzianSymanzikR d X0 Xs m

/-- On the de Sitter hyperboloid `(X0 i)^2 - ∑ a, (Xs i a)^2 = -R^2`,
    `deSitterSymanzikR` simplifies to the curved-space chordal Gram formula. -/
theorem desitter_symanzik_chordal_eq {N : ℕ} (d : ℕ) (R : ℝ)
    (X0 : Fin N → ℝ) (Xs : Fin N → Fin d → ℝ) (m : Fin N → ℝ)
    (hHyp : ∀ i : Fin N, (X0 i) ^ 2 - ∑ a : Fin d, (Xs i a) ^ 2 = -(R ^ 2))
    (i j : Fin N) :
    deSitterSymanzikR d X0 Xs m i j =
      ((m i ^ 2 + R ^ 2) + (m j ^ 2 + R ^ 2)) / 2
      + X0 i * X0 j - ∑ a : Fin d, Xs i a * Xs j a := by
  simp only [deSitterSymanzikR, lorentzianSymanzikR, Matrix.of_apply]
  have hsum :
      (∑ a : Fin d, (Xs i a - Xs j a) ^ 2) =
        (∑ a : Fin d, (Xs i a) ^ 2) + (∑ a : Fin d, (Xs j a) ^ 2) -
        2 * (∑ a : Fin d, Xs i a * Xs j a) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsum]
  have hi := hHyp i
  have hj := hHyp j
  linarith

/-- **De Sitter (`Λ > 0`) Zero Horn-Gap Theorem (All `N`, All `d`, All Unequal Masses):**
    Every copositive chordal massive Symanzik matrix on `dS_d ⊂ ℝ^{1,d}` lies in
    `PSD_N^(2) ∪ (PSD_N^(1) + N_N) ⊆ SPN_N`. -/
theorem desitter_symanzik_all_N_spn_real {N : ℕ} (d : ℕ) (R : ℝ)
    (X0 : Fin N → ℝ) (Xs : Fin N → Fin d → ℝ) (m : Fin N → ℝ)
    (_hHyp : ∀ i : Fin N, (X0 i) ^ 2 - ∑ a : Fin d, (Xs i a) ^ 2 = -(R ^ 2))
    (hCop : IsCoposR (deSitterSymanzikR d X0 Xs m)) :
    (IsRankTwoPSDR (deSitterSymanzikR d X0 Xs m) ∨
      IsRankOneSPNR (deSitterSymanzikR d X0 Xs m)) ∧
    IsSPNR (deSitterSymanzikR d X0 Xs m) :=
  lorentzian_symanzik_all_N_spn_real d X0 Xs m hCop

--------------------------------------------------------------------------------
-- Section 2. Lorentzian Anti-de Sitter (Λ < 0): Sub-Curvature Zero Horn Gap
--------------------------------------------------------------------------------

/-- Constant-curvature Lorentzian Anti-de Sitter (`AdS_{d+1} ⊂ ℝ^{2,d}`) chordal
    massive Symanzik matrix. -/
noncomputable def antiDeSitterSymanzikR {N : ℕ} (d : ℕ)
    (Xm1 X0 : Fin N → ℝ) (Xs : Fin N → Fin d → ℝ) (m : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    ((m i) ^ 2 + (m j) ^ 2 - (Xm1 i - Xm1 j) ^ 2 - (X0 i - X0 j) ^ 2
      + ∑ a : Fin d, (Xs i a - Xs j a) ^ 2) / 2

theorem antiDeSitterSymanzikR_isHermitian {N : ℕ} (d : ℕ)
    (Xm1 X0 : Fin N → ℝ) (Xs : Fin N → Fin d → ℝ) (m : Fin N → ℝ) :
    (antiDeSitterSymanzikR d Xm1 X0 Xs m).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, antiDeSitterSymanzikR, Matrix.of_apply]
  have hsum : (∑ a : Fin d, (Xs j a - Xs i a) ^ 2) = ∑ a : Fin d, (Xs i a - Xs j a) ^ 2 :=
    Finset.sum_congr rfl fun a _ => by ring
  rw [hsum]
  ring

theorem ads_symanzik_chordal_eq {N : ℕ} (d : ℕ) (R : ℝ)
    (Xm1 X0 : Fin N → ℝ) (Xs : Fin N → Fin d → ℝ) (m : Fin N → ℝ)
    (hHyp : ∀ i : Fin N, (Xm1 i) ^ 2 + (X0 i) ^ 2 - ∑ a : Fin d, (Xs i a) ^ 2 = R ^ 2)
    (i j : Fin N) :
    antiDeSitterSymanzikR d Xm1 X0 Xs m i j =
      ((m i ^ 2 - R ^ 2) + (m j ^ 2 - R ^ 2)) / 2
      + Xm1 i * Xm1 j + X0 i * X0 j - ∑ a : Fin d, Xs i a * Xs j a := by
  simp only [antiDeSitterSymanzikR, Matrix.of_apply]
  have hsum :
      (∑ a : Fin d, (Xs i a - Xs j a) ^ 2) =
        (∑ a : Fin d, (Xs i a) ^ 2) + (∑ a : Fin d, (Xs j a) ^ 2) -
        2 * (∑ a : Fin d, Xs i a * Xs j a) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsum]
  have hi := hHyp i
  have hj := hHyp j
  linarith

/-- **Anti-de Sitter Sub-Curvature (`m^2 ≤ R^2`) Inertia Bound:**
    For equal masses `m0` with `m0^2 ≤ R^2` (including massless `m0 = 0`),
    `antiDeSitterSymanzikR` admits a rank-2-minus-PSD decomposition (`n_+ ≤ 2`). -/
theorem ads_equal_mass_subcurvature_inertia_two {N : ℕ} (d : ℕ) (R m0 : ℝ)
    (Xm1 X0 : Fin N → ℝ) (Xs : Fin N → Fin d → ℝ)
    (hHyp : ∀ i : Fin N, (Xm1 i) ^ 2 + (X0 i) ^ 2 - ∑ a : Fin d, (Xs i a) ^ 2 = R ^ 2)
    (hSub : m0 ^ 2 ≤ R ^ 2) :
    HasInertiaTwoDecomp (antiDeSitterSymanzikR d Xm1 X0 Xs (fun _ => m0)) := by
  let c : ℝ := R ^ 2 - m0 ^ 2
  have hc : 0 ≤ c := sub_nonneg.mpr hSub
  let W : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j => c + ∑ a : Fin d, Xs i a * Xs j a
  refine ⟨Xm1, X0, W, ?_, ?_⟩
  · refine ⟨?_, fun v => ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, W, Matrix.of_apply]
      congr 1
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    · have hsq : ∀ w : Fin N → ℝ,
          (∑ i : Fin N, ∑ j : Fin N, w i * w j) = (∑ i : Fin N, w i) ^ 2 := fun w => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hgram :
          (∑ i : Fin N, ∑ j : Fin N, v i * (∑ a : Fin d, Xs i a * Xs j a) * v j) =
            ∑ a : Fin d, (∑ i : Fin N, v i * Xs i a) ^ 2 := by
        have h1 : ∀ i j : Fin N,
            v i * (∑ a : Fin d, Xs i a * Xs j a) * v j =
              ∑ a : Fin d, (v i * Xs i a) * (v j * Xs j a) := by
          intro i j
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
        simp_rw [h1]
        have h2 : ∀ i : Fin N,
            (∑ j : Fin N, ∑ a : Fin d, (v i * Xs i a) * (v j * Xs j a)) =
              ∑ a : Fin d, ∑ j : Fin N, (v i * Xs i a) * (v j * Xs j a) :=
          fun i => Finset.sum_comm
        simp_rw [h2]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => hsq (fun i => v i * Xs i a)
      have hq : quadFormR W v =
          c * (∑ i : Fin N, v i) ^ 2 + ∑ a : Fin d, (∑ i : Fin N, v i * Xs i a) ^ 2 := by
        simp only [quadFormR, W, Matrix.of_apply]
        have hadd : ∀ i j : Fin N,
            v i * (c + ∑ a : Fin d, Xs i a * Xs j a) * v j =
              c * (v i * v j) + v i * (∑ a : Fin d, Xs i a * Xs j a) * v j := fun i j => by ring
        have hc_part : (∑ i : Fin N, ∑ j : Fin N, c * (v i * v j)) = c * (∑ i : Fin N, v i) ^ 2 := by
          have hpull : (∑ i : Fin N, ∑ j : Fin N, c * (v i * v j)) =
              c * (∑ i : Fin N, ∑ j : Fin N, v i * v j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
          rw [hpull, hsq v]
        simp_rw [hadd, Finset.sum_add_distrib]
        rw [hc_part, hgram]
      rw [hq]
      exact add_nonneg (mul_nonneg hc (sq_nonneg _))
        (Finset.sum_nonneg fun a _ => sq_nonneg _)
  · intro i j
    rw [ads_symanzik_chordal_eq d R Xm1 X0 Xs (fun _ => m0) hHyp i j]
    simp only [W, Matrix.of_apply, c]
    ring

/-- **Anti-de Sitter Sub-Curvature (`m^2 ≤ R^2`) Zero Horn-Gap Theorem:**
    Below or at the AdS curvature scale (`m0^2 ≤ R^2`), every equal-mass copositive
    chordal Symanzik matrix on `AdS_{d+1}` lies in `PSD_N^(2) ∪ (PSD_N^(1) + N_N) ⊆ SPN_N`. -/
theorem ads_equal_mass_subcurvature_all_N_spn_real {N : ℕ} (d : ℕ) (R m0 : ℝ)
    (Xm1 X0 : Fin N → ℝ) (Xs : Fin N → Fin d → ℝ)
    (hHyp : ∀ i : Fin N, (Xm1 i) ^ 2 + (X0 i) ^ 2 - ∑ a : Fin d, (Xs i a) ^ 2 = R ^ 2)
    (hSub : m0 ^ 2 ≤ R ^ 2)
    (hCop : IsCoposR (antiDeSitterSymanzikR d Xm1 X0 Xs (fun _ => m0))) :
    (IsRankTwoPSDR (antiDeSitterSymanzikR d Xm1 X0 Xs (fun _ => m0)) ∨
      IsRankOneSPNR (antiDeSitterSymanzikR d Xm1 X0 Xs (fun _ => m0))) ∧
    IsSPNR (antiDeSitterSymanzikR d Xm1 X0 Xs (fun _ => m0)) := by
  have hIn := ads_equal_mass_subcurvature_inertia_two d R m0 Xm1 X0 Xs hHyp hSub
  have hcls := copositive_inertia_two_classification_decomp N
    (antiDeSitterSymanzikR d Xm1 X0 Xs (fun _ => m0)) hCop hIn
  exact ⟨hcls, by
    rcases hcls with hR2 | hR1
    · exact rankTwoPSD_subset_SPN hCop.1 hR2
    · exact rankOneSPN_subset_SPN hCop.1 hR1⟩

--------------------------------------------------------------------------------
-- Section 3. Lorentzian AdS_3 Super-Curvature (m > R): Exact Golden-Ratio Horn H_5
--------------------------------------------------------------------------------

/-- Helper cyclic distance on `Fin 5`: `0` (same), `1` (adjacent on 5-cycle), `2` (pentagram). -/
private def cycDist5 (i j : Fin 5) : ℕ :=
  match (i.1 + 5 - j.1) % 5 with
  | 0 => 0
  | 1 => 1
  | 4 => 1
  | _ => 2

/-- The classic 5×5 Horn matrix `H_5` over `ℝ`. -/
def hornH5R : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    match cycDist5 i j with
    | 1 => -1
    | _ => 1

/-- The doubly nonnegative Horn dual matrix `X_H` over `ℝ`. -/
def hornDualXH : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    match cycDist5 i j with
    | 0 => 5
    | 1 => 3
    | _ => 0

/-- Exact Parrilo Level-1 SOS proof that `hornH5R` is copositive over `ℝ`. -/
theorem hornH5R_isCopos : IsCoposR hornH5R := by
  refine ⟨?_, fun a ha => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · let S : ℝ := a 0 + a 1 + a 2 + a 3 + a 4
    have hS : 0 ≤ S := by
      dsimp only [S]
      linarith [ha 0, ha 1, ha 2, ha 3, ha 4]
    by_cases hS0 : S = 0
    · have ha0 : ∀ i : Fin 5, a i = 0 := by
        intro i
        dsimp only [S] at hS0
        fin_cases i
        · change a 0 = 0; linarith [ha 0, ha 1, ha 2, ha 3, ha 4]
        · change a 1 = 0; linarith [ha 0, ha 1, ha 2, ha 3, ha 4]
        · change a 2 = 0; linarith [ha 0, ha 1, ha 2, ha 3, ha 4]
        · change a 3 = 0; linarith [ha 0, ha 1, ha 2, ha 3, ha 4]
        · change a 4 = 0; linarith [ha 0, ha 1, ha 2, ha 3, ha 4]
      simp [quadFormR, ha0]
    · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
      have hquad : quadFormR hornH5R a =
          (a 0)^2 + (a 1)^2 + (a 2)^2 + (a 3)^2 + (a 4)^2
          - 2*(a 0*a 1 + a 1*a 2 + a 2*a 3 + a 3*a 4 + a 4*a 0)
          + 2*(a 0*a 2 + a 1*a 3 + a 2*a 4 + a 3*a 0 + a 4*a 1) := by
        simp only [quadFormR, Fin.sum_univ_five]
        change a 0 * 1 * a 0 + a 0 * (-1) * a 1 + a 0 * 1 * a 2 + a 0 * 1 * a 3 + a 0 * (-1) * a 4 +
          (a 1 * (-1) * a 0 + a 1 * 1 * a 1 + a 1 * (-1) * a 2 + a 1 * 1 * a 3 + a 1 * 1 * a 4) +
          (a 2 * 1 * a 0 + a 2 * (-1) * a 1 + a 2 * 1 * a 2 + a 2 * (-1) * a 3 + a 2 * 1 * a 4) +
          (a 3 * 1 * a 0 + a 3 * 1 * a 1 + a 3 * (-1) * a 2 + a 3 * 1 * a 3 + a 3 * (-1) * a 4) +
          (a 4 * (-1) * a 0 + a 4 * 1 * a 1 + a 4 * 1 * a 2 + a 4 * (-1) * a 3 + a 4 * 1 * a 4) = _
        ring
      have hparrilo :
          S * quadFormR hornH5R a =
            a 0 * (a 0 - a 1 + a 2 + a 3 - a 4) ^ 2 +
            a 1 * (a 1 - a 2 + a 3 + a 4 - a 0) ^ 2 +
            a 2 * (a 2 - a 3 + a 4 + a 0 - a 1) ^ 2 +
            a 3 * (a 3 - a 4 + a 0 + a 1 - a 2) ^ 2 +
            a 4 * (a 4 - a 0 + a 1 + a 2 - a 3) ^ 2 +
            4 * (a 0 * a 1 * a 3 + a 1 * a 2 * a 4 + a 2 * a 3 * a 0 +
                 a 3 * a 4 * a 1 + a 4 * a 0 * a 2) := by
        rw [hquad]
        dsimp only [S]
        ring
      have hrhs : 0 ≤ S * quadFormR hornH5R a := by
        rw [hparrilo]
        have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; have h3 := ha 3; have h4 := ha 4
        positivity
      exact nonneg_of_mul_nonneg_right hrhs hSpos

/-- Exact 5-square rational LDL^T decomposition of `hornDualXH`, certifying
    `⟨X_H, M⟩ < 0 → ¬ IsSPNR M` for any real 5×5 matrix `M`. -/
theorem hornDualXH_not_spn {M : Matrix (Fin 5) (Fin 5) ℝ}
    (hneg : (∑ i : Fin 5, ∑ j : Fin 5, hornDualXH i j * M i j) < 0) :
    ¬ IsSPNR M := by
  rintro ⟨P, Nmat, hP, hN, rfl⟩
  let w0 : Fin 5 → ℝ := fun i => match i.1 with | 0 => 1 | 1 => 3/5 | 2 => 0 | 3 => 0 | _ => 3/5
  let w1 : Fin 5 → ℝ := fun i => match i.1 with | 0 => 0 | 1 => 1 | 2 => 15/16 | 3 => 0 | _ => -9/16
  let w2 : Fin 5 → ℝ := fun i => match i.1 with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 48/35 | _ => 27/35
  let w3 : Fin 5 → ℝ := fun i => match i.1 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | _ => 24/31
  let w4 : Fin 5 → ℝ := fun i => match i.1 with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | _ => 1
  have hXH_decomp : ∀ i j : Fin 5,
      hornDualXH i j =
        5 * (w0 i * w0 j) + (16/5) * (w1 i * w1 j) + (35/16) * (w2 i * w2 j) +
        (31/35) * (w3 i * w3 j) + (11/31) * (w4 i * w4 j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [hornDualXH, cycDist5, Matrix.of_apply, w0, w1, w2, w3, w4] <;> norm_num
  have hP_nonneg : 0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, hornDualXH i j * P i j := by
    have hsplit :
        (∑ i : Fin 5, ∑ j : Fin 5, hornDualXH i j * P i j) =
          5 * quadFormR P w0 + (16/5) * quadFormR P w1 + (35/16) * quadFormR P w2 +
          (31/35) * quadFormR P w3 + (11/31) * quadFormR P w4 := by
      simp only [quadFormR, Fin.sum_univ_five, hXH_decomp]
      ring
    rw [hsplit]
    have hq0 := hP.2 w0; have hq1 := hP.2 w1; have hq2 := hP.2 w2
    have hq3 := hP.2 w3; have hq4 := hP.2 w4
    linarith
  have hN_nonneg : 0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, hornDualXH i j * Nmat i j := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hXH_nn : 0 ≤ hornDualXH i j := by
      fin_cases i <;> fin_cases j <;> dsimp only [hornDualXH, cycDist5, Matrix.of_apply] <;> norm_num
    exact mul_nonneg hXH_nn (hN.2 i j)
  have htot :
      (∑ i : Fin 5, ∑ j : Fin 5, hornDualXH i j * (P + Nmat) i j) =
        (∑ i : Fin 5, ∑ j : Fin 5, hornDualXH i j * P i j) +
        (∑ i : Fin 5, ∑ j : Fin 5, hornDualXH i j * Nmat i j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.add_apply]; ring
  linarith

private theorem hornDualXH_dot_hornH5R :
    (∑ i : Fin 5, ∑ j : Fin 5, hornDualXH i j * hornH5R i j) = -5 := by
  have hentry : ∀ i j : Fin 5, hornDualXH i j * hornH5R i j =
      match cycDist5 i j with | 0 => 5 | 1 => -3 | _ => 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [hornDualXH, hornH5R, cycDist5, Matrix.of_apply] <;> norm_num
  simp_rw [hentry]
  simp only [Fin.sum_univ_five]
  dsimp only [cycDist5]
  norm_num

/-- Opaque algebraic helper for the 5-point regular-pentagon `AdS_3` Horn geometry
    (avoids zeta-unfolding nested `Real.sqrt` bindings!). -/
private theorem ads3_horn_abstract
    (R m0 phi psi ch sh c1 s1 c2 s2 : ℝ)
    (hR : 0 < R)
    (hm_sq : m0 ^ 2 = (5 / 4) * R ^ 2)
    (hch_sq : ch ^ 2 = phi) (hsh_sq : sh ^ 2 = psi)
    (hcs1 : c1 ^ 2 + s1 ^ 2 = 1) (hcs2 : c2 ^ 2 + s2 ^ 2 = 1)
    (hcc_p : c1 * c2 + s1 * s2 = c1) (hcc_m : c1 * c2 - s1 * s2 = c2)
    (hc1m : c1 ^ 2 - s1 ^ 2 = c2) (hc2m : c2 ^ 2 - s2 ^ 2 = c1)
    (h12 : 1 + 2 * c1 + 2 * c2 = 0)
    (hG0 : phi - psi = 1)
    (hG1 : phi * c2 - psi * c1 = -(3 / 2))
    (hG2 : phi * c1 - psi * c2 = 1) :
    ∃ (Xm1 X0 : Fin 5 → ℝ) (Xs : Fin 5 → Fin 2 → ℝ),
      (∀ k : Fin 5, (Xm1 k) ^ 2 + (X0 k) ^ 2 - ∑ a : Fin 2, (Xs k a) ^ 2 = R ^ 2) ∧
      ((∑ k : Fin 5, Xm1 k) = 0 ∧ (∑ k : Fin 5, X0 k) = 0 ∧
        (∑ k : Fin 5, Xs k 0) = 0 ∧ (∑ k : Fin 5, Xs k 1) = 0) ∧
      (∀ Nv : Fin 4 → ℝ, ¬ ∀ k : Fin 5,
        0 < Nv 0 * Xm1 k + Nv 1 * X0 k - Nv 2 * Xs k 0 - Nv 3 * Xs k 1) ∧
      (antiDeSitterSymanzikR 2 Xm1 X0 Xs (fun _ => m0) = ((5 / 4) * R ^ 2) • hornH5R) ∧
      IsCoposR (antiDeSitterSymanzikR 2 Xm1 X0 Xs (fun _ => m0)) ∧
      ¬ IsSPNR (antiDeSitterSymanzikR 2 Xm1 X0 Xs (fun _ => m0)) := by
  let um1 : Fin 5 → ℝ := fun k => match k.1 with | 0 => 1 | 1 => c2 | 2 => c1 | 3 => c1 | _ => c2
  let u0 : Fin 5 → ℝ := fun k => match k.1 with | 0 => 0 | 1 => s2 | 2 => -s1 | 3 => s1 | _ => -s2
  let us0 : Fin 5 → ℝ := fun k => match k.1 with | 0 => 1 | 1 => c1 | 2 => c2 | 3 => c2 | _ => c1
  let us1 : Fin 5 → ℝ := fun k => match k.1 with | 0 => 0 | 1 => s1 | 2 => s2 | 3 => -s2 | _ => -s1
  let Xm1 : Fin 5 → ℝ := fun k => R * ch * um1 k
  let X0 : Fin 5 → ℝ := fun k => R * ch * u0 k
  let Xs : Fin 5 → Fin 2 → ℝ := fun k a =>
    match a.1 with | 0 => R * sh * us0 k | _ => R * sh * us1 k
  have hdot_t : ∀ i j : Fin 5,
      um1 i * um1 j + u0 i * u0 j =
        match cycDist5 i j with | 0 => 1 | 1 => c2 | _ => c1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [um1, u0, cycDist5] <;>
      first | linear_combination hcs1 | linear_combination hcs2 |
              linear_combination hcc_p | linear_combination hcc_m |
              linear_combination hc1m | linear_combination hc2m | ring
  have hdot_s : ∀ i j : Fin 5,
      us0 i * us0 j + us1 i * us1 j =
        match cycDist5 i j with | 0 => 1 | 1 => c1 | _ => c2 := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [us0, us1, cycDist5] <;>
      first | linear_combination hcs1 | linear_combination hcs2 |
              linear_combination hcc_p | linear_combination hcc_m |
              linear_combination hc1m | linear_combination hc2m | ring
  have hHyp : ∀ k : Fin 5, (Xm1 k) ^ 2 + (X0 k) ^ 2 - ∑ a : Fin 2, (Xs k a) ^ 2 = R ^ 2 := by
    intro k
    rw [Fin.sum_univ_two]
    have hfact : (Xm1 k) ^ 2 + (X0 k) ^ 2 - ((Xs k 0) ^ 2 + (Xs k 1) ^ 2) =
        R ^ 2 * (ch ^ 2 * (um1 k * um1 k + u0 k * u0 k)
                 - sh ^ 2 * (us0 k * us0 k + us1 k * us1 k)) := by
      dsimp only [Xm1, X0, Xs]; ring
    rw [hfact, hdot_t k k, hdot_s k k]
    have h0 : cycDist5 k k = 0 := by fin_cases k <;> rfl
    rw [h0, hch_sq, hsh_sq]
    dsimp only
    rw [mul_one, mul_one, hG0, mul_one]
  have hBary : (∑ k : Fin 5, Xm1 k) = 0 ∧ (∑ k : Fin 5, X0 k) = 0 ∧
      (∑ k : Fin 5, Xs k 0) = 0 ∧ (∑ k : Fin 5, Xs k 1) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_five]
      change R * ch * 1 + R * ch * c2 + R * ch * c1 + R * ch * c1 + R * ch * c2 = 0
      linear_combination R * ch * h12
    · rw [Fin.sum_univ_five]
      change R * ch * 0 + R * ch * s2 + R * ch * (-s1) + R * ch * s1 + R * ch * (-s2) = 0
      ring
    · rw [Fin.sum_univ_five]
      change R * sh * 1 + R * sh * c1 + R * sh * c2 + R * sh * c2 + R * sh * c1 = 0
      linear_combination R * sh * h12
    · rw [Fin.sum_univ_five]
      change R * sh * 0 + R * sh * s1 + R * sh * s2 + R * sh * (-s2) + R * sh * (-s1) = 0
      ring
  have hNoPatch : ∀ Nv : Fin 4 → ℝ, ¬ ∀ k : Fin 5,
      0 < Nv 0 * Xm1 k + Nv 1 * X0 k - Nv 2 * Xs k 0 - Nv 3 * Xs k 1 := by
    intro Nv hpos
    have hsum_pos : 0 < ∑ k : Fin 5, (Nv 0 * Xm1 k + Nv 1 * X0 k - Nv 2 * Xs k 0 - Nv 3 * Xs k 1) :=
      Finset.sum_pos (fun k _ => hpos k) Finset.univ_nonempty
    have hsum_zero : (∑ k : Fin 5, (Nv 0 * Xm1 k + Nv 1 * X0 k - Nv 2 * Xs k 0 - Nv 3 * Xs k 1)) = 0 := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hBary.1, hBary.2.1, hBary.2.2.1, hBary.2.2.2]
      ring
    linarith
  have hY_eq : antiDeSitterSymanzikR 2 Xm1 X0 Xs (fun _ => m0) = ((5 / 4) * R ^ 2) • hornH5R := by
    ext i j
    rw [ads_symanzik_chordal_eq 2 R Xm1 X0 Xs (fun _ => m0) hHyp i j]
    simp only [Matrix.smul_apply, smul_eq_mul, hornH5R, Matrix.of_apply, Fin.sum_univ_two]
    rw [hm_sq]
    have hfact :
        ((5 / 4) * R ^ 2 - R ^ 2 + ((5 / 4) * R ^ 2 - R ^ 2)) / 2 +
          Xm1 i * Xm1 j + X0 i * X0 j - (Xs i 0 * Xs j 0 + Xs i 1 * Xs j 1) =
        R ^ 2 * (1 / 4 + ch ^ 2 * (um1 i * um1 j + u0 i * u0 j)
                       - sh ^ 2 * (us0 i * us0 j + us1 i * us1 j)) := by
      dsimp only [Xm1, X0, Xs]; ring
    rw [hfact, hch_sq, hsh_sq, hdot_t i j, hdot_s i j]
    have hcases : cycDist5 i j = 0 ∨ cycDist5 i j = 1 ∨ cycDist5 i j = 2 := by
      fin_cases i <;> fin_cases j <;> decide
    rcases hcases with hd | hd | hd
    · rw [hd]; dsimp only
      linear_combination R ^ 2 * hG0
    · rw [hd]; dsimp only
      linear_combination R ^ 2 * hG1
    · rw [hd]; dsimp only
      linear_combination R ^ 2 * hG2
  have hCop : IsCoposR (antiDeSitterSymanzikR 2 Xm1 X0 Xs (fun _ => m0)) := by
    rw [hY_eq]
    have hc_pos : 0 ≤ (5 / 4) * R ^ 2 := by positivity
    refine ⟨?_, fun a ha => ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
      have hH := hornH5R_isCopos.1
      have hji : hornH5R j i = hornH5R i j := by
        have := congrFun (congrFun hH i) j; simpa using this
      rw [hji]
    · have hq : quadFormR (((5 / 4) * R ^ 2) • hornH5R) a =
          ((5 / 4) * R ^ 2) * quadFormR hornH5R a := by
        simp only [quadFormR, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hq]
      exact mul_nonneg hc_pos (hornH5R_isCopos.2 a ha)
  have hNotSPN : ¬ IsSPNR (antiDeSitterSymanzikR 2 Xm1 X0 Xs (fun _ => m0)) := by
    rw [hY_eq]
    apply hornDualXH_not_spn
    have hdot : (∑ i : Fin 5, ∑ j : Fin 5, hornDualXH i j * (((5 / 4) * R ^ 2) • hornH5R) i j) =
        ((5 / 4) * R ^ 2) * (∑ i : Fin 5, ∑ j : Fin 5, hornDualXH i j * hornH5R i j) := by
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hdot, hornDualXH_dot_hornH5R]
    have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
    linarith
  exact ⟨Xm1, X0, Xs, hHyp, hBary, hNoPatch, hY_eq, hCop, hNotSPN⟩

/-- **EXACT GOLDEN-RATIO `AdS_3` HORN EMBEDDING THEOREM (`Λ < 0`, `m = (√5/2) R > R`):**
    For EVERY curvature radius `R > 0`, five explicit points on the Lorentzian `AdS_3`
    hyperboloid at golden-ratio radius `cosh^2 ρ = (1+√5)/2, sinh^2 ρ = (√5-1)/2`
    with super-curvature mass `m = (√5/2) R` have zero barycenter (impossible to fit
    in any single causal Poincaré patch), realize `Y^{AdS_3} = ((5/4) R^2) • hornH5R`
    identically, and lie strictly in the exceptional Horn gap `C_5 \ SPN_5`. -/
theorem ads3_golden_ratio_exact_horn_H5 (R : ℝ) (hR : 0 < R) :
    ∃ (Xm1 X0 : Fin 5 → ℝ) (Xs : Fin 5 → Fin 2 → ℝ),
      (∀ k : Fin 5, (Xm1 k) ^ 2 + (X0 k) ^ 2 - ∑ a : Fin 2, (Xs k a) ^ 2 = R ^ 2) ∧
      ((∑ k : Fin 5, Xm1 k) = 0 ∧ (∑ k : Fin 5, X0 k) = 0 ∧
        (∑ k : Fin 5, Xs k 0) = 0 ∧ (∑ k : Fin 5, Xs k 1) = 0) ∧
      (∀ Nv : Fin 4 → ℝ, ¬ ∀ k : Fin 5,
        0 < Nv 0 * Xm1 k + Nv 1 * X0 k - Nv 2 * Xs k 0 - Nv 3 * Xs k 1) ∧
      (antiDeSitterSymanzikR 2 Xm1 X0 Xs (fun _ => (Real.sqrt 5 / 2) * R) =
        ((5 / 4) * R ^ 2) • hornH5R) ∧
      IsCoposR (antiDeSitterSymanzikR 2 Xm1 X0 Xs (fun _ => (Real.sqrt 5 / 2) * R)) ∧
      ¬ IsSPNR (antiDeSitterSymanzikR 2 Xm1 X0 Xs (fun _ => (Real.sqrt 5 / 2) * R)) := by
  let s5 : ℝ := Real.sqrt 5
  have hs5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hs5_pos : 0 < s5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_gt1 : 1 < s5 := by
    have : (1 : ℝ) ^ 2 < s5 ^ 2 := by rw [hs5_sq]; norm_num
    nlinarith
  have hs5_lt5 : s5 < 5 := by
    have : s5 ^ 2 < (5 : ℝ) ^ 2 := by rw [hs5_sq]; norm_num
    nlinarith
  let phi : ℝ := (1 + s5) / 2
  let psi : ℝ := (s5 - 1) / 2
  let ch : ℝ := Real.sqrt phi
  let sh : ℝ := Real.sqrt psi
  let c1 : ℝ := (s5 - 1) / 4
  let c2 : ℝ := -(s5 + 1) / 4
  let s1 : ℝ := Real.sqrt (10 + 2 * s5) / 4
  let s2 : ℝ := Real.sqrt (10 - 2 * s5) / 4
  have hch_sq : ch ^ 2 = phi := Real.sq_sqrt (by dsimp only [phi]; linarith)
  have hsh_sq : sh ^ 2 = psi := Real.sq_sqrt (by dsimp only [psi]; linarith)
  have hs1_sq : s1 ^ 2 = (10 + 2 * s5) / 16 := by
    dsimp only [s1]; rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
  have hs2_sq : s2 ^ 2 = (10 - 2 * s5) / 16 := by
    dsimp only [s2]; rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
  have hc1_sq : c1 ^ 2 = (6 - 2 * s5) / 16 := by
    dsimp only [c1]; linear_combination hs5_sq / 16
  have hc2_sq : c2 ^ 2 = (6 + 2 * s5) / 16 := by
    dsimp only [c2]; linear_combination hs5_sq / 16
  have hc1c2 : c1 * c2 = -(1 / 4) := by
    dsimp only [c1, c2]; linear_combination -hs5_sq / 16
  have hs1s2 : s1 * s2 = s5 / 4 := by
    have hprod_sq : (s1 * s2) ^ 2 = (s5 / 4) ^ 2 := by
      rw [mul_pow, hs1_sq, hs2_sq, div_pow, hs5_sq]
      linear_combination -4 * hs5_sq / 256
    have hnn1 : 0 ≤ s1 * s2 := mul_nonneg
      (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
      (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
    have hnn2 : 0 ≤ s5 / 4 := div_nonneg (le_of_lt hs5_pos) (by norm_num)
    nlinarith
  exact ads3_horn_abstract R ((s5 / 2) * R) phi psi ch sh c1 s1 c2 s2 hR
    (by linear_combination (R ^ 2 / 4) * hs5_sq)
    hch_sq hsh_sq
    (by rw [hc1_sq, hs1_sq]; ring)
    (by rw [hc2_sq, hs2_sq]; ring)
    (by rw [hc1c2, hs1s2]; dsimp only [c1]; ring)
    (by rw [hc1c2, hs1s2]; dsimp only [c2]; ring)
    (by rw [hc1_sq, hs1_sq]; dsimp only [c2]; ring)
    (by rw [hc2_sq, hs2_sq]; dsimp only [c1]; ring)
    (by dsimp only [c1, c2]; ring)
    (by dsimp only [phi, psi]; ring)
    (by dsimp only [phi, psi, c1, c2]; linear_combination -(1 / 4) * hs5_sq)
    (by dsimp only [phi, psi, c1, c2]; linear_combination (1 / 4) * hs5_sq)

--------------------------------------------------------------------------------
-- Section 4. Single Causal Poincaré Patch of AdS_4: Exact Rational Horn-Gap Witness
--------------------------------------------------------------------------------

/-- **EXACT RATIONAL SINGLE-POINCARÉ-PATCH `AdS_4` HORN-GAP THEOREM (`m = 10 R > R`):**
    Resolves Open Question A4 formally: for EVERY curvature radius `R > 0`, five explicit
    rational points `(z_k, t_k, x_k)` inside a SINGLE causal Poincaré patch of `AdS_4 ⊂ ℝ^{2,3}`
    (`z_k > 0`, equivalently `X_{-1}(k) - X_1(k) = R / z_k > 0` for all `k : Fin 5`)
    with equal mass `m = 10 R` lie on the `AdS_4` hyperboloid and produce a chordal
    Symanzik matrix `Y^{AdS_4}` satisfying:
      1. `Y^{AdS_4} ≥ (53777711 / 578000) R^2 • H_5` entrywise  ⇒  `IsCoposR Y^{AdS_4}`,
      2. `⟨X_H, Y^{AdS_4}⟩ = -(75528641 / 289000) R^2 < 0`      ⇒  `¬ IsSPNR Y^{AdS_4}`! -/
theorem ads4_single_poincare_patch_exact_horn_gap (R : ℝ) (hR : 0 < R) :
    ∃ (Xm1 X0 : Fin 5 → ℝ) (Xs : Fin 5 → Fin 3 → ℝ),
      (∀ k : Fin 5, (Xm1 k) ^ 2 + (X0 k) ^ 2 - ∑ a : Fin 3, (Xs k a) ^ 2 = R ^ 2) ∧
      (∀ k : Fin 5, 0 < Xm1 k - Xs k 0) ∧
      IsCoposR (antiDeSitterSymanzikR 3 Xm1 X0 Xs (fun _ => 10 * R)) ∧
      ¬ IsSPNR (antiDeSitterSymanzikR 3 Xm1 X0 Xs (fun _ => 10 * R)) := by
  -- Dimensionless rational Poincaré coordinates `(z_k, t_k, x1_k, x2_k)` (all `z_k > 0`):
  let z : Fin 5 → ℝ := fun k => match k.1 with | 1 => 1 / 1000 | _ => 1
  let t : Fin 5 → ℝ := fun k => match k.1 with
    | 0 => 0
    | 1 => 20 / 17
    | 2 => 40 / 17
    | 3 => -250
    | _ => 250 + 40 / 17
  let x1 : Fin 5 → ℝ := fun k => match k.1 with | 3 => 35 / 2 | 4 => 35 / 2 | _ => 0
  let x2 : Fin 5 → ℝ := fun k => match k.1 with | 3 => 17067 / 68 | 4 => -(17067 / 68) | _ => 0
  -- Standard Poincaré-to-embedding map into `AdS_4 ⊂ ℝ^{2,3}` scaled by `R`:
  let xsq : Fin 5 → ℝ := fun k => -(t k) ^ 2 + (x1 k) ^ 2 + (x2 k) ^ 2
  let Xm1 : Fin 5 → ℝ := fun k => R * ((z k) ^ 2 + 1 + xsq k) / (2 * z k)
  let X0  : Fin 5 → ℝ := fun k => R * (t k) / z k
  let Xs  : Fin 5 → Fin 3 → ℝ := fun k a => match a.1 with
    | 0 => R * ((z k) ^ 2 - 1 + xsq k) / (2 * z k)
    | 1 => R * (x1 k) / z k
    | _ => R * (x2 k) / z k
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hz_pos : ∀ k : Fin 5, 0 < z k := by
    intro k; fin_cases k <;> dsimp only [z] <;> norm_num
  have hHyp : ∀ k : Fin 5, (Xm1 k) ^ 2 + (X0 k) ^ 2 - ∑ a : Fin 3, (Xs k a) ^ 2 = R ^ 2 := by
    intro k
    rw [Fin.sum_univ_three]
    have hzk : z k ≠ 0 := ne_of_gt (hz_pos k)
    dsimp only [Xm1, X0, Xs, xsq]
    field_simp [hzk]
    ring
  have hPatch : ∀ k : Fin 5, 0 < Xm1 k - Xs k 0 := by
    intro k
    have hzk : z k ≠ 0 := ne_of_gt (hz_pos k)
    have heq : Xm1 k - Xs k 0 = R / z k := by
      dsimp only [Xm1, Xs]
      field_simp [hzk]
      ring
    rw [heq]
    exact div_pos hR (hz_pos k)
  -- Express `Y_{ij}` in terms of dimensionless Poincaré matrix `Y0 i j`:
  let Y0 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j =>
    100 + ((z i - z j) ^ 2 + (x1 i - x1 j) ^ 2 + (x2 i - x2 j) ^ 2 - (t i - t j) ^ 2) /
          (2 * z i * z j)
  have hY_eq : antiDeSitterSymanzikR 3 Xm1 X0 Xs (fun _ => 10 * R) = (R ^ 2) • Y0 := by
    ext i j
    rw [ads_symanzik_chordal_eq 3 R Xm1 X0 Xs (fun _ => 10 * R) hHyp i j]
    rw [Fin.sum_univ_three]
    simp only [Matrix.smul_apply, smul_eq_mul, Y0, Matrix.of_apply]
    have hzi : z i ≠ 0 := ne_of_gt (hz_pos i)
    have hzj : z j ≠ 0 := ne_of_gt (hz_pos j)
    dsimp only [Xm1, X0, Xs, xsq]
    field_simp [hzi, hzj]
    ring
  -- Certify entrywise dominance `Y0 i j ≥ (53777711 / 578000) * hornH5R i j`!
  let c0 : ℝ := 53777711 / 578000
  have hdom : ∀ i j : Fin 5, c0 * hornH5R i j ≤ Y0 i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [c0, hornH5R, cycDist5, Y0, Matrix.of_apply, z, t, x1, x2] <;> norm_num
  have hCop : IsCoposR (antiDeSitterSymanzikR 3 Xm1 X0 Xs (fun _ => 10 * R)) := by
    refine ⟨antiDeSitterSymanzikR_isHermitian 3 Xm1 X0 Xs (fun _ => 10 * R), fun a ha => ?_⟩
    rw [hY_eq]
    have hq_sc : quadFormR ((R ^ 2) • Y0) a = R ^ 2 * quadFormR Y0 a := by
      simp only [quadFormR, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hq_sc]
    have hq_ge : c0 * quadFormR hornH5R a ≤ quadFormR Y0 a := by
      simp only [quadFormR, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have h1 := hdom i j
      have hij : 0 ≤ a i * a j := mul_nonneg (ha i) (ha j)
      nlinarith
    have hc0_nn : 0 ≤ c0 := by dsimp only [c0]; norm_num
    have hH_nn : 0 ≤ quadFormR hornH5R a := hornH5R_isCopos.2 a ha
    exact mul_nonneg (le_of_lt hR2) (le_trans (mul_nonneg hc0_nn hH_nn) hq_ge)
  have hNotSPN : ¬ IsSPNR (antiDeSitterSymanzikR 3 Xm1 X0 Xs (fun _ => 10 * R)) := by
    rw [hY_eq]
    apply hornDualXH_not_spn
    have hdot_sc :
        (∑ i : Fin 5, ∑ j : Fin 5, hornDualXH i j * ((R ^ 2) • Y0) i j) =
          R ^ 2 * (∑ i : Fin 5, ∑ j : Fin 5, hornDualXH i j * Y0 i j) := by
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hdot_sc]
    have hdot0 : (∑ i : Fin 5, ∑ j : Fin 5, hornDualXH i j * Y0 i j) = -(75528641 / 289000) := by
      simp only [Fin.sum_univ_five]
      dsimp only [hornDualXH, cycDist5, Y0, Matrix.of_apply, z, t, x1, x2]
      norm_num
    rw [hdot0]
    nlinarith [hR2]
  exact ⟨Xm1, X0, Xs, hHyp, hPatch, hCop, hNotSPN⟩

end InertiaTwoMathlib
