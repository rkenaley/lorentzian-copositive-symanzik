/-
  InertiaTwoMathlib.TwoLoopEulerDeletion
  ======================================
  Multi-Frame 2-Loop Euler Deletion Level-0 Even-SOS_6 Theorem in Mathlib4.

  Bridges our 1-loop real positive-inertia <= 2 classification theorem
  (`copositive_inertia_two_classification_real` / `copositive_inertia_two_spn_real`)
  directly into 2-loop multi-frame Lorentzian Feynman Symanzik cubics:

  For ANY symmetric homogeneous cubic tensor `T : Fin E → Fin E → Fin E → ℝ`
  with zero pure-cube entries `T k k k = 0` and nonnegative quadratic-linear
  coefficients `0 ≤ T k k j` (automatically satisfied by every 2-loop Symanzik
  polynomial `F_G^{1,d}(a)` because `U_G(a)` is square-free and `m_k^2 U_{kj} ≥ 0`):

    1. **Exact Euler Cubic Slice Identity** (`euler_cubic_deletion_identity`):
         3 * ∑ i j k, T i j k * a i * a j * a k
           = ∑ k, a k * (quadFormR (delSlice T k) a + ∑ j, (if j = k then 0 else 6 * T k k j) * a k * a j),
       where `(delSlice T k) i j = if i = k ∨ j = k then 0 else 3 * T i j k` equals
       the contraction-shifted Euler slice
         `D_k(a_{-k}) = (∂F_G/∂a_k)|_{a_k = 0} = F_{G \ e_k}^{1,d}(a_{-k}) + m_k^2 U_{G / e_k}(a_{-k})`
       (which equals bare `F_{G \ e_k}^{1,d}` when `m_k = 0` and dominates it entrywise
       for `m_k ≠ 0`, while still retaining `n_+(D_k) ≤ 2` on 2-loop theta graphs via
       `m_k^2 S_2 S_3 = (m_k^2/4)((S_2 + S_3)^2 - (S_2 - S_3)^2)`).

    2. **Multi-Frame 2-Loop Level-0 Even-SOS_6 Theorem**
       (`two_loop_euler_deletion_multiframe_level0_sos_real`):
       Whenever every contraction-shifted Euler slice `delSlice T k` is copositive and
       has positive inertia `n_+(delSlice T k) ≤ 2` (in particular, whenever all 1-loop
       deletions `G \ e_k` are individually copositive in `ℝ^{1,d}`, with NO single
       global Lorentz boost required!), `F(a)` admits an explicit Level-0 Even-SOS_6
       decomposition
         F(a) = ∑ k, a k * quadFormR (P k) a + ∑ i j k, N i j k * a i * a j * a k
       with every `P k` PSD of rank ≤ 2 (in fact `IsRankTwoPSDR (P k)`) and every
       `0 ≤ N i j k`.
-/

import InertiaTwoMathlib.UnifiedTheorem

open scoped Matrix BigOperators

namespace InertiaTwoMathlib

/-- Contraction-shifted Euler slice matrix `D_k = (∂F/∂a_k)|_{a_k=0}` of a cubic tensor `T`:
    equals `3 * T i j k` for `i ≠ k, j ≠ k` and `0` on row/column `k`.
    For a 2-loop Symanzik polynomial `F_G`, `D_k = F_{G \ e_k} + m_k^2 U_{G / e_k}`. -/
def delSlice {E : ℕ} (T : Fin E → Fin E → Fin E → ℝ) (k : Fin E) :
    Matrix (Fin E) (Fin E) ℝ :=
  Matrix.of fun i j => if i = k ∨ j = k then 0 else 3 * T i j k

/-- Symmetry of `delSlice T k` whenever `T` is symmetric in its first two indices. -/
theorem delSlice_isHermitian {E : ℕ} (T : Fin E → Fin E → Fin E → ℝ)
    (hT12 : ∀ i j k, T i j k = T j i k) (k : Fin E) :
    (delSlice T k).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, delSlice, Matrix.of_apply]
  by_cases h : j = k ∨ i = k
  · have h' : i = k ∨ j = k := h.symm
    simp [h, h']
  · have h' : ¬(i = k ∨ j = k) := fun hc => h hc.symm
    simp [h, h', hT12 j i k]

/-- **Exact Euler 1-Loop Deletion Identity** for any fully symmetric cubic tensor `T`
    with `T k k k = 0`:
      `3 * ∑ i j k, T i j k * a i * a j * a k
         = ∑ k, a k * quadFormR (delSlice T k) a
           + ∑ k, ∑ j, (if j = k then 0 else 6 * T k k j) * a k * a k * a j`. -/
theorem euler_cubic_deletion_identity {E : ℕ}
    (T : Fin E → Fin E → Fin E → ℝ)
    (hT12 : ∀ i j k, T i j k = T j i k)
    (hT23 : ∀ i j k, T i j k = T i k j)
    (hTdiag : ∀ k, T k k k = 0)
    (a : Fin E → ℝ) :
    3 * (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E, T i j k * a i * a j * a k) =
      (∑ k : Fin E, a k * quadFormR (delSlice T k) a) +
      (∑ k : Fin E, ∑ j : Fin E, (if j = k then 0 else 6 * T k k j) * a k * a k * a j) := by
  -- Expand `∑ k, a k * quadFormR (delSlice T k) a` as a triple sum over `(i, j, k)`.
  have h1 :
      (∑ k : Fin E, a k * quadFormR (delSlice T k) a) =
        ∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E,
          (if i = k ∨ j = k then 0 else 3 * T i j k) * a i * a j * a k := by
    simp_rw [quadFormR, delSlice, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  -- Express `∑ k, ∑ j, (if j = k then 0 else 6 * T k k j) * a k * a k * a j` as the sum
  -- of the `(i = k ∧ j ≠ k)` and `(j = k ∧ i ≠ k)` slices of `3 * T i j k * a i * a j * a k`.
  have h2a :
      (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E,
        (if i = k ∧ j ≠ k then 3 * T i j k else 0) * a i * a j * a k) =
        ∑ k : Fin E, ∑ j : Fin E, (if j = k then 0 else 3 * T k k j) * a k * a k * a j := by
    rw [Finset.sum_comm]
    trans (∑ j : Fin E, ∑ k : Fin E, ∑ i : Fin E,
        (if i = k ∧ j ≠ k then 3 * T i j k else 0) * a i * a j * a k)
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hjk : j = k
    · subst hjk
      simp
    · rw [Finset.sum_eq_single k]
      · simp [hjk, hT23 k j k]; ring
      · intro i _ hik
        simp [hik]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
  have h2b :
      (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E,
        (if i ≠ k ∧ j = k then 3 * T i j k else 0) * a i * a j * a k) =
        ∑ k : Fin E, ∑ i : Fin E, (if i = k then 0 else 3 * T k k i) * a k * a k * a i := by
    rw [Finset.sum_comm]
    trans (∑ j : Fin E, ∑ k : Fin E, ∑ i : Fin E,
        (if i ≠ k ∧ j = k then 3 * T i j k else 0) * a i * a j * a k)
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hik : i = k
    · subst hik
      simp
    · rw [Finset.sum_eq_single k]
      · simp only [hik, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        have hsym : T i k k = T k k i := by
          rw [hT12 i k k, hT23 k i k]
        rw [hsym]
        ring
      · intro j _ hjk
        simp [hjk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
  have h2 :
      (∑ k : Fin E, ∑ j : Fin E, (if j = k then 0 else 6 * T k k j) * a k * a k * a j) =
        (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E,
          (if i = k ∧ j ≠ k then 3 * T i j k else 0) * a i * a j * a k) +
        (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E,
          (if i ≠ k ∧ j = k then 3 * T i j k else 0) * a i * a j * a k) := by
    rw [h2a, h2b, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjk : j = k
    · simp [hjk]
    · simp [hjk]; ring
  rw [h1, h2, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hik : i = k <;> by_cases hjk : j = k
  · subst hik; subst hjk
    simp [hTdiag j]
  · simp [hik, hjk]; ring
  · simp [hik, hjk]; ring
  · simp [hik, hjk]; ring

/-- **Multi-Frame 2-Loop Level-0 Even-SOS_6 Theorem** (strictly beyond single-Wick-frame):
    For any symmetric 2-loop cubic tensor `T` with `T k k k = 0` and `0 ≤ T k k j`,
    if EVERY contraction-shifted Euler slice `delSlice T k` (`= F_{G \ e_k} + m_k^2 U_{G / e_k}`)
    is copositive and has positive inertia `n_+(delSlice T k) ≤ 2` (NO single global
    Lorentz frame required — each slice may live in its own Lorentz boost frame!),
    then `F(a)` admits an exact Level-0 Even-SOS_6 representation:
      `F(a) = ∑ k, a k * quadFormR (P k) a + ∑ i j k, N i j k * a i * a j * a k`
    where EVERY slice `P k` is PSD of rank ≤ 2 (`IsPSDR (P k) ∧ IsRankTwoPSDR (P k)`)
    and EVERY remainder entry satisfies `0 ≤ N i j k`! -/
theorem two_loop_euler_deletion_multiframe_level0_sos_real {E : ℕ}
    (T : Fin E → Fin E → Fin E → ℝ)
    (hT12 : ∀ i j k, T i j k = T j i k)
    (hT23 : ∀ i j k, T i j k = T i k j)
    (hTdiag : ∀ k, T k k k = 0)
    (hTsq : ∀ k j, 0 ≤ T k k j)
    (hCop : ∀ k : Fin E, IsCoposR (delSlice T k))
    (hIn : ∀ k : Fin E, PosInertiaLeTwo (delSlice_isHermitian T hT12 k)) :
    ∃ (P : Fin E → Matrix (Fin E) (Fin E) ℝ) (N : Fin E → Fin E → Fin E → ℝ),
      (∀ k, IsPSDR (P k) ∧ IsRankTwoPSDR (P k)) ∧
      (∀ i j k, 0 ≤ N i j k) ∧
      (∀ a : Fin E → ℝ,
        (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E, T i j k * a i * a j * a k) =
          (∑ k : Fin E, a k * quadFormR (P k) a) +
          (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E, N i j k * a i * a j * a k)) := by
  -- Apply `copositive_inertia_two_classification_real` independently to each slice `k`!
  have hslice : ∀ k : Fin E,
      ∃ (Pk Nk : Matrix (Fin E) (Fin E) ℝ),
        IsPSDR Pk ∧ IsRankTwoPSDR Pk ∧ (∀ i j, 0 ≤ Nk i j) ∧
        delSlice T k = Pk + Nk := by
    intro k
    have hcls := copositive_inertia_two_classification_real (hCop k) (hIn k)
    rcases hcls with hR2 | hR1
    · refine ⟨delSlice T k, 0, ?_, hR2, fun _ _ => le_refl 0, (add_zero _).symm⟩
      rcases hR2 with ⟨x, y, hxy⟩
      refine ⟨delSlice_isHermitian T hT12 k, fun v => ?_⟩
      have hq : quadFormR (delSlice T k) v = (∑ i, v i * x i) ^ 2 + (∑ i, v i * y i) ^ 2 := by
        simp only [quadFormR]
        have heq : (∑ i : Fin E, ∑ j : Fin E, v i * delSlice T k i j * v j) =
            (∑ i : Fin E, ∑ j : Fin E, (v i * x i) * (v j * x j)) +
            (∑ i : Fin E, ∑ j : Fin E, (v i * y i) * (v j * y j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hxy i j]; ring
        rw [heq]
        have hsq : ∀ w : Fin E → ℝ,
            (∑ i : Fin E, ∑ j : Fin E, w i * w j) = (∑ i : Fin E, w i) ^ 2 := fun w => by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        rw [hsq, hsq]
      rw [hq]
      positivity
    · rcases hR1 with ⟨u, hu⟩
      let Pk : Matrix (Fin E) (Fin E) ℝ := Matrix.of fun i j => u i * u j
      let Nk : Matrix (Fin E) (Fin E) ℝ := delSlice T k - Pk
      refine ⟨Pk, Nk, ?_, ⟨u, 0, fun i j => by simp [Pk]⟩, ?_, ?_⟩
      · refine ⟨?_, fun v => ?_⟩
        · ext i j; simp [Pk, mul_comm]
        · have hq : quadFormR Pk v = (∑ i, v i * u i) ^ 2 := by
            simp only [quadFormR, Pk, Matrix.of_apply]
            have heq : (∑ i : Fin E, ∑ j : Fin E, v i * (u i * u j) * v j) =
                ∑ i : Fin E, ∑ j : Fin E, (v i * u i) * (v j * u j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            rw [heq, sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
          rw [hq]; exact sq_nonneg _
      · intro i j
        simp only [Nk, Matrix.sub_apply, Pk, Matrix.of_apply]
        linarith [hu i j]
      · ext i j; simp [Nk]
  choose P0 N0 hP0_psd hP0_r2 hN0_nn hdecomp using hslice
  -- Scale by 1/3 so `∑ k, a k * quadFormR (P k) a + ∑ i j k, N i j k * a i * a j * a k = F(a)`!
  let c3 : ℝ := (1 : ℝ) / 3
  let sc : ℝ := Real.sqrt c3
  have hc3_pos : 0 ≤ c3 := by norm_num [c3]
  have hsc_sq : sc * sc = c3 := Real.mul_self_sqrt hc3_pos
  let P : Fin E → Matrix (Fin E) (Fin E) ℝ := fun k => c3 • P0 k
  let N : Fin E → Fin E → Fin E → ℝ := fun i j k =>
    c3 * N0 k i j + (if i = k ∧ j ≠ k then 2 * T k k j else 0)
  refine ⟨P, N, ?_, ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_⟩
    · refine ⟨?_, fun v => ?_⟩
      · ext i j
        simp only [P, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
        have hH := (hP0_psd k).1
        have hji : P0 k j i = P0 k i j := by
          have := congrFun (congrFun hH i) j
          simpa using this
        rw [hji]
      · have hq : quadFormR (P k) v = c3 * quadFormR (P0 k) v := by
          simp only [quadFormR, P, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hq]
        exact mul_nonneg hc3_pos ((hP0_psd k).2 v)
    · rcases hP0_r2 k with ⟨x, y, hxy⟩
      refine ⟨fun i => sc * x i, fun i => sc * y i, fun i j => ?_⟩
      simp only [P, Matrix.smul_apply, smul_eq_mul]
      rw [hxy i j]
      calc c3 * (x i * x j + y i * y j)
          = (sc * sc) * (x i * x j + y i * y j) := by rw [hsc_sq]
        _ = (sc * x i) * (sc * x j) + (sc * y i) * (sc * y j) := by ring
  · intro i j k
    dsimp only [N]
    have h1 : 0 ≤ c3 * N0 k i j := mul_nonneg hc3_pos (hN0_nn k i j)
    have h2 : 0 ≤ (if i = k ∧ j ≠ k then 2 * T k k j else 0) := by
      split_ifs
      · linarith [hTsq k j]
      · exact le_refl 0
    linarith
  · intro a
    have heuler := euler_cubic_deletion_identity T hT12 hT23 hTdiag a
    -- First rewrite `∑ k, a k * quadFormR (delSlice T k) a` using `delSlice T k = P0 k + N0 k`.
    have hsplit_del :
        (∑ k : Fin E, a k * quadFormR (delSlice T k) a) =
          (∑ k : Fin E, a k * quadFormR (P0 k) a) +
          (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E, N0 k i j * a i * a j * a k) := by
      have hterm : ∀ k : Fin E,
          a k * quadFormR (delSlice T k) a =
            a k * quadFormR (P0 k) a + a k * quadFormR (N0 k) a := by
        intro k
        have hq : quadFormR (delSlice T k) a = quadFormR (P0 k) a + quadFormR (N0 k) a := by
          simp only [quadFormR, hdecomp k, Matrix.add_apply]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hq]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      simp_rw [quadFormR, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => by ring
    -- Next express `∑ k, ∑ j, (if j = k then 0 else 6 * T k k j) * a k * a k * a j` as a triple sum.
    have hsq_triple :
        (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E,
          (if i = k ∧ j ≠ k then 2 * T k k j else 0) * a i * a j * a k) =
          c3 * (∑ k : Fin E, ∑ j : Fin E, (if j = k then 0 else 6 * T k k j) * a k * a k * a j) := by
      rw [Finset.sum_comm]
      trans (∑ j : Fin E, ∑ k : Fin E, ∑ i : Fin E,
          (if i = k ∧ j ≠ k then 2 * T k k j else 0) * a i * a j * a k)
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjk : j = k
      · subst hjk; simp
      · rw [Finset.sum_eq_single k]
        · simp only [hjk, ne_eq, not_false_eq_true, and_self, ↓reduceIte, c3]
          ring
        · intro i _ hik; simp [hik]
        · intro hk; exact absurd (Finset.mem_univ k) hk
    -- Combine!
    have hP_sc : (∑ k : Fin E, a k * quadFormR (P k) a) =
        c3 * (∑ k : Fin E, a k * quadFormR (P0 k) a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hq : quadFormR (P k) a = c3 * quadFormR (P0 k) a := by
        simp only [quadFormR, P, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hq]; ring
    have hN_split :
        (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E, N i j k * a i * a j * a k) =
          c3 * (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E, N0 k i j * a i * a j * a k) +
          (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E,
            (if i = k ∧ j ≠ k then 2 * T k k j else 0) * a i * a j * a k) := by
      simp only [N]
      have hadd : ∀ i j k : Fin E,
          (c3 * N0 k i j + (if i = k ∧ j ≠ k then 2 * T k k j else 0)) * a i * a j * a k =
            c3 * (N0 k i j * a i * a j * a k) +
            (if i = k ∧ j ≠ k then 2 * T k k j else 0) * a i * a j * a k := fun i j k => by ring
      simp_rw [hadd, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hP_sc, hN_split, hsq_triple]
    have h3 : (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E, T i j k * a i * a j * a k) =
        c3 * (3 * (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E, T i j k * a i * a j * a k)) := by
      dsimp only [c3]; ring
    rw [h3, heuler, hsplit_del]
    ring

--------------------------------------------------------------------------------
-- Milestone 4C: Graph-Level Proof that Contraction-Shifted Slices D_k Have n_+ <= 2
--------------------------------------------------------------------------------

/-- Contraction-shifted 2-loop theta-graph Euler slice `D_k = F_{G \ e_k}^{1,d} + m_k^2 U_{G / e_k}`
    on `E` edges partitioned into three disjoint chains `C₁, C₂, C₃` (with `e_k ∈ C₁`):
    - On the 1-loop cycle `C₂ ∪ C₃`, `D_k` equals the 1-loop Lorentzian Symanzik matrix
      `lorentzianSymanzikR d t s m` PLUS the contraction-mass cross-chain coupling
      `(m_k^2 / 2)` between `C₂` and `C₃` (encoding `m_k^2 S_2 S_3`).
    - Between bridge edges `e ∈ C₁ \ {k}` (with shifted bridge coefficient `b e := m_e^2 + m_k^2 - P_e^2`)
      and cycle edges `j ∈ C₂ ∪ C₃`, `D_k` has entry `(b e) / 2` (encoding `b_e α_e (S_2 + S_3)`).
    - All entries on `C₁ × C₁` (and row/col `k`) vanish. -/
noncomputable def twoLoopThetaSliceR {E : ℕ} (d : ℕ)
    (inC2 inC3 : Fin E → Prop) [DecidablePred inC2] [DecidablePred inC3]
    (t : Fin E → ℝ) (s : Fin E → Fin d → ℝ) (m b : Fin E → ℝ) (mk : ℝ) :
    Matrix (Fin E) (Fin E) ℝ :=
  Matrix.of fun i j =>
    let onLoop := fun e => inC2 e ∨ inC3 e
    if onLoop i ∧ onLoop j then
      lorentzianSymanzikR d t s m i j +
        if (inC2 i ∧ inC3 j) ∨ (inC3 i ∧ inC2 j) then mk ^ 2 / 2 else 0
    else if onLoop i ∧ ¬ onLoop j then b j / 2
    else if ¬ onLoop i ∧ onLoop j then b i / 2
    else 0

/-- **GRAPH-LEVEL 2-LOOP CONTRACTION-SHIFTED INERTIA THEOREM (All `E`, All `d`, All Masses):**
    For EVERY 2-loop theta (or figure-eight, when `inC3 = ∅`) graph in Minkowski
    spacetime `ℝ^{1,d}` with disjoint cycle chains `C₂, C₃`, arbitrary dual momenta
    `(t, s)`, arbitrary masses `m`, arbitrary shifted bridge coefficients `b`, and
    arbitrary differentiated-edge mass `mk`, the contraction-shifted Euler slice
    `D_k = F_{G \ e_k}^{1,d} + m_k^2 U_{G / e_k}` admits an exact rank-2-minus-PSD
    decomposition (`HasInertiaTwoDecomp`, hence `n_+(D_k) ≤ 2`)!

    Algebraic core:
      `m_k^2 S_2 S_3 = (m_k^2 / 4) * (S_2 + S_3)^2 - (m_k^2 / 4) * (S_2 - S_3)^2`
    absorbs the positive rank-1 square into `2 R(α) (S_2 + S_3)` and sends the negative
    square into `-W ≼ 0`. -/
theorem two_loop_theta_contraction_slice_inertia_two {E : ℕ} (d : ℕ)
    (inC2 inC3 : Fin E → Prop) [DecidablePred inC2] [DecidablePred inC3]
    (hDisj : ∀ e : Fin E, ¬ (inC2 e ∧ inC3 e))
    (t : Fin E → ℝ) (s : Fin E → Fin d → ℝ) (m b : Fin E → ℝ) (mk : ℝ) :
    HasInertiaTwoDecomp (twoLoopThetaSliceR d inC2 inC3 t s m b mk) := by
  let onLoop : Fin E → Prop := fun e => inC2 e ∨ inC3 e
  let Svec : Fin E → ℝ := fun e => if onLoop e then 1 else 0
  let Dvec : Fin E → ℝ := fun e => if inC2 e then 1 else if inC3 e then -1 else 0
  let q : Fin E → ℝ := fun i => t i ^ 2 - ∑ a : Fin d, s i a ^ 2
  let Rvec : Fin E → ℝ := fun i =>
    if onLoop i then (m i ^ 2 - q i) / 2 + mk ^ 2 / 8 else b i / 2
  let x : Fin E → ℝ := fun i => (Rvec i + Svec i) / Real.sqrt 2
  let y : Fin E → ℝ := fun i => if onLoop i then t i else 0
  let W : Matrix (Fin E) (Fin E) ℝ :=
    Matrix.of fun i j =>
      ((Rvec i - Svec i) / Real.sqrt 2) * ((Rvec j - Svec j) / Real.sqrt 2) +
      (mk / 2 * Dvec i) * (mk / 2 * Dvec j) +
      ∑ a : Fin d, (if onLoop i then s i a else 0) * (if onLoop j then s j a else 0)
  have hW_sym : W.IsHermitian := by
    ext i j
    simp only [W, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    have hsp : (∑ a : Fin d, (if onLoop j then s j a else 0) * (if onLoop i then s i a else 0)) =
        ∑ a : Fin d, (if onLoop i then s i a else 0) * (if onLoop j then s j a else 0) :=
      Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hsp]; ring
  have hW_psd : IsPSDR W := by
    refine ⟨hW_sym, fun v => ?_⟩
    have hsq : ∀ w : Fin E → ℝ,
        (∑ i : Fin E, ∑ j : Fin E, v i * (w i * w j) * v j) = (∑ i : Fin E, v i * w i) ^ 2 := by
      intro w
      have h1 : ∀ i j : Fin E, v i * (w i * w j) * v j = (v i * w i) * (v j * w j) := fun i j => by ring
      simp_rw [h1]
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hq : quadFormR W v =
        (∑ i, v i * ((Rvec i - Svec i) / Real.sqrt 2)) ^ 2 +
        (∑ i, v i * (mk / 2 * Dvec i)) ^ 2 +
        ∑ a : Fin d, (∑ i, v i * (if onLoop i then s i a else 0)) ^ 2 := by
      unfold quadFormR
      simp only [W, Matrix.of_apply]
      have hsplit : ∀ i j : Fin E,
          v i * (((Rvec i - Svec i) / Real.sqrt 2) * ((Rvec j - Svec j) / Real.sqrt 2) +
                 (mk / 2 * Dvec i) * (mk / 2 * Dvec j) +
                 ∑ a : Fin d, (if onLoop i then s i a else 0) * (if onLoop j then s j a else 0)) * v j =
          v i * (((Rvec i - Svec i) / Real.sqrt 2) * ((Rvec j - Svec j) / Real.sqrt 2)) * v j +
          v i * ((mk / 2 * Dvec i) * (mk / 2 * Dvec j)) * v j +
          ∑ a : Fin d, v i * ((if onLoop i then s i a else 0) * (if onLoop j then s j a else 0)) * v j := by
        intro i j
        rw [mul_add, mul_add, add_mul, add_mul, Finset.mul_sum, Finset.sum_mul]
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [hsq, hsq]
      congr 1
      calc
        (∑ i, ∑ j, ∑ a : Fin d, v i * ((if onLoop i then s i a else 0) * (if onLoop j then s j a else 0)) * v j)
          = ∑ i, ∑ a : Fin d, ∑ j, v i * ((if onLoop i then s i a else 0) * (if onLoop j then s j a else 0)) * v j :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ a : Fin d, ∑ i, ∑ j, v i * ((if onLoop i then s i a else 0) * (if onLoop j then s j a else 0)) * v j :=
              Finset.sum_comm
        _ = ∑ a : Fin d, (∑ i, v i * (if onLoop i then s i a else 0)) ^ 2 :=
              Finset.sum_congr rfl fun a _ => hsq _
    rw [hq]
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.sum_nonneg fun a _ => sq_nonneg _)
  refine ⟨x, y, W, hW_psd, fun i j => ?_⟩
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hxy_diff : x i * x j - ((Rvec i - Svec i) / Real.sqrt 2) * ((Rvec j - Svec j) / Real.sqrt 2) =
      Rvec i * Svec j + Svec i * Rvec j := by
    dsimp only [x]
    have hmul : ((Rvec i + Svec i) / Real.sqrt 2) * ((Rvec j + Svec j) / Real.sqrt 2) -
        ((Rvec i - Svec i) / Real.sqrt 2) * ((Rvec j - Svec j) / Real.sqrt 2) =
        (2 * (Rvec i * Svec j + Svec i * Rvec j)) / (Real.sqrt 2) ^ 2 := by ring
    rw [hmul, hsq2]; ring
  simp only [twoLoopThetaSliceR, W, Matrix.of_apply]
  -- Simplify RHS using `hxy_diff`
  have hrhs : x i * x j + y i * y j -
      (((Rvec i - Svec i) / Real.sqrt 2) * ((Rvec j - Svec j) / Real.sqrt 2) +
       (mk / 2 * Dvec i) * (mk / 2 * Dvec j) +
       ∑ a : Fin d, (if onLoop i then s i a else 0) * (if onLoop j then s j a else 0)) =
      (Rvec i * Svec j + Svec i * Rvec j) + y i * y j -
      (mk ^ 2 / 4) * (Dvec i * Dvec j) -
      ∑ a : Fin d, (if onLoop i then s i a else 0) * (if onLoop j then s j a else 0) := by
    linarith [hxy_diff]
  rw [hrhs]
  have hsp : ∑ a : Fin d, (s i a - s j a) ^ 2 =
      (∑ a : Fin d, s i a ^ 2) + (∑ a : Fin d, s j a ^ 2) - 2 * ∑ a : Fin d, s i a * s j a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  by_cases hi2 : inC2 i <;> by_cases hi3 : inC3 i
  · exact absurd ⟨hi2, hi3⟩ (hDisj i)
  · by_cases hj2 : inC2 j <;> by_cases hj3 : inC3 j
    · exact absurd ⟨hj2, hj3⟩ (hDisj j)
    · simp only [onLoop, hi2, hi3, hj2, hj3, Rvec, Svec, Dvec, y, lorentzianSymanzikR,
        Matrix.of_apply, q, true_or, or_true, false_or, or_false, and_self, and_false,
        false_and, not_true_eq_false, not_false_eq_true, ↓reduceIte]
      rw [hsp]; ring
    · simp only [onLoop, hi2, hi3, hj2, hj3, Rvec, Svec, Dvec, y, lorentzianSymanzikR,
        Matrix.of_apply, q, true_or, or_true, false_or, or_false, and_self, and_false,
        false_and, not_true_eq_false, not_false_eq_true, ↓reduceIte]
      rw [hsp]; ring
    · simp only [onLoop, hi2, hi3, hj2, hj3, Rvec, Svec, Dvec, y,
        true_or, or_true, false_or, or_false, and_self, and_false,
        false_and, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        mul_zero, Finset.sum_const_zero]
      ring
  · by_cases hj2 : inC2 j <;> by_cases hj3 : inC3 j
    · exact absurd ⟨hj2, hj3⟩ (hDisj j)
    · simp only [onLoop, hi2, hi3, hj2, hj3, Rvec, Svec, Dvec, y, lorentzianSymanzikR,
        Matrix.of_apply, q, true_or, or_true, false_or, or_false, and_self, and_false,
        false_and, not_true_eq_false, not_false_eq_true, ↓reduceIte]
      rw [hsp]; ring
    · simp only [onLoop, hi2, hi3, hj2, hj3, Rvec, Svec, Dvec, y, lorentzianSymanzikR,
        Matrix.of_apply, q, true_or, or_true, false_or, or_false, and_self, and_false,
        false_and, not_true_eq_false, not_false_eq_true, ↓reduceIte]
      rw [hsp]; ring
    · simp only [onLoop, hi2, hi3, hj2, hj3, Rvec, Svec, Dvec, y,
        true_or, or_true, false_or, or_false, and_self, and_false,
        false_and, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        mul_zero, Finset.sum_const_zero]
      ring
  · by_cases hj2 : inC2 j <;> by_cases hj3 : inC3 j
    · exact absurd ⟨hj2, hj3⟩ (hDisj j)
    · simp only [onLoop, hi2, hi3, hj2, hj3, Rvec, Svec, Dvec, y,
        true_or, or_true, false_or, or_false, and_self, and_false,
        false_and, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        zero_mul, Finset.sum_const_zero]
      ring
    · simp only [onLoop, hi2, hi3, hj2, hj3, Rvec, Svec, Dvec, y,
        true_or, or_true, false_or, or_false, and_self, and_false,
        false_and, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        zero_mul, Finset.sum_const_zero]
      ring
    · simp only [onLoop, hi2, hi3, hj2, hj3, Rvec, Svec, Dvec, y,
        true_or, or_true, false_or, or_false, and_self, and_false,
        false_and, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        zero_mul, mul_zero, Finset.sum_const_zero]
      ring

/-- **END-TO-END GRAPH-LEVEL 2-LOOP THETA / FIGURE-EIGHT MULTI-FRAME LEVEL-0 EVEN-SOS_6 THEOREM:**
    Closes the graph-combinatorics bridge (`AUDIT_LEDGER.md` A5(iii)): for any symmetric
    2-loop cubic tensor `T` (`T k k k = 0`, `0 ≤ T k k j`) whose Euler slices `delSlice T k`
    are each realized by a physical 2-loop theta or figure-eight contraction-shifted slice
    `twoLoopThetaSliceR d (inC2 k) (inC3 k) (t k) (s k) (m k) (b k) (mk k)` in `ℝ^{1,d}`
    (each slice may live in its own Lorentz boost frame; NO `PosInertiaLeTwo` hypothesis
    is assumed!), copositivity of the slices implies an explicit Rank-≤ 2 Level-0 Even-SOS_6
    representation of the entire 2-loop Symanzik cubic `F(a)`. -/
theorem two_loop_theta_multiframe_level0_sos_real {E : ℕ} (d : ℕ)
    (T : Fin E → Fin E → Fin E → ℝ)
    (hT12 : ∀ i j k, T i j k = T j i k)
    (hT23 : ∀ i j k, T i j k = T i k j)
    (hTdiag : ∀ k, T k k k = 0)
    (hTsq : ∀ k j, 0 ≤ T k k j)
    (inC2 inC3 : Fin E → Fin E → Prop)
    [∀ k, DecidablePred (inC2 k)] [∀ k, DecidablePred (inC3 k)]
    (hDisj : ∀ k e, ¬ (inC2 k e ∧ inC3 k e))
    (t : Fin E → Fin E → ℝ) (s : Fin E → Fin E → Fin d → ℝ)
    (m b : Fin E → Fin E → ℝ) (mk : Fin E → ℝ)
    (hSliceEq : ∀ k : Fin E,
      delSlice T k = twoLoopThetaSliceR d (inC2 k) (inC3 k) (t k) (s k) (m k) (b k) (mk k))
    (hCop : ∀ k : Fin E, IsCoposR (delSlice T k)) :
    ∃ (P : Fin E → Matrix (Fin E) (Fin E) ℝ) (N : Fin E → Fin E → Fin E → ℝ),
      (∀ k, IsPSDR (P k) ∧ IsRankTwoPSDR (P k)) ∧
      (∀ i j k, 0 ≤ N i j k) ∧
      (∀ a : Fin E → ℝ,
        (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E, T i j k * a i * a j * a k) =
          (∑ k : Fin E, a k * quadFormR (P k) a) +
          (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E, N i j k * a i * a j * a k)) := by
  -- Directly classify each slice via `two_loop_theta_contraction_slice_inertia_two`
  -- + `copositive_inertia_two_classification_decomp` (no spectral `PosInertiaLeTwo` needed!)
  have hslice : ∀ k : Fin E,
      ∃ (Pk Nk : Matrix (Fin E) (Fin E) ℝ),
        IsPSDR Pk ∧ IsRankTwoPSDR Pk ∧ (∀ i j, 0 ≤ Nk i j) ∧
        delSlice T k = Pk + Nk := by
    intro k
    have hIn2 : HasInertiaTwoDecomp (delSlice T k) := by
      rw [hSliceEq k]
      exact two_loop_theta_contraction_slice_inertia_two d (inC2 k) (inC3 k) (hDisj k)
        (t k) (s k) (m k) (b k) (mk k)
    have hcls := copositive_inertia_two_classification_decomp E (delSlice T k) (hCop k) hIn2
    rcases hcls with hR2 | hR1
    · refine ⟨delSlice T k, 0, ?_, hR2, fun _ _ => le_refl 0, (add_zero _).symm⟩
      rcases hR2 with ⟨x, y, hxy⟩
      refine ⟨delSlice_isHermitian T hT12 k, fun v => ?_⟩
      have hq : quadFormR (delSlice T k) v = (∑ i, v i * x i) ^ 2 + (∑ i, v i * y i) ^ 2 := by
        simp only [quadFormR]
        have heq : (∑ i : Fin E, ∑ j : Fin E, v i * delSlice T k i j * v j) =
            (∑ i : Fin E, ∑ j : Fin E, (v i * x i) * (v j * x j)) +
            (∑ i : Fin E, ∑ j : Fin E, (v i * y i) * (v j * y j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hxy i j]; ring
        rw [heq]
        have hsq : ∀ w : Fin E → ℝ,
            (∑ i : Fin E, ∑ j : Fin E, w i * w j) = (∑ i : Fin E, w i) ^ 2 := fun w => by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        rw [hsq, hsq]
      rw [hq]; positivity
    · rcases hR1 with ⟨u, hu⟩
      let Pk : Matrix (Fin E) (Fin E) ℝ := Matrix.of fun i j => u i * u j
      let Nk : Matrix (Fin E) (Fin E) ℝ := delSlice T k - Pk
      refine ⟨Pk, Nk, ?_, ⟨u, 0, fun i j => by simp [Pk]⟩, ?_, ?_⟩
      · refine ⟨?_, fun v => ?_⟩
        · ext i j; simp [Pk, mul_comm]
        · have hq : quadFormR Pk v = (∑ i, v i * u i) ^ 2 := by
            simp only [quadFormR, Pk, Matrix.of_apply]
            have heq : (∑ i : Fin E, ∑ j : Fin E, v i * (u i * u j) * v j) =
                ∑ i : Fin E, ∑ j : Fin E, (v i * u i) * (v j * u j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            rw [heq, sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
          rw [hq]; exact sq_nonneg _
      · intro i j
        simp only [Nk, Matrix.sub_apply, Pk, Matrix.of_apply]
        linarith [hu i j]
      · ext i j; simp [Nk]
  choose P0 N0 hP0_psd hP0_r2 hN0_nn hdecomp using hslice
  let c3 : ℝ := (1 : ℝ) / 3
  let sc : ℝ := Real.sqrt c3
  have hc3_pos : 0 ≤ c3 := by norm_num [c3]
  have hsc_sq : sc * sc = c3 := Real.mul_self_sqrt hc3_pos
  let P : Fin E → Matrix (Fin E) (Fin E) ℝ := fun k => c3 • P0 k
  let N : Fin E → Fin E → Fin E → ℝ := fun i j k =>
    c3 * N0 k i j + (if i = k ∧ j ≠ k then 2 * T k k j else 0)
  refine ⟨P, N, ?_, ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_⟩
    · refine ⟨?_, fun v => ?_⟩
      · ext i j
        simp only [P, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
        have hH := (hP0_psd k).1
        have hji : P0 k j i = P0 k i j := by
          have := congrFun (congrFun hH i) j; simpa using this
        rw [hji]
      · have hq : quadFormR (P k) v = c3 * quadFormR (P0 k) v := by
          simp only [quadFormR, P, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hq]; exact mul_nonneg hc3_pos ((hP0_psd k).2 v)
    · rcases hP0_r2 k with ⟨x, y, hxy⟩
      refine ⟨fun i => sc * x i, fun i => sc * y i, fun i j => ?_⟩
      simp only [P, Matrix.smul_apply, smul_eq_mul]
      rw [hxy i j]
      calc c3 * (x i * x j + y i * y j)
          = (sc * sc) * (x i * x j + y i * y j) := by rw [hsc_sq]
        _ = (sc * x i) * (sc * x j) + (sc * y i) * (sc * y j) := by ring
  · intro i j k
    dsimp only [N]
    split_ifs with h
    · linarith [mul_nonneg hc3_pos (hN0_nn k i j), hTsq k j]
    · linarith [mul_nonneg hc3_pos (hN0_nn k i j)]
  · intro a
    have heuler := euler_cubic_deletion_identity T hT12 hT23 hTdiag a
    have hsplit : (∑ k : Fin E, a k * quadFormR (delSlice T k) a) =
        (∑ k : Fin E, a k * quadFormR (P0 k) a) +
        (∑ k : Fin E, a k * quadFormR (N0 k) a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hdecomp k]
      have hqa : quadFormR (P0 k + N0 k) a = quadFormR (P0 k) a + quadFormR (N0 k) a := by
        unfold quadFormR
        simp only [Matrix.add_apply]
        have hterm : ∀ i j : Fin E,
            a i * (P0 k i j + N0 k i j) * a j = a i * P0 k i j * a j + a i * N0 k i j * a j :=
          fun i j => by ring
        simp_rw [hterm, Finset.sum_add_distrib]
      rw [hqa]; ring
    have hPscale : (∑ k : Fin E, a k * quadFormR (P k) a) =
        c3 * (∑ k : Fin E, a k * quadFormR (P0 k) a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hq : quadFormR (P k) a = c3 * quadFormR (P0 k) a := by
        simp only [quadFormR, P, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hq]; ring
    have hNsum : (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E, N i j k * a i * a j * a k) =
        c3 * (∑ k : Fin E, a k * quadFormR (N0 k) a) +
        (∑ k : Fin E, a k * (∑ j : Fin E, if j = k then 0 else 2 * T k k j * a k * a j)) := by
      have hNsplit : ∀ i j k : Fin E,
          N i j k * a i * a j * a k =
          c3 * (a k * (a i * N0 k i j * a j)) +
          (if i = k ∧ j ≠ k then 2 * T k k j * a k * a j * a k else 0) := by
        intro i j k; dsimp only [N]; split_ifs with h
        · rcases h with ⟨rfl, _⟩; ring
        · ring
      simp_rw [hNsplit, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        calc (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E, c3 * (a k * (a i * N0 k i j * a j)))
            = ∑ i : Fin E, ∑ k : Fin E, ∑ j : Fin E, c3 * (a k * (a i * N0 k i j * a j)) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k : Fin E, ∑ i : Fin E, ∑ j : Fin E, c3 * (a k * (a i * N0 k i j * a j)) :=
                Finset.sum_comm
          _ = ∑ k : Fin E, c3 * (a k * quadFormR (N0 k) a) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                unfold quadFormR
                simp only [Finset.mul_sum]
      · calc (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E,
                if i = k ∧ j ≠ k then 2 * T k k j * a k * a j * a k else 0)
            = ∑ i : Fin E, ∑ k : Fin E, ∑ j : Fin E,
                if i = k ∧ j ≠ k then 2 * T k k j * a k * a j * a k else 0 :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k : Fin E, ∑ i : Fin E, ∑ j : Fin E,
                if i = k ∧ j ≠ k then 2 * T k k j * a k * a j * a k else 0 :=
                Finset.sum_comm
          _ = ∑ k : Fin E, a k * (∑ j : Fin E, if j = k then 0 else 2 * T k k j * a k * a j) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_eq_single k]
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  by_cases hjk : j = k
                  · simp [hjk]
                  · simp [hjk]; ring
                · intro i _ hik
                  refine Finset.sum_eq_zero fun j _ => ?_
                  simp [hik]
                · intro hk; exact absurd (Finset.mem_univ k) hk
    have hT_eq : (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E, T i j k * a i * a j * a k) =
        c3 * (3 * (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E, T i j k * a i * a j * a k)) := by
      dsimp only [c3]; ring
    have hdiag_scale : c3 * (∑ k : Fin E, ∑ j : Fin E, (if j = k then 0 else 6 * T k k j) * a k * a k * a j) =
        ∑ k : Fin E, a k * (∑ j : Fin E, if j = k then 0 else 2 * T k k j * a k * a j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> dsimp only [c3] <;> ring
    rw [hT_eq, heuler, hsplit, mul_add, mul_add, hdiag_scale, hPscale, hNsum]
    ring

end InertiaTwoMathlib
