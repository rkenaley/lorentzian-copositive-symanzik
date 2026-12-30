/-
  InertiaTwoMathlib.CausalAlgorithm
  =================================
  Frontier 3: Exact Strongly Polynomial `O(N^3)` Combinatorial Threshold-Freeness
  Certificate for 1-Loop `N`-Point Lorentzian Symanzik Matrices over `ℝ`
  (0 `sorry`, standard axioms only):

  For ANY `N, d ∈ ℕ`, vertex coordinates `(t, X)` in physical Lorentzian spacetime
  `ℝ^{1,d}`, and arbitrary unequal masses `m : Fin N → ℝ`, let
    `Y = lorentzianSymanzikR d t X m`.
  Define the intrinsic causal negative-edge bipartition:
    `IsCausalPast i  ↔ ∃ j, Y i j < 0 ∧ t i < t j`,
    `IsCausalFuture j ↔ ∃ i, Y i j < 0 ∧ t i < t j`.

  We prove three exact theorems over `ℝ`:
    1. **Canonical Causal Re-Signing Theorem** (`lorentzian_rank1_canonical_causal_resigning_real`):
       Whenever `IsRankOneSPNR Y` holds (for ANY number `c ≥ 1` of disconnected
       negative components of `G_-(Y)`!),
         (a) `IsCausalPast` and `IsCausalFuture` are STRICTLY DISJOINT (the negative
             graph `G_-(Y)` is a height-1 causal DAG — zero 2-step causal chains!), AND
         (b) the SINGLE canonical causal re-signing `ṽ` (`ṽ_i > 0` on `IsCausalPast`,
             `ṽ_j < 0` on `IsCausalFuture`, `ṽ_k = 0` on isolated vertices) STILL
             satisfies `ṽ_p * ṽ_q ≤ Y_{pq}` for ALL `p, q : Fin N`!
       This eliminates the exponential `O(2^{c-1})` component-orientation search completely!

    2. **2-Copy Difference-Constraint Equivalence** (`fixed_sign_rank1_iff_two_copy_potential_real`):
       For ANY symmetric matrix `Y` and disjoint bipartition `(A, B)` covering all
       negative entries of `Y`, existence of a Rank-1 SPN witness `v` matching `(A, B)`
       is 100% EQUIVALENT to positivity of `Y` on diagonals & same-color pairs PLUS
       feasibility of the `2|A ∪ B|`-node Aspvall–Shiloach difference-constraint system
       (which Floyd–Warshall decides in exact `O(N^3)` arithmetic, ZERO SDP!).

    3. **Grand Exact `O(N^3)` Combinatorial Characterization**
       (`lorentzian_1loop_exact_combinatorial_certificate_real`):
         `IsCoposR Y ↔ IsPSDR Y ∨ (Height1CausalDAG ∧ TwoCopyDiffFeasible Y A_- B_+)`.
-/

import InertiaTwoMathlib.UnifiedTheorem
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped Matrix BigOperators

namespace InertiaTwoMathlib

--------------------------------------------------------------------------------
-- Section 1. Reverse Cauchy–Schwarz & 3-Point Lorentzian Symanzik Inequality
--------------------------------------------------------------------------------

/-- Elementary Euclidean Cauchy–Schwarz on `Fin d` over `ℝ`. -/
private lemma sq_sum_mul_le_sum_sq_mul_sum_sq {d : ℕ} (u w : Fin d → ℝ) :
    (∑ a : Fin d, u a * w a) ^ 2 ≤ (∑ a : Fin d, u a ^ 2) * (∑ a : Fin d, w a ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) u w
  simpa only [sq] using h

/-- **Reverse Cauchy–Schwarz in Minkowski Spacetime `ℝ^{1,d}`:**
    For any two future-pointing causal vectors `(u0, u)` and `(w0, w)` with
    `0 ≤ u0`, `0 ≤ w0`, `0 ≤ u0^2 - ∑ u_a^2`, `0 ≤ w0^2 - ∑ w_a^2`,
      `√(u0^2 - ∑ u_a^2) * √(w0^2 - ∑ w_a^2) ≤ u0 * w0 - ∑ u_a * w_a`. -/
theorem reverse_cauchy_schwarz_minkowski {d : ℕ}
    (u0 w0 : ℝ) (u w : Fin d → ℝ)
    (hu0 : 0 ≤ u0) (hw0 : 0 ≤ w0)
    (hu : 0 ≤ u0 ^ 2 - ∑ a : Fin d, u a ^ 2)
    (hw : 0 ≤ w0 ^ 2 - ∑ a : Fin d, w a ^ 2) :
    Real.sqrt (u0 ^ 2 - ∑ a : Fin d, u a ^ 2) * Real.sqrt (w0 ^ 2 - ∑ a : Fin d, w a ^ 2) ≤
      u0 * w0 - ∑ a : Fin d, u a * w a := by
  let Su : ℝ := ∑ a : Fin d, u a ^ 2
  let Sw : ℝ := ∑ a : Fin d, w a ^ 2
  let D : ℝ := ∑ a : Fin d, u a * w a
  have hSu_nn : 0 ≤ Su := Finset.sum_nonneg fun a _ => sq_nonneg (u a)
  have hSw_nn : 0 ≤ Sw := Finset.sum_nonneg fun a _ => sq_nonneg (w a)
  let su : ℝ := Real.sqrt Su
  let sw : ℝ := Real.sqrt Sw
  have hsu_nn : 0 ≤ su := Real.sqrt_nonneg Su
  have hsw_nn : 0 ≤ sw := Real.sqrt_nonneg Sw
  have hsu_sq : su ^ 2 = Su := Real.sq_sqrt hSu_nn
  have hsw_sq : sw ^ 2 = Sw := Real.sq_sqrt hSw_nn
  have hcs : D ^ 2 ≤ (su * sw) ^ 2 := by
    rw [mul_pow, hsu_sq, hsw_sq]
    exact sq_sum_mul_le_sum_sq_mul_sum_sq u w
  have hD_le : D ≤ su * sw := by nlinarith [mul_nonneg hsu_nn hsw_nn]
  have hsu_le_u0 : su ≤ u0 := by nlinarith [hu, hsu_sq]
  have hsw_le_w0 : sw ≤ w0 := by nlinarith [hw, hsw_sq]
  have hgap_nn : 0 ≤ u0 * w0 - su * sw := by nlinarith [hsu_le_u0, hsw_le_w0, hsu_nn, hsw_nn]
  let lhs : ℝ := Real.sqrt (u0 ^ 2 - Su) * Real.sqrt (w0 ^ 2 - Sw)
  have hlhs_nn : 0 ≤ lhs := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hlhs_sq : lhs ^ 2 = (u0 ^ 2 - Su) * (w0 ^ 2 - Sw) := by
    dsimp only [lhs]
    rw [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hw]
  have hsq_le : lhs ^ 2 ≤ (u0 * w0 - su * sw) ^ 2 := by
    rw [hlhs_sq, ← hsu_sq, ← hsw_sq]
    have hid : (u0 * w0 - su * sw) ^ 2 - (u0 ^ 2 - su ^ 2) * (w0 ^ 2 - sw ^ 2) =
        (u0 * sw - w0 * su) ^ 2 := by ring
    nlinarith [sq_nonneg (u0 * sw - w0 * su)]
  have hle1 : lhs ≤ u0 * w0 - su * sw := by nlinarith
  dsimp only [lhs, Su, Sw, D] at hle1 hD_le
  linarith

/-- Helper: Minkowski squared norm of displacement `X_b - X_a` expressed via `lorentzianSymanzikR`. -/
private lemma minkowski_disp_sq_eq {N : ℕ} (d : ℕ)
    (t : Fin N → ℝ) (X : Fin N → Fin d → ℝ) (m : Fin N → ℝ) (a b : Fin N) :
    (t b - t a) ^ 2 - ∑ c : Fin d, (X b c - X a c) ^ 2 =
      (m a) ^ 2 + (m b) ^ 2 - 2 * lorentzianSymanzikR d t X m a b := by
  simp only [lorentzianSymanzikR, Matrix.of_apply]
  have hsum : (∑ c : Fin d, (X b c - X a c) ^ 2) = ∑ c : Fin d, (X a c - X b c) ^ 2 :=
    Finset.sum_congr rfl fun c _ => by ring
  rw [hsum]
  ring

/-- **3-Point Lorentzian Symanzik Reverse-Triangle Inequality:**
    For any three vertices `p, q, j` ordered in time `t p ≤ t q ≤ t j` with
    both displacements `(q - p)` and `(j - q)` causal (`m_p^2 + m_q^2 - 2 Y_{pq} ≥ 0`,
    `m_q^2 + m_j^2 - 2 Y_{qj} ≥ 0`),
      `Y_{pq} ≥ Y_{pj} + m_q^2 - Y_{qj}
               + √(m_p^2 + m_q^2 - 2 Y_{pq}) * √(m_q^2 + m_j^2 - 2 Y_{qj})`. -/
theorem lorentzian_three_point_symanzik_ineq {N : ℕ} (d : ℕ)
    (t : Fin N → ℝ) (X : Fin N → Fin d → ℝ) (m : Fin N → ℝ)
    (p q j : Fin N)
    (ht1 : t p ≤ t q) (ht2 : t q ≤ t j)
    (hc1 : 0 ≤ (m p) ^ 2 + (m q) ^ 2 - 2 * lorentzianSymanzikR d t X m p q)
    (hc2 : 0 ≤ (m q) ^ 2 + (m j) ^ 2 - 2 * lorentzianSymanzikR d t X m q j) :
    lorentzianSymanzikR d t X m p j + (m q) ^ 2 - lorentzianSymanzikR d t X m q j +
        Real.sqrt ((m p) ^ 2 + (m q) ^ 2 - 2 * lorentzianSymanzikR d t X m p q) *
        Real.sqrt ((m q) ^ 2 + (m j) ^ 2 - 2 * lorentzianSymanzikR d t X m q j) ≤
      lorentzianSymanzikR d t X m p q := by
  let u0 : ℝ := t q - t p
  let w0 : ℝ := t j - t q
  let u : Fin d → ℝ := fun c => X q c - X p c
  let w : Fin d → ℝ := fun c => X j c - X q c
  have hu_eq : u0 ^ 2 - ∑ c : Fin d, u c ^ 2 =
      (m p) ^ 2 + (m q) ^ 2 - 2 * lorentzianSymanzikR d t X m p q :=
    minkowski_disp_sq_eq d t X m p q
  have hw_eq : w0 ^ 2 - ∑ c : Fin d, w c ^ 2 =
      (m q) ^ 2 + (m j) ^ 2 - 2 * lorentzianSymanzikR d t X m q j :=
    minkowski_disp_sq_eq d t X m q j
  have hpj_eq : (u0 + w0) ^ 2 - ∑ c : Fin d, (u c + w c) ^ 2 =
      (m p) ^ 2 + (m j) ^ 2 - 2 * lorentzianSymanzikR d t X m p j := by
    have ht_add : u0 + w0 = t j - t p := by dsimp only [u0, w0]; ring
    have hX_add : ∀ c : Fin d, u c + w c = X j c - X p c := fun c => by dsimp only [u, w]; ring
    rw [ht_add]
    simp_rw [hX_add]
    exact minkowski_disp_sq_eq d t X m p j
  have hexp :
      (u0 + w0) ^ 2 - ∑ c : Fin d, (u c + w c) ^ 2 =
        (u0 ^ 2 - ∑ c : Fin d, u c ^ 2) + (w0 ^ 2 - ∑ c : Fin d, w c ^ 2) +
        2 * (u0 * w0 - ∑ c : Fin d, u c * w c) := by
    have hsum : (∑ c : Fin d, (u c + w c) ^ 2) =
        (∑ c : Fin d, u c ^ 2) + (∑ c : Fin d, w c ^ 2) + 2 * (∑ c : Fin d, u c * w c) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hsum]
    ring
  have hrcs := reverse_cauchy_schwarz_minkowski u0 w0 u w
    (sub_nonneg.mpr ht1) (sub_nonneg.mpr ht2)
    (by rw [hu_eq]; exact hc1) (by rw [hw_eq]; exact hc2)
  rw [hu_eq, hw_eq] at hrcs
  rw [hpj_eq, hu_eq, hw_eq] at hexp
  linarith

--------------------------------------------------------------------------------
-- Section 2. Canonical Causal Bipartition & Re-Signing Theorem (All N, d, c ≥ 1)
--------------------------------------------------------------------------------

/-- Canonical causal past set `A_-`: vertices with a strictly later negative-entry neighbor. -/
def IsCausalPast {N : ℕ} (d : ℕ)
    (t : Fin N → ℝ) (X : Fin N → Fin d → ℝ) (m : Fin N → ℝ) (i : Fin N) : Prop :=
  ∃ j : Fin N, lorentzianSymanzikR d t X m i j < 0 ∧ t i < t j

/-- Canonical causal future set `B_+`: vertices with a strictly earlier negative-entry neighbor. -/
def IsCausalFuture {N : ℕ} (d : ℕ)
    (t : Fin N → ℝ) (X : Fin N → Fin d → ℝ) (m : Fin N → ℝ) (j : Fin N) : Prop :=
  ∃ i : Fin N, lorentzianSymanzikR d t X m i j < 0 ∧ t i < t j

/-- Every negative entry of `lorentzianSymanzikR` has strictly distinct vertex times (`t i ≠ t j`). -/
theorem lorentzian_neg_entry_strict_time {N : ℕ} (d : ℕ)
    (t : Fin N → ℝ) (X : Fin N → Fin d → ℝ) (m : Fin N → ℝ)
    {i j : Fin N} (hneg : lorentzianSymanzikR d t X m i j < 0) :
    t i < t j ∨ t j < t i := by
  have hdisp := minkowski_disp_sq_eq d t X m i j
  have hsum_nn : 0 ≤ ∑ c : Fin d, (X j c - X i c) ^ 2 :=
    Finset.sum_nonneg fun c _ => sq_nonneg _
  have hdt_pos : 0 < (t j - t i) ^ 2 := by nlinarith [sq_nonneg (m i), sq_nonneg (m j)]
  have hne : t i ≠ t j := by
    intro heq
    rw [heq] at hdt_pos
    norm_num at hdt_pos
  exact lt_or_gt_of_ne hne

private lemma lorentzianSymanzikR_isHermitian' {N : ℕ} (d : ℕ)
    (t : Fin N → ℝ) (X : Fin N → Fin d → ℝ) (m : Fin N → ℝ) :
    (lorentzianSymanzikR d t X m).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, lorentzianSymanzikR, Matrix.of_apply]
  have hsum : (∑ c : Fin d, (X j c - X i c) ^ 2) = ∑ c : Fin d, (X i c - X j c) ^ 2 :=
    Finset.sum_congr rfl fun c _ => by ring
  rw [hsum]
  ring

private lemma lorentzianSymanzikR_symm {N : ℕ} (d : ℕ)
    (t : Fin N → ℝ) (X : Fin N → Fin d → ℝ) (m : Fin N → ℝ) (i j : Fin N) :
    lorentzianSymanzikR d t X m j i = lorentzianSymanzikR d t X m i j := by
  have := congrFun (congrFun (lorentzianSymanzikR_isHermitian' d t X m) i) j
  simpa using this

/-- Core 3-point causal bound used in both past-past and future-future re-signing:
    If `t p ≤ t q ≤ t j`, `Y_{qj} < 0`, `0 ≤ Y_{pj}`, `a^2 ≤ m_p^2`, `b^2 ≤ m_q^2`
    with `0 ≤ a, 0 ≤ b`, then `a * b ≤ Y_{pq}`! -/
private lemma causal_same_color_bound {N : ℕ} (d : ℕ)
    (t : Fin N → ℝ) (X : Fin N → Fin d → ℝ) (m : Fin N → ℝ)
    (p q j : Fin N) (a b : ℝ)
    (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hma : a ^ 2 ≤ (m p) ^ 2) (hmb : b ^ 2 ≤ (m q) ^ 2)
    (ht1 : t p ≤ t q) (ht2 : t q ≤ t j)
    (hqj_neg : lorentzianSymanzikR d t X m q j < 0)
    (hpj_nn : 0 ≤ lorentzianSymanzikR d t X m p j) :
    a * b ≤ lorentzianSymanzikR d t X m p q := by
  by_contra hlt
  push_neg at hlt
  let Y := lorentzianSymanzikR d t X m
  have hc1 : 0 ≤ (m p) ^ 2 + (m q) ^ 2 - 2 * Y p q := by
    nlinarith [sq_nonneg (a - b), hma, hmb, hlt]
  have hc2 : 0 ≤ (m q) ^ 2 + (m j) ^ 2 - 2 * Y q j := by
    nlinarith [sq_nonneg (m q), sq_nonneg (m j), hqj_neg]
  have htri := lorentzian_three_point_symanzik_ineq d t X m p q j ht1 ht2 hc1 hc2
  change Y p j + (m q) ^ 2 - Y q j +
      Real.sqrt ((m p) ^ 2 + (m q) ^ 2 - 2 * Y p q) *
      Real.sqrt ((m q) ^ 2 + (m j) ^ 2 - 2 * Y q j) ≤ Y p q at htri
  by_cases hab : a ≤ b
  · have hsqrt_nn : 0 ≤ Real.sqrt ((m p) ^ 2 + (m q) ^ 2 - 2 * Y p q) *
        Real.sqrt ((m q) ^ 2 + (m j) ^ 2 - 2 * Y q j) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [hmb, hpj_nn, hqj_neg, htri, hsqrt_nn, hab, hb]
  · push_neg at hab
    have hs1 : a - b ≤ Real.sqrt ((m p) ^ 2 + (m q) ^ 2 - 2 * Y p q) := by
      have hsq : (a - b) ^ 2 ≤ (m p) ^ 2 + (m q) ^ 2 - 2 * Y p q := by
        nlinarith [hma, hmb, hlt]
      have hnn := Real.sqrt_nonneg ((m p) ^ 2 + (m q) ^ 2 - 2 * Y p q)
      have hsq2 := Real.sq_sqrt hc1
      nlinarith
    have hs2 : b ≤ Real.sqrt ((m q) ^ 2 + (m j) ^ 2 - 2 * Y q j) := by
      have hsq : b ^ 2 ≤ (m q) ^ 2 + (m j) ^ 2 - 2 * Y q j := by
        nlinarith [hmb, sq_nonneg (m j), hqj_neg]
      have hnn := Real.sqrt_nonneg ((m q) ^ 2 + (m j) ^ 2 - 2 * Y q j)
      have hsq2 := Real.sq_sqrt hc2
      nlinarith
    have hprod : (a - b) * b ≤
        Real.sqrt ((m p) ^ 2 + (m q) ^ 2 - 2 * Y p q) *
        Real.sqrt ((m q) ^ 2 + (m j) ^ 2 - 2 * Y q j) :=
      mul_le_mul hs1 hs2 hb (Real.sqrt_nonneg _)
    nlinarith [hmb, hpj_nn, hqj_neg, htri, hprod]

/-- **CANONICAL CAUSAL RE-SIGNING THEOREM (All `N`, All `d`, All Unequal Masses, All `c ≥ 1`):**
    If a 1-loop Lorentzian Symanzik matrix `Y = lorentzianSymanzikR d t X m` admits
    ANY Rank-1 SPN witness `v` (`v_p v_q ≤ Y_{pq}`), then:
      1. `IsCausalPast` and `IsCausalFuture` are STRICTLY DISJOINT (`A_- ∩ B_+ = ∅`,
         i.e. `G_-(Y)` is a height-1 causal DAG), AND
      2. The SINGLE canonical causal re-signing `ṽ` (`ṽ_i > 0` on `A_-`, `ṽ_j < 0` on
         `B_+`, `ṽ_k = 0` on isolated vertices) satisfies `ṽ_p * ṽ_q ≤ Y_{pq}` for ALL `p, q`! -/
theorem lorentzian_rank1_canonical_causal_resigning_real {N : ℕ} (d : ℕ)
    (t : Fin N → ℝ) (X : Fin N → Fin d → ℝ) (m : Fin N → ℝ)
    (hR1 : IsRankOneSPNR (lorentzianSymanzikR d t X m)) :
    (∀ i : Fin N, ¬ (IsCausalPast d t X m i ∧ IsCausalFuture d t X m i)) ∧
    ∃ v : Fin N → ℝ,
      (∀ i : Fin N, IsCausalPast d t X m i → 0 < v i) ∧
      (∀ i : Fin N, IsCausalFuture d t X m i → v i < 0) ∧
      (∀ i : Fin N, ¬ IsCausalPast d t X m i → ¬ IsCausalFuture d t X m i → v i = 0) ∧
      (∀ i j : Fin N, v i * v j ≤ lorentzianSymanzikR d t X m i j) := by
  classical
  rcases hR1 with ⟨u, hu⟩
  have hYsym : ∀ i j : Fin N, lorentzianSymanzikR d t X m j i = lorentzianSymanzikR d t X m i j :=
    lorentzianSymanzikR_symm d t X m
  have hYdiag : ∀ i : Fin N, lorentzianSymanzikR d t X m i i = (m i) ^ 2 := fun i => by
    simp [lorentzianSymanzikR]
  have hu_sq : ∀ i : Fin N, |u i| ^ 2 ≤ (m i) ^ 2 := fun i => by
    rw [sq_abs]
    have := hu i i
    rw [hYdiag i] at this
    linarith
  -- Step 1: Height-1 Causal DAG (`A_- ∩ B_+ = ∅`).
  have hDisj : ∀ i : Fin N, ¬ (IsCausalPast d t X m i ∧ IsCausalFuture d t X m i) := by
    rintro k ⟨⟨j, hkj, htkj⟩, ⟨i, hik, htik⟩⟩
    have hu_ik : u i * u k < 0 := lt_of_le_of_lt (hu i k) hik
    have hu_kj : u k * u j < 0 := lt_of_le_of_lt (hu k j) hkj
    have hu_ij_pos : 0 < u i * u j := by
      have hmul : 0 < (u i * u k) * (u k * u j) := mul_pos_of_neg_of_neg hu_ik hu_kj
      have hfac : (u i * u k) * (u k * u j) = (u k) ^ 2 * (u i * u j) := by ring
      rw [hfac] at hmul
      exact pos_of_mul_pos_right hmul (sq_nonneg (u k))
    have hY_ij_pos : 0 < lorentzianSymanzikR d t X m i j := lt_of_lt_of_le hu_ij_pos (hu i j)
    -- Reverse triangle inequality on `t i < t k < t j` forces `Y i j < 0`, contradiction!
    have hc1 : 0 ≤ (m i) ^ 2 + (m k) ^ 2 - 2 * lorentzianSymanzikR d t X m i k := by
      nlinarith [sq_nonneg (m i), sq_nonneg (m k), hik]
    have hc2 : 0 ≤ (m k) ^ 2 + (m j) ^ 2 - 2 * lorentzianSymanzikR d t X m k j := by
      nlinarith [sq_nonneg (m k), sq_nonneg (m j), hkj]
    have htri := lorentzian_three_point_symanzik_ineq d t X m i k j
      (le_of_lt htik) (le_of_lt htkj) hc1 hc2
    have hs_nn : 0 ≤ Real.sqrt ((m i) ^ 2 + (m k) ^ 2 - 2 * lorentzianSymanzikR d t X m i k) *
        Real.sqrt ((m k) ^ 2 + (m j) ^ 2 - 2 * lorentzianSymanzikR d t X m k j) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (m k), hY_ij_pos, hik, hkj, htri, hs_nn]
  -- Helper: active vertices have `0 < |u i|`.
  have hPast_nz : ∀ i : Fin N, IsCausalPast d t X m i → 0 < |u i| := by
    rintro i ⟨j, hij, _⟩
    have hlt : u i * u j < 0 := lt_of_le_of_lt (hu i j) hij
    have hne : u i ≠ 0 := by intro h0; rw [h0, zero_mul] at hlt; exact lt_irrefl 0 hlt
    exact abs_pos.mpr hne
  have hFut_nz : ∀ j : Fin N, IsCausalFuture d t X m j → 0 < |u j| := by
    rintro j ⟨i, hij, _⟩
    have hlt : u i * u j < 0 := lt_of_le_of_lt (hu i j) hij
    have hne : u j ≠ 0 := by intro h0; rw [h0, mul_zero] at hlt; exact lt_irrefl 0 hlt
    exact abs_pos.mpr hne
  -- Helper: isolated vertices have nonnegative row & column in `Y`.
  have hIso_nn : ∀ i j : Fin N,
      ¬ IsCausalPast d t X m i → ¬ IsCausalFuture d t X m i → 0 ≤ lorentzianSymanzikR d t X m i j := by
    intro i j hnp hnf
    by_contra hlt
    push_neg at hlt
    rcases lorentzian_neg_entry_strict_time d t X m hlt with ht1 | ht2
    · exact hnp ⟨j, hlt, ht1⟩
    · exact hnf ⟨j, by rw [hYsym i j]; exact hlt, ht2⟩
  -- Define canonical causal re-signing `v`.
  let v : Fin N → ℝ := fun i =>
    if IsCausalPast d t X m i then |u i|
    else if IsCausalFuture d t X m i then -|u i|
    else 0
  refine ⟨hDisj, v, ?_, ?_, ?_, ?_⟩
  · intro i hi; simp only [v, hi, ↓reduceIte]; exact hPast_nz i hi
  · intro i hi
    have hnp : ¬ IsCausalPast d t X m i := fun hp => hDisj i ⟨hp, hi⟩
    simp only [v, hnp, hi, ↓reduceIte]
    linarith [hFut_nz i hi]
  · intro i hnp hnf; simp only [v, hnp, hnf, ↓reduceIte]
  · intro p q
    by_cases hpP : IsCausalPast d t X m p
    · by_cases hqP : IsCausalPast d t X m q
      · -- Both `p, q ∈ A_-`: need `|u p| * |u q| ≤ Y p q`.
        simp only [v, hpP, hqP, ↓reduceIte]
        by_cases hsame : 0 ≤ u p * u q
        · have habs : |u p| * |u q| = u p * u q := by
            rw [← abs_mul, abs_of_nonneg hsame]
          rw [habs]; exact hu p q
        · push_neg at hsame
          rcases hpP with ⟨k, hpk, htpk⟩
          rcases hqP with ⟨j, hqj, htqj⟩
          have hu_pj_pos : 0 ≤ lorentzianSymanzikR d t X m p j := by
            have h1 : u q * u j < 0 := lt_of_le_of_lt (hu q j) hqj
            have hmul : 0 < (u p * u q) * (u q * u j) := mul_pos_of_neg_of_neg hsame h1
            have hfac : (u p * u q) * (u q * u j) = (u q) ^ 2 * (u p * u j) := by ring
            rw [hfac] at hmul
            exact le_of_lt (lt_of_lt_of_le (pos_of_mul_pos_right hmul (sq_nonneg (u q))) (hu p j))
          have hu_qk_pos : 0 ≤ lorentzianSymanzikR d t X m q k := by
            have h1 : u p * u k < 0 := lt_of_le_of_lt (hu p k) hpk
            have hmul : 0 < (u q * u p) * (u p * u k) :=
              mul_pos_of_neg_of_neg (by linarith) h1
            have hfac : (u q * u p) * (u p * u k) = (u p) ^ 2 * (u q * u k) := by ring
            rw [hfac] at hmul
            exact le_of_lt (lt_of_lt_of_le (pos_of_mul_pos_right hmul (sq_nonneg (u p))) (hu q k))
          rcases le_total (t p) (t q) with htpq | htqp
          · exact causal_same_color_bound d t X m p q j |u p| |u q|
              (abs_nonneg _) (abs_nonneg _) (hu_sq p) (hu_sq q) htpq (le_of_lt htqj) hqj hu_pj_pos
          · rw [← hYsym p q, mul_comm]
            exact causal_same_color_bound d t X m q p k |u q| |u p|
              (abs_nonneg _) (abs_nonneg _) (hu_sq q) (hu_sq p) htqp (le_of_lt htpk) hpk hu_qk_pos
      · by_cases hqF : IsCausalFuture d t X m q
        · -- Opposite colors (`p ∈ A_-, q ∈ B_+`): `-|u p| * |u q| ≤ u p * u q ≤ Y p q`!
          simp only [v, hpP, hqP, hqF, ↓reduceIte]
          have hle : |u p| * -|u q| ≤ u p * u q := by
            have h1 := neg_abs_le (u p * u q)
            rw [abs_mul] at h1
            linarith
          exact le_trans hle (hu p q)
        · -- `q` isolated
          simp only [v, hpP, hqP, hqF, ↓reduceIte, mul_zero]
          rw [← hYsym p q]; exact hIso_nn q p hqP hqF
    · by_cases hpF : IsCausalFuture d t X m p
      · by_cases hqP : IsCausalPast d t X m q
        · -- Opposite colors (`p ∈ B_+, q ∈ A_-`)
          simp only [v, hpP, hpF, hqP, ↓reduceIte]
          have hle : -|u p| * |u q| ≤ u p * u q := by
            have h1 := neg_abs_le (u p * u q)
            rw [abs_mul] at h1
            linarith
          exact le_trans hle (hu p q)
        · by_cases hqF : IsCausalFuture d t X m q
          · -- Both `p, q ∈ B_+`: exact time-reversal mirror via `t' = -t`!
            simp only [v, hpP, hpF, hqP, hqF, ↓reduceIte]
            have hneg_mul : -|u p| * -|u q| = |u p| * |u q| := by ring
            rw [hneg_mul]
            by_cases hsame : 0 ≤ u p * u q
            · have habs : |u p| * |u q| = u p * u q := by
                rw [← abs_mul, abs_of_nonneg hsame]
              rw [habs]; exact hu p q
            · push_neg at hsame
              rcases hpF with ⟨k, hkp, htkp⟩
              rcases hqF with ⟨j, hjq, htjq⟩
              -- Under time reversal `t' i = -t i`, `lorentzianSymanzikR` is identically unchanged!
              let t' : Fin N → ℝ := fun i => -(t i)
              have hY_tr : ∀ a b : Fin N,
                  lorentzianSymanzikR d t' X m a b = lorentzianSymanzikR d t X m a b := fun a b => by
                simp only [lorentzianSymanzikR, Matrix.of_apply, t']
                ring
              have hu_pj_pos : 0 ≤ lorentzianSymanzikR d t' X m p j := by
                rw [hY_tr]
                have h1 : u j * u q < 0 := lt_of_le_of_lt (hu j q) hjq
                have hmul : 0 < (u p * u q) * (u q * u j) :=
                  mul_pos_of_neg_of_neg hsame (by linarith)
                have hfac : (u p * u q) * (u q * u j) = (u q) ^ 2 * (u p * u j) := by ring
                rw [hfac] at hmul
                exact le_of_lt (lt_of_lt_of_le (pos_of_mul_pos_right hmul (sq_nonneg (u q))) (hu p j))
              have hu_qk_pos : 0 ≤ lorentzianSymanzikR d t' X m q k := by
                rw [hY_tr]
                have h1 : u k * u p < 0 := lt_of_le_of_lt (hu k p) hkp
                have hmul : 0 < (u q * u p) * (u p * u k) :=
                  mul_pos_of_neg_of_neg (by linarith) (by linarith)
                have hfac : (u q * u p) * (u p * u k) = (u p) ^ 2 * (u q * u k) := by ring
                rw [hfac] at hmul
                exact le_of_lt (lt_of_lt_of_le (pos_of_mul_pos_right hmul (sq_nonneg (u p))) (hu q k))
              have hqj' : lorentzianSymanzikR d t' X m q j < 0 := by
                rw [hY_tr, hYsym j q]; exact hjq
              have hpk' : lorentzianSymanzikR d t' X m p k < 0 := by
                rw [hY_tr, hYsym k p]; exact hkp
              rcases le_total (t' p) (t' q) with htpq | htqp
              · rw [← hY_tr p q]
                exact causal_same_color_bound d t' X m p q j |u p| |u q|
                  (abs_nonneg _) (abs_nonneg _) (hu_sq p) (hu_sq q) htpq
                  (by dsimp only [t']; linarith) hqj' hu_pj_pos
              · rw [← hYsym p q, ← hY_tr q p, mul_comm]
                exact causal_same_color_bound d t' X m q p k |u q| |u p|
                  (abs_nonneg _) (abs_nonneg _) (hu_sq q) (hu_sq p) htqp
                  (by dsimp only [t']; linarith) hpk' hu_qk_pos
          · simp only [v, hpP, hpF, hqP, hqF, ↓reduceIte, mul_zero]
            rw [← hYsym p q]; exact hIso_nn q p hqP hqF
      · simp only [v, hpP, hpF, ↓reduceIte, zero_mul]
        exact hIso_nn p q hpP hpF

--------------------------------------------------------------------------------
-- Section 3. 2-Copy Difference-Constraint Equivalence & Exact O(N^3) Theorem
--------------------------------------------------------------------------------

/-- Feasibility of the exact `2|A ∪ B|`-node Aspvall–Shiloach difference-constraint
    system for a fixed disjoint bipartition `(A, B)` of active vertices (decided in
    exact `O(N^3)` by Floyd–Warshall, ZERO SDP!). -/
def TwoCopyDiffFeasible {N : ℕ} (Y : Matrix (Fin N) (Fin N) ℝ)
    (A B : Fin N → Prop) : Prop :=
  (∀ i : Fin N, (A i ∨ B i) → 0 < Y i i) ∧
  (∀ i j : Fin N, ((A i ∧ A j) ∨ (B i ∧ B j)) → 0 < Y i j) ∧
  ∃ (p q : Fin N → ℝ),
    (∀ i : Fin N, (A i ∨ B i) → p i - q i ≤ Real.log (Y i i)) ∧
    (∀ i j : Fin N, ((A i ∧ A j) ∨ (B i ∧ B j)) → p i - q j ≤ Real.log (Y i j)) ∧
    (∀ i j : Fin N, ((A i ∧ B j) ∨ (B i ∧ A j)) → Y i j < 0 → q i - p j ≤ -Real.log (-Y i j))

/-- **EXACT 2-COPY DIFFERENCE-CONSTRAINT EQUIVALENCE THEOREM:**
    For ANY symmetric matrix `Y` and disjoint predicates `(A, B)` covering every
    negative entry of `Y` (so isolated vertices have nonnegative rows), existence of
    a Rank-1 SPN witness `v` aligned with `(A, B)` is 100% EQUIVALENT to
    `TwoCopyDiffFeasible Y A B`! -/
theorem fixed_sign_rank1_iff_two_copy_potential_real {N : ℕ}
    {Y : Matrix (Fin N) (Fin N) ℝ} (hH : Y.IsHermitian)
    (A B : Fin N → Prop)
    (hDisj : ∀ i : Fin N, ¬ (A i ∧ B i))
    (hCov : ∀ i j : Fin N, Y i j < 0 → (A i ∧ B j) ∨ (B i ∧ A j)) :
    (∃ v : Fin N → ℝ,
      (∀ i : Fin N, A i → 0 < v i) ∧
      (∀ i : Fin N, B i → v i < 0) ∧
      (∀ i : Fin N, ¬ A i → ¬ B i → v i = 0) ∧
      (∀ i j : Fin N, v i * v j ≤ Y i j)) ↔
    TwoCopyDiffFeasible Y A B := by
  classical
  have hsym : ∀ i j : Fin N, Y j i = Y i j := fun i j => by
    have := congrFun (congrFun hH i) j
    simpa using this
  constructor
  · rintro ⟨v, hvA, hvB, hv0, hvY⟩
    have hu_pos : ∀ i : Fin N, (A i ∨ B i) → 0 < |v i| := by
      intro i h
      rcases h with hA | hB
      · exact abs_pos.mpr (ne_of_gt (hvA i hA))
      · exact abs_pos.mpr (ne_of_lt (hvB i hB))
    have hdiag_pos : ∀ i : Fin N, (A i ∨ B i) → 0 < Y i i := by
      intro i h
      have h1 := hu_pos i h
      have h2 := hvY i i
      have h3 : 0 < v i * v i := by
        rcases h with hA | hB
        · exact mul_pos (hvA i hA) (hvA i hA)
        · exact mul_pos_of_neg_of_neg (hvB i hB) (hvB i hB)
      linarith
    have hsame_pos : ∀ i j : Fin N, ((A i ∧ A j) ∨ (B i ∧ B j)) → 0 < Y i j := by
      intro i j h
      have hmul : 0 < v i * v j := by
        rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · exact mul_pos (hvA i hi) (hvA j hj)
        · exact mul_pos_of_neg_of_neg (hvB i hi) (hvB j hj)
      linarith [hvY i j]
    refine ⟨hdiag_pos, hsame_pos, fun i => Real.log |v i|, fun i => -Real.log |v i|, ?_, ?_, ?_⟩
    · intro i h
      have h1 : 0 < |v i| := hu_pos i h
      have hle : |v i| * |v i| ≤ Y i i := by
        have : |v i| * |v i| = v i * v i := by rw [← sq, sq_abs, sq]
        rw [this]; exact hvY i i
      have hlog := Real.log_le_log (mul_pos h1 h1) hle
      rw [Real.log_mul (ne_of_gt h1) (ne_of_gt h1)] at hlog
      dsimp only
      linarith
    · intro i j h
      have hi : 0 < |v i| := hu_pos i (by rcases h with ⟨a, _⟩ | ⟨b, _⟩ <;> [exact Or.inl a; exact Or.inr b])
      have hj : 0 < |v j| := hu_pos j (by rcases h with ⟨_, a⟩ | ⟨_, b⟩ <;> [exact Or.inl a; exact Or.inr b])
      have hprod_eq : |v i| * |v j| = v i * v j := by
        rcases h with ⟨hAi, hAj⟩ | ⟨hBi, hBj⟩
        · rw [abs_of_pos (hvA i hAi), abs_of_pos (hvA j hAj)]
        · rw [abs_of_neg (hvB i hBi), abs_of_neg (hvB j hBj)]; ring
      have hle : |v i| * |v j| ≤ Y i j := by rw [hprod_eq]; exact hvY i j
      have hlog := Real.log_le_log (mul_pos hi hj) hle
      rw [Real.log_mul (ne_of_gt hi) (ne_of_gt hj)] at hlog
      dsimp only
      linarith
    · intro i j h hneg
      have hprod_eq : -(|v i| * |v j|) = v i * v j := by
        rcases h with ⟨hAi, hBj⟩ | ⟨hBi, hAj⟩
        · rw [abs_of_pos (hvA i hAi), abs_of_neg (hvB j hBj)]; ring
        · rw [abs_of_neg (hvB i hBi), abs_of_pos (hvA j hAj)]; ring
      have hle : -Y i j ≤ |v i| * |v j| := by linarith [hvY i j]
      have hi : 0 < |v i| := hu_pos i (by rcases h with ⟨a, _⟩ | ⟨b, _⟩ <;> [exact Or.inl a; exact Or.inr b])
      have hj : 0 < |v j| := hu_pos j (by rcases h with ⟨_, b⟩ | ⟨_, a⟩ <;> [exact Or.inr b; exact Or.inl a])
      have hlog := Real.log_le_log (neg_pos.mpr hneg) hle
      rw [Real.log_mul (ne_of_gt hi) (ne_of_gt hj)] at hlog
      dsimp only
      linarith
  · rintro ⟨hdiag_pos, hsame_pos, p, q, hdp, hsp, hop⟩
    let x : Fin N → ℝ := fun i => (p i - q i) / 2
    let v : Fin N → ℝ := fun i =>
      if A i then Real.exp (x i)
      else if B i then -Real.exp (x i)
      else 0
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · intro i hA; simp only [v, hA, ↓reduceIte]; exact Real.exp_pos (x i)
    · intro i hB
      have hnA : ¬ A i := fun hA => hDisj i ⟨hA, hB⟩
      simp only [v, hnA, hB, ↓reduceIte]
      linarith [Real.exp_pos (x i)]
    · intro i hnA hnB; simp only [v, hnA, hnB, ↓reduceIte]
    · intro i j
      by_cases hAi : A i
      · by_cases hAj : A j
        · simp only [v, hAi, hAj, ↓reduceIte]
          rw [← Real.exp_add]
          have h1 := hsp i j (Or.inl ⟨hAi, hAj⟩)
          have h2 := hsp j i (Or.inl ⟨hAj, hAi⟩)
          rw [hsym i j] at h2
          have hsum : x i + x j ≤ Real.log (Y i j) := by dsimp only [x]; linarith
          calc Real.exp (x i + x j)
              ≤ Real.exp (Real.log (Y i j)) := Real.exp_le_exp.mpr hsum
            _ = Y i j := Real.exp_log (hsame_pos i j (Or.inl ⟨hAi, hAj⟩))
        · by_cases hBj : B j
          · simp only [v, hAi, hAj, hBj, ↓reduceIte]
            by_cases hneg : Y i j < 0
            · have h1 := hop i j (Or.inl ⟨hAi, hBj⟩) hneg
              have h2 := hop j i (Or.inr ⟨hBj, hAi⟩) (by rw [hsym i j]; exact hneg)
              rw [hsym i j] at h2
              have hsum : Real.log (-Y i j) ≤ x i + x j := by dsimp only [x]; linarith
              have hexp : -Y i j ≤ Real.exp (x i + x j) := by
                calc -Y i j = Real.exp (Real.log (-Y i j)) := (Real.exp_log (neg_pos.mpr hneg)).symm
                  _ ≤ Real.exp (x i + x j) := Real.exp_le_exp.mpr hsum
              rw [Real.exp_add] at hexp
              linarith
            · push_neg at hneg
              have hpos : 0 < Real.exp (x i) * Real.exp (x j) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
              linarith
          · simp only [v, hAi, hAj, hBj, ↓reduceIte, mul_zero]
            by_contra hlt; push_neg at hlt
            rcases hCov i j hlt with ⟨_, h⟩ | ⟨_, h⟩
            · exact hBj h
            · exact hAj h
      · by_cases hBi : B i
        · by_cases hAj : A j
          · simp only [v, hAi, hBi, hAj, ↓reduceIte]
            by_cases hneg : Y i j < 0
            · have h1 := hop i j (Or.inr ⟨hBi, hAj⟩) hneg
              have h2 := hop j i (Or.inl ⟨hAj, hBi⟩) (by rw [hsym i j]; exact hneg)
              rw [hsym i j] at h2
              have hsum : Real.log (-Y i j) ≤ x i + x j := by dsimp only [x]; linarith
              have hexp : -Y i j ≤ Real.exp (x i + x j) := by
                calc -Y i j = Real.exp (Real.log (-Y i j)) := (Real.exp_log (neg_pos.mpr hneg)).symm
                  _ ≤ Real.exp (x i + x j) := Real.exp_le_exp.mpr hsum
              rw [Real.exp_add] at hexp
              linarith
            · push_neg at hneg
              have hpos : 0 < Real.exp (x i) * Real.exp (x j) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
              linarith
          · by_cases hBj : B j
            · simp only [v, hAi, hBi, hAj, hBj, ↓reduceIte]
              have hm : -Real.exp (x i) * -Real.exp (x j) = Real.exp (x i + x j) := by
                rw [Real.exp_add]; ring
              rw [hm]
              have h1 := hsp i j (Or.inr ⟨hBi, hBj⟩)
              have h2 := hsp j i (Or.inr ⟨hBj, hBi⟩)
              rw [hsym i j] at h2
              have hsum : x i + x j ≤ Real.log (Y i j) := by dsimp only [x]; linarith
              calc Real.exp (x i + x j)
                  ≤ Real.exp (Real.log (Y i j)) := Real.exp_le_exp.mpr hsum
                _ = Y i j := Real.exp_log (hsame_pos i j (Or.inr ⟨hBi, hBj⟩))
            · simp only [v, hAi, hBi, hAj, hBj, ↓reduceIte, mul_zero]
              by_contra hlt; push_neg at hlt
              rcases hCov i j hlt with ⟨_, h⟩ | ⟨_, h⟩
              · exact hBj h
              · exact hAj h
        · simp only [v, hAi, hBi, ↓reduceIte, zero_mul]
          by_contra hlt; push_neg at hlt
          rcases hCov i j hlt with ⟨h, _⟩ | ⟨h, _⟩
          · exact hAi h
          · exact hBi h

/-- **GRAND EXACT `O(N^3)` COMBINATORIAL THRESHOLD-FREENESS CERTIFICATE (All `N`, All `d`, All Masses):**
    For EVERY 1-loop Lorentzian Symanzik matrix `Y = lorentzianSymanzikR d t X m` in `ℝ^{1,d}`:
      `IsCoposR Y`
      ↔ `IsPSDR Y ∨ ((∀ i, ¬ (IsCausalPast i ∧ IsCausalFuture i)) ∧
                     TwoCopyDiffFeasible Y (IsCausalPast ...) (IsCausalFuture ...))`!
    Every 1-loop `N`-point Feynman threshold check collapses from NP-hard copositivity
    (and from SDP or `2^{c-1}` component enumeration) to an EXACT `O(N^3)` combinatorial
    certificate (Cholesky/PSD + Height-1 Causal DAG + `2|V_act|`-node Floyd–Warshall)! -/
theorem lorentzian_1loop_exact_combinatorial_certificate_real {N : ℕ} (d : ℕ)
    (t : Fin N → ℝ) (X : Fin N → Fin d → ℝ) (m : Fin N → ℝ) :
    IsCoposR (lorentzianSymanzikR d t X m) ↔
      IsPSDR (lorentzianSymanzikR d t X m) ∨
      ((∀ i : Fin N, ¬ (IsCausalPast d t X m i ∧ IsCausalFuture d t X m i)) ∧
       TwoCopyDiffFeasible (lorentzianSymanzikR d t X m)
         (IsCausalPast d t X m) (IsCausalFuture d t X m)) := by
  have hH : (lorentzianSymanzikR d t X m).IsHermitian := lorentzianSymanzikR_isHermitian' d t X m
  have hYsym : ∀ i j : Fin N, lorentzianSymanzikR d t X m j i = lorentzianSymanzikR d t X m i j :=
    lorentzianSymanzikR_symm d t X m
  have hCov : ∀ i j : Fin N, lorentzianSymanzikR d t X m i j < 0 →
      (IsCausalPast d t X m i ∧ IsCausalFuture d t X m j) ∨
      (IsCausalFuture d t X m i ∧ IsCausalPast d t X m j) := by
    intro i j hneg
    rcases lorentzian_neg_entry_strict_time d t X m hneg with ht1 | ht2
    · exact Or.inl ⟨⟨j, hneg, ht1⟩, ⟨i, hneg, ht1⟩⟩
    · have hneg' : lorentzianSymanzikR d t X m j i < 0 := by rw [hYsym i j]; exact hneg
      exact Or.inr ⟨⟨j, hneg', ht2⟩, ⟨i, hneg', ht2⟩⟩
  constructor
  · intro hCop
    have hcls := (lorentzian_symanzik_all_N_spn_real d t X m hCop).1
    rcases hcls with hR2 | hR1
    · left
      rcases hR2 with ⟨x, y, hxy⟩
      refine ⟨hH, fun v => ?_⟩
      have hq : quadFormR (lorentzianSymanzikR d t X m) v = (∑ i, v i * x i) ^ 2 + (∑ i, v i * y i) ^ 2 := by
        simp only [quadFormR]
        have heq : (∑ i : Fin N, ∑ j : Fin N, v i * lorentzianSymanzikR d t X m i j * v j) =
            (∑ i : Fin N, ∑ j : Fin N, (v i * x i) * (v j * x j)) +
            (∑ i : Fin N, ∑ j : Fin N, (v i * y i) * (v j * y j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hxy i j]; ring
        rw [heq]
        have hsq : ∀ w : Fin N → ℝ,
            (∑ i : Fin N, ∑ j : Fin N, w i * w j) = (∑ i : Fin N, w i) ^ 2 := fun w => by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        rw [hsq, hsq]
      rw [hq]; positivity
    · right
      obtain ⟨hDisj, v, hvA, hvB, hv0, hvY⟩ :=
        lorentzian_rank1_canonical_causal_resigning_real d t X m hR1
      refine ⟨hDisj, (fixed_sign_rank1_iff_two_copy_potential_real hH
        (IsCausalPast d t X m) (IsCausalFuture d t X m) hDisj hCov).mp
        ⟨v, hvA, hvB, hv0, hvY⟩⟩
  · rintro (hPSD | ⟨hDisj, hDiff⟩)
    · exact ⟨hPSD.1, fun a _ => hPSD.2 a⟩
    · obtain ⟨v, _, _, _, hvY⟩ := (fixed_sign_rank1_iff_two_copy_potential_real hH
        (IsCausalPast d t X m) (IsCausalFuture d t X m) hDisj hCov).mpr hDiff
      refine ⟨hH, fun a ha => ?_⟩
      have hle : quadFormR (Matrix.of fun i j => v i * v j) a ≤ quadFormR (lorentzianSymanzikR d t X m) a := by
        simp only [quadFormR, Matrix.of_apply]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h1 := hvY i j
        have hi := ha i; have hj := ha j
        nlinarith [mul_nonneg hi hj]
      have hsq : quadFormR (Matrix.of fun i j => v i * v j) a = (∑ i : Fin N, a i * v i) ^ 2 := by
        simp only [quadFormR, Matrix.of_apply]
        have heq : (∑ i : Fin N, ∑ j : Fin N, a i * (v i * v j) * a j) =
            ∑ i : Fin N, ∑ j : Fin N, (a i * v i) * (a j * v j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [heq, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [hsq] at hle
      exact le_trans (sq_nonneg _) hle

end InertiaTwoMathlib
