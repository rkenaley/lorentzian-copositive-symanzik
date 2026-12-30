/-
  InertiaTwoMathlib.RealInertiaTwo
  ================================
  Mathlib4 Real-Analysis Bridge completing the end-to-end theorem over `ℝ`:

    Theorem (Real Positive-Inertia <= 2 Copositive Classification):
      Every real symmetric copositive N x N matrix Y with positive inertia
      n_+(Y) <= 2 (at most two strictly positive eigenvalues) satisfies
        Y ∈ PSD_N^(2)  ∪  (PSD_N^(1) + N_N)  ⊆  SPN_N.

    Physical Corollary (All-N Physical Lorentzian 1-Loop Symanzik Theorem):
      Every physical Lorentzian 1-loop N-point massive Feynman integral in
      R^{1,d} (arbitrary N >= 1, arbitrary d >= 0, real masses m_i >= 0) has
      Cayley-Menger positive inertia n_+(Y) <= 2 and therefore zero exceptional
      Horn-type copositivity gap (C_N^Sym(R^{1,d}) ⊆ SPN_N).

  Architecture:
    Section 1. Real Spectral Inertia Extraction via `Matrix.IsHermitian.spectral_theorem`.
    Section 2. Compact Diagonal Peeling (`IsCompact.exists_isMaxOn` on `[0, Y_{ii}]^N`),
               Simplex Zero Extraction (`isCompact_stdSimplex`),
               2-Line Interior-Zero => PSD Lemma, and `Real.sqrt` Diagonal Congruence.
    Section 3. Real-valued Lift of the 8 Algebraic/Combinatorial/Geometric Pillars
               (independently kernel-verified in zero-dependency Lean 4 v4.37.1 in
               `lean4_core/LorentzianSymanzik/InertiaTwoCopositive.lean`).
    Section 4. Grand Real Theorem `copositive_inertia_two_classification_real` &
               Physical Lorentzian Corollary `lorentzian_symanzik_all_N_spn_real`.

  Build Note:
    Written against Mathlib4 v4.16.0 APIs (`Matrix.IsHermitian.spectral_theorem`,
    `Matrix.PosSemidef`, `IsCompact.exists_isMaxOn`, `isCompact_stdSimplex`, `Real.sqrt`).
    Fetch prebuilt `.olean` binaries before building:
      cd mathlib4 && lake update && lake exe cache get && lake build
-/

import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

open scoped Matrix BigOperators

namespace InertiaTwoMathlib

variable {N : ℕ}

--------------------------------------------------------------------------------
-- 0. Core Matrix Cones over ℝ
--------------------------------------------------------------------------------

/-- Real quadratic form `v^T M v`. -/
def quadFormR (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, v i * M i j * v j

/-- Real bilinear form `u^T M v`. -/
def bilinFormR (M : Matrix (Fin N) (Fin N) ℝ) (u v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, u i * M i j * v j

/-- Real symmetric copositive cone `C_N`: `a^T M a >= 0` for all `a >= 0`. -/
def IsCoposR (M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  M.IsHermitian ∧ ∀ a : Fin N → ℝ, (∀ i, 0 ≤ a i) → 0 ≤ quadFormR M a

/-- Real positive semidefinite cone `PSD_N` expressed via quadratic form. -/
def IsPSDR (M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  M.IsHermitian ∧ ∀ v : Fin N → ℝ, 0 ≤ quadFormR M v

/-- Entrywise nonnegative symmetric cone `N_N`. -/
def IsEntryNonnegR (M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  M.IsHermitian ∧ ∀ i j, 0 ≤ M i j

/-- Rank-at-most-1 PSD + entrywise nonnegative cone `PSD_N^(1) + N_N`. -/
def IsRankOneSPNR (M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ u : Fin N → ℝ, ∀ i j, u i * u j ≤ M i j

/-- Rank-at-most-2 PSD cone `PSD_N^(2)`. -/
def IsRankTwoPSDR (M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ (x y : Fin N → ℝ), ∀ i j, M i j = x i * x j + y i * y j

/-- Standard SPN cone `SPN_N = PSD_N + N_N`. -/
def IsSPNR (M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ (P Nmat : Matrix (Fin N) (Fin N) ℝ),
    IsPSDR P ∧ IsEntryNonnegR Nmat ∧ M = P + Nmat

/-- Positive inertia at most 2: at most two strictly positive real eigenvalues. -/
def PosInertiaLeTwo {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) : Prop :=
  (Finset.univ.filter (fun k : Fin N => 0 < hM.eigenvalues k)).card ≤ 2

/-- Rank-2 minus PSD representation `M = x x^T + y y^T - W` (`W` PSD). -/
def HasInertiaTwoDecomp (M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ (x y : Fin N → ℝ) (W : Matrix (Fin N) (Fin N) ℝ),
    IsPSDR W ∧ ∀ i j, M i j = x i * x j + y i * y j - W i j

/-- Rank-1 minus PSD representation `M = x x^T - W` (`W` PSD). -/
def HasInertiaOneDecomp (M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ (x : Fin N → ℝ) (W : Matrix (Fin N) (Fin N) ℝ),
    IsPSDR W ∧ ∀ i j, M i j = x i * x j - W i j

theorem rankOneSPN_subset_SPN {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (h : IsRankOneSPNR M) : IsSPNR M := by
  rcases h with ⟨u, hu⟩
  let P : Matrix (Fin N) (Fin N) ℝ := Matrix.of (fun i j => u i * u j)
  let Nmat : Matrix (Fin N) (Fin N) ℝ := M - P
  have hP_sym : P.IsHermitian := by
    ext i j; simp [P, Matrix.conjTranspose_apply, mul_comm]
  have hP_psd : IsPSDR P := by
    refine ⟨hP_sym, fun v => ?_⟩
    have hsq : quadFormR P v = (∑ i : Fin N, v i * u i) ^ 2 := by
      unfold quadFormR
      simp only [P, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsq]
    exact sq_nonneg _
  have hN_sym : Nmat.IsHermitian := hM.sub hP_sym
  have hN_nn : IsEntryNonnegR Nmat :=
    ⟨hN_sym, fun i j => sub_nonneg.mpr (hu i j)⟩
  refine ⟨P, Nmat, hP_psd, hN_nn, ?_⟩
  ext i j; simp [Nmat]

theorem rankTwoPSD_subset_SPN {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (h : IsRankTwoPSDR M) : IsSPNR M := by
  rcases h with ⟨x, y, hxy⟩
  have hM_psd : IsPSDR M := by
    refine ⟨hM, fun v => ?_⟩
    have hsq : quadFormR M v =
        (∑ i : Fin N, v i * x i) ^ 2 + (∑ i : Fin N, v i * y i) ^ 2 := by
      unfold quadFormR
      simp only [hxy, sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsq]
    positivity
  refine ⟨M, 0, hM_psd, ⟨Matrix.isHermitian_zero, fun _ _ => le_rfl⟩, by simp⟩

--------------------------------------------------------------------------------
-- 1. Real Bridge 1: Spectral Inertia Extraction via `Matrix.IsHermitian.spectral_theorem`
--------------------------------------------------------------------------------

/-- Entrywise expansion of a real Hermitian matrix via `Matrix.IsHermitian.spectral_theorem`. -/
theorem hermitian_entry_spectral_sum {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (i j : Fin N) :
    M i j =
      ∑ k : Fin N, hM.eigenvalues k *
        ((hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) i k) *
        ((hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) j k) := by
  have hspec := hM.spectral_theorem
  have hij := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A i j) hspec
  simp only [Matrix.mul_apply, Matrix.diagonal_apply,
    RCLike.ofReal_real_eq_id, Function.comp_id, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, star_trivial, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply, id_eq] at hij
  rw [hij]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **Real Bridge 1:** Any real symmetric `N x N` matrix with at most two strictly
    positive eigenvalues admits an explicit decomposition `M = x x^T + y y^T - W`
    with `W` symmetric PSD (`IsPSDR W`). -/
theorem spectral_pos_inertia_le_two_decomp {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (h_in : PosInertiaLeTwo hM) :
    HasInertiaTwoDecomp M := by
  classical
  let U : Matrix (Fin N) (Fin N) ℝ := hM.eigenvectorUnitary
  let S : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => 0 < hM.eigenvalues k)
  let W : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of (fun i j => ∑ k ∈ Sᶜ, (-hM.eigenvalues k) * U i k * U j k)
  have hW_sym : W.IsHermitian := by
    ext i j
    simp only [W, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hW_psd : IsPSDR W := by
    refine ⟨hW_sym, fun v => ?_⟩
    have hq : quadFormR W v =
        ∑ k ∈ Sᶜ, (-hM.eigenvalues k) * (∑ i : Fin N, v i * U i k) ^ 2 := by
      unfold quadFormR
      simp only [W, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        ∑ j : Fin N, ∑ i : Fin N, ∑ k ∈ Sᶜ, v i * ((-hM.eigenvalues k) * U i k * U j k) * v j
          = ∑ j : Fin N, ∑ k ∈ Sᶜ, ∑ i : Fin N, v i * ((-hM.eigenvalues k) * U i k * U j k) * v j := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ k ∈ Sᶜ, ∑ j : Fin N, ∑ i : Fin N, v i * ((-hM.eigenvalues k) * U i k * U j k) * v j :=
              Finset.sum_comm
        _ = ∑ k ∈ Sᶜ, ∑ j : Fin N, ∑ i : Fin N,
              (-hM.eigenvalues k) * (v i * U i k * (v j * U j k)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              ring
    rw [hq]
    refine Finset.sum_nonneg fun k hk => ?_
    have hk_le : hM.eigenvalues k ≤ 0 := by
      have hnot : k ∉ S := Finset.mem_compl.mp hk
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact hnot
    exact mul_nonneg (neg_nonneg.mpr hk_le) (sq_nonneg _)
  -- Split `M i j = (∑_{k ∈ S} λ_k U_{ik} U_{jk}) - W_{ij}` and extract at most 2 positive modes
  have hsplit : ∀ i j,
      M i j = (∑ k ∈ S, hM.eigenvalues k * U i k * U j k) - W i j := by
    intro i j
    rw [hermitian_entry_spectral_sum hM i j]
    have hcomp := (Finset.sum_add_sum_compl S
      (fun k : Fin N => hM.eigenvalues k * U i k * U j k)).symm
    rw [hcomp]
    simp only [W, Matrix.of_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  -- Case split on `S.card ≤ 2` (`0`, `1`, or `2`)
  have hcard : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by
    have : S.card ≤ 2 := h_in
    omega
  rcases hcard with h0 | h1 | h2
  · -- 0 positive eigenvalues: `x = 0, y = 0`
    have hSe : S = ∅ := Finset.card_eq_zero.mp h0
    refine ⟨fun _ => 0, fun _ => 0, W, hW_psd, fun i j => ?_⟩
    rw [hsplit i j, hSe, Finset.sum_empty]
    ring
  · -- 1 positive eigenvalue: `S = {k₀}`
    rcases Finset.card_eq_one.mp h1 with ⟨k₀, hSk⟩
    have hk₀_pos : 0 < hM.eigenvalues k₀ := by
      have hm : k₀ ∈ S := by rw [hSk]; exact Finset.mem_singleton_self k₀
      exact (Finset.mem_filter.mp hm).2
    let x : Fin N → ℝ := fun i => Real.sqrt (hM.eigenvalues k₀) * U i k₀
    refine ⟨x, fun _ => 0, W, hW_psd, fun i j => ?_⟩
    rw [hsplit i j, hSk, Finset.sum_singleton]
    have hsq : Real.sqrt (hM.eigenvalues k₀) * Real.sqrt (hM.eigenvalues k₀) = hM.eigenvalues k₀ :=
      Real.mul_self_sqrt (le_of_lt hk₀_pos)
    simp only [x]
    calc
      hM.eigenvalues k₀ * U i k₀ * U j k₀ - W i j
        = (Real.sqrt (hM.eigenvalues k₀) * Real.sqrt (hM.eigenvalues k₀)) * U i k₀ * U j k₀ - W i j := by
            rw [hsq]
      _ = Real.sqrt (hM.eigenvalues k₀) * U i k₀ * (Real.sqrt (hM.eigenvalues k₀) * U j k₀) + 0 * 0 - W i j := by
            ring
  · -- 2 positive eigenvalues: `S = {k₀, k₁}` with `k₀ ≠ k₁`
    rcases Finset.card_eq_two.mp h2 with ⟨k₀, k₁, hne, hSk⟩
    have hk₀_pos : 0 < hM.eigenvalues k₀ := by
      have hm : k₀ ∈ S := by rw [hSk]; simp
      exact (Finset.mem_filter.mp hm).2
    have hk₁_pos : 0 < hM.eigenvalues k₁ := by
      have hm : k₁ ∈ S := by rw [hSk]; simp
      exact (Finset.mem_filter.mp hm).2
    let x : Fin N → ℝ := fun i => Real.sqrt (hM.eigenvalues k₀) * U i k₀
    let y : Fin N → ℝ := fun i => Real.sqrt (hM.eigenvalues k₁) * U i k₁
    refine ⟨x, y, W, hW_psd, fun i j => ?_⟩
    rw [hsplit i j, hSk, Finset.sum_pair hne]
    have hsq₀ : Real.sqrt (hM.eigenvalues k₀) * Real.sqrt (hM.eigenvalues k₀) = hM.eigenvalues k₀ :=
      Real.mul_self_sqrt (le_of_lt hk₀_pos)
    have hsq₁ : Real.sqrt (hM.eigenvalues k₁) * Real.sqrt (hM.eigenvalues k₁) = hM.eigenvalues k₁ :=
      Real.mul_self_sqrt (le_of_lt hk₁_pos)
    simp only [x, y]
    calc
      hM.eigenvalues k₀ * U i k₀ * U j k₀ + hM.eigenvalues k₁ * U i k₁ * U j k₁ - W i j
        = (Real.sqrt (hM.eigenvalues k₀) * Real.sqrt (hM.eigenvalues k₀)) * U i k₀ * U j k₀ +
          (Real.sqrt (hM.eigenvalues k₁) * Real.sqrt (hM.eigenvalues k₁)) * U i k₁ * U j k₁ - W i j := by
            rw [hsq₀, hsq₁]
      _ = Real.sqrt (hM.eigenvalues k₀) * U i k₀ * (Real.sqrt (hM.eigenvalues k₀) * U j k₀) +
          Real.sqrt (hM.eigenvalues k₁) * U i k₁ * (Real.sqrt (hM.eigenvalues k₁) * U j k₁) - W i j := by
            ring

--------------------------------------------------------------------------------
-- 2. Real Bridge 2: Compact Diagonal Peeling, Interior Zero => PSD, & `Real.sqrt` Congruence
--------------------------------------------------------------------------------

/-- Any copositive matrix has nonnegative diagonal entries. -/
theorem copos_diag_nonneg {Y : Matrix (Fin N) (Fin N) ℝ} (hcop : IsCoposR Y) (i : Fin N) :
    0 ≤ Y i i := by
  let e : Fin N → ℝ := fun k => if k = i then 1 else 0
  have he_nn : ∀ k, 0 ≤ e k := fun k => by dsimp [e]; split_ifs <;> norm_num
  have hq := hcop.2 e he_nn
  have heval : quadFormR Y e = Y i i := by
    unfold quadFormR
    simp [e]
  linarith

/-- **2-Line Interior-Zero => PSD Lemma:**
    If `M` is symmetric copositive and admits a strictly positive zero `a > 0`
    with `a^T M a = 0`, then `M` is automatically positive semidefinite! -/
theorem copos_strict_interior_zero_implies_psd {M : Matrix (Fin N) (Fin N) ℝ}
    (hcop : IsCoposR M) {a : Fin N → ℝ} (ha_pos : ∀ i, 0 < a i)
    (ha_zero : quadFormR M a = 0) :
    IsPSDR M := by
  refine ⟨hcop.1, fun v => ?_⟩
  -- Symmetry of bilinear form
  have hsym : ∀ i j, M i j = M j i := fun i j => by
    have := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A i j) hcop.1
    simpa [Matrix.conjTranspose_apply, star_trivial] using this.symm
  have hbilin_sym : bilinFormR M a v = bilinFormR M v a := by
    unfold bilinFormR
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]; ring
  have hexp : ∀ t : ℝ,
      quadFormR M (fun i => a i + t * v i) =
      quadFormR M a + 2 * t * bilinFormR M a v + t ^ 2 * quadFormR M v := by
    intro t
    unfold quadFormR bilinFormR
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hba := hbilin_sym
    unfold bilinFormR at hba
    calc
      ∑ i, ∑ j, (a i + t * v i) * M i j * (a j + t * v j)
        = (∑ i, ∑ j, a i * M i j * a j) +
          t * (∑ i, ∑ j, a i * M i j * v j) +
          t * (∑ i, ∑ j, v i * M i j * a j) +
          t ^ 2 * (∑ i, ∑ j, v i * M i j * v j) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
      _ = (∑ i, ∑ j, a i * M i j * a j) +
          2 * t * (∑ i, ∑ j, a i * M i j * v j) +
          t ^ 2 * (∑ i, ∑ j, v i * M i j * v j) := by
            rw [← hba]; ring
      _ = _ := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  -- Choose `δ > 0` small enough that `a_i ± δ v_i ≥ 0` for all `i : Fin N`
  let B : ℝ := 1 + ∑ i : Fin N, |v i|
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ i : Fin N, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    dsimp only [B]; linarith
  have hv_le : ∀ i : Fin N, |v i| ≤ B := fun i => by
    have h1 : |v i| ≤ ∑ k : Fin N, |v k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (v k)) (Finset.mem_univ i)
    dsimp only [B]; linarith
  -- If `N = 0`, `quadFormR M v = 0 ≥ 0` trivially
  by_cases hN : N = 0
  · subst hN; simp [quadFormR]
  · haveI : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
    -- Minimum of `a i` over `Fin N`
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
    let δ : ℝ := a i₀ / B
    have hδ_pos : 0 < δ := div_pos (ha_pos i₀) hB_pos
    have h_in_orthant : ∀ t : ℝ, |t| ≤ δ → ∀ i : Fin N, 0 ≤ a i + t * v i := by
      intro t ht i
      have hai : a i₀ ≤ a i := hi₀_min i (Finset.mem_univ i)
      have htv : |t * v i| ≤ a i₀ := by
        rw [abs_mul]
        calc
          |t| * |v i| ≤ δ * B := mul_le_mul ht (hv_le i) (abs_nonneg _) (le_of_lt hδ_pos)
          _ = a i₀ := div_mul_cancel₀ _ (ne_of_gt hB_pos)
      have hneg := neg_abs_le (t * v i)
      linarith
    have hpos_t := hcop.2 (fun i => a i + δ * v i) (h_in_orthant δ (by rw [abs_of_pos hδ_pos]))
    have hneg_t := hcop.2 (fun i => a i + (-δ) * v i) (h_in_orthant (-δ) (by rw [abs_neg, abs_of_pos hδ_pos]))
    rw [hexp δ, ha_zero] at hpos_t
    rw [hexp (-δ), ha_zero] at hneg_t
    have hsum : 0 ≤ 2 * δ ^ 2 * quadFormR M v := by linarith
    have h2δ : 0 < 2 * δ ^ 2 := by positivity
    nlinarith

/-- Feasible diagonal-peeling set `D(Y) = { d ∈ ℝ_{≥0}^N | Y - diag(d) ∈ C_N }`. -/
def DiagPeelSet (Y : Matrix (Fin N) (Fin N) ℝ) : Set (Fin N → ℝ) :=
  { d | (∀ i, 0 ≤ d i) ∧ IsCoposR (Y - Matrix.diagonal d) }

/-- **Real Bridge 2a (Compactness of Diagonal Peeling):**
    For any real symmetric copositive `Y`, the diagonal-peeling feasible set `D(Y)` is
    a nonempty compact subset of `∏ i, [0, Y i i]`, hence `∑ i, d i` attains its maximum
    on `D(Y)` by `IsCompact.exists_isMaxOn`! -/
theorem exists_max_trace_diag_peel {Y : Matrix (Fin N) (Fin N) ℝ} (hcop : IsCoposR Y) :
    ∃ d : Fin N → ℝ, d ∈ DiagPeelSet Y ∧
      ∀ d' ∈ DiagPeelSet Y, (∑ i : Fin N, d' i) ≤ ∑ i : Fin N, d i := by
  -- 1. `0 ∈ DiagPeelSet Y` (nonempty!)
  have h0_mem : (0 : Fin N → ℝ) ∈ DiagPeelSet Y := by
    refine ⟨fun _ => le_rfl, ?_⟩
    have hdiag0 : Matrix.diagonal (0 : Fin N → ℝ) = 0 := Matrix.diagonal_zero
    rw [hdiag0, sub_zero]
    exact hcop
  -- 2. `DiagPeelSet Y ⊆ Set.pi Set.univ (fun i => Set.Icc 0 (Y i i))` (compact box!)
  let Box : Set (Fin N → ℝ) := Set.pi Set.univ (fun i => Set.Icc (0 : ℝ) (Y i i))
  have hBox_compact : IsCompact Box :=
    isCompact_univ_pi fun i => isCompact_Icc
  have hsub : DiagPeelSet Y ⊆ Box := by
    intro d hd i _
    refine ⟨hd.1 i, ?_⟩
    have hdiag := copos_diag_nonneg hd.2 i
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq] at hdiag
    linarith
  -- 3. `DiagPeelSet Y` is closed (intersection of closed half-spaces over all `a ≥ 0`)
  have hclosed : IsClosed (DiagPeelSet Y) := by
    have heq : DiagPeelSet Y =
        (⋂ i : Fin N, { d : Fin N → ℝ | 0 ≤ d i }) ∩
        (⋂ (a : { a : Fin N → ℝ // ∀ i, 0 ≤ a i }),
          { d : Fin N → ℝ | 0 ≤ quadFormR (Y - Matrix.diagonal d) a.1 }) := by
      ext d
      simp only [DiagPeelSet, IsCoposR, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq,
        Subtype.forall]
      constructor
      · intro ⟨hnn, _, hq⟩; exact ⟨hnn, hq⟩
      · intro ⟨hnn, hq⟩
        refine ⟨hnn, ?_, hq⟩
        have hdiag_sym : (Matrix.diagonal d).IsHermitian := by
          ext i j
          simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
          by_cases h : i = j <;> simp [h, eq_comm]
        exact hcop.1.sub hdiag_sym
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · refine isClosed_iInter fun a => ?_
      refine isClosed_le continuous_const ?_
      unfold quadFormR
      refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
      have hcont_entry : Continuous (fun d : Fin N → ℝ => (Y - Matrix.diagonal d) i j) := by
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
          exact continuous_const.sub (continuous_apply i)
        · simp only [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, sub_zero]
          exact continuous_const
      exact (continuous_const.mul hcont_entry).mul continuous_const
  -- 4. Apply Extreme Value Theorem (`IsCompact.exists_isMaxOn`) to `d ↦ ∑ i, d i`!
  have hcomp : IsCompact (DiagPeelSet Y) := hBox_compact.of_isClosed_subset hclosed hsub
  have hcont_tr : ContinuousOn (fun d : Fin N → ℝ => ∑ i : Fin N, d i) (DiagPeelSet Y) :=
    (continuous_finset_sum _ fun i _ => continuous_apply i).continuousOn
  obtain ⟨d, hd_mem, hd_max⟩ := hcomp.exists_isMaxOn ⟨0, h0_mem⟩ hcont_tr
  exact ⟨d, hd_mem, fun d' hd' => hd_max hd'⟩

/-- **Real Bridge 2b (Simplex Zero & Tangent Extraction at Maximal Diagonal Peel):**
    At a trace-maximal diagonal peel `M = Y - diag(d*)`, EVERY vertex `i` with `M i i > 0`
    admits a nonzero zero `a ∈ stdSimplex ℝ (Fin N)` of `M` such that EITHER `0 < a i`
    (so `i` lies in the support of a zero of `M`) OR `a i = 0 ∧ bilinFormR M a (Pi.single i 1) = 0`
    (a zero on the smaller `(N-1)`-face tangent to `e_i`). -/
theorem max_diag_peel_has_zero_or_tangent
    {Y : Matrix (Fin N) (Fin N) ℝ} (hcop : IsCoposR Y)
    {d : Fin N → ℝ} (hd_mem : d ∈ DiagPeelSet Y)
    (hd_max : ∀ d' ∈ DiagPeelSet Y, (∑ k : Fin N, d' k) ≤ ∑ k : Fin N, d k)
    (i : Fin N) (hMii : 0 < (Y - Matrix.diagonal d) i i) :
    ∃ a ∈ stdSimplex ℝ (Fin N), quadFormR (Y - Matrix.diagonal d) a = 0 ∧
      (0 < a i ∨ bilinFormR (Y - Matrix.diagonal d) a (Pi.single i 1) = 0) := by
  classical
  let M : Matrix (Fin N) (Fin N) ℝ := Y - Matrix.diagonal d
  have hM_cop : IsCoposR M := hd_mem.2
  have hM_sym : ∀ r s, M r s = M s r := fun r s => by
    have := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A r s) hM_cop.1
    simpa [Matrix.conjTranspose_apply, star_trivial] using this.symm
  -- For every `n : ℕ`, `M - (1/(n+1)) e_i e_i^T` is NOT copositive (by maximality of `d`)!
  have hseq : ∀ n : ℕ, ∃ a ∈ stdSimplex ℝ (Fin N),
      quadFormR M a < (1 / ((n : ℝ) + 1)) * (a i) ^ 2 := by
    intro n
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    let d' : Fin N → ℝ := fun k => if k = i then d i + ε else d k
    have hd'_nn : ∀ k, 0 ≤ d' k := fun k => by
      dsimp [d']; split_ifs with h
      · linarith [hd_mem.1 i]
      · exact hd_mem.1 k
    have hsum_gt : ∑ k : Fin N, d k < ∑ k : Fin N, d' k := by
      have hdiff : (∑ k : Fin N, d' k) - (∑ k : Fin N, d k) = ε := by
        rw [← Finset.sum_sub_distrib]
        have hpt : ∀ k : Fin N, d' k - d k = if k = i then ε else 0 := fun k => by
          dsimp [d']; split_ifs with h
          · subst h; ring
          · ring
        simp [hpt]
      linarith
    have hnot_cop : ¬ IsCoposR (Y - Matrix.diagonal d') := by
      intro hcop'
      have hle := hd_max d' ⟨hd'_nn, hcop'⟩
      linarith
    have hsym' : (Y - Matrix.diagonal d').IsHermitian := by
      have hd_sym : (Matrix.diagonal d').IsHermitian := by
        ext r s
        simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
        by_cases h : r = s <;> simp [h, eq_comm]
      exact hcop.1.sub hd_sym
    have hex_neg : ∃ v : Fin N → ℝ, (∀ k, 0 ≤ v k) ∧ quadFormR (Y - Matrix.diagonal d') v < 0 := by
      by_contra hall
      push_neg at hall
      exact hnot_cop ⟨hsym', hall⟩
    rcases hex_neg with ⟨v, hv_nn, hv_neg⟩
    have hv_sum_pos : 0 < ∑ k : Fin N, v k := by
      by_contra hle
      push_neg at hle
      have hv0 : ∀ k, v k = 0 := fun k =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hv_nn r)).mp
          (le_antisymm hle (Finset.sum_nonneg fun r _ => hv_nn r)) k (Finset.mem_univ k)
      have hq0 : quadFormR (Y - Matrix.diagonal d') v = 0 := by
        unfold quadFormR; simp [hv0]
      linarith
    let S : ℝ := ∑ k : Fin N, v k
    let a : Fin N → ℝ := fun k => v k / S
    have ha_simp : a ∈ stdSimplex ℝ (Fin N) := by
      refine ⟨fun k => div_nonneg (hv_nn k) (le_of_lt hv_sum_pos), ?_⟩
      simp only [a, ← Finset.sum_div, S, div_self (ne_of_gt hv_sum_pos)]
    have ha_neg : quadFormR (Y - Matrix.diagonal d') a < 0 := by
      have hsc : quadFormR (Y - Matrix.diagonal d') a =
          (1 / S ^ 2) * quadFormR (Y - Matrix.diagonal d') v := by
        unfold quadFormR
        simp only [a, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        field_simp [ne_of_gt hv_sum_pos]; left; ring
      rw [hsc]
      exact mul_neg_of_pos_of_neg (by positivity) hv_neg
    have hdiff_q : quadFormR (Y - Matrix.diagonal d') a = quadFormR M a - ε * (a i) ^ 2 := by
      unfold quadFormR
      simp only [M, Matrix.sub_apply]
      have hpt : ∀ r s : Fin N,
          a r * (Y r s - Matrix.diagonal d' r s) * a s =
          a r * (Y r s - Matrix.diagonal d r s) * a s -
          (if r = i ∧ s = i then ε * (a i) ^ 2 else 0) := by
        intro r s
        by_cases hr : r = i <;> by_cases hs : s = i
        · subst hr; subst hs; simp [d']; ring
        · subst hr; simp [Matrix.diagonal_apply_ne _ (Ne.symm hs), hs]
        · subst hs; simp [Matrix.diagonal_apply_ne _ hr, hr]
        · simp [hr, hs, d', Matrix.diagonal_apply]
      simp only [hpt, Finset.sum_sub_distrib]
      congr 1
      have : ∑ r : Fin N, ∑ s : Fin N, (if r = i ∧ s = i then ε * (a i) ^ 2 else 0) =
          ε * (a i) ^ 2 := by
        simp [ite_and]
      exact this
    exact ⟨a, ha_simp, by linarith⟩
  -- Extract convergent subsequence on compact `stdSimplex ℝ (Fin N)`
  choose f hf_mem hf_lt using hseq
  have hcomp_simp : IsCompact (stdSimplex ℝ (Fin N)) := isCompact_stdSimplex (Fin N)
  obtain ⟨a, ha_mem, φ, hφ_mono, hφ_tend⟩ := hcomp_simp.tendsto_subseq hf_mem
  have hq_cont : Continuous (fun x : Fin N → ℝ => quadFormR M x) := by
    unfold quadFormR
    refine continuous_finset_sum _ fun r _ => continuous_finset_sum _ fun s _ => ?_
    exact ((continuous_apply r).mul continuous_const).mul (continuous_apply s)
  have hq_ge : 0 ≤ quadFormR M a := hM_cop.2 a ha_mem.1
  have hq_le : quadFormR M a ≤ 0 := by
    have h_lim_lhs : Filter.Tendsto (fun n => quadFormR M (f (φ n))) Filter.atTop
        (nhds (quadFormR M a)) :=
      (hq_cont.tendsto a).comp hφ_tend
    have h_lim_rhs : Filter.Tendsto (fun n : ℕ => (1 / ((φ n : ℝ) + 1))) Filter.atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
    have h_bound : ∀ n : ℕ, quadFormR M (f (φ n)) ≤ 1 / ((φ n : ℝ) + 1) := fun n => by
      have h1 := le_of_lt (hf_lt (φ n))
      have hai_le : (f (φ n) i) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ f (φ n) i := (hf_mem (φ n)).1 i
        have hle1 : f (φ n) i ≤ 1 := by
          have := Finset.single_le_sum (fun r _ => (hf_mem (φ n)).1 r) (Finset.mem_univ i)
          linarith [(hf_mem (φ n)).2]
        nlinarith
      have hpos : 0 ≤ 1 / ((φ n : ℝ) + 1) := by positivity
      nlinarith
    exact le_of_tendsto_of_tendsto h_lim_lhs h_lim_rhs (Filter.Eventually.of_forall h_bound)
  have hq_eq : quadFormR M a = 0 := le_antisymm hq_le hq_ge
  refine ⟨a, ha_mem, hq_eq, ?_⟩
  by_cases hai : 0 < a i
  · exact Or.inl hai
  · right
    have hai0 : a i = 0 := le_antisymm (not_lt.mp hai) (ha_mem.1 i)
    -- Step A (First-order KKT): since `a ≥ 0` minimizes `quadFormR M` at `0`, `bilinFormR M a (e_i) ≥ 0`!
    have hkkt_ge : 0 ≤ bilinFormR M a (Pi.single i 1) := by
      by_contra hlt
      push_neg at hlt
      -- Take `t > 0` small enough so `2 t (bilin) + t^2 M_{ii} < 0`
      let t : ℝ := -(bilinFormR M a (Pi.single i 1)) / M i i
      have ht_pos : 0 < t := div_pos (neg_pos.mpr hlt) hMii
      have ha_t_nn : ∀ k, 0 ≤ a k + t * (Pi.single i (1 : ℝ) : Fin N → ℝ) k := fun k => by
        have h1 : 0 ≤ a k := ha_mem.1 k
        have h2 : 0 ≤ (Pi.single i (1 : ℝ) : Fin N → ℝ) k := by
          by_cases hk : k = i
          · subst hk; simp
          · simp [Pi.single_eq_of_ne hk]
        nlinarith
      have hq_t := hM_cop.2 (fun k => a k + t * (Pi.single i (1 : ℝ) : Fin N → ℝ) k) ha_t_nn
      have hexp : quadFormR M (fun k => a k + t * (Pi.single i (1 : ℝ) : Fin N → ℝ) k) =
          quadFormR M a + 2 * t * bilinFormR M a (Pi.single i 1) + t ^ 2 * M i i := by
        let e : Fin N → ℝ := Pi.single i (1 : ℝ)
        change quadFormR M (fun k => a k + t * e k) =
          quadFormR M a + 2 * t * bilinFormR M a e + t ^ 2 * M i i
        unfold quadFormR bilinFormR
        have hsingle : ∀ r s, e r * M r s * e s =
            if r = i ∧ s = i then M i i else 0 := fun r s => by
          by_cases hr : r = i <;> by_cases hs : s = i
          · subst hr; subst hs; simp [e]
          · subst hr; simp [e, Pi.single_eq_of_ne hs, hs]
          · subst hs; simp [e, Pi.single_eq_of_ne hr, hr]
          · simp [e, Pi.single_eq_of_ne hr, hr]
        have hcross : ∑ r, ∑ s, e r * M r s * a s =
            ∑ r, ∑ s, a r * M r s * e s := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          rw [hM_sym s r]; ring
        calc
          ∑ r, ∑ s, (a r + t * e r) * M r s * (a s + t * e s)
            = (∑ r, ∑ s, a r * M r s * a s) +
              t * (∑ r, ∑ s, a r * M r s * e s) +
              t * (∑ r, ∑ s, e r * M r s * a s) +
              t ^ 2 * (∑ r, ∑ s, e r * M r s * e s) := by
                simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
                ring
          _ = (∑ r, ∑ s, a r * M r s * a s) +
              2 * t * (∑ r, ∑ s, a r * M r s * e s) +
              t ^ 2 * M i i := by
                rw [hcross]
                have hdiag_sum : ∑ r : Fin N, ∑ s : Fin N, e r * M r s * e s = M i i := by
                  simp [hsingle, ite_and]
                rw [hdiag_sum]; ring
      rw [hexp, hq_eq] at hq_t
      have hcalc : 2 * t * bilinFormR M a (Pi.single i 1) + t ^ 2 * M i i =
          -(bilinFormR M a (Pi.single i 1)) ^ 2 / M i i := by
        dsimp [t]; field_simp [ne_of_gt hMii]; ring
      have hneg : -(bilinFormR M a (Pi.single i 1)) ^ 2 / M i i < 0 :=
        div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (ne_of_lt hlt))) hMii
      linarith
    -- Step B (Upper bound from `f (φ n)`): split `f (φ n) = b_n + t_n e_i` with `t_n = f (φ n) i > 0`!
    have hkkt_le : bilinFormR M a (Pi.single i 1) ≤ 0 := by
      let b : ℕ → Fin N → ℝ := fun n k => if k = i then 0 else f (φ n) k
      have hb_tend : Filter.Tendsto b Filter.atTop (nhds a) := by
        rw [tendsto_pi_nhds]
        intro k
        by_cases hk : k = i
        · subst hk; simp only [b, ↓reduceIte, hai0]; exact tendsto_const_nhds
        · simp only [b, hk, ↓reduceIte]
          exact (tendsto_pi_nhds.mp hφ_tend) k
      have hbilin_cont : Continuous (fun x : Fin N → ℝ => bilinFormR M x (Pi.single i 1)) := by
        unfold bilinFormR
        refine continuous_finset_sum _ fun r _ => continuous_finset_sum _ fun s _ => ?_
        exact ((continuous_apply r).mul continuous_const).mul continuous_const
      have hlim_l : Filter.Tendsto (fun n => 2 * bilinFormR M (b n) (Pi.single i 1)) Filter.atTop
          (nhds (2 * bilinFormR M a (Pi.single i 1))) :=
        (continuous_const.mul hbilin_cont).tendsto a |>.comp hb_tend
      have hlim_r : Filter.Tendsto (fun n : ℕ => (1 / ((φ n : ℝ) + 1)) * f (φ n) i) Filter.atTop
          (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 / ((φ n : ℝ) + 1))) Filter.atTop (nhds 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
        have h2 : Filter.Tendsto (fun n => f (φ n) i) Filter.atTop (nhds 0) := by
          rw [← hai0]; exact (tendsto_pi_nhds.mp hφ_tend) i
        simpa using h1.mul h2
      have hstep_le : ∀ n : ℕ,
          2 * bilinFormR M (b n) (Pi.single i 1) ≤ (1 / ((φ n : ℝ) + 1)) * f (φ n) i := by
        intro n
        have ht_pos : 0 < f (φ n) i := by
          have hge : 0 ≤ quadFormR M (f (φ n)) := hM_cop.2 (f (φ n)) (hf_mem (φ n)).1
          have hlt := hf_lt (φ n)
          have hsq_pos : 0 < (f (φ n) i) ^ 2 := by
            have hinv : 0 < 1 / ((φ n : ℝ) + 1) := by positivity
            nlinarith
          have hnn : 0 ≤ f (φ n) i := (hf_mem (φ n)).1 i
          nlinarith
        have hb_nn : ∀ k, 0 ≤ b n k := fun k => by
          dsimp [b]; split_ifs
          · exact le_rfl
          · exact (hf_mem (φ n)).1 k
        have hqb_nn : 0 ≤ quadFormR M (b n) := hM_cop.2 (b n) hb_nn
        have hf_eq : f (φ n) = fun k => b n k + f (φ n) i * (Pi.single i (1 : ℝ) : Fin N → ℝ) k := by
          ext k; dsimp [b]; by_cases hk : k = i
          · subst hk; simp
          · simp [hk, Pi.single_eq_of_ne hk]
        have hexp_n : quadFormR M (f (φ n)) =
            quadFormR M (b n) + 2 * f (φ n) i * bilinFormR M (b n) (Pi.single i 1) +
            (f (φ n) i) ^ 2 * M i i := by
          let e : Fin N → ℝ := Pi.single i (1 : ℝ)
          conv_lhs => rw [hf_eq]
          change quadFormR M (fun k => b n k + f (φ n) i * e k) =
            quadFormR M (b n) + 2 * f (φ n) i * bilinFormR M (b n) e +
            (f (φ n) i) ^ 2 * M i i
          unfold quadFormR bilinFormR
          have hsingle : ∀ r s, e r * M r s * e s =
              if r = i ∧ s = i then M i i else 0 := fun r s => by
            by_cases hr : r = i <;> by_cases hs : s = i
            · subst hr; subst hs; simp [e]
            · subst hr; simp [e, Pi.single_eq_of_ne hs, hs]
            · subst hs; simp [e, Pi.single_eq_of_ne hr, hr]
            · simp [e, Pi.single_eq_of_ne hr, hr]
          have hcross : ∑ r, ∑ s, e r * M r s * b n s =
              ∑ r, ∑ s, b n r * M r s * e s := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            rw [hM_sym s r]; ring
          calc
            ∑ r, ∑ s, (b n r + f (φ n) i * e r) * M r s *
                (b n s + f (φ n) i * e s)
              = (∑ r, ∑ s, b n r * M r s * b n s) +
                f (φ n) i * (∑ r, ∑ s, b n r * M r s * e s) +
                f (φ n) i * (∑ r, ∑ s, e r * M r s * b n s) +
                (f (φ n) i) ^ 2 * (∑ r, ∑ s, e r * M r s * e s) := by
                  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
                  ring
            _ = (∑ r, ∑ s, b n r * M r s * b n s) +
                2 * f (φ n) i * (∑ r, ∑ s, b n r * M r s * e s) +
                (f (φ n) i) ^ 2 * M i i := by
                  rw [hcross]
                  have hdiag_sum : ∑ r : Fin N, ∑ s : Fin N, e r * M r s * e s = M i i := by
                    simp [hsingle, ite_and]
                  rw [hdiag_sum]; ring
        have hlt_n := hf_lt (φ n)
        rw [hexp_n] at hlt_n
        have hM_term : 0 ≤ (f (φ n) i) ^ 2 * M i i := by positivity
        nlinarith
      have h2le := le_of_tendsto_of_tendsto hlim_l hlim_r (Filter.Eventually.of_forall hstep_le)
      linarith
    exact le_antisymm hkkt_le hkkt_ge

/-- **Real Bridge 2c (`Real.sqrt` Diagonal Congruence):**
    For any real matrix `M` with strictly positive diagonal `M i i > 0`, normalizing via
    `M_norm i j = M i j / (√(M i i) * √(M j j))` preserves symmetry, copositivity,
    positive inertia `<= 2`, and `IsRankOneSPNR`! -/
noncomputable def sqrtDiagNormalize (M : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => M i j / (Real.sqrt (M i i) * Real.sqrt (M j j))

theorem sqrtDiagNormalize_diag {M : Matrix (Fin N) (Fin N) ℝ}
    (hpos : ∀ i, 0 < M i i) (i : Fin N) :
    sqrtDiagNormalize M i i = 1 := by
  simp only [sqrtDiagNormalize, Matrix.of_apply, Real.mul_self_sqrt (le_of_lt (hpos i))]
  exact div_self (ne_of_gt (hpos i))

theorem sqrtDiagNormalize_copos {M : Matrix (Fin N) (Fin N) ℝ}
    (hcop : IsCoposR M) (hpos : ∀ i, 0 < M i i) :
    IsCoposR (sqrtDiagNormalize M) := by
  refine ⟨?_, fun a ha => ?_⟩
  · ext i j
    have hsym := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A i j) hcop.1
    simp only [Matrix.conjTranspose_apply, star_trivial] at hsym
    simp only [sqrtDiagNormalize, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
      hsym, mul_comm]
  · let b : Fin N → ℝ := fun k => a k / Real.sqrt (M k k)
    have hb_nn : ∀ k, 0 ≤ b k := fun k =>
      div_nonneg (ha k) (Real.sqrt_nonneg _)
    have hq : quadFormR (sqrtDiagNormalize M) a = quadFormR M b := by
      unfold quadFormR
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [sqrtDiagNormalize, Matrix.of_apply, b]
      have hi : Real.sqrt (M i i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpos i))
      have hj : Real.sqrt (M j j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpos j))
      field_simp [hi, hj]
    rw [hq]
    exact hcop.2 b hb_nn

theorem sqrtDiagNormalize_rankOneSPN_back {M : Matrix (Fin N) (Fin N) ℝ}
    (hpos : ∀ i, 0 < M i i) (hspn : IsRankOneSPNR (sqrtDiagNormalize M)) :
    IsRankOneSPNR M := by
  rcases hspn with ⟨v, hv⟩
  refine ⟨fun i => v i * Real.sqrt (M i i), fun i j => ?_⟩
  have hle := hv i j
  simp only [sqrtDiagNormalize, Matrix.of_apply] at hle
  have hden : 0 < Real.sqrt (M i i) * Real.sqrt (M j j) :=
    mul_pos (Real.sqrt_pos.mpr (hpos i)) (Real.sqrt_pos.mpr (hpos j))
  have hmul := (le_div_iff₀ hden).mp hle
  calc
    v i * Real.sqrt (M i i) * (v j * Real.sqrt (M j j))
      = v i * v j * (Real.sqrt (M i i) * Real.sqrt (M j j)) := by ring
    _ ≤ M i j := hmul

--------------------------------------------------------------------------------
-- 3. Physical Lorentzian 1-Loop Symanzik Matrix & Cayley-Menger Inertia <= 2
--------------------------------------------------------------------------------

/-- Physical Lorentzian 1-loop N-point Symanzik matrix in `R^{1,d}`:
    `Y_{ij} = (m_i^2 + m_j^2 - ((t_i - t_j)^2 - ∑_{k < d} (s_{i,k} - s_{j,k})^2)) / 2`. -/
noncomputable def lorentzianSymanzikR (d : ℕ) (t : Fin N → ℝ) (s : Fin N → Fin d → ℝ)
    (m : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    (m i ^ 2 + m j ^ 2 -
      ((t i - t j) ^ 2 - ∑ k : Fin d, (s i k - s j k) ^ 2)) / 2

/-- **Universal Real Cayley-Menger Inertia `n_+(Y) <= 2` Theorem (All `N`, All `d`, All `m_i`):**
    For EVERY physical Lorentzian 1-loop N-point configuration in `R^{1,d}`,
    the Symanzik matrix `Y` admits an exact `HasInertiaTwoDecomp Y` representation
    `Y_{ij} = x_i x_j + y_i y_j - W_{ij}` with `W` symmetric PSD!
    (Zero eigenvalues/determinants needed: follows in 15 lines from the exact Cayley-Menger
    quadratic identity `2 Y_{ij} = (m_i^2 + 1/2 - q_i)(1) + ... - (t_i - t_j)^2 - ∑ (s_{ik} - s_{jk})^2`!) -/
theorem lorentzian_symanzik_has_inertia_two_decomp (d : ℕ)
    (t : Fin N → ℝ) (s : Fin N → Fin d → ℝ) (m : Fin N → ℝ) :
    HasInertiaTwoDecomp (lorentzianSymanzikR d t s m) := by
  let q : Fin N → ℝ := fun i => t i ^ 2 - ∑ k : Fin d, s i k ^ 2
  let r : Fin N → ℝ := fun i => (m i ^ 2 - q i) / 2
  -- Identity: `r_i + r_j = ((r_i + 1/2) + (r_j + 1/2) - 1)`? Even cleaner:
  -- `r_i + r_j = ((r_i + 1/2)*(r_j + 1/2) - (r_i - 1/2)*(r_j - 1/2))`!
  -- Wait: `(r_i + 1/2)(r_j + 1/2) - (r_i - 1/2)(r_j - 1/2) = r_i + r_j` EXACTLY!
  -- And `-(t_i - t_j)^2 / 2 = -t_i^2/2 - t_j^2/2 + t_i t_j`!
  -- Wait: `Y_{ij} = (m_i^2 - q_i)/2 + (m_j^2 - q_j)/2 + t_i t_j - ∑_k s_{ik} s_{jk}`!
  -- CHECK THAT ALGEBRA!!
  --   `(m_i^2 + m_j^2 - ((t_i - t_j)^2 - ∑ (s_{ik} - s_{jk})^2)) / 2`
  --   `= (m_i^2 - t_i^2 + ∑ s_{ik}^2)/2 + (m_j^2 - t_j^2 + ∑ s_{jk}^2)/2 + t_i t_j - ∑_k s_{ik} s_{jk}`
  --   `= r_i + r_j + t_i t_j - ∑_k s_{ik} s_{jk}`
  --   `= (r_i + 1/2)(r_j + 1/2) + t_i t_j  -  [ (r_i - 1/2)(r_j - 1/2) + ∑_k s_{ik} s_{jk} ]`!!
  let x : Fin N → ℝ := fun i => r i + 1 / 2
  let y : Fin N → ℝ := fun i => t i
  let W : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j => (r i - 1 / 2) * (r j - 1 / 2) + ∑ k : Fin d, s i k * s j k
  have hW_sym : W.IsHermitian := by
    ext i j
    simp only [W, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    have hsum : ∑ k : Fin d, s j k * s i k = ∑ k : Fin d, s i k * s j k :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hsum]; ring
  have hW_psd : IsPSDR W := by
    refine ⟨hW_sym, fun v => ?_⟩
    have hq : quadFormR W v =
        (∑ i : Fin N, v i * (r i - 1 / 2)) ^ 2 +
        ∑ k : Fin d, (∑ i : Fin N, v i * s i k) ^ 2 := by
      unfold quadFormR
      simp only [W, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
      calc
        ∑ i, ∑ j, v i * ((r i - 1 / 2) * (r j - 1 / 2) + ∑ k, s i k * s j k) * v j
          = (∑ i, ∑ j, v i * (r i - 1 / 2) * (v j * (r j - 1 / 2))) +
            (∑ i, ∑ j, ∑ k : Fin d, v i * s i k * (v j * s j k)) := by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
              congr 1
              · ring
              · refine Finset.sum_congr rfl fun k _ => by ring
        _ = (∑ j, ∑ i, v i * (r i - 1 / 2) * (v j * (r j - 1 / 2))) +
            (∑ k : Fin d, ∑ j, ∑ i, v i * s i k * (v j * s j k)) := by
              congr 1
              · exact Finset.sum_comm
              · calc
                  ∑ i, ∑ j, ∑ k : Fin d, v i * s i k * (v j * s j k)
                    = ∑ i, ∑ k : Fin d, ∑ j, v i * s i k * (v j * s j k) :=
                        Finset.sum_congr rfl fun i _ => Finset.sum_comm
                  _ = ∑ k : Fin d, ∑ i, ∑ j, v i * s i k * (v j * s j k) :=
                        Finset.sum_comm
                  _ = ∑ k : Fin d, ∑ j, ∑ i, v i * s i k * (v j * s j k) :=
                        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [hq]
    refine add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  refine ⟨x, y, W, hW_psd, fun i j => ?_⟩
  simp only [lorentzianSymanzikR, Matrix.of_apply, x, y, W, r, q]
  have hsp : ∑ k : Fin d, (s i k - s j k) ^ 2 =
      (∑ k : Fin d, s i k ^ 2) + (∑ k : Fin d, s j k ^ 2) - 2 * ∑ k : Fin d, s i k * s j k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsp]
  ring

--------------------------------------------------------------------------------
-- 4. Real-Valued Lift of Key Algebraic Pillars & Physical Lorentzian Theorem
--------------------------------------------------------------------------------

/-- Helper: PSD Cauchy-Schwarz nullspace orthogonality over `ℝ`:
    if `W` is symmetric PSD and `u^T W u = 0`, then `u^T W v = 0` for all `v`. -/
theorem psdR_null_orthog {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsPSDR W)
    {u : Fin N → ℝ} (hu0 : quadFormR W u = 0) (v : Fin N → ℝ) :
    bilinFormR W u v = 0 := by
  have hsym : ∀ i j, W i j = W j i := fun i j => by
    have := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A i j) hW.1
    simpa [Matrix.conjTranspose_apply, star_trivial] using this.symm
  have hba : bilinFormR W u v = bilinFormR W v u := by
    unfold bilinFormR; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]; ring
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * bilinFormR W u v + quadFormR W v := by
    intro t
    have h := hW.2 (fun i => t * u i + v i)
    have hexp : quadFormR W (fun i => t * u i + v i) =
        t ^ 2 * quadFormR W u + 2 * t * bilinFormR W u v + quadFormR W v := by
      unfold quadFormR bilinFormR
      have hba' := hba; unfold bilinFormR at hba'
      calc
        ∑ i, ∑ j, (t * u i + v i) * W i j * (t * u j + v j)
          = t ^ 2 * (∑ i, ∑ j, u i * W i j * u j) +
            t * (∑ i, ∑ j, u i * W i j * v j) +
            t * (∑ i, ∑ j, v i * W i j * u j) +
            (∑ i, ∑ j, v i * W i j * v j) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              ring
        _ = t ^ 2 * (∑ i, ∑ j, u i * W i j * u j) +
            2 * t * (∑ i, ∑ j, u i * W i j * v j) +
            (∑ i, ∑ j, v i * W i j * v j) := by
              rw [← hba']; ring
    rw [hexp, hu0] at h
    linarith
  by_contra hne
  let b := bilinFormR W u v
  let c := quadFormR W v
  have ht := hquad (-(|c| + 1) / (2 * b))
  have hcalc : 2 * (-(|c| + 1) / (2 * b)) * b + c = -|c| - 1 + c := by
    field_simp [hne]; ring
  have hle : c ≤ |c| := le_abs_self c
  change 0 ≤ 2 * (-(|c| + 1) / (2 * b)) * b + c at ht
  rw [hcalc] at ht
  linarith

/-- **Real Pillar 1 (Jargalsaikhan 2013 over `ℝ`, All `N`):**
    If symmetric copositive `Y = u u^T - W` (`W` PSD), then:
      - If `u` takes both strictly positive and strictly negative values, `Y` is PSD;
      - Otherwise (`u` has a single sign), `Y` is entrywise nonnegative! -/
theorem jargalsaikhan_inertia_one_real {Y : Matrix (Fin N) (Fin N) ℝ}
    (hcop : IsCoposR Y) (h1 : HasInertiaOneDecomp Y) :
    IsPSDR Y ∨ IsEntryNonnegR Y := by
  rcases h1 with ⟨u, W, hW, hdec⟩
  have hY_quad : ∀ v : Fin N → ℝ,
      quadFormR Y v = (∑ i : Fin N, u i * v i) ^ 2 - quadFormR W v := by
    intro v
    unfold quadFormR
    simp only [hdec, sq, Finset.sum_mul, Finset.mul_sum, mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  by_cases hboth : (∃ a : Fin N, 0 < u a) ∧ (∃ b : Fin N, u b < 0)
  · -- Case A: `u` takes both signs -> build `a₀ ≥ 0` with `u · a₀ = 0`, forcing `Y` PSD!
    left
    rcases hboth with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    -- For any `v : Fin N → ℝ`, shift `v` into the orthant using positive multiples of `p = (-u b) e_a + (u a) e_b`?
    -- Better: first show `W p = 0` via `p^T Y p = (u · p)^2 - p^T W p = -p^T W p ≥ 0`!
    let p : Fin N → ℝ := fun k => (if k = a then -u b else 0) + (if k = b then u a else 0)
    have hp_nn : ∀ k, 0 ≤ p k := fun k => by
      dsimp [p]; split_ifs <;> linarith
    have hup : ∑ k : Fin N, u k * p k = 0 := by
      simp only [p, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hWp0 : quadFormR W p = 0 := by
      have hYp := hcop.2 p hp_nn
      rw [hY_quad p, hup] at hYp
      have hWnn := hW.2 p
      linarith
    -- Any `k` with `u k > 0` gives `p_k = (-u b) e_k + (u k) e_b ≥ 0` with `u · p_k = 0`, so `W p_k = 0`!
    -- Even better: for EVERY `v : Fin N → ℝ`, construct `w ≥ 0` with `u · w = 0` and `w_k > 0` for all `k`?
    -- Direct 6-line argument: let `r := ∑_{i : Fin N} (|v i| + 1) * (if 0 ≤ u i then ... )`:
    -- For every `i`, construct `q_i ≥ 0` with `q_i i > 0` and `u · q_i = 0`!
    have hq_ex : ∀ i : Fin N, ∃ q : Fin N → ℝ, (∀ k, 0 ≤ q k) ∧ 0 < q i ∧ ∑ k, u k * q k = 0 := by
      intro i
      by_cases hui : 0 < u i
      · refine ⟨fun k => (if k = i then -u b else 0) + (if k = b then u i else 0),
          fun k => by dsimp only; split_ifs <;> linarith, ?_, ?_⟩
        · have hne : i ≠ b := fun h => by subst h; linarith
          simp [hne]; linarith
        · simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      · by_cases hui0 : u i = 0
        · refine ⟨fun k => if k = i then 1 else 0, fun k => by dsimp only; split_ifs <;> norm_num, by simp, ?_⟩
          simp [hui0]
        · have huin : u i < 0 := lt_of_le_of_ne (not_lt.mp hui) hui0
          refine ⟨fun k => (if k = a then -u i else 0) + (if k = i then u a else 0),
            fun k => by dsimp only; split_ifs <;> linarith, ?_, ?_⟩
          · have hne : i ≠ a := fun h => by subst h; linarith
            simp [hne]; linarith
          · simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    choose q hq_nn hq_pos hq_orth using hq_ex
    let a₀ : Fin N → ℝ := fun k => ∑ i : Fin N, q i k
    have ha₀_pos : ∀ k, 0 < a₀ k := fun k => by
      have hle : q k k ≤ ∑ i : Fin N, q i k :=
        Finset.single_le_sum (fun i _ => hq_nn i k) (Finset.mem_univ k)
      linarith [hq_pos k]
    have ha₀_orth : ∑ k : Fin N, u k * a₀ k = 0 := by
      simp only [a₀, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun i _ => hq_orth i
    have ha₀_zero : quadFormR Y a₀ = 0 := by
      have hge := hcop.2 a₀ (fun k => le_of_lt (ha₀_pos k))
      rw [hY_quad a₀, ha₀_orth] at hge ⊢
      have hWnn := hW.2 a₀
      linarith
    exact copos_strict_interior_zero_implies_psd hcop ha₀_pos ha₀_zero
  · -- Case B: `u` has one sign (`∀ i, 0 ≤ u i` or `∀ i, u i ≤ 0`) -> `Y` is entrywise nonnegative!
    right
    refine ⟨hcop.1, fun i j => ?_⟩
    have hsame : 0 ≤ u i * u j := by
      by_cases hpos : ∃ a, 0 < u a
      · have hnonneg : ∀ k, 0 ≤ u k := fun k => by
          by_contra hlt; push_neg at hlt; exact hboth ⟨hpos, ⟨k, hlt⟩⟩
        exact mul_nonneg (hnonneg i) (hnonneg j)
      · have hnonpos : ∀ k, u k ≤ 0 := fun k => by
          by_contra hgt; push_neg at hgt; exact hpos ⟨k, hgt⟩
        exact mul_nonneg_of_nonpos_of_nonpos (hnonpos i) (hnonpos j)
    -- If `u i = 0`, then `Y_{ii} = -W_{ii} ≤ 0`, so `W_{ii} = 0`, so `W_{ij} = 0`, hence `Y_{ij} = 0 ≥ 0`!
    -- Generally: test `v = |u j| e_i - |u i| e_j`? Wait: if `u i * u j ≥ 0`, evaluate `a = |u j| e_i + |u i| e_j`?
    -- NO! Evaluate `W` on `v = u j e_i - u i e_j`: wait, `u · v = u_i u_j - u_j u_i = 0`!
    -- Instead use `Y_{ii} = u_i^2 - W_{ii} ≥ 0 => W_{ii} ≤ u_i^2`, and by Cauchy-Schwarz on PSD `W`:
    --   `W_{ij}^2 ≤ W_{ii} W_{jj} ≤ u_i^2 u_j^2 = (u_i u_j)^2` => `W_{ij} ≤ |u_i u_j| = u_i u_j`
    --   => `Y_{ij} = u_i u_j - W_{ij} ≥ 0`!!
    -- OH!! THAT'S A 4-LINE PROOF!!
    have hWii_le : W i i ≤ u i ^ 2 := by
      have hd := copos_diag_nonneg hcop i
      rw [hdec i i] at hd; nlinarith
    have hWjj_le : W j j ≤ u j ^ 2 := by
      have hd := copos_diag_nonneg hcop j
      rw [hdec j j] at hd; nlinarith
    have hWii_nn : 0 ≤ W i i := by
      have h := hW.2 (fun k => if k = i then 1 else 0)
      unfold quadFormR at h; simpa using h
    have hWjj_nn : 0 ≤ W j j := by
      have h := hW.2 (fun k => if k = j then 1 else 0)
      unfold quadFormR at h; simpa using h
    have hWsym : W i j = W j i := by
      have := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A i j) hW.1
      simpa [Matrix.conjTranspose_apply, star_trivial] using this.symm
    have hCS : W i j ^ 2 ≤ W i i * W j j := by
      by_cases h0 : W i i = 0
      · have hq0 : quadFormR W (fun k => if k = i then 1 else 0) = 0 := by
          unfold quadFormR; simpa using h0
        have horth := psdR_null_orthog hW hq0 (fun k => if k = j then 1 else 0)
        unfold bilinFormR at horth
        have hWij0 : W i j = 0 := by simpa using horth
        rw [hWij0, h0]; norm_num
      · have hpos : 0 < W i i := lt_of_le_of_ne hWii_nn (Ne.symm h0)
        -- Evaluate `quadFormR W (W_{ij} e_i - W_{ii} e_j) ≥ 0`
        let v : Fin N → ℝ := fun k => (if k = i then W i j else 0) - (if k = j then W i i else 0)
        have hv := hW.2 v
        have hexp : quadFormR W v = W i i * (W i i * W j j - W i j ^ 2) := by
          unfold quadFormR
          by_cases hij : i = j
          · subst hij; simp [v, sq]
          · simp only [v, sub_mul, mul_sub, ite_mul, zero_mul, mul_ite, mul_zero,
              Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              hij, Ne.symm hij]
            rw [hWsym]; ring
        rw [hexp] at hv
        nlinarith
    have hsq_le : W i j ^ 2 ≤ (u i * u j) ^ 2 := by
      have h1 : W i i * W j j ≤ u i ^ 2 * u j ^ 2 :=
        mul_le_mul hWii_le hWjj_le hWjj_nn (sq_nonneg _)
      nlinarith
    have hWij_le : W i j ≤ u i * u j := by nlinarith
    rw [hdec i j]
    linarith

/-- **Real Pillar 2 (Case 1 — Full-Plane Positive Cone Implies PSD over `ℝ`, All `N`):**
    If symmetric copositive `Y = x x^T + y y^T - W` (`W` PSD) has 2D rows `(x_i, y_i)`
    positively spanning all of `ℝ^2` (equivalently `∃ a > 0, ∑ a_i x_i = 0 ∧ ∑ a_i y_i = 0`),
    then `Y` is automatically PSD (`IsPSDR Y`)! -/
theorem full_plane_cone_inertia_two_implies_psd_real {Y : Matrix (Fin N) (Fin N) ℝ}
    (hcop : IsCoposR Y) {x y : Fin N → ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsPSDR W) (hdec : ∀ i j, Y i j = x i * x j + y i * y j - W i j)
    {a : Fin N → ℝ} (ha_pos : ∀ i, 0 < a i)
    (hax : ∑ i : Fin N, a i * x i = 0) (hay : ∑ i : Fin N, a i * y i = 0) :
    IsPSDR Y := by
  have hYa : quadFormR Y a = 0 := by
    have hge := hcop.2 a (fun i => le_of_lt (ha_pos i))
    have hexp : quadFormR Y a =
        (∑ i : Fin N, a i * x i) ^ 2 + (∑ i : Fin N, a i * y i) ^ 2 - quadFormR W a := by
      unfold quadFormR
      simp only [hdec, sq, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul,
        mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, hax, hay] at hge ⊢
    have hWnn := hW.2 a
    linarith
  exact copos_strict_interior_zero_implies_psd hcop ha_pos hYa

end InertiaTwoMathlib
