/-
  InertiaTwoMathlib.ReggeSimplexCGA
  =================================
  Milestone 7A: Lorentzian Regge Calculus, Exact Bordered Cayley-Menger Determinant
  Identity, and Copositive Collapse of Massive Regge Simplex Matrices in
  Conformal Geometric Algebra `Cl_{2, d+1}` in Mathlib4
  (0 `sorry`, 0 `native_decide`, standard axioms only).

  For any `N` spacetime vertices `v_i = (t_i, s_i) ∈ ℝ^{1,d}` (or `k + 1` vertices
  forming a `k`-simplex) represented as null points `P_i = cgaNullPt d t_i s_i`
  inside `Cl_{2, d+1}` alongside the point at infinity `n_∞ = cgaNinf d`:
    1. `regge_cga_gram_eq_cayley_menger`:
       The `(N + 1) × (N + 1)` Clifford Gram matrix of `(P_0, ..., P_{N-1}, n_∞)` equals
       the EXACT bordered Lorentzian Cayley-Menger matrix:
         - `(i, j)` (`i, j < N`): `-(1/2) * ((t_i - t_j)^2 - ∑_a (s_{ia} - s_{ja})^2)`
         - `(i, N)` & `(N, i)` (`i < N`): `1`
         - `(N, N)`: `0`.
    2. `regge_cayley_menger_det_eq_neg_edge_gram_det`:
       For EVERY `k, d ∈ ℕ` and EVERY `(k + 1)` spacetime vertices `(t, s) : Fin (k + 1) → ℝ^{1,d}`
       with edge vectors `e_r = v_{r+1} - v_0` (`r : Fin k`) and Lorentzian edge Gram matrix
       `(G_edge)_{rs} = (t_{r+1} - t_0)(t_{s+1} - t_0) - ∑_a (s_{r+1,a} - s_{0,a})(s_{s+1,a} - s_{0,a})`:
         `det (reggeCayleyMengerR d t s) = - det (reggeEdgeGramR d t s)`!
    3. `regge_simplex_cga_all_N_spn_and_triangle_real`:
       For EVERY `N, d ∈ ℕ`, arbitrary vertex positions `(t, s)` and arbitrary vertex
       mass/length-squared shifts `m : Fin N → ℝ`, the bordered `(N + 1) × (N + 1)`
       massive Regge / Cayley-Menger Gram matrix (built from CGA spheres `X_i` + `n_∞`)
       satisfies `HasInertiaTwoDecomp` (`n_+ ≤ 2`), ZERO Horn gap (`IsCoposR → PSD^(2) ∪ (PSD^(1) + N)`),
       and exact Triangle-Sufficiency (`s ≤ 3`)!
-/

import InertiaTwoMathlib.ConformalGeometricAlgebra
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block

open scoped Matrix BigOperators

namespace InertiaTwoMathlib

/-- Exact Minkowski inner product on `ℝ^{1,d}`: `t₁ t₂ - ∑_a s₁_a s₂_a`. -/
def minkowskiDot (d : ℕ) (t1 t2 : ℝ) (s1 s2 : Fin d → ℝ) : ℝ :=
  t1 * t2 - ∑ a : Fin d, s1 a * s2 a

/-- The `(N + 1)` CGA vectors `(cgaSphere d t_0 s_0 m_0, ..., cgaSphere d t_{N-1} s_{N-1} m_{N-1}, n_∞)`
    representing `N` spacetime vertices (with optional vertex mass/radius shift `m_i`)
    together with the point at infinity `n_∞`. Setting `m = 0` gives null vertices `P(v_i)`. -/
noncomputable def reggeCGAVecs {N : ℕ} (d : ℕ)
    (t : Fin N → ℝ) (s : Fin N → Fin d → ℝ) (m : Fin N → ℝ) :
    Fin (N + 1) → CGAVec d :=
  Fin.snoc (fun i => cgaSphere d (t i) (s i) (m i)) (cgaNinf d)

/-- The `(N + 1) × (N + 1)` bordered Lorentzian Regge / Cayley-Menger Gram matrix
    (with optional vertex mass shifts `m`; `m = 0` is the exact massless Cayley-Menger matrix). -/
noncomputable def reggeMassiveCayleyMengerR {N : ℕ} (d : ℕ)
    (t : Fin N → ℝ) (s : Fin N → Fin d → ℝ) (m : Fin N → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  cgaGramMatrix d (reggeCGAVecs d t s m)

/-- The exact massless `(N + 1) × (N + 1)` bordered Lorentzian Cayley-Menger matrix
    of `N` vertices `(t, s) : Fin N → ℝ^{1,d}`. -/
noncomputable def reggeCayleyMengerR {N : ℕ} (d : ℕ)
    (t : Fin N → ℝ) (s : Fin N → Fin d → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  reggeMassiveCayleyMengerR d t s (fun _ => 0)

/-- Entrywise characterization of `reggeCayleyMengerR`:
    - `(castSucc i, castSucc j)` = `-(1/2) * ((t_i - t_j)^2 - ∑_a (s_{ia} - s_{ja})^2)`
    - `(castSucc i, last N)` = `1`, `(last N, castSucc j)` = `1`
    - `(last N, last N)` = `0`. -/
theorem regge_cga_gram_eq_cayley_menger {N : ℕ} (d : ℕ)
    (t : Fin N → ℝ) (s : Fin N → Fin d → ℝ) :
    (∀ i j : Fin N,
      reggeCayleyMengerR d t s i.castSucc j.castSucc =
        -((t i - t j) ^ 2 - ∑ a : Fin d, (s i a - s j a) ^ 2) / 2) ∧
    (∀ i : Fin N, reggeCayleyMengerR d t s i.castSucc (Fin.last N) = 1) ∧
    (∀ j : Fin N, reggeCayleyMengerR d t s (Fin.last N) j.castSucc = 1) ∧
    reggeCayleyMengerR d t s (Fin.last N) (Fin.last N) = 0 := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_, ?_⟩
  · unfold reggeCayleyMengerR reggeMassiveCayleyMengerR cgaGramMatrix reggeCGAVecs
    simp only [Matrix.of_apply, Fin.snoc_castSucc, cgaDot, cgaSphere]
    have hsp : (∑ a : Fin d, (s i a - s j a) ^ 2) =
        (∑ a : Fin d, s i a ^ 2) + (∑ a : Fin d, s j a ^ 2) - 2 * ∑ a : Fin d, s i a * s j a := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hsp]; ring
  · unfold reggeCayleyMengerR reggeMassiveCayleyMengerR cgaGramMatrix reggeCGAVecs
    simp only [Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last]
    exact cgaSphere_dot_ninf d (t i) (s i) 0
  · unfold reggeCayleyMengerR reggeMassiveCayleyMengerR cgaGramMatrix reggeCGAVecs
    simp only [Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, cgaDot, cgaNinf, cgaSphere,
      zero_mul, Finset.sum_const_zero]
    ring
  · unfold reggeCayleyMengerR reggeMassiveCayleyMengerR cgaGramMatrix reggeCGAVecs
    simp only [Matrix.of_apply, Fin.snoc_last]
    exact (cga_null_basis_relations d).2.1

/-- The `k × k` Lorentzian edge Gram matrix of a `k`-simplex with `k + 1` vertices `(t, s)`:
    `(G_edge)_{r, s} = ⟨v_{r+1} - v_0, v_{s+1} - v_0⟩_{1,d}`. -/
def reggeEdgeGramR {k : ℕ} (d : ℕ)
    (t : Fin (k + 1) → ℝ) (s : Fin (k + 1) → Fin d → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun r q =>
    minkowskiDot d (t r.succ - t 0) (t q.succ - t 0)
      (fun a => s r.succ a - s 0 a) (fun a => s q.succ a - s 0 a)

private lemma lastCases_zero {k : ℕ} {α : Type*} (a : α) (f : Fin (k + 1) → α) :
    Fin.lastCases a f (0 : Fin (k + 1 + 1)) = f 0 := by
  rw [← Fin.castSucc_zero, Fin.lastCases_castSucc]

/-- Clean dependent-free bordered block matrix on `Fin (k + 1 + 1)`:
    `[ 0   bᵀ  1 ]`
    `[ b   G   0 ]`
    `[ 1   0   0 ]`
    built via `Fin.lastCases` and `Fin.cases`! -/
private def borderedReggeBlock {k : ℕ} (b : Fin k → ℝ) (G : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℝ :=
  Matrix.of fun p q =>
    Fin.lastCases
      (Fin.lastCases 0 (Fin.cases 1 (fun _ => 0)) q)
      (Fin.cases
        (Fin.lastCases 1 (Fin.cases 0 b) q)
        (fun rp => Fin.lastCases 0 (Fin.cases (b rp) (fun rq => G rp rq)) q))
      p

/-- Exact determinant of `borderedReggeBlock b G` equals `- G.det` for EVERY `k ∈ ℕ`! -/
private theorem det_bordered_regge_block {k : ℕ} (b : Fin k → ℝ) (G : Matrix (Fin k) (Fin k) ℝ) :
    (borderedReggeBlock b G).det = - G.det := by
  let B := borderedReggeBlock b G
  rw [Matrix.det_succ_column B (Fin.last (k + 1))]
  have hsum_col :
      (∑ i : Fin (k + 1 + 1),
        (-1) ^ (i.1 + (Fin.last (k + 1)).1) * B i (Fin.last (k + 1)) *
          (B.submatrix i.succAbove (Fin.last (k + 1)).succAbove).det) =
      (-1) ^ (0 + (k + 1)) * 1 *
        (B.submatrix (0 : Fin (k + 1 + 1)).succAbove (Fin.last (k + 1)).succAbove).det := by
    rw [Finset.sum_eq_single (0 : Fin (k + 1 + 1))]
    · have hB0 : B 0 (Fin.last (k + 1)) = 1 := by
        simp [B, borderedReggeBlock, lastCases_zero]
      rw [hB0, Fin.val_zero, Fin.val_last]
    · intro i _ hi0
      have hBi : B i (Fin.last (k + 1)) = 0 := by
        revert hi0
        refine Fin.lastCases ?_ ?_ i
        · intro _; simp [B, borderedReggeBlock]
        · intro i'
          refine Fin.cases ?_ ?_ i'
          · intro h0; exact absurd Fin.castSucc_zero h0
          · intro r _; simp [B, borderedReggeBlock]
      rw [hBi, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_col, mul_one]
  let M1 := B.submatrix (0 : Fin (k + 1 + 1)).succAbove (Fin.last (k + 1)).succAbove
  change (-1 : ℝ) ^ (0 + (k + 1)) * M1.det = - G.det
  rw [Matrix.det_succ_row M1 (Fin.last k)]
  have hsum_row :
      (∑ j : Fin (k + 1),
        (-1) ^ ((Fin.last k).1 + j.1) * M1 (Fin.last k) j *
          (M1.submatrix (Fin.last k).succAbove j.succAbove).det) =
      (-1) ^ (k + 0) * 1 *
        (M1.submatrix (Fin.last k).succAbove (0 : Fin (k + 1)).succAbove).det := by
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · have hM1_0 : M1 (Fin.last k) 0 = 1 := by
        simp [M1, B, borderedReggeBlock, lastCases_zero]
      rw [hM1_0, Fin.val_last, Fin.val_zero]
    · intro j _ hj0
      have hM1_j : M1 (Fin.last k) j = 0 := by
        revert hj0
        refine Fin.cases ?_ ?_ j
        · intro h0; exact absurd rfl h0
        · intro r _
          simp only [M1, Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last,
            Fin.succ_last]
          simp [B, borderedReggeBlock]
      rw [hM1_j, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_row, mul_one]
  have hsub_eq : M1.submatrix (Fin.last k).succAbove (0 : Fin (k + 1)).succAbove = G := by
    ext r q
    simp only [M1, Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last]
    have hsucc_eq : r.castSucc.succ = r.succ.castSucc := by ext; simp
    rw [hsucc_eq]
    simp [B, borderedReggeBlock]
  rw [hsub_eq]
  have hsign : (-1 : ℝ) ^ (0 + (k + 1)) * (-1 : ℝ) ^ (k + 0) = -1 := by
    rw [← pow_add]
    have hexp : 0 + (k + 1) + (k + 0) = 2 * k + 1 := by omega
    rw [hexp, pow_add, pow_mul]
    norm_num
  calc (-1 : ℝ) ^ (0 + (k + 1)) * ((-1 : ℝ) ^ (k + 0) * G.det)
      = ((-1 : ℝ) ^ (0 + (k + 1)) * (-1 : ℝ) ^ (k + 0)) * G.det := by ring
    _ = -G.det := by rw [hsign]; ring

/-- **EXACT LORENTZIAN REGGE CAYLEY-MENGER DETERMINANT THEOREM (All `k`, All `d`):**
    For EVERY `k, d ∈ ℕ` and EVERY `(k + 1)` spacetime vertices `(t, s) : Fin (k + 1) → ℝ^{1,d}`
    in Minkowski space `ℝ^{1,d}`, the determinant of the `(k + 2) × (k + 2)` bordered
    Conformal Geometric Algebra Cayley-Menger matrix equals the exact negative determinant
    of the `k × k` Lorentzian edge Gram matrix:
      `det (reggeCayleyMengerR d t s) = - det (reggeEdgeGramR d t s)`.
    In particular, for a 4D Lorentzian Regge 4-simplex (`k = 4`, `d = 3`),
    `det (CM) = - det (G_edge) = (4! · Vol_{1,3}(Δ))^2`! -/
theorem regge_cayley_menger_det_eq_neg_edge_gram_det {k : ℕ} (d : ℕ)
    (t : Fin (k + 1) → ℝ) (s : Fin (k + 1) → Fin d → ℝ) :
    (reggeCayleyMengerR d t s).det = -(reggeEdgeGramR d t s).det := by
  let CM := reggeCayleyMengerR d t s
  let G := reggeEdgeGramR d t s
  let U : Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℝ :=
    Matrix.of fun p q =>
      if p = q then 1
      else if p = 0 ∧ q ≠ Fin.last (k + 1) then -1
      else 0
  have hU_tri : U.BlockTriangular id := by
    intro p q hpq
    simp only [U, Matrix.of_apply]
    have hne : p ≠ q := ne_of_gt hpq
    have hp0 : p ≠ 0 := by
      intro h; subst h; exact not_lt_of_ge (Fin.zero_le q) hpq
    simp [hne, hp0]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_upperTriangular hU_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [U]
  have hUt_det : Uᵀ.det = 1 := by rw [Matrix.det_transpose, hU_det]
  let b : Fin k → ℝ := fun r =>
    -((t 0 - t r.succ) ^ 2 - ∑ a : Fin d, (s 0 a - s r.succ a) ^ 2) / 2
  have hCM_entries := regge_cga_gram_eq_cayley_menger d t s
  have hmul_col : ∀ (M : Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℝ) (p q : Fin (k + 1 + 1)),
      (M * U) p q =
        if q = 0 ∨ q = Fin.last (k + 1) then M p q else M p q - M p 0 := by
    intro M p q
    simp only [Matrix.mul_apply, U, Matrix.of_apply]
    by_cases hq : q = 0 ∨ q = Fin.last (k + 1)
    · simp only [hq, ↓reduceIte]
      rw [Finset.sum_eq_single q]
      · simp
      · intro r _ hrq
        have h2 : ¬ (r = 0 ∧ q ≠ Fin.last (k + 1)) := by
          rintro ⟨rfl, hql⟩
          rcases hq with rfl | hql'
          · exact hrq rfl
          · exact hql hql'
        simp [hrq, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hq, ↓reduceIte]
      push_neg at hq
      rcases hq with ⟨hq0, hql⟩
      have hterm : ∀ r : Fin (k + 1 + 1),
          M p r * (if r = q then (1 : ℝ) else if r = 0 ∧ q ≠ Fin.last (k + 1) then -1 else 0) =
          (if r = q then M p q else 0) + (if r = 0 then -M p 0 else 0) := by
        intro r
        by_cases hrq : r = q
        · subst hrq; simp [hq0]
        · by_cases hr0 : r = 0
          · subst hr0; simp [hrq, hql]
          · simp [hrq, hr0]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
  have hmul_row : ∀ (M : Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℝ) (p q : Fin (k + 1 + 1)),
      (Uᵀ * M) p q =
        if p = 0 ∨ p = Fin.last (k + 1) then M p q else M p q - M 0 q := by
    intro M p q
    have htr : (Uᵀ * M) p q = (Mᵀ * U) q p := by
      have h1 : (Uᵀ * M)ᵀ = Mᵀ * U := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc (Uᵀ * M) p q = (Uᵀ * M)ᵀ q p := rfl
        _ = (Mᵀ * U) q p := by rw [h1]
    rw [htr, hmul_col Mᵀ q p]
    simp only [Matrix.transpose_apply]
  have h0eq : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 1 + 1)) := rfl
  have h00 : CM 0 0 = 0 := by
    have h := hCM_entries.1 0 0
    rw [h0eq] at h
    simpa [CM] using h
  have hcong : Uᵀ * CM * U = borderedReggeBlock b G := by
    ext p q
    rw [hmul_col (Uᵀ * CM) p q, hmul_row CM p q, hmul_row CM p 0]
    refine Fin.lastCases ?_ (Fin.cases ?_ ?_) p
    · -- p = Fin.last (k + 1)
      refine Fin.lastCases ?_ (Fin.cases ?_ ?_) q
      · simp [borderedReggeBlock, CM, hCM_entries.2.2.2]
      · simp only [borderedReggeBlock, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.cases_zero,
          Matrix.of_apply, h0eq, true_or, or_true, ↓reduceIte, lastCases_zero]
        have h1 := hCM_entries.2.2.1 0
        rw [h0eq] at h1
        exact h1
      · intro rq
        have hq0 : rq.succ.castSucc ≠ (0 : Fin (k + 1 + 1)) := by
          intro h; have := congrArg Fin.val h; simp at this
        have hql : rq.succ.castSucc ≠ Fin.last (k + 1) := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp only [borderedReggeBlock, Fin.lastCases_last, Fin.lastCases_castSucc,
          Fin.cases_succ, hq0, hql, or_self, or_true, ↓reduceIte, Matrix.of_apply]
        have h1 := hCM_entries.2.2.1 rq.succ
        have h2 := hCM_entries.2.2.1 0
        rw [h0eq] at h2
        dsimp only [CM]; rw [h1, h2]; ring
    · -- p = 0
      refine Fin.lastCases ?_ (Fin.cases ?_ ?_) q
      · simp only [borderedReggeBlock, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.cases_zero,
          Matrix.of_apply, h0eq, true_or, or_true, ↓reduceIte, lastCases_zero]
        have h1 := hCM_entries.2.1 0
        rw [h0eq] at h1
        exact h1
      · simp [borderedReggeBlock, h0eq, h00, lastCases_zero]
      · intro rq
        have hq0 : rq.succ.castSucc ≠ (0 : Fin (k + 1 + 1)) := by
          intro h; have := congrArg Fin.val h; simp at this
        have hql : rq.succ.castSucc ≠ Fin.last (k + 1) := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp only [borderedReggeBlock, Fin.lastCases_castSucc, Fin.cases_zero, Fin.cases_succ,
          hq0, hql, or_self, true_or, ↓reduceIte, Matrix.of_apply, h0eq, lastCases_zero]
        have h1 := hCM_entries.1 0 rq.succ
        rw [h0eq] at h1
        dsimp only [CM]; rw [h1]; rw [show reggeCayleyMengerR d t s 0 0 = 0 from h00]; simp [b]
    · -- p = rp.succ.castSucc
      intro rp
      have hp0 : rp.succ.castSucc ≠ (0 : Fin (k + 1 + 1)) := by
        intro h; have := congrArg Fin.val h; simp at this
      have hpl : rp.succ.castSucc ≠ Fin.last (k + 1) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      refine Fin.lastCases ?_ (Fin.cases ?_ ?_) q
      · simp only [borderedReggeBlock, Fin.lastCases_last, Fin.lastCases_castSucc,
          Fin.cases_succ, hp0, hpl, or_self, or_true, ↓reduceIte, Matrix.of_apply]
        have h1 := hCM_entries.2.1 rp.succ
        have h2 := hCM_entries.2.1 0
        rw [h0eq] at h2
        dsimp only [CM]; rw [h1, h2]; ring
      · simp only [borderedReggeBlock, Fin.lastCases_castSucc, Fin.cases_zero, Fin.cases_succ,
          hp0, hpl, or_self, true_or, ↓reduceIte, Matrix.of_apply, h0eq, lastCases_zero]
        have h1 := hCM_entries.1 rp.succ 0
        rw [h0eq] at h1
        dsimp only [CM]; rw [h1]; rw [show reggeCayleyMengerR d t s 0 0 = 0 from h00]
        simp only [b, sub_zero]
        have hsp : (∑ a : Fin d, (s rp.succ a - s 0 a) ^ 2) =
            ∑ a : Fin d, (s 0 a - s rp.succ a) ^ 2 :=
          Finset.sum_congr rfl fun a _ => by ring
        rw [hsp]; ring
      · intro rq
        have hq0 : rq.succ.castSucc ≠ (0 : Fin (k + 1 + 1)) := by
          intro h; have := congrArg Fin.val h; simp at this
        have hql : rq.succ.castSucc ≠ Fin.last (k + 1) := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp only [borderedReggeBlock, Fin.lastCases_castSucc, Fin.cases_succ,
          hp0, hpl, hq0, hql, or_self, ↓reduceIte, Matrix.of_apply]
        have hrpq := hCM_entries.1 rp.succ rq.succ
        have h0q := hCM_entries.1 0 rq.succ
        have hrp0 := hCM_entries.1 rp.succ 0
        rw [h0eq] at h0q hrp0
        dsimp only [CM]; rw [hrpq, h0q, hrp0]; rw [show reggeCayleyMengerR d t s 0 0 = 0 from h00]
        simp only [G, reggeEdgeGramR, minkowskiDot, Matrix.of_apply, sub_zero]
        have hsp : (∑ a : Fin d, (s rp.succ a - s rq.succ a) ^ 2) -
            (∑ a : Fin d, (s 0 a - s rq.succ a) ^ 2) -
            (∑ a : Fin d, (s rp.succ a - s 0 a) ^ 2) =
            -2 * ∑ a : Fin d, (s rp.succ a - s 0 a) * (s rq.succ a - s 0 a) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
        linarith
  have hdet_eq : CM.det = (borderedReggeBlock b G).det := by
    have h1 : (Uᵀ * CM * U).det = Uᵀ.det * CM.det * U.det := by
      rw [Matrix.det_mul, Matrix.det_mul]
    rw [hcong, hUt_det, hU_det, one_mul, mul_one] at h1
    exact h1.symm
  rw [hdet_eq]
  exact det_bordered_regge_block b G

/-- **LORENTZIAN REGGE / CAYLEY-MENGER ZERO HORN-GAP & TRIANGLE-SUFFICIENCY THEOREM:**
    For EVERY `N, d ∈ ℕ`, arbitrary spacetime vertices `(t, s) : Fin N → ℝ^{1,d}`,
    and arbitrary vertex mass/length-squared shifts `m : Fin N → ℝ`, the bordered
    `(N + 1) × (N + 1)` CGA Cayley-Menger Gram matrix `reggeMassiveCayleyMengerR d t s m`:
      1. Satisfies `HasInertiaTwoDecomp` (`n_+ ≤ 2`),
      2. Has ZERO Horn gap: `IsCoposR CM → (IsRankTwoPSDR CM ∨ IsRankOneSPNR CM) ∧ IsSPNR CM`,
      3. Obeys exact Triangle-Sufficiency (`s ≤ 3`). -/
theorem regge_simplex_cga_all_N_spn_and_triangle_real {N : ℕ} (d : ℕ)
    (t : Fin N → ℝ) (s : Fin N → Fin d → ℝ) (m : Fin N → ℝ) :
    let CM := reggeMassiveCayleyMengerR d t s m
    HasInertiaTwoDecomp CM ∧
    (IsCoposR CM → (IsRankTwoPSDR CM ∨ IsRankOneSPNR CM) ∧ IsSPNR CM) ∧
    (IsCoposR CM ↔
      ∀ (k : ℕ), k ≤ 3 → ∀ (f : Fin k ↪ Fin (N + 1)), IsCoposR (principalSub f CM)) := by
  intro CM
  have h := clifford_sig_p2_gram_all_N_spn_and_triangle_real d (reggeCGAVecs d t s m)
  exact ⟨cgaGramMatrix_has_inertia_two_decomp d (reggeCGAVecs d t s m), h.1, h.2⟩

end InertiaTwoMathlib
