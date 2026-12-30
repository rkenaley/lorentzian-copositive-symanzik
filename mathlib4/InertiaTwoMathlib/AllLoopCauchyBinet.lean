/-
  InertiaTwoMathlib.AllLoopCauchyBinet
  ====================================
  Universal All-Loop (arbitrary L >= 1, arbitrary E >= 0, arbitrary planar or
  nonplanar graph) Cauchy-Binet Adjugate-SOS Theorem in Mathlib4.

  Core Theorems (0 sorry, standard axioms only):
    1. `det_add_vecMulVec` — General Matrix Determinant Lemma over ANY `CommRing α`
       (no invertibility hypothesis `IsUnit A.det` required!):
         det(A + u v^T) = det(A) + v ⬝ᵥ (adjugate A *ᵥ u).
    2. `det_mul_cauchy_binet` — Universal Rectangular Cauchy-Binet Formula over ANY
       `CommRing α`:
         det(B₁ * B₂) = ∑_{f : Fin L → Fin M, StrictMono f}
                          det(B₁.submatrix id f) * det(B₂.submatrix f id).
    3. `kirchhoff_det_eq_sum_squares` — Universal All-Loop First Symanzik Polynomial:
         det(C diag(a) C^T) = ∑_{h : StrictMono} (∏ j, a (h j)) * (det C_h)^2.
    4. `all_loop_cauchy_binet_adjugate_sos` — Universal All-Loop Adjugate-SOS Identity
       for EVERY loop order `L + 1 ≥ 1`, EVERY edge count `E`, EVERY cycle matrix `C`
       over ANY `CommRing α`:
         b(a) ⬝ᵥ (adjugate (A(a)) *ᵥ b(a))
           = ∑_{g : Fin L → Fin E, StrictMono g}
               (∏ j, a (g j)) * (∑ e, a e * q e * det[C_g, c_e])^2.
    5. `all_loop_single_wick_frame_level0_sos_real` — Universal Physical Corollary over `ℝ`:
       For any `(L + 1)`-loop Feynman graph (planar or nonplanar) admitting a single
       Lorentz frame with feasible energy routing `|q_e| ≤ m_e`, the full Lorentzian
       second Symanzik polynomial `F_G^{1,d}(a)` is identically a Rank-1 Level-0
       Even-SOS_{2(L+2)} sum of squares (hence globally nonnegative on `ℝ_{≥ 0}^E`).
-/

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

open scoped Matrix BigOperators

namespace InertiaTwoMathlib

section CommRingGeneral

variable {α : Type*} [CommRing α]

--------------------------------------------------------------------------------
-- Section 1. General Matrix Determinant Lemma over any CommRing (no IsUnit!)
--------------------------------------------------------------------------------

/-- Auxiliary: if row `a` of a matrix is `v` and `a ∉ s`, adding scalar multiples
    `c i • v` to rows `i ∈ s` leaves the determinant unchanged. -/
private theorem det_updateRow_vec_elim {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n α) (c : n → α) (v : n → α) (a : n) (s : Finset n) (ha : a ∉ s) :
    ((Matrix.of fun i => if i ∈ s then A i + c i • v else A i).updateRow a v).det =
      (A.updateRow a v).det := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (Matrix.of fun i => if i ∈ (∅ : Finset n) then A i + c i • v else A i) = A := by
      ext i j; simp [Matrix.of_apply]
    rw [h0]
  | @insert b s hb ih =>
    have hab : a ≠ b := fun h => ha (h ▸ Finset.mem_insert_self b s)
    have has : a ∉ s := fun h => ha (Finset.mem_insert_of_mem h)
    have hba : b ≠ a := hab.symm
    let M₁ : Matrix n n α :=
      (Matrix.of fun i => if i ∈ s then A i + c i • v else A i).updateRow a v
    have hM₁_a : M₁ a = v := by simp [M₁, Matrix.updateRow_self]
    have hM₁_b : M₁ b = A b := by
      ext j
      simp [M₁, Matrix.updateRow_ne hba, Matrix.of_apply, hb]
    have heq :
        ((Matrix.of fun i => if i ∈ insert b s then A i + c i • v else A i).updateRow a v) =
          M₁.updateRow b (M₁ b + c b • M₁ a) := by
      ext i j
      by_cases hi_a : i = a
      · subst hi_a
        simp [M₁, Matrix.updateRow_self, Matrix.updateRow_ne hab]
      · by_cases hi_b : i = b
        · subst hi_b
          simp [M₁, Matrix.updateRow_self, Matrix.updateRow_ne hba, hb]
        · simp [M₁, Matrix.updateRow_ne hi_a, Matrix.updateRow_ne hi_b, hi_b]
    rw [heq, Matrix.det_updateRow_add_smul_self M₁ hba (c b)]
    exact ih has

/-- Auxiliary: determinant when perturbing rows in a `Finset n` by `u i • v`. -/
private theorem det_add_vecMulVec_finset {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n α) (u v : n → α) (s : Finset n) :
    (Matrix.of fun i => if i ∈ s then A i + u i • v else A i).det =
      A.det + ∑ j ∈ s, u j * (A.updateRow j v).det := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (Matrix.of fun i => if i ∈ (∅ : Finset n) then A i + u i • v else A i) = A := by
      ext i j; simp [Matrix.of_apply]
    rw [h0, Finset.sum_empty, add_zero]
  | @insert a s ha ih =>
    let Ms : Matrix n n α := Matrix.of fun i => if i ∈ s then A i + u i • v else A i
    have hstep :
        (Matrix.of fun i => if i ∈ insert a s then A i + u i • v else A i) =
          Ms.updateRow a (A a + u a • v) := by
      ext i j
      by_cases hi : i = a
      · subst hi
        simp [Ms, Matrix.updateRow_self]
      · simp [Ms, Matrix.updateRow_ne hi, hi]
    have hMs_a : Ms.updateRow a (A a) = Ms := by
      ext i j
      by_cases hi : i = a
      · subst hi
        simp [Ms, Matrix.updateRow_self, ha]
      · simp [Ms, Matrix.updateRow_ne hi]
    rw [hstep, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hMs_a,
      det_updateRow_vec_elim A u v a s ha, ih, Finset.sum_insert ha]
    ring

/-- Expanding `(A.updateRow j v).det` via the adjugate row `j`. -/
theorem det_updateRow_eq_sum_adjugate {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n α) (j : n) (v : n → α) :
    (A.updateRow j v).det = ∑ i : n, v i * A.adjugate i j := by
  have hv : v = ∑ i : n, v i • (Pi.single i (1 : α) : n → α) := by
    ext k
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  have h1 : (A.updateRow j v).det =
      ((Matrix.detRowAlternating : AlternatingMap α (n → α) α n).toMultilinearMap)
        (Function.update A j (∑ i : n, v i • (Pi.single i (1 : α) : n → α))) := by
    conv_lhs => rw [hv]
    rfl
  rw [h1, MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MultilinearMap.map_update_smul, smul_eq_mul]
  change v i * (A.updateRow j (Pi.single i (1 : α))).det = v i * A.adjugate i j
  rw [Matrix.adjugate_apply]

/-- **General Matrix Determinant Lemma** over any commutative ring `α`
    (no invertibility assumption on `A`!):
      `det(A + u v^T) = det(A) + v ⬝ᵥ (adjugate A *ᵥ u)`. -/
theorem det_add_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n α) (u v : n → α) :
    (A + Matrix.vecMulVec u v).det = A.det + v ⬝ᵥ (A.adjugate *ᵥ u) := by
  have hM : A + Matrix.vecMulVec u v =
      Matrix.of fun i => if i ∈ (Finset.univ : Finset n) then A i + u i • v else A i := by
    ext i j
    simp [Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hM, det_add_vecMulVec_finset]
  congr 1
  simp_rw [det_updateRow_eq_sum_adjugate, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

--------------------------------------------------------------------------------
-- Section 2. Universal Rectangular Cauchy-Binet Formula over any CommRing
--------------------------------------------------------------------------------

/-- Auxiliary: multiplying out `(B₁ * B₂).det` over all column-selection maps
    `g : Fin L → Fin M`. -/
private theorem det_mul_eq_sum_fun {L M : ℕ}
    (B₁ : Matrix (Fin L) (Fin M) α) (B₂ : Matrix (Fin M) (Fin L) α) :
    (B₁ * B₂).det =
      ∑ g : Fin L → Fin M, (∏ i : Fin L, B₂ (g i) i) * (B₁.submatrix id g).det := by
  rw [Matrix.det_apply']
  have hexp : ∀ σ : Equiv.Perm (Fin L),
      (∏ i : Fin L, (B₁ * B₂) (σ i) i) =
        ∑ g : Fin L → Fin M, (∏ i : Fin L, B₂ (g i) i) * (∏ i : Fin L, B₁ (σ i) (g i)) := by
    intro σ
    simp only [Matrix.mul_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => mul_comm _ _
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.submatrix_apply, id_eq]
  ring

/-- Two strictly monotone maps `Fin L → Fin M` with the same image are equal. -/
private theorem strictMono_eq_of_image_eq {L M : ℕ} {f₁ f₂ : Fin L → Fin M}
    (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂)
    (himg : Finset.univ.image f₁ = Finset.univ.image f₂) : f₁ = f₂ := by
  let e₁ : Fin L ↪o Fin M := OrderEmbedding.ofStrictMono f₁ hf₁
  let e₂ : Fin L ↪o Fin M := OrderEmbedding.ofStrictMono f₂ hf₂
  have h1 : ∀ i, e₁ i ∈ Finset.univ.image f₁ := fun i => Finset.mem_image_of_mem f₁ (Finset.mem_univ i)
  have h2 : ∀ i, e₂ i ∈ Finset.univ.image f₁ := fun i => himg ▸ Finset.mem_image_of_mem f₂ (Finset.mem_univ i)
  have hcard : (Finset.univ.image f₁).card = L := by
    rw [Finset.card_image_of_injective _ hf₁.injective, Finset.card_fin]
  have heq1 := Finset.orderEmbOfFin_unique hcard h1 hf₁
  have heq2 := Finset.orderEmbOfFin_unique hcard h2 hf₂
  exact heq1.trans heq2.symm

/-- Every injective map `g : Fin L → Fin M` factors uniquely as `f ∘ τ` with
    `StrictMono f` and `τ : Equiv.Perm (Fin L)`. -/
private theorem exists_strictMono_comp_perm {L M : ℕ} (g : Fin L → Fin M)
    (hg : Function.Injective g) :
    ∃ (f : Fin L → Fin M) (τ : Equiv.Perm (Fin L)), StrictMono f ∧ f ∘ τ = g := by
  let S : Finset (Fin M) := Finset.univ.image g
  have hcard : S.card = L := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_fin]
  let e : Fin L ↪o Fin M := S.orderEmbOfFin hcard
  have hmem : ∀ i : Fin L, g i ∈ Set.range e := by
    intro i
    have hgi : g i ∈ S := Finset.mem_image_of_mem g (Finset.mem_univ i)
    rw [Finset.range_orderEmbOfFin S hcard]
    exact hgi
  choose τ hτ using hmem
  have hτ_inj : Function.Injective τ := by
    intro i j hij
    apply hg
    rw [← hτ i, ← hτ j, hij]
  let τe : Equiv.Perm (Fin L) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
  refine ⟨e, τe, e.strictMono, ?_⟩
  funext i
  exact hτ i

/-- **Universal Rectangular Cauchy–Binet Theorem** over any commutative ring `α`:
    for `B₁ : Matrix (Fin L) (Fin M) α` and `B₂ : Matrix (Fin M) (Fin L) α`,
      `det(B₁ * B₂) = ∑_{f : Fin L → Fin M, StrictMono f}
                         det(B₁.submatrix id f) * det(B₂.submatrix f id)`. -/
theorem det_mul_cauchy_binet {L M : ℕ}
    (B₁ : Matrix (Fin L) (Fin M) α) (B₂ : Matrix (Fin M) (Fin L) α) :
    (B₁ * B₂).det =
      ∑ f ∈ (Finset.univ : Finset (Fin L → Fin M)).filter StrictMono,
        (B₁.submatrix id f).det * (B₂.submatrix f id).det := by
  rw [det_mul_eq_sum_fun]
  -- Drop non-injective `g` because `B₁.submatrix id g` has a repeated column.
  have hdrop :
      (∑ g : Fin L → Fin M, (∏ i : Fin L, B₂ (g i) i) * (B₁.submatrix id g).det) =
        ∑ g ∈ (Finset.univ : Finset (Fin L → Fin M)).filter Function.Injective,
          (∏ i : Fin L, B₂ (g i) i) * (B₁.submatrix id g).det := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro g _ hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rw [Function.Injective] at hg
    push_neg at hg
    rcases hg with ⟨i, j, hij_eq, hij_ne⟩
    have hdet0 : (B₁.submatrix id g).det = 0 := by
      refine Matrix.det_zero_of_column_eq hij_ne ?_
      intro r
      simp [Matrix.submatrix_apply, hij_eq]
    rw [hdet0, mul_zero]
  rw [hdrop]
  -- Biject `(f, τ)` with `StrictMono f` and `τ : Perm (Fin L)` onto injective `g = f ∘ τ`.
  let SF : Finset (Fin L → Fin M) := Finset.univ.filter StrictMono
  have hbij :
      (∑ g ∈ (Finset.univ : Finset (Fin L → Fin M)).filter Function.Injective,
          (∏ i : Fin L, B₂ (g i) i) * (B₁.submatrix id g).det) =
        ∑ p ∈ SF ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin L))),
          (∏ i : Fin L, B₂ (p.1 (p.2 i)) i) * (B₁.submatrix id (p.1 ∘ p.2)).det := by
    symm
    refine Finset.sum_bij (fun p _ => p.1 ∘ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, SF] at hp ⊢
      exact hp.1.injective.comp p.2.injective
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, SF] at hp₁ hp₂
      have himg : Finset.univ.image p₁.1 = Finset.univ.image p₂.1 := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, rfl⟩
          refine ⟨p₂.2 (p₁.2.symm k), ?_⟩
          have h := congrFun heq (p₁.2.symm k)
          simpa using h.symm
        · rintro ⟨k, rfl⟩
          refine ⟨p₁.2 (p₂.2.symm k), ?_⟩
          have h := congrFun heq (p₂.2.symm k)
          simpa using h
      have hf : p₁.1 = p₂.1 := strictMono_eq_of_image_eq hp₁.1 hp₂.1 himg
      have hτ : p₁.2 = p₂.2 := Equiv.ext fun k => by
        apply hp₁.1.injective
        have h := congrFun heq k
        simpa [hf] using h
      exact Prod.ext hf hτ
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      rcases exists_strictMono_comp_perm g hg with ⟨f, τ, hf, hcomp⟩
      exact ⟨(f, τ), by simp [SF, hf], hcomp⟩
    · intro p _
      rfl
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.det_apply' (B₂.submatrix f id), Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hsub : B₁.submatrix id (f ∘ τ) = (B₁.submatrix id f).submatrix id τ := by
    ext i j; rfl
  dsimp only
  rw [hsub, Matrix.det_permute']
  simp only [Matrix.submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul]
  ring

--------------------------------------------------------------------------------
-- Section 3. Universal All-Loop Kirchhoff U_G & Cauchy-Binet Adjugate-SOS
--------------------------------------------------------------------------------

/-- Column-scaling lemma: scaling column `j` of a square matrix by `w j` multiplies
    its determinant by `∏ j, w j`. -/
theorem det_mul_col_weights {L : ℕ} (M : Matrix (Fin L) (Fin L) α) (w : Fin L → α) :
    (Matrix.of fun i j => M i j * w j).det = (∏ j : Fin L, w j) * M.det := by
  have hmul : (Matrix.of fun i j => M i j * w j) = M * Matrix.diagonal w := by
    ext i j
    simp [Matrix.mul_diagonal]
  rw [hmul, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

/-- First Symanzik loop-Laplacian matrix `A(a) = C diag(a) C^T` for an arbitrary
    cycle-basis matrix `C : Matrix (Fin L) (Fin E) α` and edge weights `a : Fin E → α`. -/
def symanzikLoopMatrix {L E : ℕ}
    (C : Matrix (Fin L) (Fin E) α) (a : Fin E → α) : Matrix (Fin L) (Fin L) α :=
  (Matrix.of fun i e => C i e * a e) * Cᵀ

/-- **Universal All-Loop Kirchhoff First Symanzik Formula** (`U_G(a) = det A(a)`):
    for EVERY loop order `L`, EVERY edge count `E`, and EVERY cycle matrix `C`,
      `det(C diag(a) C^T) = ∑_{h : Fin L → Fin E, StrictMono h}
                              (∏ j, a (h j)) * (det (C.submatrix id h))^2`. -/
theorem kirchhoff_det_eq_sum_squares {L E : ℕ}
    (C : Matrix (Fin L) (Fin E) α) (a : Fin E → α) :
    (symanzikLoopMatrix C a).det =
      ∑ h ∈ (Finset.univ : Finset (Fin L → Fin E)).filter StrictMono,
        (∏ j : Fin L, a (h j)) * (C.submatrix id h).det ^ 2 := by
  rw [symanzikLoopMatrix, det_mul_cauchy_binet]
  refine Finset.sum_congr rfl fun h _ => ?_
  have h1 : ((Matrix.of fun i e => C i e * a e).submatrix id h) =
      Matrix.of fun i j => (C.submatrix id h) i j * a (h j) := by
    ext i j; rfl
  have h2 : (Cᵀ.submatrix h id) = (C.submatrix id h)ᵀ := by
    ext i j; rfl
  rw [h1, det_mul_col_weights, h2, Matrix.det_transpose]
  ring

/-- Augmented `(L + 1) × (L + 1)` matrix `[C_g | v]` whose first `L` columns are
    selected from `C` via `g : Fin L → Fin E` and whose last column is `v`. -/
def augCol {L E : ℕ} (C : Matrix (Fin (L + 1)) (Fin E) α)
    (g : Fin L → Fin E) (v : Fin (L + 1) → α) :
    Matrix (Fin (L + 1)) (Fin (L + 1)) α :=
  Matrix.of fun i => Fin.lastCases (v i) (fun j => C i (g j))

/-- Linearity of `det [C_g | ∑ e, w e • c_e]` in the last column. -/
theorem det_augCol_sum {L E : ℕ} (C : Matrix (Fin (L + 1)) (Fin E) α)
    (g : Fin L → Fin E) (w : Fin E → α) :
    (augCol C g (fun i => ∑ e : Fin E, w e * C i e)).det =
      ∑ e : Fin E, w e * (augCol C g (fun i => C i e)).det := by
  have htr : ∀ v : Fin (L + 1) → α,
      (augCol C g v).det = ((augCol C g 0)ᵀ.updateRow (Fin.last L) v).det := by
    intro v
    rw [← Matrix.det_transpose]
    congr 1
    ext r c
    by_cases hr : r = Fin.last L
    · subst hr
      simp [augCol, Matrix.updateRow_self]
    · simp only [Matrix.updateRow_ne hr, Matrix.transpose_apply, augCol, Matrix.of_apply]
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hr
      simp
  rw [htr]
  have hv : (fun i => ∑ e : Fin E, w e * C i e) = ∑ e : Fin E, w e • (fun i => C i e) := by
    ext i
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hml : ((augCol C g 0)ᵀ.updateRow (Fin.last L) (∑ e : Fin E, w e • fun i => C i e)).det =
      ((Matrix.detRowAlternating :
          AlternatingMap α (Fin (L + 1) → α) α (Fin (L + 1))).toMultilinearMap)
        (Function.update (augCol C g 0)ᵀ (Fin.last L) (∑ e : Fin E, w e • fun i => C i e)) := rfl
  rw [hv, hml, MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MultilinearMap.map_update_smul, smul_eq_mul]
  change w e * ((augCol C g 0)ᵀ.updateRow (Fin.last L) (fun i => C i e)).det =
    w e * (augCol C g (fun i => C i e)).det
  rw [← htr]

/-- Routing vector `b(a, q) = C (a ⊙ q)` of length `L + 1`. -/
def symanzikRoutingVec {L E : ℕ}
    (C : Matrix (Fin (L + 1)) (Fin E) α) (a q : Fin E → α) : Fin (L + 1) → α :=
  fun i => ∑ e : Fin E, a e * q e * C i e

/-- **UNIVERSAL ALL-LOOP CAUCHY–BINET ADJUGATE-SOS IDENTITY** (over ANY `CommRing α`,
    for EVERY loop order `L + 1 ≥ 1`, EVERY edge count `E`, EVERY planar or nonplanar
    graph cycle-basis matrix `C`, EVERY Schwinger weights `a`, and EVERY routing `q`):
      `b(a,q)^T adj(A(a)) b(a,q)
         = ∑_{g : Fin L → Fin E, StrictMono g}
             (∏ j, a (g j)) * (∑ e, a e * q e * det[C_g, c_e])^2`. -/
theorem all_loop_cauchy_binet_adjugate_sos {L E : ℕ}
    (C : Matrix (Fin (L + 1)) (Fin E) α) (a q : Fin E → α) :
    let A := symanzikLoopMatrix C a
    let b := symanzikRoutingVec C a q
    b ⬝ᵥ (A.adjugate *ᵥ b) =
      ∑ g ∈ (Finset.univ : Finset (Fin L → Fin E)).filter StrictMono,
        (∏ j : Fin L, a (g j)) *
          (∑ e : Fin E, a e * q e * (augCol C g (fun i => C i e)).det) ^ 2 := by
  intro A b
  -- Build the rectangular `(L + 1) × (E + 1)` and `(E + 1) × (L + 1)` matrices
  -- `B₁ = [C diag(a) | b]` and `B₂ = [C | b]^T`.
  let B₁ : Matrix (Fin (L + 1)) (Fin (E + 1)) α :=
    Matrix.of fun i => Fin.lastCases (b i) (fun e => C i e * a e)
  let B₂ : Matrix (Fin (E + 1)) (Fin (L + 1)) α :=
    Matrix.of fun k j => Fin.lastCases (b j) (fun e => C j e) k
  -- Step 1: `B₁ * B₂ = A + b b^T`.
  have hmul : B₁ * B₂ = A + Matrix.vecMulVec b b := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      symanzikLoopMatrix, A, B₁, B₂, Matrix.of_apply, Matrix.transpose_apply]
    rw [Fin.sum_univ_castSucc]
    simp
  -- Step 2: LHS via Matrix Determinant Lemma (`det_add_vecMulVec`).
  have hLHS : (B₁ * B₂).det = A.det + b ⬝ᵥ (A.adjugate *ᵥ b) := by
    rw [hmul, det_add_vecMulVec]
  -- Step 3: RHS via Cauchy-Binet (`det_mul_cauchy_binet`), splitting `StrictMono f`
  -- according to whether `f (Fin.last L) = Fin.last E` or `< Fin.last E`.
  let SAll : Finset (Fin (L + 1) → Fin (E + 1)) := Finset.univ.filter StrictMono
  let SNoLast := SAll.filter (fun f => f (Fin.last L) ≠ Fin.last E)
  let SWithLast := SAll.filter (fun f => f (Fin.last L) = Fin.last E)
  have hsplit :
      (B₁ * B₂).det =
        (∑ f ∈ SNoLast, (B₁.submatrix id f).det * (B₂.submatrix f id).det) +
        (∑ f ∈ SWithLast, (B₁.submatrix id f).det * (B₂.submatrix f id).det) := by
    rw [det_mul_cauchy_binet, ← Finset.sum_filter_add_sum_filter_not SAll
      (fun f => f (Fin.last L) ≠ Fin.last E)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext f
    simp [SNoLast, SWithLast]
  -- Step 3a: `SNoLast` bijects with `StrictMono h : Fin (L + 1) → Fin E` and sums to `A.det`.
  have hNoLast :
      (∑ f ∈ SNoLast, (B₁.submatrix id f).det * (B₂.submatrix f id).det) = A.det := by
    rw [kirchhoff_det_eq_sum_squares C a]
    symm
    refine Finset.sum_bij (fun h _ => Fin.castSucc ∘ h) ?_ ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SNoLast, SAll] at hh ⊢
      exact ⟨Fin.strictMono_castSucc.comp hh, ne_of_lt (Fin.castSucc_lt_last _)⟩
    · intro h₁ _ h₂ _ heq
      funext i
      exact Fin.castSucc_injective E (congrFun heq i)
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SNoLast, SAll] at hf
      rcases hf with ⟨hf_mono, hf_ne⟩
      have hlt : ∀ i : Fin (L + 1), f i ≠ Fin.last E := by
        intro i hi
        by_cases hlast : i = Fin.last L
        · exact hf_ne (hlast ▸ hi)
        · have h1 : f i < f (Fin.last L) := hf_mono (Fin.lt_last_iff_ne_last.mpr hlast)
          rw [hi] at h1
          exact not_lt_of_ge (Fin.le_last _) h1
      let h : Fin (L + 1) → Fin E := fun i => ⟨(f i).1, by
        have hle := (f i).2
        have hne : (f i).1 ≠ E := fun hc => hlt i (Fin.ext hc)
        omega⟩
      have hcomp : Fin.castSucc ∘ h = f := by
        funext i
        ext
        rfl
      have hh_mono : StrictMono h := by
        intro i j hij
        have := hf_mono hij
        exact this
      exact ⟨h, by simp [hh_mono], hcomp⟩
    · intro h _
      have hB1 : B₁.submatrix id (Fin.castSucc ∘ h) =
          Matrix.of fun i j => (C.submatrix id h) i j * a (h j) := by
        ext i j
        simp [B₁, Matrix.submatrix_apply]
      have hB2 : B₂.submatrix (Fin.castSucc ∘ h) id = (C.submatrix id h)ᵀ := by
        ext i j
        simp [B₂, Matrix.submatrix_apply]
      rw [hB1, det_mul_col_weights, hB2, Matrix.det_transpose]
      ring
  -- Step 3b: `SWithLast` bijects with `StrictMono g : Fin L → Fin E` and sums to the SOS!
  have hWithLast :
      (∑ f ∈ SWithLast, (B₁.submatrix id f).det * (B₂.submatrix f id).det) =
        ∑ g ∈ (Finset.univ : Finset (Fin L → Fin E)).filter StrictMono,
          (∏ j : Fin L, a (g j)) *
            (∑ e : Fin E, a e * q e * (augCol C g (fun i => C i e)).det) ^ 2 := by
    let liftG : (Fin L → Fin E) → (Fin (L + 1) → Fin (E + 1)) :=
      fun g => Fin.lastCases (Fin.last E) (fun j => Fin.castSucc (g j))
    symm
    refine Finset.sum_bij (fun g _ => liftG g) ?_ ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SWithLast, SAll] at hg ⊢
      refine ⟨?_, by simp [liftG]⟩
      intro i j hij
      by_cases hi : i = Fin.last L
      · subst hi
        exfalso; exact not_lt_of_ge (Fin.le_last j) hij
      · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
        by_cases hj : j = Fin.last L
        · subst hj
          simp [liftG, Fin.castSucc_lt_last]
        · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
          have hlt' : i' < j' := Fin.castSucc_lt_castSucc_iff.mp hij
          simpa [liftG] using Fin.castSucc_lt_castSucc_iff.mpr (hg hlt')
    · intro g₁ _ g₂ _ heq
      funext j
      have h : liftG g₁ (Fin.castSucc j) = liftG g₂ (Fin.castSucc j) := congrFun heq (Fin.castSucc j)
      simp only [liftG, Fin.lastCases_castSucc] at h
      exact Fin.castSucc_injective E h
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SWithLast, SAll] at hf
      rcases hf with ⟨hf_mono, hf_last⟩
      have hlt : ∀ j : Fin L, (f (Fin.castSucc j)).1 < E := by
        intro j
        have h1 : f (Fin.castSucc j) < f (Fin.last L) := hf_mono (Fin.castSucc_lt_last j)
        rw [hf_last] at h1
        exact h1
      let g : Fin L → Fin E := fun j => ⟨(f (Fin.castSucc j)).1, hlt j⟩
      have hg_mono : StrictMono g := by
        intro i j hij
        exact hf_mono (Fin.castSucc_lt_castSucc_iff.mpr hij)
      have hcomp : liftG g = f := by
        funext k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simp [liftG, hf_last]
        · ext; simp [liftG, g]
      exact ⟨g, by simp [hg_mono], hcomp⟩
    · intro g _
      let w : Fin (L + 1) → α := Fin.lastCases 1 (fun j => a (g j))
      have hB1 : B₁.submatrix id (liftG g) =
          Matrix.of fun i k => (augCol C g b) i k * w k := by
        ext i k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simp [B₁, liftG, augCol, w]
        · simp [B₁, liftG, augCol, w]
      have hB2 : B₂.submatrix (liftG g) id = (augCol C g b)ᵀ := by
        ext k i
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simp [B₂, liftG, augCol]
        · simp [B₂, liftG, augCol]
      have hprod : (∏ k : Fin (L + 1), w k) = ∏ j : Fin L, a (g j) := by
        rw [Fin.prod_univ_castSucc]
        simp [w]
      rw [hB1, det_mul_col_weights, hprod, hB2, Matrix.det_transpose,
        ← det_augCol_sum C g (fun e => a e * q e)]
      change (∏ j : Fin L, a (g j)) * (augCol C g b).det ^ 2 =
        (∏ j : Fin L, a (g j)) * (augCol C g b).det * (augCol C g b).det
      ring
  -- Step 4: Cancel `A.det` from `hLHS` and `hsplit`!
  have heq : A.det + b ⬝ᵥ (A.adjugate *ᵥ b) =
      A.det + ∑ g ∈ (Finset.univ : Finset (Fin L → Fin E)).filter StrictMono,
        (∏ j : Fin L, a (g j)) *
          (∑ e : Fin E, a e * q e * (augCol C g (fun i => C i e)).det) ^ 2 := by
    rw [← hLHS, hsplit, hNoLast, hWithLast]
  exact add_left_cancel heq

end CommRingGeneral

--------------------------------------------------------------------------------
-- Section 4. Universal Physical Corollary over ℝ: All-Loop Single-Wick-Frame SOS
--------------------------------------------------------------------------------

/-- **Universal All-Loop (`L + 1 ≥ 1`) Single-Wick-Frame Level-0 Even-SOS Theorem over `ℝ`**:
    For EVERY connected Feynman graph of loop order `L + 1 ≥ 1` (planar or nonplanar)
    with cycle-basis matrix `C : Matrix (Fin (L + 1)) (Fin E) ℝ`, masses `m : Fin E → ℝ`,
    and ANY single-frame feasible energy routing `|q_e| ≤ m_e` (i.e. `q e ^ 2 ≤ m e ^ 2`),
    the full Lorentzian second Symanzik polynomial
      `F_G^{1,d}(a) = U_G(a) * (∑ e, a e * m e ^ 2)
                      - (U_G(a) * (∑ e, a e * q e ^ 2) - b(a)^T adj(A(a)) b(a))
                      + F_space(a)`
    equals an explicit nonnegative Rank-1 Level-0 Even-SOS_{2(L+2)} sum of squares
    (plus nonnegative spatial kinetic energy `F_space(a) ≥ 0`), hence is globally
    nonnegative on `ℝ_{≥ 0}^E`! -/
theorem all_loop_single_wick_frame_level0_sos_real {L E : ℕ}
    (C : Matrix (Fin (L + 1)) (Fin E) ℝ)
    (a m q : Fin E → ℝ) (F_space : ℝ)
    (ha : ∀ e, 0 ≤ a e)
    (hq : ∀ e, q e ^ 2 ≤ m e ^ 2)
    (hsp : 0 ≤ F_space) :
    let A := symanzikLoopMatrix C a
    let U := A.det
    let b := symanzikRoutingVec C a q
    let F_Lorentz := U * (∑ e : Fin E, a e * m e ^ 2)
                     - (U * (∑ e : Fin E, a e * q e ^ 2) - b ⬝ᵥ (A.adjugate *ᵥ b))
                     + F_space
    F_Lorentz =
      U * (∑ e : Fin E, a e * (m e ^ 2 - q e ^ 2))
      + (∑ g ∈ (Finset.univ : Finset (Fin L → Fin E)).filter StrictMono,
           (∏ j : Fin L, a (g j)) *
             (∑ e : Fin E, a e * q e * (augCol C g (fun i => C i e)).det) ^ 2)
      + F_space
    ∧ 0 ≤ F_Lorentz := by
  intro A U b F_Lorentz
  have hcb := all_loop_cauchy_binet_adjugate_sos C a q
  have hU_nonneg : 0 ≤ U := by
    change 0 ≤ (symanzikLoopMatrix C a).det
    rw [kirchhoff_det_eq_sum_squares]
    exact Finset.sum_nonneg fun h _ =>
      mul_nonneg (Finset.prod_nonneg fun j _ => ha (h j)) (sq_nonneg _)
  have hid : F_Lorentz =
      U * (∑ e : Fin E, a e * (m e ^ 2 - q e ^ 2))
      + (∑ g ∈ (Finset.univ : Finset (Fin L → Fin E)).filter StrictMono,
           (∏ j : Fin L, a (g j)) *
             (∑ e : Fin E, a e * q e * (augCol C g (fun i => C i e)).det) ^ 2)
      + F_space := by
    dsimp only [F_Lorentz]
    rw [← hcb]
    have hdiff : (∑ e : Fin E, a e * m e ^ 2) - (∑ e : Fin E, a e * q e ^ 2) =
        ∑ e : Fin E, a e * (m e ^ 2 - q e ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    calc U * (∑ e : Fin E, a e * m e ^ 2)
          - (U * (∑ e : Fin E, a e * q e ^ 2) - b ⬝ᵥ (A.adjugate *ᵥ b)) + F_space
        = U * ((∑ e : Fin E, a e * m e ^ 2) - (∑ e : Fin E, a e * q e ^ 2))
          + b ⬝ᵥ (A.adjugate *ᵥ b) + F_space := by ring
      _ = U * (∑ e : Fin E, a e * (m e ^ 2 - q e ^ 2))
          + b ⬝ᵥ (A.adjugate *ᵥ b) + F_space := by rw [hdiff]
  refine ⟨hid, ?_⟩
  rw [hid]
  have h1 : 0 ≤ U * (∑ e : Fin E, a e * (m e ^ 2 - q e ^ 2)) :=
    mul_nonneg hU_nonneg (Finset.sum_nonneg fun e _ => mul_nonneg (ha e) (sub_nonneg.mpr (hq e)))
  have h2 : 0 ≤ ∑ g ∈ (Finset.univ : Finset (Fin L → Fin E)).filter StrictMono,
      (∏ j : Fin L, a (g j)) *
        (∑ e : Fin E, a e * q e * (augCol C g (fun i => C i e)).det) ^ 2 :=
    Finset.sum_nonneg fun g _ =>
      mul_nonneg (Finset.prod_nonneg fun j _ => ha (g j)) (sq_nonneg _)
  linarith

end InertiaTwoMathlib
