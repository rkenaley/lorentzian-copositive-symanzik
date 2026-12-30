/-
  InertiaTwoMathlib.ThreeLoopParityZero
  =====================================
  Exact 3-Loop Parity-Zero Vanishing & Lossless Reduction Theorem over `ℝ`
  (0 `sorry`, standard axioms only):

  For ANY homogeneous quartic polynomial `F : (Fin E → ℝ) → ℝ` admitting a
  **full Level-0 Even-SOS_8** decomposition across ALL `ℤ_2^E` parity blocks:
    - `|π| = 0` fully-even Gram block `Q : Matrix (UpPair E) (UpPair E) ℝ` (PSD),
    - `|π| = 2` pair Gram blocks `P a b : Matrix (Fin E) (Fin E) ℝ` (PSD for `a < b`),
    - entrywise nonnegative remainder `N : Fin E → Fin E → Fin E → Fin E → ℝ` (`0 ≤ N`),

  if `F α = 0` on every nonnegative vector `α` supported on at most 2 coordinates
  (which holds AUTOMATICALLY for EVERY 3-loop Feynman Symanzik polynomial
  `F_G(α) = U_G(α) * (∑ e, m_e^2 α_e) - F_{0,G}(α)` in ANY spacetime signature
  because `U_G` is square-free of degree 3 and `F_{0,G}` is square-free of degree 4!),
  then:
    1. **Complete `|π| = 0` Vanishing:** `Q = 0` identically!
    2. **Exact Pair-Block Support Reduction:** For every `a < b`, both rows and
       columns `a` and `b` of `P a b` vanish identically!
    3. **Lossless Equivalence:** Full Level-0 Even-SOS_8 on any 3-loop Symanzik
       polynomial reduces WITH ZERO LOSS OF GENERALITY to the reduced `(E-2) × (E-2)`
       pair-block cone `∑_{a<b} α_a α_b (α_{-a,-b}^T P^{(a,b)} α_{-a,-b}) + N(α)`.
-/

import InertiaTwoMathlib.RealInertiaTwo

open scoped Matrix BigOperators

namespace InertiaTwoMathlib

/-- Ordered index pairs `(i, j)` with `i ≤ j` indexing the `|π| = 0` even quartic Gram block
    `Q` of dimension `E(E+1)/2`. -/
abbrev UpPair (E : ℕ) := { p : Fin E × Fin E // p.1 ≤ p.2 }

/-- Strictly ordered index pairs `(a, b)` with `a < b` indexing the `|π| = 2` pair blocks
    `P a b` of dimension `E × E`. -/
abbrev StrictPair (E : ℕ) := { p : Fin E × Fin E // p.1 < p.2 }

/-- PSD predicate on an arbitrary finite type `ι` over `ℝ`. -/
def IsPSDFin {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : Prop :=
  M.IsHermitian ∧ ∀ v : ι → ℝ, 0 ≤ ∑ p : ι, ∑ q : ι, v p * M p q * v q

/-- Fundamental PSD-kernel lemma on any finite index type `ι`:
    if `M` is PSD and `v^T M v = 0`, then `M *ᵥ v = 0` (i.e. `∑ q, M r q * v q = 0` for all `r`). -/
theorem psdFin_quad_zero_implies_mulVec_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsPSDFin M) {v : ι → ℝ}
    (hv : (∑ p : ι, ∑ q : ι, v p * M p q * v q) = 0) (r : ι) :
    (∑ q : ι, M r q * v q) = 0 := by
  have hsym : ∀ p q : ι, M q p = M p q := fun p q => by
    have := congrFun (congrFun hM.1 p) q
    simpa using this
  let s : ℝ := ∑ q : ι, M r q * v q
  by_contra hs
  -- Perturb `v` along `e_r` by `t : ℝ`: `(v + t e_r)^T M (v + t e_r) = 2 t s + t^2 M r r ≥ 0`.
  have hquad_t : ∀ t : ℝ, 0 ≤ 2 * t * s + t ^ 2 * M r r := by
    intro t
    let w : ι → ℝ := fun p => v p + if p = r then t else 0
    have hnn := hM.2 w
    have hexp :
        (∑ p : ι, ∑ q : ι, w p * M p q * w q) =
          (∑ p : ι, ∑ q : ι, v p * M p q * v q) +
          (∑ p : ι, ∑ q : ι, v p * M p q * (if q = r then t else 0)) +
          (∑ p : ι, ∑ q : ι, (if p = r then t else 0) * M p q * v q) +
          (∑ p : ι, ∑ q : ι, (if p = r then t else 0) * M p q * (if q = r then t else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by dsimp only [w]; ring
    have h1 : (∑ p : ι, ∑ q : ι, v p * M p q * (if q = r then t else 0)) = t * s := by
      have hinner : ∀ p : ι,
          (∑ q : ι, v p * M p q * (if q = r then t else 0)) = t * (M r p * v p) := by
        intro p
        rw [Finset.sum_eq_single r]
        · simp [hsym r p]; ring
        · intro q _ hqr; simp [hqr]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      simp_rw [hinner, ← Finset.mul_sum]
      rfl
    have h2 : (∑ p : ι, ∑ q : ι, (if p = r then t else 0) * M p q * v q) = t * s := by
      rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte, s]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      · intro p _ hpr; simp [hpr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have h3 :
        (∑ p : ι, ∑ q : ι, (if p = r then t else 0) * M p q * (if q = r then t else 0)) =
          t ^ 2 * M r r := by
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single r]
        · simp; ring
        · intro q _ hqr; simp [hqr]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · intro p _ hpr; simp [hpr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hexp, hv, h1, h2, h3] at hnn
    linarith
  -- Choose `t = -s / (M r r + 1)` (valid since `M r r ≥ 0`, so `M r r + 1 > 0`).
  have hMrr : 0 ≤ M r r := by
    have h1 := hM.2 (fun p => if p = r then 1 else 0)
    have hval : (∑ p : ι, ∑ q : ι, (if p = r then (1 : ℝ) else 0) * M p q *
        (if q = r then 1 else 0)) = M r r := by
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro q _ hqr; simp [hqr]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · intro p _ hpr; simp [hpr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    linarith
  have hd_pos : 0 < M r r + 1 := by linarith
  have hbad := hquad_t (-(s / (M r r + 1)))
  have hsimp :
      2 * (-(s / (M r r + 1))) * s + (-(s / (M r r + 1))) ^ 2 * M r r =
        -(s ^ 2 * (M r r + 2)) / (M r r + 1) ^ 2 := by
    have hd_ne : M r r + 1 ≠ 0 := ne_of_gt hd_pos
    field_simp [hd_ne]
    ring
  rw [hsimp] at hbad
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hnum : 0 < s ^ 2 * (M r r + 2) := mul_pos hs2 (by linarith)
  have hden : 0 < (M r r + 1) ^ 2 := sq_pos_of_pos hd_pos
  have hneg : -(s ^ 2 * (M r r + 2)) / (M r r + 1) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
  linarith

/-- If `M` is PSD and its diagonal entry `M p₀ p₀ = 0`, then the entire row and column `p₀`
    of `M` vanish identically. -/
theorem psdFin_diag_zero_implies_row_col_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsPSDFin M) {p₀ : ι} (hdiag : M p₀ p₀ = 0) (r : ι) :
    M r p₀ = 0 ∧ M p₀ r = 0 := by
  let e : ι → ℝ := fun p => if p = p₀ then 1 else 0
  have he : (∑ p : ι, ∑ q : ι, e p * M p q * e q) = 0 := by
    rw [Finset.sum_eq_single p₀]
    · rw [Finset.sum_eq_single p₀]
      · simp [e, hdiag]
      · intro q _ hq; simp [e, hq]
      · intro h; exact absurd (Finset.mem_univ p₀) h
    · intro p _ hp; simp [e, hp]
    · intro h; exact absurd (Finset.mem_univ p₀) h
  have hcol := psdFin_quad_zero_implies_mulVec_zero hM he r
  have hcol' : (∑ q : ι, M r q * e q) = M r p₀ := by
    rw [Finset.sum_eq_single p₀]
    · simp [e]
    · intro q _ hq; simp [e, hq]
    · intro h; exact absurd (Finset.mem_univ p₀) h
  have hrp : M r p₀ = 0 := by linarith
  have hsym : M p₀ r = M r p₀ := by
    have := congrFun (congrFun hM.1 r) p₀
    simpa using this
  exact ⟨hrp, by rw [hsym, hrp]⟩

/-- Evaluation of a **Full Level-0 Even-SOS_8** quartic polynomial from its three
    `ℤ_2^E` parity blocks `(Q, P, N)`:
      `evalFullSOS8 Q P N α = m(α)^T Q m(α) + ∑_{a<b} α_a α_b (α^T P_{a,b} α) + ∑ N_{ijkl} α_i α_j α_k α_l`. -/
noncomputable def evalFullSOS8 {E : ℕ}
    (Q : Matrix (UpPair E) (UpPair E) ℝ)
    (P : StrictPair E → Matrix (Fin E) (Fin E) ℝ)
    (N : Fin E → Fin E → Fin E → Fin E → ℝ)
    (α : Fin E → ℝ) : ℝ :=
  (∑ p : UpPair E, ∑ q : UpPair E, (α p.1.1 * α p.1.2) * Q p q * (α q.1.1 * α q.1.2)) +
  (∑ ab : StrictPair E, α ab.1.1 * α ab.1.2 * quadFormR (P ab) α) +
  (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E, ∑ l : Fin E, N i j k l * α i * α j * α k * α l)

/-- **EXACT 3-LOOP PARITY-ZERO VANISHING THEOREM (All `E : ℕ`):**
    Suppose a full Level-0 Even-SOS_8 quartic `evalFullSOS8 Q P N` (with `Q` PSD,
    every `P ab` PSD, and `N ≥ 0` entrywise) vanishes on every nonnegative vector `α`
    supported on at most 2 coordinates. Then:
      1. The ENTIRE `|π| = 0` even Gram block vanishes identically: `∀ p q, Q p q = 0`.
      2. For EVERY pair `ab = (a, b)` (`a < b`), rows and columns `a` and `b` of `P ab`
         vanish identically:
           `∀ k, P ab a k = 0 ∧ P ab k a = 0 ∧ P ab b k = 0 ∧ P ab k b = 0`.
      3. Consequently, `evalFullSOS8 Q P N` equals its exact reduced `(E-2) × (E-2)`
         pair-block form with ZERO loss of generality! -/
theorem three_loop_parity_zero_vanishing_real {E : ℕ}
    (Q : Matrix (UpPair E) (UpPair E) ℝ)
    (P : StrictPair E → Matrix (Fin E) (Fin E) ℝ)
    (N : Fin E → Fin E → Fin E → Fin E → ℝ)
    (hQ : IsPSDFin Q)
    (hP : ∀ ab : StrictPair E, IsPSDR (P ab))
    (hN : ∀ i j k l : Fin E, 0 ≤ N i j k l)
    (hVanish2 : ∀ (i j : Fin E) (α : Fin E → ℝ),
      (∀ k, 0 ≤ α k) → (∀ k, k ≠ i → k ≠ j → α k = 0) →
      evalFullSOS8 Q P N α = 0) :
    (∀ p q : UpPair E, Q p q = 0) ∧
    (∀ (ab : StrictPair E) (k : Fin E),
      P ab ab.1.1 k = 0 ∧ P ab k ab.1.1 = 0 ∧ P ab ab.1.2 k = 0 ∧ P ab k ab.1.2 = 0) ∧
    (∀ α : Fin E → ℝ,
      evalFullSOS8 Q P N α =
        (∑ ab : StrictPair E, α ab.1.1 * α ab.1.2 *
          (∑ i : Fin E, ∑ j : Fin E,
            (if i = ab.1.1 ∨ i = ab.1.2 ∨ j = ab.1.1 ∨ j = ab.1.2 then 0
             else α i * P ab i j * α j))) +
        (∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E, ∑ l : Fin E,
          N i j k l * α i * α j * α k * α l)) := by
  -- Helper: on any nonnegative `α` where `evalFullSOS8 Q P N α = 0`, each of the 3 blocks is 0!
  have hblocks_zero : ∀ {α : Fin E → ℝ}, (∀ k, 0 ≤ α k) → evalFullSOS8 Q P N α = 0 →
      (∑ p : UpPair E, ∑ q : UpPair E, (α p.1.1 * α p.1.2) * Q p q * (α q.1.1 * α q.1.2)) = 0 ∧
      (∀ ab : StrictPair E, α ab.1.1 * α ab.1.2 * quadFormR (P ab) α = 0) := by
    intro α hα h0
    have hQ_nn : 0 ≤ ∑ p : UpPair E, ∑ q : UpPair E,
        (α p.1.1 * α p.1.2) * Q p q * (α q.1.1 * α q.1.2) :=
      hQ.2 (fun p => α p.1.1 * α p.1.2)
    have hP_term_nn : ∀ ab : StrictPair E, 0 ≤ α ab.1.1 * α ab.1.2 * quadFormR (P ab) α := fun ab =>
      mul_nonneg (mul_nonneg (hα ab.1.1) (hα ab.1.2)) ((hP ab).2 α)
    have hP_nn : 0 ≤ ∑ ab : StrictPair E, α ab.1.1 * α ab.1.2 * quadFormR (P ab) α :=
      Finset.sum_nonneg fun ab _ => hP_term_nn ab
    have hN_nn : 0 ≤ ∑ i : Fin E, ∑ j : Fin E, ∑ k : Fin E, ∑ l : Fin E,
        N i j k l * α i * α j * α k * α l :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => by
          have := hN i j k l; have hi := hα i; have hj := hα j; have hk := hα k; have hl := hα l
          positivity
    unfold evalFullSOS8 at h0
    have hQ0 : (∑ p : UpPair E, ∑ q : UpPair E,
        (α p.1.1 * α p.1.2) * Q p q * (α q.1.1 * α q.1.2)) = 0 := by linarith
    have hPsum0 : (∑ ab : StrictPair E, α ab.1.1 * α ab.1.2 * quadFormR (P ab) α) = 0 := by linarith
    refine ⟨hQ0, fun ab => ?_⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun ab' _ => hP_term_nn ab')).mp hPsum0 ab (Finset.mem_univ ab)
  -- Step 1: Every diagonal entry `Q p₀ p₀` with `p₀ = (i, i)` is zero (test `α = e_i`).
  have hQ_diag_eq : ∀ i : Fin E, Q ⟨(i, i), le_refl i⟩ ⟨(i, i), le_refl i⟩ = 0 := by
    intro i
    let e : Fin E → ℝ := fun k => if k = i then 1 else 0
    have he_nn : ∀ k, 0 ≤ e k := fun k => by dsimp only [e]; split_ifs <;> norm_num
    have he_supp : ∀ k, k ≠ i → k ≠ i → e k = 0 := fun k hki _ => by simp [e, hki]
    have hQ0 := (hblocks_zero he_nn (hVanish2 i i e he_nn he_supp)).1
    let p₀ : UpPair E := ⟨(i, i), le_refl i⟩
    have hm : ∀ p : UpPair E, e p.1.1 * e p.1.2 = if p = p₀ then 1 else 0 := by
      intro p
      by_cases hp : p = p₀
      · subst hp; simp [e, p₀]
      · have hne : p.1.1 ≠ i ∨ p.1.2 ≠ i := by
          by_contra h
          push_neg at h
          apply hp
          exact Subtype.ext (Prod.ext h.1 h.2)
        rcases hne with h1 | h2
        · simp [e, hp, h1]
        · simp [e, hp, h2]
    have hval : (∑ p : UpPair E, ∑ q : UpPair E, (e p.1.1 * e p.1.2) * Q p q * (e q.1.1 * e q.1.2)) =
        Q p₀ p₀ := by
      simp_rw [hm]
      rw [Finset.sum_eq_single p₀]
      · rw [Finset.sum_eq_single p₀]
        · simp
        · intro q _ hq; simp [hq]
        · intro h; exact absurd (Finset.mem_univ p₀) h
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ p₀) h
    linarith
  have hQ_row_eq : ∀ (i : Fin E) (r : UpPair E),
      Q r ⟨(i, i), le_refl i⟩ = 0 ∧ Q ⟨(i, i), le_refl i⟩ r = 0 :=
    fun i r => psdFin_diag_zero_implies_row_col_zero hQ (hQ_diag_eq i) r
  -- Step 2: Every off-diagonal pair `p₀ = (a, b)` with `a < b` ALSO has `Q p₀ p₀ = 0`
  -- AND `P (a, b)` vanishes on rows/columns `a` and `b`!
  have hQ_diag_strict : ∀ ab : StrictPair E,
      Q ⟨ab.1, le_of_lt ab.2⟩ ⟨ab.1, le_of_lt ab.2⟩ = 0 := by
    intro ab
    let a := ab.1.1; let b := ab.1.2
    have hab : a < b := ab.2
    have hab_ne : a ≠ b := ne_of_lt hab
    let α : Fin E → ℝ := fun k => if k = a ∨ k = b then 1 else 0
    have hα_nn : ∀ k, 0 ≤ α k := fun k => by dsimp only [α]; split_ifs <;> norm_num
    have hα_supp : ∀ k, k ≠ a → k ≠ b → α k = 0 := fun k hka hkb => by simp [α, hka, hkb]
    have hQ0 := (hblocks_zero hα_nn (hVanish2 a b α hα_nn hα_supp)).1
    let p₀ : UpPair E := ⟨(a, b), le_of_lt hab⟩
    let pa : UpPair E := ⟨(a, a), le_refl a⟩
    let pb : UpPair E := ⟨(b, b), le_refl b⟩
    have hm_zero : ∀ p : UpPair E, p ≠ p₀ → p ≠ pa → p ≠ pb → α p.1.1 * α p.1.2 = 0 := by
      intro p h1 h2 h3
      by_cases hpa : p.1.1 = a ∨ p.1.1 = b
      · by_cases hpb : p.1.2 = a ∨ p.1.2 = b
        · rcases hpa with h1a | h1b <;> rcases hpb with h2a | h2b
          · exact absurd (Subtype.ext (Prod.ext h1a h2a)) h2
          · exact absurd (Subtype.ext (Prod.ext h1a h2b)) h1
          · have hle := p.2; rw [h1b, h2a] at hle; exact absurd hle (not_le_of_gt hab)
          · exact absurd (Subtype.ext (Prod.ext h1b h2b)) h3
        · push_neg at hpb; simp [α, hpb.1, hpb.2]
      · push_neg at hpa; simp [α, hpa.1, hpa.2]
    have hterm_zero : ∀ p q : UpPair E,
        (α p.1.1 * α p.1.2) * Q p q * (α q.1.1 * α q.1.2) =
          if p = p₀ ∧ q = p₀ then Q p₀ p₀ else 0 := by
      intro p q
      by_cases hp0 : p = p₀
      · subst hp0
        by_cases hq0 : q = p₀
        · subst hq0; simp [α, p₀]
        · by_cases hqa : q = pa
          · subst hqa; simp [pa, (hQ_row_eq a p₀).1, hq0]
          · by_cases hqb : q = pb
            · subst hqb; simp [pb, (hQ_row_eq b p₀).1, hq0]
            · simp [hm_zero q hq0 hqa hqb, hq0]
      · by_cases hpa : p = pa
        · subst hpa; simp [pa, (hQ_row_eq a q).2, hp0]
        · by_cases hpb : p = pb
          · subst hpb; simp [pb, (hQ_row_eq b q).2, hp0]
          · simp [hm_zero p hp0 hpa hpb, hp0]
    have hval : (∑ p : UpPair E, ∑ q : UpPair E,
        (α p.1.1 * α p.1.2) * Q p q * (α q.1.1 * α q.1.2)) = Q p₀ p₀ := by
      simp_rw [hterm_zero]
      rw [Finset.sum_eq_single p₀]
      · rw [Finset.sum_eq_single p₀]
        · simp
        · intro q _ hq; simp [hq]
        · intro h; exact absurd (Finset.mem_univ p₀) h
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ p₀) h
    linarith
  -- Therefore EVERY diagonal entry `Q p p = 0`, hence `Q p q = 0` for ALL `p, q`!
  have hQ_zero : ∀ p q : UpPair E, Q p q = 0 := by
    intro p q
    have hdiag : Q p p = 0 := by
      rcases lt_or_eq_of_le p.2 with hlt | heq
      · exact hQ_diag_strict ⟨p.1, hlt⟩
      · have hp_eq : p = ⟨(p.1.1, p.1.1), le_refl p.1.1⟩ := Subtype.ext (Prod.ext rfl heq.symm)
        rw [hp_eq]
        exact hQ_diag_eq p.1.1
    exact (psdFin_diag_zero_implies_row_col_zero hQ hdiag q).2
  -- Step 3: For every `ab = (a, b)` with `a < b`, test `u₁ = e_a + e_b` and `u₂ = 2 e_a + e_b`
  -- to get `P ab *ᵥ u₁ = 0` and `P ab *ᵥ u₂ = 0`, hence rows & cols `a, b` of `P ab` vanish!
  have hP_zero : ∀ (ab : StrictPair E) (k : Fin E),
      P ab ab.1.1 k = 0 ∧ P ab k ab.1.1 = 0 ∧ P ab ab.1.2 k = 0 ∧ P ab k ab.1.2 = 0 := by
    intro ab k
    let a := ab.1.1; let b := ab.1.2
    have hab : a < b := ab.2
    have hab_ne : a ≠ b := ne_of_lt hab
    have hba_ne : b ≠ a := hab_ne.symm
    have hP_fin : IsPSDFin (P ab) := hP ab
    have hsym : ∀ r s : Fin E, P ab s r = P ab r s := fun r s => by
      have := congrFun (congrFun (hP ab).1 r) s
      simpa using this
    let u1 : Fin E → ℝ := fun i => if i = a then 1 else if i = b then 1 else 0
    let u2 : Fin E → ℝ := fun i => if i = a then 2 else if i = b then 1 else 0
    have hu1_nn : ∀ i, 0 ≤ u1 i := fun i => by dsimp only [u1]; split_ifs <;> norm_num
    have hu2_nn : ∀ i, 0 ≤ u2 i := fun i => by dsimp only [u2]; split_ifs <;> norm_num
    have hu1_supp : ∀ i, i ≠ a → i ≠ b → u1 i = 0 := fun i ha hb => by simp [u1, ha, hb]
    have hu2_supp : ∀ i, i ≠ a → i ≠ b → u2 i = 0 := fun i ha hb => by simp [u2, ha, hb]
    have hq1_mul := (hblocks_zero hu1_nn (hVanish2 a b u1 hu1_nn hu1_supp)).2 ab
    have hq2_mul := (hblocks_zero hu2_nn (hVanish2 a b u2 hu2_nn hu2_supp)).2 ab
    have hu1_a : u1 a = 1 := by simp [u1]
    have hu1_b : u1 b = 1 := by simp [u1, hba_ne]
    have hu2_a : u2 a = 2 := by simp [u2]
    have hu2_b : u2 b = 1 := by simp [u2, hba_ne]
    have hq1 : quadFormR (P ab) u1 = 0 := by
      change u1 a * u1 b * quadFormR (P ab) u1 = 0 at hq1_mul
      rw [hu1_a, hu1_b] at hq1_mul
      linarith
    have hq2 : quadFormR (P ab) u2 = 0 := by
      change u2 a * u2 b * quadFormR (P ab) u2 = 0 at hq2_mul
      rw [hu2_a, hu2_b] at hq2_mul
      linarith
    have hmv1 := psdFin_quad_zero_implies_mulVec_zero hP_fin hq1 k
    have hmv2 := psdFin_quad_zero_implies_mulVec_zero hP_fin hq2 k
    have hsum_ab : ∀ (c1 c2 : ℝ) (u : Fin E → ℝ),
        (∀ i, u i = if i = a then c1 else if i = b then c2 else 0) →
        (∑ q : Fin E, P ab k q * u q) = c1 * P ab k a + c2 * P ab k b := by
      intro c1 c2 u hu
      have hsplit : ∀ q : Fin E, P ab k q * u q =
          (if q = a then c1 * P ab k a else 0) + (if q = b then c2 * P ab k b else 0) := by
        intro q
        rw [hu q]
        by_cases hqa : q = a
        · subst hqa; simp [hab_ne]; ring
        · by_cases hqb : q = b
          · subst hqb; simp [hba_ne]; ring
          · simp [hqa, hqb]
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have he1 : 1 * P ab k a + 1 * P ab k b = 0 := by
      rw [← hsum_ab 1 1 u1 (fun _ => rfl)]; exact hmv1
    have he2 : 2 * P ab k a + 1 * P ab k b = 0 := by
      rw [← hsum_ab 2 1 u2 (fun _ => rfl)]; exact hmv2
    have hka : P ab k a = 0 := by linarith
    have hkb : P ab k b = 0 := by linarith
    exact ⟨by rw [hsym k a, hka], hka, by rw [hsym k b, hkb], hkb⟩
  -- Step 4: Reduced-cone equality follows directly!
  refine ⟨hQ_zero, hP_zero, fun α => ?_⟩
  unfold evalFullSOS8
  have hQ_sum : (∑ p : UpPair E, ∑ q : UpPair E,
      (α p.1.1 * α p.1.2) * Q p q * (α q.1.1 * α q.1.2)) = 0 := by
    simp [hQ_zero]
  rw [hQ_sum, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun ab _ => ?_
  congr 1
  unfold quadFormR
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = ab.1.1 ∨ i = ab.1.2 ∨ j = ab.1.1 ∨ j = ab.1.2
  · simp only [h, ↓reduceIte]
    rcases h with rfl | rfl | rfl | rfl
    · rw [(hP_zero ab j).1]; ring
    · rw [(hP_zero ab j).2.2.1]; ring
    · rw [(hP_zero ab i).2.1]; ring
    · rw [(hP_zero ab i).2.2.2]; ring
  · simp [h]

/-- **3-Loop Symanzik 2-Coordinate Vanishing Lemma (All Signatures, Masses, and Graphs):**
    For ANY 3-loop Symanzik polynomial
      `F(α) = (∑ t ∈ T1, α t.1 * α t.2.1 * α t.2.2) * (∑ e, m2 e * α e)
              - ∑ s ∈ T2, c2 s * α s.1 * α s.2.1 * α s.2.2.1 * α s.2.2.2`
    where every 1-tree triple `t ∈ T1` has 3 distinct edges and every 2-tree quadruple
    `s ∈ T2` has 4 distinct edges, `F α = 0` on EVERY vector `α` supported on ≤ 2 coordinates! -/
theorem three_loop_symanzik_vanishes_on_two_coords {E : ℕ}
    (T1 : Finset (Fin E × Fin E × Fin E))
    (hT1 : ∀ t ∈ T1, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (T2 : Finset (Fin E × Fin E × Fin E × Fin E))
    (hT2 : ∀ s ∈ T2, s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2.1 ∧ s.2.1 ≠ s.2.2.1)
    (m2 : Fin E → ℝ) (c2 : (Fin E × Fin E × Fin E × Fin E) → ℝ)
    (i j : Fin E) (α : Fin E → ℝ)
    (hsupp : ∀ k, k ≠ i → k ≠ j → α k = 0) :
    ((∑ t ∈ T1, α t.1 * α t.2.1 * α t.2.2) * (∑ e : Fin E, m2 e * α e) -
      ∑ s ∈ T2, c2 s * α s.1 * α s.2.1 * α s.2.2.1 * α s.2.2.2) = 0 := by
  have htriple_zero : ∀ a b c : Fin E, a ≠ b → a ≠ c → b ≠ c → α a * α b * α c = 0 := by
    intro a b c hab hac hbc
    by_cases ha : a = i ∨ a = j
    · by_cases hb : b = i ∨ b = j
      · by_cases hc : c = i ∨ c = j
        · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
            first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
        · push_neg at hc; rw [hsupp c hc.1 hc.2]; ring
      · push_neg at hb; rw [hsupp b hb.1 hb.2]; ring
    · push_neg at ha; rw [hsupp a ha.1 ha.2]; ring
  have h1 : (∑ t ∈ T1, α t.1 * α t.2.1 * α t.2.2) = 0 :=
    Finset.sum_eq_zero fun t ht =>
      let ⟨h12, h13, h23⟩ := hT1 t ht
      htriple_zero t.1 t.2.1 t.2.2 h12 h13 h23
  have h2 : (∑ s ∈ T2, c2 s * α s.1 * α s.2.1 * α s.2.2.1 * α s.2.2.2) = 0 :=
    Finset.sum_eq_zero fun s hs => by
      let ⟨h12, h13, h23⟩ := hT2 s hs
      have h0 := htriple_zero s.1 s.2.1 s.2.2.1 h12 h13 h23
      calc c2 s * α s.1 * α s.2.1 * α s.2.2.1 * α s.2.2.2
          = c2 s * (α s.1 * α s.2.1 * α s.2.2.1) * α s.2.2.2 := by ring
        _ = 0 := by rw [h0]; ring
  rw [h1, h2]
  ring

end InertiaTwoMathlib
