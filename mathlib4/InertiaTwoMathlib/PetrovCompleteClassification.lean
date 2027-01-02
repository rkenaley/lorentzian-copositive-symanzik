/-
  InertiaTwoMathlib.PetrovCompleteClassification
  ==============================================
  Milestone 7B: Complete 6-Class 4D Spacetime Algebra (`Cl_{1,3}`) Petrov Weyl
  Curvature Copositivity Dichotomy & Universal 4-Bivector Sufficiency (`n_+ ≤ 3`)
  (0 `sorry`, 0 `native_decide`, standard axioms only).

  Extends `PetrovWeylCopositivity.lean` (Types N, III, and D Schwarzschild) to ALL 6 Petrov classes:
    1. `weyl_duality_antisymmetry`: Exact Hodge-duality anti-symmetry `Q_W(J u, J v) = -Q_W(u, v)`.
    2. `weylMat6_pos_inertia_le_three`: Determinant-free Axler-style subspace proof that
       `V_+ ∩ J(V_+) = {0}` in `ℝ^6` forces `n_+(M_W) ≤ 3` for EVERY symmetric `(E, B)`.
    3. `weyl_all_petrov_four_bivector_sufficiency_real`: Universal 4-bivector (`O(N^4)`)
       sufficiency for ALL 6 Petrov classes across ALL `N` bivectors.
    4. `kerr_nut_petrov_type_D_exact_horn_H5`: Rotating Kerr & Taub-NUT black holes
       (`Ψ_2 = α + i β ≠ 0`) realize `|Ψ_2| • H_5 ∈ C_5 \ SPN_5` via exact duality rotation.
    5. `petrov_type_I_general_exact_horn_H5`: Algebraically general Type I (`λ1, λ2 > 0`)
       realizes `H_5 ∈ C_5 \ SPN_5`.
    6. `petrov_type_II_radiating_bh_exact_horn_H5`: Radiating black-hole Type II (`μ > 0, A ∈ ℝ`)
       realizes `H_5 ∈ C_5 \ SPN_5`.
-/

import InertiaTwoMathlib.PetrovWeylCopositivity

open scoped Matrix BigOperators

namespace InertiaTwoMathlib

/-- Hodge-duality complex structure `J(e, b) = (-b, e)` on 6D spacetime bivectors. -/
def bivDual (u : Bivector4D) : Bivector4D := (fun a => -u.2 a, u.1)

/-- **Exact Hodge-Duality Anti-Symmetry of the 4D Weyl Bilinear Form:**
    For EVERY `3 × 3` matrices `E, B`, `Q_W(J u, J v) = - Q_W(u, v)`! -/
theorem weyl_duality_antisymmetry (E B : Matrix (Fin 3) (Fin 3) ℝ) (u v : Bivector4D) :
    weylBilin E B (bivDual u) (bivDual v) = -weylBilin E B u v := by
  unfold weylBilin bivDual
  simp only [neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib]
  ring

/-- Pack a 6D spacetime bivector `(e, b) : Bivector4D` into a vector in `Fin 6 → ℝ`. -/
def bivToVec6 (u : Bivector4D) : Fin 6 → ℝ :=
  fun k => if h : k.1 < 3 then u.1 ⟨k.1, h⟩ else u.2 ⟨k.1 - 3, by omega⟩

/-- Unpack a vector `x : Fin 6 → ℝ` into a 6D spacetime bivector `(e, b)`. -/
def vec6ToBiv (x : Fin 6 → ℝ) : Bivector4D :=
  (fun a => x ⟨a.1, by omega⟩, fun a => x ⟨a.1 + 3, by omega⟩)

/-- Canonical `6 × 6` real symmetric matrix `M_W = [[E, -B], [-B, -E]]` representing
    `weylBilin E B` on `Fin 6 → ℝ`. -/
def weylMat6 (E B : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun p q =>
    if hp : p.1 < 3 then
      if hq : q.1 < 3 then E ⟨p.1, hp⟩ ⟨q.1, hq⟩
      else -B ⟨p.1, hp⟩ ⟨q.1 - 3, by omega⟩
    else
      if hq : q.1 < 3 then -B ⟨p.1 - 3, by omega⟩ ⟨q.1, hq⟩
      else -E ⟨p.1 - 3, by omega⟩ ⟨q.1 - 3, by omega⟩

theorem weylMat6_isHermitian {E B : Matrix (Fin 3) (Fin 3) ℝ}
    (hE : E.IsHermitian) (hB : B.IsHermitian) : (weylMat6 E B).IsHermitian := by
  ext p q
  simp only [weylMat6, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  have hEij : ∀ a c, E c a = E a c := fun a c => by
    have := congrFun (congrFun hE a) c; simpa using this
  have hBij : ∀ a c, B c a = B a c := fun a c => by
    have := congrFun (congrFun hB a) c; simpa using this
  split_ifs with hq hp hp'
  · exact hEij _ _
  · exact congrArg Neg.neg (hBij _ _)
  · exact congrArg Neg.neg (hBij _ _)
  · exact congrArg Neg.neg (hEij _ _)

private lemma sum_fin6_split (f : Fin 6 → ℝ) :
    (∑ p : Fin 6, f p) =
      (∑ a : Fin 3, f ⟨a.1, by omega⟩) + (∑ a : Fin 3, f ⟨a.1 + 3, by omega⟩) := by
  simp only [Fin.sum_univ_six, Fin.sum_univ_three]
  change f 0 + f 1 + f 2 + f 3 + f 4 + f 5 = (f 0 + f 1 + f 2) + (f 3 + f 4 + f 5)
  ring

private theorem weylMat6_bilin_eq (E B : Matrix (Fin 3) (Fin 3) ℝ) (u v : Bivector4D) :
    (∑ p : Fin 6, ∑ q : Fin 6, bivToVec6 u p * weylMat6 E B p q * bivToVec6 v q) =
      weylBilin E B u v := by
  rw [sum_fin6_split]
  simp_rw [sum_fin6_split]
  have h00 : ∀ a c : Fin 3,
      bivToVec6 u ⟨a.1, by omega⟩ * weylMat6 E B ⟨a.1, by omega⟩ ⟨c.1, by omega⟩ *
        bivToVec6 v ⟨c.1, by omega⟩ = u.1 a * E a c * v.1 c := fun a c => by
    have ha : a.1 < 3 := a.2
    have hc : c.1 < 3 := c.2
    simp [bivToVec6, weylMat6, ha, hc]
  have h01 : ∀ a c : Fin 3,
      bivToVec6 u ⟨a.1, by omega⟩ * weylMat6 E B ⟨a.1, by omega⟩ ⟨c.1 + 3, by omega⟩ *
        bivToVec6 v ⟨c.1 + 3, by omega⟩ = -(u.1 a * B a c * v.2 c) := fun a c => by
    have ha : a.1 < 3 := a.2
    have hc : ¬ (c.1 + 3 < 3) := by omega
    simp only [bivToVec6, weylMat6, Matrix.of_apply, ha, hc, ↓reduceDIte, Nat.add_sub_cancel,
      Fin.eta]
    ring
  have h10 : ∀ a c : Fin 3,
      bivToVec6 u ⟨a.1 + 3, by omega⟩ * weylMat6 E B ⟨a.1 + 3, by omega⟩ ⟨c.1, by omega⟩ *
        bivToVec6 v ⟨c.1, by omega⟩ = -(u.2 a * B a c * v.1 c) := fun a c => by
    have ha : ¬ (a.1 + 3 < 3) := by omega
    have hc : c.1 < 3 := c.2
    simp only [bivToVec6, weylMat6, Matrix.of_apply, ha, hc, ↓reduceDIte, Nat.add_sub_cancel,
      Fin.eta]
    ring
  have h11 : ∀ a c : Fin 3,
      bivToVec6 u ⟨a.1 + 3, by omega⟩ * weylMat6 E B ⟨a.1 + 3, by omega⟩ ⟨c.1 + 3, by omega⟩ *
        bivToVec6 v ⟨c.1 + 3, by omega⟩ = -(u.2 a * E a c * v.2 c) := fun a c => by
    have ha : ¬ (a.1 + 3 < 3) := by omega
    have hc : ¬ (c.1 + 3 < 3) := by omega
    simp only [bivToVec6, weylMat6, Matrix.of_apply, ha, hc, ↓reduceDIte, Nat.add_sub_cancel,
      Fin.eta]
    ring
  simp_rw [Finset.sum_add_distrib, h00, h01, h10, h11, Finset.sum_neg_distrib]
  unfold weylBilin
  ring

private theorem weylMat6_quad_eq (E B : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 6 → ℝ) :
    quadFormR (weylMat6 E B) x = weylBilin E B (vec6ToBiv x) (vec6ToBiv x) := by
  unfold quadFormR
  have hx : bivToVec6 (vec6ToBiv x) = x := by
    ext k; fin_cases k <;> simp [bivToVec6, vec6ToBiv]
  rw [← hx]
  exact weylMat6_bilin_eq E B (vec6ToBiv x) (vec6ToBiv x)

/-- Linear Hodge-duality operator `J6 : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ)` with `J6^2 = -I`. -/
private def J6Lin : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun x := bivToVec6 (bivDual (vec6ToBiv x))
  map_add' x y := by
    ext k
    dsimp only [bivToVec6, bivDual, vec6ToBiv, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext k
    dsimp only [bivToVec6, bivDual, vec6ToBiv, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private theorem J6Lin_sq (x : Fin 6 → ℝ) : J6Lin (J6Lin x) = -x := by
  ext k
  fin_cases k
  · change -x 0 = -x 0; rfl
  · change -x 1 = -x 1; rfl
  · change -x 2 = -x 2; rfl
  · change -x 3 = -x 3; rfl
  · change -x 4 = -x 4; rfl
  · change -x 5 = -x 5; rfl

private theorem J6Lin_injective : Function.Injective J6Lin := by
  intro x y h
  have h2 : -x = -y := by rw [← J6Lin_sq x, ← J6Lin_sq y, h]
  exact neg_injective h2

private theorem quadFormR_weylMat6_J6 (E B : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 6 → ℝ) :
    quadFormR (weylMat6 E B) (J6Lin x) = -quadFormR (weylMat6 E B) x := by
  rw [weylMat6_quad_eq, weylMat6_quad_eq]
  have h1 : vec6ToBiv (J6Lin x) = bivDual (vec6ToBiv x) := by
    ext a
    · fin_cases a <;> rfl
    · fin_cases a <;> rfl
  rw [h1]
  exact weyl_duality_antisymmetry E B (vec6ToBiv x) (vec6ToBiv x)

/-- Opaque bilinear expansion of `dotProduct (∑ k, a k • e k) (∑ l, b l • e l)` for plain
    vectors `e : Fin 6 → Fin 6 → ℝ` (avoids `EuclideanSpace` coercion unfolding in `whnf`). -/
private theorem dotProduct_sum_smul_fin6 (e : Fin 6 → Fin 6 → ℝ) (a b : Fin 6 → ℝ) :
    dotProduct (∑ k : Fin 6, a k • e k) (∑ l : Fin 6, b l • e l) =
      ∑ k : Fin 6, ∑ l : Fin 6, (a k * b l) * dotProduct (e k) (e l) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc (∑ i : Fin 6, (∑ k : Fin 6, a k * e k i) * (∑ l : Fin 6, b l * e l i))
      = ∑ i : Fin 6, ∑ k : Fin 6, ∑ l : Fin 6, a k * e k i * (b l * e l i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
    _ = ∑ k : Fin 6, ∑ i : Fin 6, ∑ l : Fin 6, a k * e k i * (b l * e l i) := Finset.sum_comm
    _ = ∑ k : Fin 6, ∑ l : Fin 6, ∑ i : Fin 6, a k * e k i * (b l * e l i) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k : Fin 6, ∑ l : Fin 6, (a k * b l) * (∑ i : Fin 6, e k i * e l i) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring

/-- **Abstract Axler-Style Determinant-Free Subspace Inertia Cap (`n_+(M) ≤ 3`):**
    For ANY `6 × 6` real symmetric matrix `M` and ANY injective linear operator `J` on `ℝ^6`
    flipping the sign of `quadFormR M`, the positive eigenspace `V_+` satisfies
    `V_+ ∩ J(V_+) = {0}`, forcing `2 · dim V_+ ≤ 6`, hence `PosInertiaLeK hM 3`! -/
private theorem pos_inertia_le_three_of_anti_symm
    {M : Matrix (Fin 6) (Fin 6) ℝ} (hM : M.IsHermitian)
    (J : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ)) (hJ_inj : Function.Injective J)
    (hJ_anti : ∀ x : Fin 6 → ℝ, quadFormR M (J x) = -quadFormR M x) :
    PosInertiaLeK hM 3 := by
  classical
  let P : Finset (Fin 6) := Finset.univ.filter (fun k : Fin 6 => 0 < hM.eigenvalues k)
  let e : Fin 6 → (Fin 6 → ℝ) := fun k => (hM.eigenvectorBasis k : Fin 6 → ℝ)
  let Vp : Submodule ℝ (Fin 6 → ℝ) := Submodule.span ℝ (e '' (P : Set (Fin 6)))
  have he_li : LinearIndependent ℝ e := by
    have hli := hM.eigenvectorBasis.toBasis.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg i
    apply hli g
    ext j
    have hj := congrFun hg j
    simpa [e] using hj
  have hVp_range : Vp = Submodule.span ℝ (Set.range (fun p : P => e p.1)) := by
    have hrange : Set.range (fun p : P => e p.1) = e '' (P : Set (Fin 6)) := by
      ext y; simp
    rw [hrange]
  have hfin_Vp : Module.finrank ℝ Vp = P.card := by
    have hli_sub : LinearIndependent ℝ (fun p : P => e p.1) :=
      he_li.comp (fun p : P => p.1) Subtype.val_injective
    rw [hVp_range, finrank_span_eq_card hli_sub, Fintype.card_coe]
  have hVp_pos : ∀ x ∈ Vp, x ≠ 0 → 0 < quadFormR M x := by
    intro x hx hxne
    rw [hVp_range, mem_span_range_iff_exists_fun] at hx
    rcases hx with ⟨cp, rfl⟩
    let c : Fin 6 → ℝ := fun k => if hk : k ∈ P then cp ⟨k, hk⟩ else 0
    have hc_zero_off : ∀ k : Fin 6, k ∉ P → c k = 0 := fun k hk => by simp [c, hk]
    have hsum_eq : (∑ p : P, cp p • e p.1) = ∑ k : Fin 6, c k • e k := by
      have h1 : (∑ p : P, cp p • e p.1) = ∑ k ∈ P, c k • e k := by
        rw [← Finset.sum_coe_sort P (fun k => c k • e k)]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp [c, p.2]
      rw [h1]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 6 => k ∈ P)]
      have h2 : (∑ k ∈ Finset.univ.filter (fun k : Fin 6 => k ∉ P), c k • e k) = 0 :=
        Finset.sum_eq_zero fun k hk => by simp [c, (Finset.mem_filter.mp hk).2]
      rw [h2, add_zero]
      refine Finset.sum_congr (by ext k; simp) fun _ _ => rfl
    have hM_mul : ∀ k : Fin 6, M.mulVec (e k) = hM.eigenvalues k • e k := fun k => by
      simpa [e] using hM.mulVec_eigenvectorBasis k
    have hquad_spec : quadFormR M (∑ k : Fin 6, c k • e k) =
        ∑ k : Fin 6, hM.eigenvalues k * (c k) ^ 2 := by
      have hqv : ∀ v : Fin 6 → ℝ, quadFormR M v = dotProduct v (M.mulVec v) := fun v => by
        simp only [quadFormR, dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hqv]
      have hMv : M.mulVec (∑ k : Fin 6, c k • e k) =
          ∑ k : Fin 6, (c k * hM.eigenvalues k) • e k := by
        change M.mulVecLin (∑ k : Fin 6, c k • e k) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, Matrix.mulVecLin_apply, hM_mul k, smul_smul]
      rw [hMv, dotProduct_sum_smul_fin6 e c (fun l => c l * hM.eigenvalues l)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · have hnorm : dotProduct (e k) (e k) = 1 := by
          have h1 := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal k k
          simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
          exact h1
        rw [hnorm]; ring
      · intro l _ hlk
        have horth : dotProduct (e k) (e l) = 0 := by
          have h1 := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal k l
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            if_neg (Ne.symm hlk)] at h1
          exact h1
        rw [horth]; ring
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hsum_eq, hquad_spec]
    have hex_nz : ∃ k : Fin 6, c k ≠ 0 := by
      by_contra hall; push_neg at hall
      apply hxne; rw [hsum_eq]; exact Finset.sum_eq_zero fun k _ => by simp [hall k]
    rcases hex_nz with ⟨k0, hk0⟩
    have hk0P : k0 ∈ P := by
      by_contra hnot; exact hk0 (hc_zero_off k0 hnot)
    have hterm_nn : ∀ k : Fin 6, 0 ≤ hM.eigenvalues k * (c k) ^ 2 := fun k => by
      by_cases hkP : k ∈ P
      · have hpos : 0 < hM.eigenvalues k := (Finset.mem_filter.mp hkP).2
        exact mul_nonneg (le_of_lt hpos) (sq_nonneg _)
      · rw [hc_zero_off k hkP]; simp
    have hterm_pos : 0 < hM.eigenvalues k0 * (c k0) ^ 2 :=
      mul_pos (Finset.mem_filter.mp hk0P).2 (sq_pos_of_ne_zero hk0)
    exact Finset.sum_pos' (fun k _ => hterm_nn k) ⟨k0, Finset.mem_univ k0, hterm_pos⟩
  have hdisj : Vp ⊓ Vp.map J = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    rcases hy with ⟨hy1, ⟨x, hx1, rfl⟩⟩
    by_contra hne
    have hxne : x ≠ 0 := fun h0 => hne (by simp [h0])
    have hpos1 : 0 < quadFormR M (J x) := hVp_pos (J x) hy1 hne
    have hpos2 : 0 < quadFormR M x := hVp_pos x hx1 hxne
    have hneg : quadFormR M (J x) = -quadFormR M x := hJ_anti x
    linarith only [hpos1, hpos2, hneg]
  have hfin_map : Module.finrank ℝ (Vp.map J) = Module.finrank ℝ Vp :=
    (Submodule.equivMapOfInjective J hJ_inj Vp).finrank_eq.symm
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq Vp (Vp.map J)
  rw [hdisj, finrank_bot, add_zero, hfin_map] at hadd
  have hle6 : Module.finrank ℝ (Vp ⊔ Vp.map J : Submodule ℝ (Fin 6 → ℝ)) ≤ 6 := by
    calc Module.finrank ℝ (Vp ⊔ Vp.map J : Submodule ℝ (Fin 6 → ℝ))
        ≤ Module.finrank ℝ (Fin 6 → ℝ) := Submodule.finrank_le _
      _ = 6 := by simp [Module.finrank_pi]
  change P.card ≤ 3
  omega

/-- **Axler-Style Determinant-Free Universal 4D Weyl Inertia Cap (`n_+(M_W) ≤ 3`):**
    Because `J6` is injective on `ℝ^6` and flips the sign of `quadFormR (weylMat6 E B)`,
    the positive eigenspace `V_+` satisfies `V_+ ∩ J6(V_+) = {0}`, forcing
    `2 · dim V_+ ≤ 6`, hence `n_+(M_W) ≤ 3` for EVERY symmetric `(E, B)` (ALL 6 Petrov types)! -/
theorem weylMat6_pos_inertia_le_three {E B : Matrix (Fin 3) (Fin 3) ℝ}
    (hE : E.IsHermitian) (hB : B.IsHermitian) :
    PosInertiaLeK (weylMat6_isHermitian hE hB) 3 :=
  pos_inertia_le_three_of_anti_symm (weylMat6_isHermitian hE hB) J6Lin J6Lin_injective
    (quadFormR_weylMat6_J6 E B)

/-- **UNIVERSAL 4D WEYL CURVATURE 4-BIVECTOR SUFFICIENCY THEOREM (ALL 6 PETROV TYPES!):**
    For EVERY 4D vacuum Weyl tensor `(E, B)` (`E = Eᵀ`, `B = Bᵀ`, covering ALL Petrov types
    O, N, III, D, II, and I) and EVERY `N ∈ ℕ` spacetime bivectors `bivs : Fin N → Bivector4D`:
      1. The `N × N` tidal Gram matrix `G = weylGramMatrix E B bivs` ALWAYS satisfies
         `HasInertiaKDecomp G 3` (`n_+(G) ≤ 3`).
      2. **Universal 4-Bivector Sufficiency (`O(N^4)`):** `G` is copositive IF AND ONLY IF
         every principal submatrix of order `s ≤ 4` (every 4-bivector tetrahedron!) is copositive! -/
theorem weyl_all_petrov_four_bivector_sufficiency_real {N : ℕ}
    {E B : Matrix (Fin 3) (Fin 3) ℝ} (hE : E.IsHermitian) (hB : B.IsHermitian)
    (bivs : Fin N → Bivector4D) :
    let G := weylGramMatrix E B bivs
    HasInertiaKDecomp G 3 ∧
    (IsCoposR G ↔
      ∀ (s : ℕ), s ≤ 4 → ∀ (f : Fin s ↪ Fin N), IsCoposR (principalSub f G)) := by
  intro G
  have hK6 := spectral_pos_inertia_le_k_decomp (weylMat6_isHermitian hE hB) 3
    (weylMat6_pos_inertia_le_three hE hB)
  rcases hK6 with ⟨u6, W6, hW6, hM6⟩
  let uN : Fin 3 → Fin N → ℝ := fun r i => ∑ p : Fin 6, bivToVec6 (bivs i) p * u6 r p
  let WN : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j => ∑ p : Fin 6, ∑ q : Fin 6, bivToVec6 (bivs i) p * W6 p q * bivToVec6 (bivs j) q
  have hWN_psd : IsPSDR WN := by
    refine ⟨?_, fun v => ?_⟩
    · ext i j
      simp only [WN, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have hWqp : W6 q p = W6 p q := by
        have := congrFun (congrFun hW6.1 p) q; simpa using this
      rw [hWqp]; ring
    · let x6 : Fin 6 → ℝ := fun p => ∑ i : Fin N, v i * bivToVec6 (bivs i) p
      have hq : quadFormR WN v = quadFormR W6 x6 := by
        unfold quadFormR
        simp only [WN, Matrix.of_apply, x6, Finset.mul_sum, Finset.sum_mul]
        trans (∑ p : Fin 6, ∑ q : Fin 6, ∑ i : Fin N, ∑ j : Fin N,
            v i * (bivToVec6 (bivs i) p * W6 p q * bivToVec6 (bivs j) q) * v j)
        · calc (∑ i : Fin N, ∑ j : Fin N, ∑ p : Fin 6, ∑ q : Fin 6,
                  v i * (bivToVec6 (bivs i) p * W6 p q * bivToVec6 (bivs j) q) * v j)
              = ∑ i : Fin N, ∑ p : Fin 6, ∑ j : Fin N, ∑ q : Fin 6,
                  v i * (bivToVec6 (bivs i) p * W6 p q * bivToVec6 (bivs j) q) * v j :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ p : Fin 6, ∑ i : Fin N, ∑ j : Fin N, ∑ q : Fin 6,
                  v i * (bivToVec6 (bivs i) p * W6 p q * bivToVec6 (bivs j) q) * v j :=
                  Finset.sum_comm
            _ = ∑ p : Fin 6, ∑ i : Fin N, ∑ q : Fin 6, ∑ j : Fin N,
                  v i * (bivToVec6 (bivs i) p * W6 p q * bivToVec6 (bivs j) q) * v j :=
                  Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ p : Fin 6, ∑ q : Fin 6, ∑ i : Fin N, ∑ j : Fin N,
                  v i * (bivToVec6 (bivs i) p * W6 p q * bivToVec6 (bivs j) q) * v j :=
                  Finset.sum_congr rfl fun p _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hq]; exact hW6.2 x6
  have hK3 : HasInertiaKDecomp G 3 := by
    refine ⟨uN, WN, hWN_psd, fun i j => ?_⟩
    simp only [G, weylGramMatrix, Matrix.of_apply]
    rw [← weylMat6_bilin_eq E B (bivs i) (bivs j)]
    have hsub : (∑ p : Fin 6, ∑ q : Fin 6,
        bivToVec6 (bivs i) p * weylMat6 E B p q * bivToVec6 (bivs j) q) =
      (∑ p : Fin 6, ∑ q : Fin 6, ∑ r : Fin 3,
        (bivToVec6 (bivs i) p * u6 r p) * (bivToVec6 (bivs j) q * u6 r q)) - WN i j := by
      simp only [WN, Matrix.of_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [hM6 p q, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hsub]
    congr 1
    calc (∑ p : Fin 6, ∑ q : Fin 6, ∑ r : Fin 3,
            (bivToVec6 (bivs i) p * u6 r p) * (bivToVec6 (bivs j) q * u6 r q))
        = ∑ p : Fin 6, ∑ r : Fin 3, ∑ q : Fin 6,
            (bivToVec6 (bivs i) p * u6 r p) * (bivToVec6 (bivs j) q * u6 r q) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ r : Fin 3, ∑ p : Fin 6, ∑ q : Fin 6,
            (bivToVec6 (bivs i) p * u6 r p) * (bivToVec6 (bivs j) q * u6 r q) :=
            Finset.sum_comm
      _ = ∑ r : Fin 3, uN r i * uN r j := by
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [uN, Finset.sum_mul]
            exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
  have hGH : G.IsHermitian := by
    ext i j
    simp only [G, weylGramMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [← weylMat6_bilin_eq, ← weylMat6_bilin_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hMqp : weylMat6 E B q p = weylMat6 E B p q := by
      have := congrFun (congrFun (weylMat6_isHermitian hE hB) p) q; simpa using this
    rw [hMqp]; ring
  exact ⟨hK3, copositive_iff_principal_submatrices_le_k_succ hGH hK3⟩

/-- Opaque algebraic helper for Kerr–NUT duality rotation. -/
private theorem kerr_bilin_rot (α β μ c s : ℝ)
    (hA : α * (c ^ 2 - s ^ 2) + 2 * β * c * s = μ)
    (hB : 2 * α * c * s - β * (c ^ 2 - s ^ 2) = 0)
    (u v : Bivector4D) :
    let rot : Bivector4D → Bivector4D := fun w =>
      (fun a => c * w.1 a + s * w.2 a, fun a => -s * w.1 a + c * w.2 a)
    weylBilin (schwarzschild_E α) (schwarzschild_E β) (rot u) (rot v) =
      weylBilin (schwarzschild_E μ) 0 u v := by
  intro rot
  simp only [weylBilin, Fin.sum_univ_three, schwarzschild_E, Matrix.zero_apply, Matrix.of_apply,
    rot, mul_zero, zero_mul, sub_zero, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  linear_combination
    (-(2 * u.1 0 * v.1 0) + u.1 1 * v.1 1 + u.1 2 * v.1 2 +
     2 * u.2 0 * v.2 0 - u.2 1 * v.2 1 - u.2 2 * v.2 2) * hA +
    (-(2 * u.1 0 * v.2 0) - 2 * u.2 0 * v.1 0 + u.1 1 * v.2 1 + u.2 1 * v.1 1 +
     u.1 2 * v.2 2 + u.2 2 * v.1 2) * hB

/-- **ROTATING KERR / TAUB-NUT PETROV TYPE D EXACT HORN-GAP THEOREM (`Ψ_2 = α + i β ≠ 0`):**
    For EVERY complex Type D tidal parameter `(α, β) ∈ ℝ²` with `α^2 + β^2 > 0`,
    an explicit duality rotation yields 5 explicit bivectors realizing `√(α^2 + β^2) • hornH5R ∈ C_5 \ SPN_5`! -/
theorem kerr_nut_petrov_type_D_exact_horn_H5 (α β : ℝ) (hne : 0 < α ^ 2 + β ^ 2) :
    let μ := Real.sqrt (α ^ 2 + β ^ 2)
    ∃ bivs : Fin 5 → Bivector4D,
      weylGramMatrix (schwarzschild_E α) (schwarzschild_E β) bivs = μ • hornH5R ∧
      IsCoposR (weylGramMatrix (schwarzschild_E α) (schwarzschild_E β) bivs) ∧
      ¬ IsSPNR (weylGramMatrix (schwarzschild_E α) (schwarzschild_E β) bivs) := by
  intro μ
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hne
  have hμ_sq : μ ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt (le_of_lt hne)
  have hα_le : -μ ≤ α ∧ α ≤ μ := by
    have hα2 : α ^ 2 ≤ μ ^ 2 := by nlinarith only [hμ_sq, sq_nonneg β]
    have hμ_nn : 0 ≤ μ := le_of_lt hμ_pos
    constructor <;> nlinarith only [hα2, hμ_nn]
  let c : ℝ := Real.sqrt ((μ + α) / (2 * μ))
  let sgn : ℝ := if 0 ≤ β then 1 else -1
  let s : ℝ := sgn * Real.sqrt ((μ - α) / (2 * μ))
  have hc_sq : c ^ 2 = (μ + α) / (2 * μ) :=
    Real.sq_sqrt (div_nonneg (by linarith only [hα_le.1]) (by linarith only [hμ_pos]))
  have hs_sq : s ^ 2 = (μ - α) / (2 * μ) := by
    have hsgn2 : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    dsimp only [s]
    rw [mul_pow, hsgn2, one_mul, Real.sq_sqrt (div_nonneg (by linarith only [hα_le.2]) (by linarith only [hμ_pos]))]
  have hcs_diff : c ^ 2 - s ^ 2 = α / μ := by
    rw [hc_sq, hs_sq]; field_simp [ne_of_gt hμ_pos]; ring
  have h2cs : 2 * c * s = β / μ := by
    have hprod_sq : (2 * c * s) ^ 2 = (β / μ) ^ 2 := by
      have h1 : (2 * c * s) ^ 2 = 4 * c ^ 2 * s ^ 2 := by ring
      rw [h1, hc_sq, hs_sq]
      field_simp [ne_of_gt hμ_pos]
      nlinarith only [hμ_sq]
    have hroot_nn : 0 ≤ Real.sqrt ((μ + α) / (2 * μ)) * Real.sqrt ((μ - α) / (2 * μ)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    by_cases hβ : 0 ≤ β
    · have hlhs_nn : 0 ≤ 2 * c * s := by
        dsimp only [c, s, sgn]; rw [if_pos hβ]; linarith only [hroot_nn]
      have hrhs_nn : 0 ≤ β / μ := div_nonneg hβ (le_of_lt hμ_pos)
      nlinarith only [hprod_sq, hlhs_nn, hrhs_nn]
    · push_neg at hβ
      have hlhs_np : 2 * c * s ≤ 0 := by
        dsimp only [c, s, sgn]; rw [if_neg (not_le_of_gt hβ)]; linarith only [hroot_nn]
      have hrhs_np : β / μ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_lt hβ) (le_of_lt hμ_pos)
      nlinarith only [hprod_sq, hlhs_np, hrhs_np]
  obtain ⟨bivs0, hG0, hCop0, hNotSPN0⟩ := schwarzschild_petrov_type_D_exact_horn_H5 μ hμ_pos
  let rot : Bivector4D → Bivector4D := fun u =>
    (fun a => c * u.1 a + s * u.2 a, fun a => -s * u.1 a + c * u.2 a)
  have hA : α * (c ^ 2 - s ^ 2) + 2 * β * c * s = μ := by
    have h1 : α * (c ^ 2 - s ^ 2) + β * (2 * c * s) = α * (α / μ) + β * (β / μ) := by
      rw [hcs_diff, h2cs]
    have h2 : α * (α / μ) + β * (β / μ) = μ := by
      field_simp [ne_of_gt hμ_pos]; nlinarith only [hμ_sq]
    linarith only [h1, h2]
  have hB : 2 * α * c * s - β * (c ^ 2 - s ^ 2) = 0 := by
    have h1 : α * (2 * c * s) - β * (c ^ 2 - s ^ 2) = α * (β / μ) - β * (α / μ) := by
      rw [hcs_diff, h2cs]
    have h2 : α * (β / μ) - β * (α / μ) = 0 := by field_simp [ne_of_gt hμ_pos]; ring
    linarith only [h1, h2]
  have hEq : weylGramMatrix (schwarzschild_E α) (schwarzschild_E β) (fun i => rot (bivs0 i)) =
      weylGramMatrix (schwarzschild_E μ) 0 bivs0 := by
    ext i j
    exact kerr_bilin_rot α β μ c s hA hB (bivs0 i) (bivs0 j)
  exact ⟨fun i => rot (bivs0 i), by rw [hEq, hG0], by rw [hEq]; exact hCop0, by rw [hEq]; exact hNotSPN0⟩

/-- Canonical algebraically general Petrov Type I electric tidal matrix
    `E = diag(-(l1 + l2), l1, l2)` (traceless, nondegenerate tidal axes, `B = 0`). -/
def petrovI_E (l1 l2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a c =>
    if a = c then
      match a.1 with
      | 0 => -(l1 + l2)
      | 1 => l1
      | _ => l2
    else 0

private theorem petrovI_bilin_rescale (l1 l2 s0 s1 s2 : ℝ)
    (h0' : (l1 + l2) * s0 ^ 2 = 2) (h1' : l1 * s1 ^ 2 = 1) (h2' : l2 * s2 ^ 2 = 1)
    (u v : Bivector4D) :
    let rescale : Bivector4D → Bivector4D := fun w =>
      (fun a => match a.1 with | 0 => s0 * w.1 0 | 1 => s1 * w.1 1 | _ => s2 * w.1 2,
       fun a => match a.1 with | 0 => s0 * w.2 0 | 1 => s1 * w.2 1 | _ => s2 * w.2 2)
    weylBilin (petrovI_E l1 l2) 0 (rescale u) (rescale v) =
      weylBilin (schwarzschild_E 1) 0 u v := by
  intro rescale
  simp only [weylBilin, Fin.sum_univ_three, petrovI_E, schwarzschild_E, Matrix.zero_apply,
    Matrix.of_apply, rescale, mul_zero, zero_mul, sub_zero, Fin.ext_iff,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  linear_combination
    (u.2 0 * v.2 0 - u.1 0 * v.1 0) * h0' +
    (u.1 1 * v.1 1 - u.2 1 * v.2 1) * h1' +
    (u.1 2 * v.1 2 - u.2 2 * v.2 2) * h2'

/-- **PETROV TYPE I (ALGEBRAICALLY GENERAL) EXACT HORN-GAP THEOREM (`n_+ = 3`):**
    For EVERY pair of positive principal tidal eigenvalues `l1 > 0, l2 > 0`,
    five explicit bivectors realize the exact unscaled Horn matrix `hornH5R ∈ C_5 \ SPN_5`! -/
theorem petrov_type_I_general_exact_horn_H5 (l1 l2 : ℝ) (h1 : 0 < l1) (h2 : 0 < l2) :
    ∃ bivs : Fin 5 → Bivector4D,
      weylGramMatrix (petrovI_E l1 l2) 0 bivs = hornH5R ∧
      IsCoposR (weylGramMatrix (petrovI_E l1 l2) 0 bivs) ∧
      ¬ IsSPNR (weylGramMatrix (petrovI_E l1 l2) 0 bivs) := by
  obtain ⟨bivs0, hG0, hCop0, hNotSPN0⟩ := schwarzschild_petrov_type_D_exact_horn_H5 1 (by norm_num)
  let s0 : ℝ := Real.sqrt (2 / (l1 + l2))
  let s1 : ℝ := Real.sqrt (1 / l1)
  let s2 : ℝ := Real.sqrt (1 / l2)
  have hs0 : s0 ^ 2 = 2 / (l1 + l2) := Real.sq_sqrt (by positivity)
  have hs1 : s1 ^ 2 = 1 / l1 := Real.sq_sqrt (by positivity)
  have hs2 : s2 ^ 2 = 1 / l2 := Real.sq_sqrt (by positivity)
  have h0' : (l1 + l2) * s0 ^ 2 = 2 := by rw [hs0]; field_simp [ne_of_gt (add_pos h1 h2)]
  have h1' : l1 * s1 ^ 2 = 1 := by rw [hs1]; field_simp [ne_of_gt h1]
  have h2' : l2 * s2 ^ 2 = 1 := by rw [hs2]; field_simp [ne_of_gt h2]
  let rescale : Bivector4D → Bivector4D := fun u =>
    (fun a => match a.1 with | 0 => s0 * u.1 0 | 1 => s1 * u.1 1 | _ => s2 * u.1 2,
     fun a => match a.1 with | 0 => s0 * u.2 0 | 1 => s1 * u.2 1 | _ => s2 * u.2 2)
  have hEq : weylGramMatrix (petrovI_E l1 l2) 0 (fun i => rescale (bivs0 i)) =
      weylGramMatrix (schwarzschild_E 1) 0 bivs0 := by
    ext i j
    exact petrovI_bilin_rescale l1 l2 s0 s1 s2 h0' h1' h2' (bivs0 i) (bivs0 j)
  rw [one_smul] at hG0
  exact ⟨fun i => rescale (bivs0 i), by rw [hEq, hG0], by rw [hEq]; exact hCop0, by rw [hEq]; exact hNotSPN0⟩

/-- Canonical Petrov Type II (radiating black hole, `Ψ_2 = μ > 0`, `Ψ_4 = A ∈ ℝ`)
    electric and magnetic Weyl matrices. -/
def petrovII_E (μ A : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a c =>
    if a = c then
      match a.1 with
      | 0 => -(2 * μ)
      | 1 => μ + A
      | _ => μ - A
    else 0

def petrovII_B (A : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a c =>
    if (a.1 = 1 ∧ c.1 = 2) ∨ (a.1 = 2 ∧ c.1 = 1) then A else 0

private theorem petrovII_bilin_diag (μ A r s0 ap am : ℝ)
    (h0' : μ * s0 ^ 2 = 1)
    (h1p : ap ^ 2 * ((μ + A) * (μ + r) ^ 2 + 2 * A ^ 2 * (μ + r) - (μ - A) * A ^ 2) = 1)
    (h1m : am ^ 2 * ((μ + A) * A ^ 2 - 2 * A ^ 2 * (μ + r) - (μ - A) * (μ + r) ^ 2) = -1)
    (h2p : am ^ 2 * ((μ - A) * (μ + r) ^ 2 + 2 * A ^ 2 * (μ + r) - (μ + A) * A ^ 2) = 1)
    (h2m : ap ^ 2 * ((μ - A) * A ^ 2 - 2 * A ^ 2 * (μ + r) - (μ + A) * (μ + r) ^ 2) = -1)
    (hcross : (μ + A) * (μ + r) * A - A * (μ + r) ^ 2 + A ^ 3 + (μ - A) * A * (μ + r) = 0)
    (hcross2 : (μ - A) * (μ + r) * A - A * (μ + r) ^ 2 + A ^ 3 + (μ + A) * A * (μ + r) = 0)
    (u v : Bivector4D) :
    let mapII : Bivector4D → Bivector4D := fun w =>
      (fun a => match a.1 with
        | 0 => s0 * w.1 0
        | 1 => ap * (μ + r) * w.1 1 + am * A * w.2 2
        | _ => am * (μ + r) * w.1 2 + ap * A * w.2 1,
       fun a => match a.1 with
        | 0 => s0 * w.2 0
        | 1 => -am * A * w.1 2 + ap * (μ + r) * w.2 1
        | _ => -ap * A * w.1 1 + am * (μ + r) * w.2 2)
    weylBilin (petrovII_E μ A) (petrovII_B A) (mapII u) (mapII v) =
      weylBilin (schwarzschild_E 1) 0 u v := by
  intro mapII
  simp only [weylBilin, Fin.sum_univ_three, petrovII_E, petrovII_B, schwarzschild_E,
    Matrix.zero_apply, Matrix.of_apply, mapII, mul_zero, zero_mul, sub_zero, Fin.ext_iff,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  have hb0 : -(s0 * u.1 0 * (2 * μ) * (s0 * v.1 0)) + s0 * u.2 0 * (2 * μ) * (s0 * v.2 0) =
      -(u.1 0 * 2 * v.1 0) + u.2 0 * 2 * v.2 0 := by
    linear_combination (2 * (u.2 0 * v.2 0 - u.1 0 * v.1 0)) * h0'
  have hb1 : (ap * (μ + r) * u.1 1 + am * A * u.2 2) * (μ + A) * (ap * (μ + r) * v.1 1 + am * A * v.2 2) -
      (-ap * A * u.1 1 + am * (μ + r) * u.2 2) * (μ - A) * (-ap * A * v.1 1 + am * (μ + r) * v.2 2) -
      (ap * (μ + r) * u.1 1 + am * A * u.2 2) * A * (-ap * A * v.1 1 + am * (μ + r) * v.2 2) -
      (-ap * A * u.1 1 + am * (μ + r) * u.2 2) * A * (ap * (μ + r) * v.1 1 + am * A * v.2 2) =
      u.1 1 * v.1 1 - u.2 2 * v.2 2 := by
    linear_combination (u.1 1 * v.1 1) * h1p + (u.2 2 * v.2 2) * h1m +
      (ap * am * (u.1 1 * v.2 2 + u.2 2 * v.1 1)) * hcross
  have hb2 : (am * (μ + r) * u.1 2 + ap * A * u.2 1) * (μ - A) * (am * (μ + r) * v.1 2 + ap * A * v.2 1) -
      (-am * A * u.1 2 + ap * (μ + r) * u.2 1) * (μ + A) * (-am * A * v.1 2 + ap * (μ + r) * v.2 1) -
      (am * (μ + r) * u.1 2 + ap * A * u.2 1) * A * (-am * A * v.1 2 + ap * (μ + r) * v.2 1) -
      (-am * A * u.1 2 + ap * (μ + r) * u.2 1) * A * (am * (μ + r) * v.1 2 + ap * A * v.2 1) =
      u.1 2 * v.1 2 - u.2 1 * v.2 1 := by
    linear_combination (u.1 2 * v.1 2) * h2p + (u.2 1 * v.2 1) * h2m +
      (am * ap * (u.1 2 * v.2 1 + u.2 1 * v.1 2)) * hcross2
  linear_combination hb0 + hb1 + hb2

/-- Opaque algebraic identities for Petrov Type II eigenvector eigenvalues (avoids `let r := √...`). -/
private theorem petrovII_eig_ids (μ A r : ℝ) (hr_sq : r ^ 2 = μ ^ 2 + A ^ 2) :
    ((μ + A) * (μ + r) ^ 2 + 2 * A ^ 2 * (μ + r) - (μ - A) * A ^ 2 = 2 * r * (r + μ) * (r + A)) ∧
    ((μ + A) * A ^ 2 - 2 * A ^ 2 * (μ + r) - (μ - A) * (μ + r) ^ 2 = -(2 * r * (r + μ) * (r - A))) ∧
    ((μ - A) * (μ + r) ^ 2 + 2 * A ^ 2 * (μ + r) - (μ + A) * A ^ 2 = 2 * r * (r + μ) * (r - A)) ∧
    ((μ - A) * A ^ 2 - 2 * A ^ 2 * (μ + r) - (μ + A) * (μ + r) ^ 2 = -(2 * r * (r + μ) * (r + A))) ∧
    ((μ + A) * (μ + r) * A - A * (μ + r) ^ 2 + A ^ 3 + (μ - A) * A * (μ + r) = 0) ∧
    ((μ - A) * (μ + r) * A - A * (μ + r) ^ 2 + A ^ 3 + (μ + A) * A * (μ + r) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -(2 * r + μ + A) * hr_sq
  · linear_combination (2 * r + μ - A) * hr_sq
  · linear_combination -(2 * r + μ - A) * hr_sq
  · linear_combination (2 * r + μ + A) * hr_sq
  · linear_combination -A * hr_sq
  · linear_combination -A * hr_sq

/-- **PETROV TYPE II (RADIATING BLACK HOLE) EXACT HORN-GAP THEOREM (`n_+ = 3`):**
    For EVERY Coulomb tidal scale `μ > 0` and EVERY gravitational wave amplitude `A ∈ ℝ`,
    five explicit bivectors in the Petrov Type II field `(petrovII_E μ A, petrovII_B A)`
    realize the exact Horn matrix `hornH5R ∈ C_5 \ SPN_5`! -/
theorem petrov_type_II_radiating_bh_exact_horn_H5 (μ A : ℝ) (hμ : 0 < μ) :
    ∃ bivs : Fin 5 → Bivector4D,
      weylGramMatrix (petrovII_E μ A) (petrovII_B A) bivs = hornH5R ∧
      IsCoposR (weylGramMatrix (petrovII_E μ A) (petrovII_B A) bivs) ∧
      ¬ IsSPNR (weylGramMatrix (petrovII_E μ A) (petrovII_B A) bivs) := by
  obtain ⟨bivs0, hG0, hCop0, hNotSPN0⟩ := schwarzschild_petrov_type_D_exact_horn_H5 1 (by norm_num)
  let r : ℝ := Real.sqrt (μ ^ 2 + A ^ 2)
  have hr_sq : r ^ 2 = μ ^ 2 + A ^ 2 := Real.sq_sqrt (by positivity)
  have hr_gt_abs : |A| < r := by
    have h1 : A ^ 2 < r ^ 2 := by nlinarith only [hr_sq, sq_pos_of_pos hμ]
    have h2 : 0 ≤ r := Real.sqrt_nonneg _
    rw [← sq_abs A] at h1
    nlinarith only [h1, h2, abs_nonneg A]
  have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg A) hr_gt_abs
  have hrp_pos : 0 < r + A := by linarith only [neg_abs_le A, hr_gt_abs]
  have hrm_pos : 0 < r - A := by linarith only [le_abs_self A, hr_gt_abs]
  let Nr : ℝ := 2 * r * (r + μ)
  have hNr_pos : 0 < Nr := by positivity
  let s0 : ℝ := Real.sqrt (1 / μ)
  let ap : ℝ := Real.sqrt (1 / (Nr * (r + A)))
  let am : ℝ := Real.sqrt (1 / (Nr * (r - A)))
  have hs0_sq : s0 ^ 2 = 1 / μ := Real.sq_sqrt (by positivity)
  have hap_sq : ap ^ 2 = 1 / (Nr * (r + A)) := Real.sq_sqrt (by positivity)
  have ham_sq : am ^ 2 = 1 / (Nr * (r - A)) := Real.sq_sqrt (by positivity)
  have hids := petrovII_eig_ids μ A r hr_sq
  have h0' : μ * s0 ^ 2 = 1 := by rw [hs0_sq]; field_simp [ne_of_gt hμ]
  have h1p : ap ^ 2 * ((μ + A) * (μ + r) ^ 2 + 2 * A ^ 2 * (μ + r) - (μ - A) * A ^ 2) = 1 := by
    rw [hids.1, hap_sq]; dsimp only [Nr]; field_simp [ne_of_gt hNr_pos, ne_of_gt hrp_pos, ne_of_gt hr_pos, ne_of_gt (add_pos hr_pos hμ)]
  have h1m : am ^ 2 * ((μ + A) * A ^ 2 - 2 * A ^ 2 * (μ + r) - (μ - A) * (μ + r) ^ 2) = -1 := by
    rw [hids.2.1, ham_sq]; dsimp only [Nr]; field_simp [ne_of_gt hNr_pos, ne_of_gt hrm_pos, ne_of_gt hr_pos, ne_of_gt (add_pos hr_pos hμ)]
  have h2p : am ^ 2 * ((μ - A) * (μ + r) ^ 2 + 2 * A ^ 2 * (μ + r) - (μ + A) * A ^ 2) = 1 := by
    rw [hids.2.2.1, ham_sq]; dsimp only [Nr]; field_simp [ne_of_gt hNr_pos, ne_of_gt hrm_pos, ne_of_gt hr_pos, ne_of_gt (add_pos hr_pos hμ)]
  have h2m : ap ^ 2 * ((μ - A) * A ^ 2 - 2 * A ^ 2 * (μ + r) - (μ + A) * (μ + r) ^ 2) = -1 := by
    rw [hids.2.2.2.1, hap_sq]; dsimp only [Nr]; field_simp [ne_of_gt hNr_pos, ne_of_gt hrp_pos, ne_of_gt hr_pos, ne_of_gt (add_pos hr_pos hμ)]
  let mapII : Bivector4D → Bivector4D := fun w =>
    (fun a => match a.1 with
      | 0 => s0 * w.1 0
      | 1 => ap * (μ + r) * w.1 1 + am * A * w.2 2
      | _ => am * (μ + r) * w.1 2 + ap * A * w.2 1,
     fun a => match a.1 with
      | 0 => s0 * w.2 0
      | 1 => -am * A * w.1 2 + ap * (μ + r) * w.2 1
      | _ => -ap * A * w.1 1 + am * (μ + r) * w.2 2)
  have hEq : weylGramMatrix (petrovII_E μ A) (petrovII_B A) (fun i => mapII (bivs0 i)) =
      weylGramMatrix (schwarzschild_E 1) 0 bivs0 := by
    ext i j
    exact petrovII_bilin_diag μ A r s0 ap am h0' h1p h1m h2p h2m hids.2.2.2.2.1 hids.2.2.2.2.2 (bivs0 i) (bivs0 j)
  rw [one_smul] at hG0
  exact ⟨fun i => mapII (bivs0 i), by rw [hEq, hG0], by rw [hEq]; exact hCop0, by rw [hEq]; exact hNotSPN0⟩

end InertiaTwoMathlib
