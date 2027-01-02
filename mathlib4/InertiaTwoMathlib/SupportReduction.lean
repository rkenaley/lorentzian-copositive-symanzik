/-
  InertiaTwoMathlib.SupportReduction
  ==================================
  Milestone 4A: Universal Support <= n_+(Y) + 1 Theorem & 1-Loop Triangle-Sufficiency
  Corollary in Mathlib4 (0 `sorry`, 0 `native_decide`, standard axioms only).

  Core Theorems:
    1. `pos_inertia_nonpos_on_high_dim_tangent`:
       Axler-style determinant-free linear-map kernel lemma: for any real symmetric
       `N × N` matrix `Y` with `n_+(Y) ≤ k` (`PosInertiaLeK hY k`) and any face
       `f : Fin s ↪ Fin N` with `k + 1 < s`, there exists a nonzero tangent vector
       `v : Fin s → ℝ` (`∑ i, v i = 0`) with `quadFormR (principalSub f Y) v ≤ 0`.

    2. `simplex_min_attained_on_support_le_posInertia_succ`:
       For EVERY `N ≥ 1`, EVERY `k ∈ ℕ`, and EVERY symmetric `Y` with `n_+(Y) ≤ k`,
       the global minimum of `a^T Y a` over `stdSimplex ℝ (Fin N)` is attained at a
       vector `a*` with `|supp(a*)| ≤ k + 1`.

    3. `copositive_iff_principal_submatrices_le_posInertia_succ`:
       For EVERY `N, k ∈ ℕ` and symmetric `Y` with `n_+(Y) ≤ k`:
         `IsCoposR Y ↔ ∀ (s : ℕ), s ≤ k + 1 → ∀ (f : Fin s ↪ Fin N), IsCoposR (principalSub f Y)`.
       Hence copositivity for any fixed positive inertia `n_+(Y) ≤ k` is decidable in
       `O(N^{k+1})` time (sharpening the complexity contrast with Chen–Xia 2026 at `n_- = 2`).

    4. `lorentzian_1loop_triangle_sufficiency_real`:
       **1-Loop Triangle-Sufficiency Theorem (QFT):**
       For EVERY `N, d ∈ ℕ`, all dual momenta `(t, s) : Fin N → ℝ^{1,d}`, and all real
       masses `m : Fin N → ℝ`, the 1-loop `N`-point Symanzik matrix `Y` is copositive
       if and only if every `s × s` principal submatrix with `s ≤ 3` (every bubble and
       triangle subdiagram!) is copositive. No isolated `N ≥ 4` (box, pentagon, ...)
       leading anomalous threshold can bound the Euclidean convergence region.
-/

import InertiaTwoMathlib.ZeroDiagAndRigidity
import Mathlib.LinearAlgebra.Dimension.Finrank

open scoped Matrix BigOperators

namespace InertiaTwoMathlib

/-- Positive inertia at most `k`: at most `k` strictly positive real eigenvalues. -/
def PosInertiaLeK {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) (k : ℕ) : Prop :=
  (Finset.univ.filter (fun r : Fin N => 0 < hM.eigenvalues r)).card ≤ k

/-- General rank-`k`-minus-PSD decomposition `M = ∑ r < k, u_r u_r^T - W` (`W` PSD). -/
def HasInertiaKDecomp {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (k : ℕ) : Prop :=
  ∃ (u : Fin k → Fin N → ℝ) (W : Matrix (Fin N) (Fin N) ℝ),
    IsPSDR W ∧ ∀ i j, M i j = (∑ r : Fin k, u r i * u r j) - W i j

/-- `HasInertiaTwoDecomp M` directly implies `HasInertiaKDecomp M 2`. -/
theorem hasInertiaTwoDecomp_to_K {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (h2 : HasInertiaTwoDecomp M) : HasInertiaKDecomp M 2 := by
  rcases h2 with ⟨x, y, W, hW, hM⟩
  refine ⟨fun r => if r.1 = 0 then x else y, W, hW, fun i j => ?_⟩
  rw [Fin.sum_univ_two, hM i j]
  simp

/-- Spectral bridge for arbitrary `k`: `PosInertiaLeK hM k → HasInertiaKDecomp M k`. -/
theorem spectral_pos_inertia_le_k_decomp {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (k : ℕ) (hk : PosInertiaLeK hM k) :
    HasInertiaKDecomp M k := by
  classical
  let U : Matrix (Fin N) (Fin N) ℝ := hM.eigenvectorUnitary
  let S : Finset (Fin N) := Finset.univ.filter (fun r : Fin N => 0 < hM.eigenvalues r)
  let W : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j => ∑ r ∈ Sᶜ, (-hM.eigenvalues r) * U i r * U j r
  have hW_sym : W.IsHermitian := by
    ext i j
    simp only [W, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hW_psd : IsPSDR W := by
    refine ⟨hW_sym, fun v => ?_⟩
    have hq : quadFormR W v =
        ∑ r ∈ Sᶜ, (-hM.eigenvalues r) * (∑ i : Fin N, v i * U i r) ^ 2 := by
      unfold quadFormR
      simp only [W, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        ∑ j : Fin N, ∑ i : Fin N, ∑ r ∈ Sᶜ, v i * ((-hM.eigenvalues r) * U i r * U j r) * v j
          = ∑ j : Fin N, ∑ r ∈ Sᶜ, ∑ i : Fin N, v i * ((-hM.eigenvalues r) * U i r * U j r) * v j :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ r ∈ Sᶜ, ∑ j : Fin N, ∑ i : Fin N, v i * ((-hM.eigenvalues r) * U i r * U j r) * v j :=
              Finset.sum_comm
        _ = ∑ r ∈ Sᶜ, ∑ j : Fin N, ∑ i : Fin N,
              (-hM.eigenvalues r) * (v i * U i r * (v j * U j r)) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun i _ => by ring
    rw [hq]
    refine Finset.sum_nonneg fun r hr => ?_
    have hr_le : hM.eigenvalues r ≤ 0 := by
      have hnot : r ∉ S := Finset.mem_compl.mp hr
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact hnot
    exact mul_nonneg (neg_nonneg.mpr hr_le) (sq_nonneg _)
  -- Enumerate `S` via `S.equivFin : S ≃ Fin S.card` and pad up to `Fin k` with zeros!
  let eS : S ≃ Fin S.card := S.equivFin
  let u : Fin k → Fin N → ℝ := fun r i =>
    if hr : r.1 < S.card then
      let idx := (eS.symm ⟨r.1, hr⟩).1
      Real.sqrt (hM.eigenvalues idx) * U i idx
    else 0
  refine ⟨u, W, hW_psd, fun i j => ?_⟩
  have hsplit : M i j = (∑ r ∈ S, hM.eigenvalues r * U i r * U j r) - W i j := by
    rw [hermitian_entry_spectral_sum hM i j]
    have hcomp := (Finset.sum_add_sum_compl S
      (fun r : Fin N => hM.eigenvalues r * U i r * U j r)).symm
    rw [hcomp]
    simp only [W, Matrix.of_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hsplit]
  congr 1
  -- Show `∑ r ∈ S, λ_r U_{ir} U_{jr} = ∑ r : Fin k, u r i * u r j`
  have hsum_k :
      (∑ r : Fin k, u r i * u r j) =
        ∑ r : Fin S.card,
          let idx := (eS.symm r).1
          hM.eigenvalues idx * U i idx * U j idx := by
    have hfilt : (∑ r : Fin k, u r i * u r j) =
        ∑ r ∈ (Finset.univ : Finset (Fin k)).filter (fun r => r.1 < S.card), u r i * u r j := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hne : ¬ r.1 < S.card := not_lt.mpr hnot
      simp [u, hne]
    rw [hfilt]
    refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ => ⟨⟨b.1, lt_of_lt_of_le b.2 hk⟩, by simp [b.2], Fin.ext rfl⟩)
      fun r hr => ?_
    have hlt : r.1 < S.card := (Finset.mem_filter.mp hr).2
    simp only [u, hlt, ↓reduceDIte]
    have hpos : 0 < hM.eigenvalues (eS.symm ⟨r.1, hlt⟩).1 :=
      (Finset.mem_filter.mp (eS.symm ⟨r.1, hlt⟩).2).2
    have hsq := Real.mul_self_sqrt (le_of_lt hpos)
    calc
      Real.sqrt (hM.eigenvalues (eS.symm ⟨r.1, hlt⟩).1) * U i (eS.symm ⟨r.1, hlt⟩).1 *
          (Real.sqrt (hM.eigenvalues (eS.symm ⟨r.1, hlt⟩).1) * U j (eS.symm ⟨r.1, hlt⟩).1)
        = (Real.sqrt (hM.eigenvalues (eS.symm ⟨r.1, hlt⟩).1) *
           Real.sqrt (hM.eigenvalues (eS.symm ⟨r.1, hlt⟩).1)) *
          U i (eS.symm ⟨r.1, hlt⟩).1 * U j (eS.symm ⟨r.1, hlt⟩).1 := by ring
      _ = hM.eigenvalues (eS.symm ⟨r.1, hlt⟩).1 * U i (eS.symm ⟨r.1, hlt⟩).1 *
          U j (eS.symm ⟨r.1, hlt⟩).1 := by rw [hsq]
  rw [hsum_k]
  symm
  rw [← Finset.sum_attach S]
  exact Fintype.sum_equiv eS.symm _ _ (fun _ => rfl)

/-- Quadratic form expansion for `HasInertiaKDecomp M k`. -/
lemma quadFormR_inertia_k {N k : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    {u : Fin k → Fin N → ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j, M i j = (∑ r : Fin k, u r i * u r j) - W i j)
    (v : Fin N → ℝ) :
    quadFormR M v = (∑ r : Fin k, (∑ i : Fin N, v i * u r i) ^ 2) - quadFormR W v := by
  unfold quadFormR
  have h1 : (∑ i : Fin N, ∑ j : Fin N, v i * M i j * v j) =
      (∑ i : Fin N, ∑ j : Fin N, ∑ r : Fin k, (v i * u r i) * (v j * u r j)) -
      (∑ i : Fin N, ∑ j : Fin N, v i * W i j * v j) := by
    simp only [hM, mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [h1]
  congr 1
  calc
    (∑ i : Fin N, ∑ j : Fin N, ∑ r : Fin k, (v i * u r i) * (v j * u r j))
      = ∑ i : Fin N, ∑ r : Fin k, ∑ j : Fin N, (v i * u r i) * (v j * u r j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r : Fin k, ∑ i : Fin N, ∑ j : Fin N, (v i * u r i) * (v j * u r j) :=
          Finset.sum_comm
    _ = ∑ r : Fin k, (∑ i : Fin N, v i * u r i) ^ 2 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

/-- **Axler-Style Determinant-Free Kernel Lemma:**
    If `M` has `HasInertiaKDecomp M k` and `f : Fin s ↪ Fin N` has `k + 1 < s`,
    then there exists a nonzero vector `v : Fin s → ℝ` with `∑ i, v i = 0` and
    `quadFormR (principalSub f M) v ≤ 0`. -/
theorem pos_inertia_nonpos_on_high_dim_tangent {N s k : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hK : HasInertiaKDecomp M k)
    (f : Fin s ↪ Fin N) (hs : k + 1 < s) :
    ∃ v : Fin s → ℝ, v ≠ 0 ∧ (∑ i : Fin s, v i) = 0 ∧
      quadFormR (principalSub f M) v ≤ 0 := by
  rcases hK with ⟨u, W, hW, hM⟩
  -- Build the linear map `L : (Fin s → ℝ) →ₗ[ℝ] (ℝ × (Fin k → ℝ))`
  let L : (Fin s → ℝ) →ₗ[ℝ] (ℝ × (Fin k → ℝ)) :=
    { toFun := fun v => (∑ i : Fin s, v i, fun r => ∑ i : Fin s, v i * u r (f i))
      map_add' := fun v w => by
        ext
        · simp [Finset.sum_add_distrib]
        · simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext
        · simp [Finset.mul_sum]
        · simp [mul_assoc, Finset.mul_sum] }
  have hdim : Module.finrank ℝ (ℝ × (Fin k → ℝ)) < Module.finrank ℝ (Fin s → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Module.finrank_pi]
    simp only [Fintype.card_fin]
    omega
  have hnotinj : ¬ Function.Injective L := fun hinj =>
    not_le_of_gt hdim (LinearMap.finrank_le_finrank_of_injective hinj)
  have hne_bot : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    exact hnotinj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  rw [LinearMap.mem_ker] at hv_ker
  have hv_sum : (∑ i : Fin s, v i) = 0 := congrArg Prod.fst hv_ker
  have hv_orth : ∀ r : Fin k, (∑ i : Fin s, v i * u r (f i)) = 0 := fun r =>
    congrFun (congrArg Prod.snd hv_ker) r
  refine ⟨v, hv_ne, hv_sum, ?_⟩
  rw [← quadFormR_liftVec f M v, quadFormR_inertia_k hM (liftVec f v)]
  have hzero : ∀ r : Fin k, (∑ i : Fin N, liftVec f v i * u r i) = 0 := fun r => by
    rw [sum_liftVec_mul f v (u r)]
    exact hv_orth r
  simp only [hzero, sq, mul_zero, Finset.sum_const_zero, zero_sub]
  linarith [hW.2 (liftVec f v)]

/-- **Support ≤ `k + 1` Simplex-Minimum Theorem (All `N ≥ 1`, All `k ∈ ℕ`):**
    For EVERY symmetric `N × N` matrix `M` with `HasInertiaKDecomp M k` (in particular
    every `M` with `n_+(M) ≤ k`), the global minimum of `a^T M a` over the standard
    simplex `stdSimplex ℝ (Fin N)` is attained at a point `a*` with at most `k + 1`
    nonzero coordinates (`(Finset.univ.filter (fun i => a* i ≠ 0)).card ≤ k + 1`). -/
theorem simplex_min_attained_on_support_le_k_succ {N k : ℕ} [NeZero N]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) (hK : HasInertiaKDecomp M k) :
    ∃ a ∈ stdSimplex ℝ (Fin N),
      (∀ b ∈ stdSimplex ℝ (Fin N), quadFormR M a ≤ quadFormR M b) ∧
      (Finset.univ.filter (fun i : Fin N => a i ≠ 0)).card ≤ k + 1 := by
  classical
  -- Step 1: Existence of a global minimizer on the nonempty compact standard simplex.
  have hne : (stdSimplex ℝ (Fin N)).Nonempty := by
    let e0 : Fin N → ℝ := fun i => if i = 0 then 1 else 0
    refine ⟨e0, fun i => ?_, ?_⟩
    · dsimp [e0]; split_ifs <;> norm_num
    · simp [e0]
  have hcont : Continuous (fun x : Fin N → ℝ => quadFormR M x) := by
    unfold quadFormR
    refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      ((continuous_apply i).mul continuous_const).mul (continuous_apply j)
  obtain ⟨a0, ha0_mem, ha0_min⟩ :=
    (isCompact_stdSimplex (Fin N)).exists_isMinOn hne hcont.continuousOn
  let mStar : ℝ := quadFormR M a0
  -- Step 2: Pick a global minimizer `a` with MINIMAL support cardinality `s`.
  let P : ℕ → Prop := fun s =>
    ∃ a ∈ stdSimplex ℝ (Fin N), quadFormR M a = mStar ∧
      (Finset.univ.filter (fun i : Fin N => a i ≠ 0)).card = s
  have hPex : ∃ s, P s := ⟨_, a0, ha0_mem, rfl, rfl⟩
  let s : ℕ := Nat.find hPex
  obtain ⟨a, ha_mem, ha_val, ha_card⟩ := Nat.find_spec hPex
  have ha_global : ∀ b ∈ stdSimplex ℝ (Fin N), quadFormR M a ≤ quadFormR M b := by
    intro b hb
    rw [ha_val]
    exact ha0_min hb
  refine ⟨a, ha_mem, ha_global, ?_⟩
  -- Step 3: Suppose for contradiction that `k + 1 < s`.
  by_contra hgt
  push_neg at hgt
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => a i ≠ 0)
  have hScard : S.card = s := ha_card
  let eS : Fin s ≃ S := (S.equivFin.trans (finCongr hScard)).symm
  let f : Fin s ↪ Fin N := ⟨fun r => (eS r).1, fun r₁ r₂ h => eS.injective (Subtype.ext h)⟩
  have hf_mem : ∀ r : Fin s, f r ∈ S := fun r => (eS r).2
  have hf_pos : ∀ r : Fin s, 0 < a (f r) := fun r =>
    lt_of_le_of_ne (ha_mem.1 (f r)) (Ne.symm (Finset.mem_filter.mp (hf_mem r)).2)
  -- Extract nonzero tangent vector `v` on `S` with `w^T M w ≤ 0` (`w = liftVec f v`).
  have hgt_s : k + 1 < s := by rwa [← hScard]
  obtain ⟨v, hv_ne, hv_sum, hv_nonpos⟩ := pos_inertia_nonpos_on_high_dim_tangent hK f hgt_s
  let w : Fin N → ℝ := liftVec f v
  have hw_quad_le : quadFormR M w ≤ 0 := by
    simpa [w, quadFormR_liftVec f M v] using hv_nonpos
  have hw_sum : (∑ i : Fin N, w i) = 0 := by
    have h1 := sum_liftVec_mul f v (fun _ => (1 : ℝ))
    simp only [mul_one] at h1
    exact h1.trans hv_sum
  have hw_zero_off : ∀ i : Fin N, i ∉ S → w i = 0 := by
    intro i hi
    apply liftVec_apply_not_mem f v
    intro r hfr
    exact hi (hfr ▸ hf_mem r)
  -- Find small `δ > 0` so `a + t • w ∈ stdSimplex` for `|t| ≤ δ`.
  have hs_pos : 0 < s := by omega
  have hex_r0 : Nonempty (Fin s) := ⟨⟨0, hs_pos⟩⟩
  let ratios : Finset ℝ := Finset.univ.image (fun r : Fin s => a (f r) / (|v r| + 1))
  have hratios_ne : ratios.Nonempty := Finset.univ_nonempty.image _
  let δ : ℝ := ratios.min' hratios_ne
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
    exact div_pos (hf_pos r) (by linarith [abs_nonneg (v r)])
  have hmem_small : ∀ t : ℝ, |t| ≤ δ → (fun i => a i + t * w i) ∈ stdSimplex ℝ (Fin N) := by
    intro t ht
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hiS : i ∈ S
      · obtain ⟨r, hr⟩ : ∃ r : Fin s, f r = i := ⟨eS.symm ⟨i, hiS⟩, by simp [f]⟩
        subst hr
        have hδ_le : δ ≤ a (f r) / (|v r| + 1) :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
        have hden : 0 < |v r| + 1 := by linarith [abs_nonneg (v r)]
        have htv : |t| * (|v r| + 1) ≤ a (f r) :=
          (le_div_iff₀ hden).mp (le_trans ht hδ_le)
        have hwf : w (f r) = v r := liftVec_apply_mem f v r
        dsimp only
        rw [hwf]
        have habs : |t * v r| ≤ a (f r) := by
          rw [abs_mul]
          nlinarith [abs_nonneg t, abs_nonneg (v r)]
        linarith [neg_abs_le (t * v r)]
      · dsimp only
        rw [hw_zero_off i hiS, mul_zero, add_zero]
        exact ha_mem.1 i
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, mul_zero, add_zero]
      exact ha_mem.2
  -- First- and second-order optimality at `a` along `w`: forces `bilinFormR M a w = 0` AND `quadFormR M w = 0`!
  have hstep : ∀ t : ℝ, |t| ≤ δ → 0 ≤ 2 * t * bilinFormR M a w + t ^ 2 * quadFormR M w := by
    intro t ht
    have hge := ha_global _ (hmem_small t ht)
    have hexp : quadFormR M (fun i => a i + t * w i) =
        quadFormR M a + 2 * t * bilinFormR M a w + t ^ 2 * quadFormR M w := by
      have h1 := quadFormR_add hM a (fun i => t * w i)
      have h2 : bilinFormR M a (fun i => t * w i) = t * bilinFormR M a w := by
        unfold bilinFormR; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have h3 : quadFormR M (fun i => t * w i) = t ^ 2 * quadFormR M w := by
        unfold quadFormR; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, h3]; ring
    linarith
  have hplus := hstep δ (by rw [abs_of_pos hδ_pos])
  have hminus := hstep (-δ) (by rw [abs_neg, abs_of_pos hδ_pos])
  have hw_quad_ge : 0 ≤ quadFormR M w := by
    have hsum2 : 0 ≤ 2 * δ ^ 2 * quadFormR M w := by linarith
    have hpos2 : 0 < 2 * δ ^ 2 := by positivity
    nlinarith
  have hw_quad_zero : quadFormR M w = 0 := le_antisymm hw_quad_le hw_quad_ge
  have hbilin_zero : bilinFormR M a w = 0 := by
    rw [hw_quad_zero] at hplus hminus
    nlinarith [hδ_pos]
  -- Hence `quadFormR M (a + t * w) = mStar` for EVERY `t ∈ ℝ`!
  have hconst : ∀ t : ℝ, quadFormR M (fun i => a i + t * w i) = mStar := by
    intro t
    have h1 := quadFormR_add hM a (fun i => t * w i)
    have h2 : bilinFormR M a (fun i => t * w i) = t * bilinFormR M a w := by
      unfold bilinFormR; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h3 : quadFormR M (fun i => t * w i) = t ^ 2 * quadFormR M w := by
      unfold quadFormR; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, h3, hbilin_zero, hw_quad_zero, ha_val]; ring
  -- Since `v ≠ 0` and `∑ v = 0`, there is at least one `r` with `v r < 0`.
  have hneg_ex : ∃ r : Fin s, v r < 0 := by
    by_contra hall
    push_neg at hall
    have hv0 : ∀ r : Fin s, v r = 0 := fun r =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hall j)).mp hv_sum r (Finset.mem_univ r)
    exact hv_ne (funext hv0)
  let NegIdx : Finset (Fin s) := Finset.univ.filter (fun r => v r < 0)
  have hNeg_ne : NegIdx.Nonempty := by
    rcases hneg_ex with ⟨r, hr⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  let steps : Finset ℝ := NegIdx.image (fun r => a (f r) / (-v r))
  have hsteps_ne : steps.Nonempty := hNeg_ne.image _
  let t0 : ℝ := steps.min' hsteps_ne
  obtain ⟨r0, hr0_neg, hr0_eq⟩ : ∃ r0 ∈ NegIdx, a (f r0) / (-v r0) = t0 := by
    have hmem := Finset.min'_mem steps hsteps_ne
    rcases Finset.mem_image.mp hmem with ⟨r0, hr0, heq⟩
    exact ⟨r0, hr0, heq⟩
  have hr0_vneg : v r0 < 0 := (Finset.mem_filter.mp hr0_neg).2
  have ht0_pos : 0 < t0 := by
    rw [← hr0_eq]
    exact div_pos (hf_pos r0) (neg_pos.mpr hr0_vneg)
  -- Define `a' = a + t0 * w`: it lies in `stdSimplex`, achieves `mStar`, and has STRICTLY smaller support!
  let a' : Fin N → ℝ := fun i => a i + t0 * w i
  have ha'_mem : a' ∈ stdSimplex ℝ (Fin N) := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hiS : i ∈ S
      · obtain ⟨r, hr⟩ : ∃ r : Fin s, f r = i := ⟨eS.symm ⟨i, hiS⟩, by simp [f]⟩
        subst hr
        simp only [a', w, liftVec_apply_mem]
        by_cases hvr : v r < 0
        · have ht0_le : t0 ≤ a (f r) / (-v r) :=
            Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hvr⟩))
          have hmul : t0 * (-v r) ≤ a (f r) := (le_div_iff₀ (neg_pos.mpr hvr)).mp ht0_le
          linarith
        · push_neg at hvr
          have h1 : 0 ≤ t0 * v r := mul_nonneg (le_of_lt ht0_pos) hvr
          linarith [hf_pos r]
      · simp only [a', hw_zero_off i hiS, mul_zero, add_zero]
        exact ha_mem.1 i
    · simp only [a', Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, mul_zero, add_zero]
      exact ha_mem.2
  have ha'_zero_r0 : a' (f r0) = 0 := by
    simp only [a', w, liftVec_apply_mem]
    have hmul : t0 * (-v r0) = a (f r0) := by
      rw [← hr0_eq]
      exact div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hr0_vneg))
    linarith
  have hsub : (Finset.univ.filter (fun i : Fin N => a' i ≠ 0)) ⊂ S := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun i hi => ?_, fun heq => ?_⟩
    · by_contra hiS
      have ha0_i : a i = 0 := by
        by_contra hne_i
        exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩)
      have ha'_i : a' i = 0 := by simp [a', ha0_i, hw_zero_off i hiS]
      exact (Finset.mem_filter.mp hi).2 ha'_i
    · have hmem : f r0 ∈ Finset.univ.filter (fun i : Fin N => a' i ≠ 0) := by
        rw [heq]; exact hf_mem r0
      exact (Finset.mem_filter.mp hmem).2 ha'_zero_r0
  have hlt_card : (Finset.univ.filter (fun i : Fin N => a' i ≠ 0)).card < s := by
    rw [← hScard]
    exact Finset.card_lt_card hsub
  exact Nat.find_min hPex hlt_card ⟨a', ha'_mem, hconst t0, rfl⟩

/-- **Universal `O(N^{k+1})` Principal-Submatrix Copositivity Reduction (All `N, k ∈ ℕ`):**
    A symmetric matrix `M` with `HasInertiaKDecomp M k` is copositive if and only if
    every principal submatrix of size `s ≤ k + 1` is copositive. -/
theorem copositive_iff_principal_submatrices_le_k_succ {N k : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) (hK : HasInertiaKDecomp M k) :
    IsCoposR M ↔
      ∀ (s : ℕ), s ≤ k + 1 → ∀ (f : Fin s ↪ Fin N), IsCoposR (principalSub f M) := by
  constructor
  · intro hCop s _ f
    exact principalSub_copos f hCop
  · intro hSub
    refine ⟨hM, fun x hx => ?_⟩
    by_cases hN0 : N = 0
    · subst hN0; simp [quadFormR]
    · haveI : NeZero N := ⟨hN0⟩
      by_cases hsum0 : (∑ i : Fin N, x i) = 0
      · have hx0 : ∀ i : Fin N, x i = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hx j)).mp hsum0 i (Finset.mem_univ i)
        simp [quadFormR, hx0]
      · have hS_pos : 0 < ∑ i : Fin N, x i :=
          lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hx i) (Ne.symm hsum0)
        let Sx := ∑ i : Fin N, x i
        let b : Fin N → ℝ := fun i => x i / Sx
        have hb_mem : b ∈ stdSimplex ℝ (Fin N) :=
          ⟨fun i => div_nonneg (hx i) (le_of_lt hS_pos),
           by simp only [b, ← Finset.sum_div, Sx, div_self (ne_of_gt hS_pos)]⟩
        obtain ⟨a, ha_mem, ha_min, ha_supp⟩ := simplex_min_attained_on_support_le_k_succ hM hK
        -- Restrict `a` to its support `Supp` of size `s ≤ k + 1`!
        classical
        let Supp : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => a i ≠ 0)
        let s := Supp.card
        let eS : Fin s ≃ Supp := Supp.equivFin.symm
        let f : Fin s ↪ Fin N := ⟨fun r => (eS r).1, fun r₁ r₂ h => eS.injective (Subtype.ext h)⟩
        let u : Fin s → ℝ := fun r => a (f r)
        have hu_nn : ∀ r : Fin s, 0 ≤ u r := fun r => ha_mem.1 (f r)
        have ha_eq_lift : liftVec f u = a := by
          ext i
          by_cases hi : i ∈ Supp
          · obtain ⟨r, hr⟩ : ∃ r : Fin s, f r = i := ⟨eS.symm ⟨i, hi⟩, by simp [f]⟩
            subst hr
            simp [u, liftVec_apply_mem]
          · have ha0 : a i = 0 := by
              by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
            rw [ha0]
            apply liftVec_apply_not_mem f u
            intro r hfr
            exact hi (hfr ▸ (eS r).2)
        have ha_nonneg : 0 ≤ quadFormR M a := by
          rw [← ha_eq_lift, quadFormR_liftVec f M u]
          exact (hSub s ha_supp f).2 u hu_nn
        have hb_nonneg : 0 ≤ quadFormR M b := le_trans ha_nonneg (ha_min b hb_mem)
        have hscale : quadFormR M x = Sx ^ 2 * quadFormR M b := by
          unfold quadFormR
          simp only [b, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          field_simp [ne_of_gt hS_pos]; ring
        rw [hscale]
        exact mul_nonneg (sq_nonneg Sx) hb_nonneg

/-- **Spectral Form of the Principal-Submatrix Reduction:**
    If `n_+(M) ≤ k` (`PosInertiaLeK hM k`), then `M` is copositive iff every principal
    submatrix of order `≤ k + 1` is copositive. -/
theorem copositive_iff_principal_submatrices_le_posInertia_succ {N k : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) (hk : PosInertiaLeK hM k) :
    IsCoposR M ↔
      ∀ (s : ℕ), s ≤ k + 1 → ∀ (f : Fin s ↪ Fin N), IsCoposR (principalSub f M) :=
  copositive_iff_principal_submatrices_le_k_succ hM (spectral_pos_inertia_le_k_decomp hM k hk)

/-- **1-LOOP TRIANGLE-SUFFICIENCY THEOREM (Physical Perturbative QFT — All `N`, All `d`, All Masses):**
    A physical Lorentzian 1-loop `N`-point Symanzik matrix `Y = lorentzianSymanzikR d t X m`
    in `ℝ^{1,d}` is copositive (Euclidean / threshold-free) IF AND ONLY IF every
    bubble (`s = 2`) and triangle (`s = 3`) principal subdiagram is copositive!
    Consequently, no isolated `N ≥ 4` (box, pentagon, ...) leading anomalous threshold
    can bound the 1-loop Euclidean convergence region. -/
theorem lorentzian_1loop_triangle_sufficiency_real {N : ℕ} (d : ℕ)
    (t : Fin N → ℝ) (X : Fin N → Fin d → ℝ) (m : Fin N → ℝ) :
    IsCoposR (lorentzianSymanzikR d t X m) ↔
      ∀ (s : ℕ), s ≤ 3 → ∀ (f : Fin s ↪ Fin N),
        IsCoposR (principalSub f (lorentzianSymanzikR d t X m)) := by
  have hH : (lorentzianSymanzikR d t X m).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, lorentzianSymanzikR, Matrix.of_apply]
    have hsum : (∑ c : Fin d, (X j c - X i c) ^ 2) = ∑ c : Fin d, (X i c - X j c) ^ 2 :=
      Finset.sum_congr rfl fun c _ => by ring
    rw [hsum]; ring
  exact copositive_iff_principal_submatrices_le_k_succ hH
    (hasInertiaTwoDecomp_to_K (lorentzian_symanzik_has_inertia_two_decomp d t X m))

end InertiaTwoMathlib
