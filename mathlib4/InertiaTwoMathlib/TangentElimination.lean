import InertiaTwoMathlib.ZeroDiagAndRigidity

open scoped Matrix BigOperators

namespace InertiaTwoMathlib

--------------------------------------------------------------------------------
-- 4. Tangent-Case Elimination: Maximal Peel Unit Matrix Has Tight Cover or Zero-Kernel Edge
--------------------------------------------------------------------------------

/-- **Maximal-Peel Tight-Cover / Zero-Kernel Dichotomy:**
    Suppose `M` is unit-diagonal (`M i i = 1`), copositive, indefinite (`¬ IsPSDR M`),
    satisfies `HasInertiaTwoDecomp M`, and no positive diagonal perturbation `ε e_i e_i^T`
    can be subtracted while preserving copositivity.
    Then EITHER `M` has a zero-kernel tight edge (`M r s = -1 ∧ ∀ k, M r k + M s k = 0`),
    OR every vertex `i` has a tight 2-edge (`∀ i, ∃ j, M i j = -1`)! -/
theorem max_peel_unit_has_tight_or_zero_ker {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hcop : IsCoposR M) (h2 : HasInertiaTwoDecomp M) (hnotpsd : ¬ IsPSDR M)
    (hdiag : ∀ i, M i i = 1)
    (hmax : ∀ (i : Fin N) (ε : ℝ), 0 < ε →
      ¬ IsCoposR (M - Matrix.diagonal (fun k => if k = i then ε else 0))) :
    (∃ r s : Fin N, M r s = -1 ∧ ∀ k, M r k + M s k = 0) ∨
    (∀ i : Fin N, ∃ j : Fin N, M i j = -1) := by
  classical
  by_cases hzk : ∃ r s : Fin N, M r s = -1 ∧ ∀ k, M r k + M s k = 0
  · exact Or.inl hzk
  · right
    intro i₀
    by_contra hno_tight
    push_neg at hno_tight
    -- Step 1: Extract sequence `f n ∈ stdSimplex` with `quadFormR M (f n) < (1/(n+1)) * (f n i₀)^2`!
    have hseq : ∀ n : ℕ, ∃ v ∈ stdSimplex ℝ (Fin N),
        quadFormR M v < (1 / ((n : ℝ) + 1)) * (v i₀) ^ 2 := by
      intro n
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hnc := hmax i₀ ε hε
      have hsym' : (M - Matrix.diagonal (fun k => if k = i₀ then ε else 0)).IsHermitian := by
        refine hcop.1.sub ?_
        ext r s; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
        by_cases h : r = s <;> simp [h, eq_comm]
      have hex : ∃ w : Fin N → ℝ, (∀ k, 0 ≤ w k) ∧
          quadFormR (M - Matrix.diagonal (fun k => if k = i₀ then ε else 0)) w < 0 := by
        by_contra hall; push_neg at hall; exact hnc ⟨hsym', hall⟩
      rcases hex with ⟨w, hw_nn, hw_neg⟩
      have hS_pos : 0 < ∑ k, w k := by
        by_contra hle; push_neg at hle
        have hw0 : ∀ k, w k = 0 := fun k =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hw_nn r)).mp
            (le_antisymm hle (Finset.sum_nonneg fun r _ => hw_nn r)) k (Finset.mem_univ k)
        have : quadFormR (M - Matrix.diagonal (fun k => if k = i₀ then ε else 0)) w = 0 := by
          unfold quadFormR; simp [hw0]
        linarith
      let S := ∑ k, w k
      let v : Fin N → ℝ := fun k => w k / S
      have hv_mem : v ∈ stdSimplex ℝ (Fin N) :=
        ⟨fun k => div_nonneg (hw_nn k) (le_of_lt hS_pos), by simp only [v, ← Finset.sum_div, S, div_self (ne_of_gt hS_pos)]⟩
      have hv_neg : quadFormR (M - Matrix.diagonal (fun k => if k = i₀ then ε else 0)) v < 0 := by
        have hsc : quadFormR (M - Matrix.diagonal (fun k => if k = i₀ then ε else 0)) v =
            (1 / S ^ 2) * quadFormR (M - Matrix.diagonal (fun k => if k = i₀ then ε else 0)) w := by
          unfold quadFormR; simp only [v, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          field_simp [ne_of_gt hS_pos]; left; ring
        rw [hsc]; exact mul_neg_of_pos_of_neg (by positivity) hw_neg
      have hdiff : quadFormR (M - Matrix.diagonal (fun k => if k = i₀ then ε else 0)) v =
          quadFormR M v - ε * (v i₀) ^ 2 := by
        unfold quadFormR
        have hpt : ∀ r s : Fin N,
            v r * (M - Matrix.diagonal (fun k => if k = i₀ then ε else 0)) r s * v s =
            v r * M r s * v s - (if r = i₀ ∧ s = i₀ then ε * (v i₀) ^ 2 else 0) := fun r s => by
          simp only [Matrix.sub_apply]
          by_cases hr : r = i₀ <;> by_cases hs : s = i₀
          · subst hr; subst hs; simp; ring
          · subst hr; simp [Matrix.diagonal_apply_ne _ (Ne.symm hs), hs]
          · subst hs; simp [Matrix.diagonal_apply_ne _ hr, hr]
          · simp [hr, hs, Matrix.diagonal_apply]
        simp only [hpt, Finset.sum_sub_distrib]
        congr 1; simp [ite_and]
      exact ⟨v, hv_mem, by linarith⟩
    choose seq hseq_mem hseq_lt using hseq
    obtain ⟨a, ha_mem, φ, hφ_mono, hφ_tend⟩ := (isCompact_stdSimplex (Fin N)).tendsto_subseq hseq_mem
    -- Show `quadFormR M a = 0`
    have hq_cont : Continuous (fun x : Fin N → ℝ => quadFormR M x) := by
      unfold quadFormR
      refine continuous_finset_sum _ fun r _ => continuous_finset_sum _ fun s _ =>
        ((continuous_apply r).mul continuous_const).mul (continuous_apply s)
    have ha_zero : quadFormR M a = 0 := by
      have hge := hcop.2 a ha_mem.1
      have hle : quadFormR M a ≤ 0 := by
        have hl : Filter.Tendsto (fun n => quadFormR M (seq (φ n))) Filter.atTop (nhds (quadFormR M a)) :=
          (hq_cont.tendsto a).comp hφ_tend
        have hr : Filter.Tendsto (fun n : ℕ => (1 / ((φ n : ℝ) + 1))) Filter.atTop (nhds 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
        refine le_of_tendsto_of_tendsto hl hr (Filter.Eventually.of_forall fun n => ?_)
        have h1 := le_of_lt (hseq_lt (φ n))
        have hvi : seq (φ n) i₀ ≤ 1 := by
          have := Finset.single_le_sum (fun r _ => (hseq_mem (φ n)).1 r) (Finset.mem_univ i₀)
          linarith [(hseq_mem (φ n)).2]
        have hvi0 := (hseq_mem (φ n)).1 i₀
        have hsq : (seq (φ n) i₀) ^ 2 ≤ 1 := by
          have := mul_le_mul hvi hvi hvi0 zero_le_one; linarith
        have hpos : 0 ≤ 1 / ((φ n : ℝ) + 1) := by positivity
        have hmul : (1 / ((φ n : ℝ) + 1)) * (seq (φ n) i₀) ^ 2 ≤ 1 / ((φ n : ℝ) + 1) := by
          simpa using mul_le_mul_of_nonneg_left hsq hpos
        linarith
      exact le_antisymm hle hge
    -- Step 2: By `unit_copos_zero_is_rank1_tight`, `a` has a tight pair `(r₀, s₀)` in `S = supp(a)`,
    --         so `a i₀ = 0` (since `i₀` has no tight partner)!
    obtain ⟨σ, hσ_pm, hσ_M, ⟨r₀, hr₀_pos, hσr₀⟩, ⟨s₀, hs₀_pos, hσs₀⟩⟩ :=
      unit_copos_zero_is_rank1_tight hcop h2 hnotpsd hdiag ha_mem ha_zero
    have hr₀s₀ : M r₀ s₀ = -1 := by rw [hσ_M r₀ s₀ hr₀_pos hs₀_pos, hσr₀, hσs₀]; norm_num
    have hai₀_0 : a i₀ = 0 := by
      by_contra hne
      have hpos : 0 < a i₀ := lt_of_le_of_ne (ha_mem.1 i₀) (Ne.symm hne)
      rcases hσ_pm i₀ hpos with h1 | h1
      · exact hno_tight s₀ (by rw [hσ_M i₀ s₀ hpos hs₀_pos, h1, hσs₀]; norm_num)
      · exact hno_tight r₀ (by rw [hσ_M i₀ r₀ hpos hr₀_pos, h1, hσr₀]; norm_num)
    -- Step 3: First-order KKT at `a`: for EVERY `k`, `0 ≤ (M a)_k`, and at `i₀`, `(M a)_{i₀} = 0`!
    have hMa_ge : ∀ k : Fin N, 0 ≤ ∑ j, M k j * a j := by
      intro k
      by_contra hlt; push_neg at hlt
      let g := ∑ j, M k j * a j
      let t := -g
      have ht : 0 < t := by dsimp [t, g]; linarith
      have hnn : ∀ p, 0 ≤ a p + (if p = k then t else 0) := fun p => by split_ifs <;> linarith [ha_mem.1 p]
      have hq := hcop.2 _ hnn
      rw [quadFormR_add hcop.1 a (fun p => if p = k then t else 0), ha_zero, quadFormR_e1,
        hdiag k, bilinFormR_symm hcop.1, bilinFormR_e1_left] at hq
      have : 0 + 2 * (t * g) + t ^ 2 * 1 = -(g ^ 2) := by dsimp [t]; ring
      linarith [sq_pos_of_ne_zero (ne_of_lt hlt)]
    have hMai₀_0 : ∑ j, M i₀ j * a j = 0 := by
      have hge := hMa_ge i₀
      have hle : ∑ j, M i₀ j * a j ≤ 0 := by
        let b : ℕ → Fin N → ℝ := fun n k => if k = i₀ then 0 else seq (φ n) k
        have hb_tend : Filter.Tendsto b Filter.atTop (nhds a) := by
          rw [tendsto_pi_nhds]; intro k
          by_cases hk : k = i₀
          · subst hk; simp only [b, ↓reduceIte, hai₀_0]; exact tendsto_const_nhds
          · simp only [b, hk, ↓reduceIte]; exact (tendsto_pi_nhds.mp hφ_tend) k
        have hcont : Continuous (fun x : Fin N → ℝ => 2 * ∑ j, M i₀ j * x j) :=
          continuous_const.mul (continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j))
        have hl : Filter.Tendsto (fun n => 2 * ∑ j, M i₀ j * b n j) Filter.atTop
            (nhds (2 * ∑ j, M i₀ j * a j)) := (hcont.tendsto a).comp hb_tend
        have hr : Filter.Tendsto (fun n : ℕ => (1 / ((φ n : ℝ) + 1)) * seq (φ n) i₀) Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun n : ℕ => (1 / ((φ n : ℝ) + 1))) Filter.atTop (nhds 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
          have h2 : Filter.Tendsto (fun n => seq (φ n) i₀) Filter.atTop (nhds 0) := by
            rw [← hai₀_0]; exact (tendsto_pi_nhds.mp hφ_tend) i₀
          simpa using h1.mul h2
        have hstep : ∀ n : ℕ, 2 * ∑ j, M i₀ j * b n j ≤ (1 / ((φ n : ℝ) + 1)) * seq (φ n) i₀ := by
          intro n
          have ht_pos : 0 < seq (φ n) i₀ := by
            have h1 := hcop.2 (seq (φ n)) (hseq_mem (φ n)).1
            have h2 := hseq_lt (φ n)
            have hinv : 0 < 1 / ((φ n : ℝ) + 1) := by positivity
            have hsq : 0 < (seq (φ n) i₀) ^ 2 := pos_of_mul_pos_right (lt_of_le_of_lt h1 h2) (le_of_lt hinv)
            exact lt_of_le_of_ne ((hseq_mem (φ n)).1 i₀) fun h0 => by rw [← h0] at hsq; norm_num at hsq
          have hb_nn : ∀ k, 0 ≤ b n k := fun k => by dsimp [b]; split_ifs; exact le_rfl; exact (hseq_mem (φ n)).1 k
          have hqb := hcop.2 (b n) hb_nn
          have hsplit : seq (φ n) = fun k => b n k + (if k = i₀ then seq (φ n) i₀ else 0) := by
            ext k; dsimp [b]; by_cases hk : k = i₀
            · rw [hk]; simp
            · simp [hk]
          have hlt := hseq_lt (φ n)
          conv_lhs at hlt => rw [hsplit]
          rw [quadFormR_add hcop.1, quadFormR_e1, hdiag i₀, bilinFormR_symm hcop.1, bilinFormR_e1_left] at hlt
          have hprod : seq (φ n) i₀ * (2 * ∑ j, M i₀ j * b n j) ≤ seq (φ n) i₀ * ((1 / ((φ n : ℝ) + 1)) * seq (φ n) i₀) := by
            have hsq_nn : 0 ≤ (seq (φ n) i₀) ^ 2 := sq_nonneg _
            linarith
          exact le_of_mul_le_mul_left hprod ht_pos
        have h2le := le_of_tendsto_of_tendsto hl hr (Filter.Eventually.of_forall hstep)
        linarith
      exact le_antisymm hle hge
    -- Step 4: Define `Z := {k | ∑ j, M k j * a j = 0}`!
    -- Show: (a) `S ⊆ Z` and `i₀ ∈ Z`; (b) for EVERY `k ∈ Z`, `M r₀ k + M s₀ k = 0`!
    let Z : Finset (Fin N) := Finset.univ.filter (fun k => ∑ j, M k j * a j = 0)
    have hZ_sub : ∀ k : Fin N, k ∈ Z → M r₀ k + M s₀ k = 0 := by
      intro k hkZ
      have hMak : ∑ j, M k j * a j = 0 := (Finset.mem_filter.mp hkZ).2
      -- Express `∑ j, M k j * a j = ∑_{j ∈ S^+} a_j M_{kj} + ∑_{j ∈ S^-} a_j M_{kj}`!
      let Sp := Finset.univ.filter (fun j => 0 < a j ∧ σ j = 1)
      let Sm := Finset.univ.filter (fun j => 0 < a j ∧ σ j = -1)
      have hAp : ∑ j ∈ Sp, a j = ∑ j ∈ Sm, a j := by
        have h1 : ∑ j, a j * (if 0 < a j then σ j else 0) = 0 := by
          have hq : quadFormR M a = (∑ j, a j * (if 0 < a j then σ j else 0)) ^ 2 := by
            unfold quadFormR
            simp only [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            by_cases hr : 0 < a r <;> by_cases hs : 0 < a s
            · simp only [hr, hs, ↓reduceIte]; rw [hσ_M r s hr hs]; ring
            · have : a s = 0 := le_antisymm (not_lt.mp hs) (ha_mem.1 s); simp [this]
            · have : a r = 0 := le_antisymm (not_lt.mp hr) (ha_mem.1 r); simp [this]
            · have : a r = 0 := le_antisymm (not_lt.mp hr) (ha_mem.1 r); simp [this]
          rw [hq] at ha_zero; exact sq_eq_zero_iff.mp ha_zero
        have hsplit : ∑ j, a j * (if 0 < a j then σ j else 0) = (∑ j ∈ Sp, a j) - (∑ j ∈ Sm, a j) := by
          have hdisj : Disjoint Sp Sm := Finset.disjoint_filter.mpr fun j _ h1 h2 => by linarith
          have hrew : ∀ j : Fin N, a j * (if 0 < a j then σ j else 0) =
              (if j ∈ Sp then a j else 0) - (if j ∈ Sm then a j else 0) := fun j => by
            by_cases hj : 0 < a j
            · rcases hσ_pm j hj with hs1 | hs1
              · have h1 : j ∈ Sp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hs1⟩
                have h2 : j ∉ Sm := Finset.disjoint_left.mp hdisj h1
                simp [hj, hs1, h1, h2]
              · have h2 : j ∈ Sm := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hs1⟩
                have h1 : j ∉ Sp := Finset.disjoint_right.mp hdisj h2
                simp [hj, hs1, h1, h2]
            · have hj0 : a j = 0 := le_antisymm (not_lt.mp hj) (ha_mem.1 j)
              have h1 : j ∉ Sp := by simp [Sp, hj]
              have h2 : j ∉ Sm := by simp [Sm, hj]
              simp [hj, hj0, h1, h2]
          simp [hrew, Finset.sum_sub_distrib]
        linarith
      have hA_pos : 0 < ∑ j ∈ Sp, a j := by
        have hr0_mem : r₀ ∈ Sp := Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀_pos, hσr₀⟩
        exact lt_of_lt_of_le hr₀_pos (Finset.single_le_sum (fun j _ => ha_mem.1 j) hr0_mem)
      -- Double sum `∑_{r ∈ Sp} ∑_{s ∈ Sm} a_r a_s (M_{rk} + M_{sk}) = (∑_{Sp} a) * (∑_j M_{kj} a_j) = 0`!
      have hdouble : ∑ r ∈ Sp, ∑ s ∈ Sm, a r * a s * (M r k + M s k) = 0 := by
        have h1 : ∑ r ∈ Sp, ∑ s ∈ Sm, a r * a s * (M r k + M s k) =
            (∑ s ∈ Sm, a s) * (∑ r ∈ Sp, M k r * a r) + (∑ r ∈ Sp, a r) * (∑ s ∈ Sm, M k s * a s) := by
          have hsplit : ∑ r ∈ Sp, ∑ s ∈ Sm, a r * a s * (M r k + M s k) =
              (∑ r ∈ Sp, ∑ s ∈ Sm, a r * a s * M r k) + (∑ r ∈ Sp, ∑ s ∈ Sm, a r * a s * M s k) := by
            simp only [mul_add, Finset.sum_add_distrib]
          rw [hsplit]
          congr 1
          · rw [Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by rw [hermitian_symm hcop.1 r k]; ring
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by rw [hermitian_symm hcop.1 s k]; ring
        rw [h1, ← hAp, ← mul_add]
        have htot : (∑ r ∈ Sp, M k r * a r) + (∑ s ∈ Sm, M k s * a s) = ∑ j, M k j * a j := by
          have hdisj : Disjoint Sp Sm := Finset.disjoint_filter.mpr fun j _ h1 h2 => by linarith
          rw [← Finset.sum_union hdisj]
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not => ?_
          by_cases hpos : 0 < a j
          · exfalso; rcases hσ_pm j hpos with hs1 | hs1
            · exact hj_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos, hs1⟩))
            · exact hj_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos, hs1⟩))
          · have : a j = 0 := le_antisymm (not_lt.mp hpos) (ha_mem.1 j); simp [this]
        rw [htot, hMak, mul_zero]
      -- Every term in the double sum is `≥ 0` by KKT on tight edges `(r, s)`!
      have hterm_nn : ∀ r ∈ Sp, ∀ s ∈ Sm, 0 ≤ a r * a s * (M r k + M s k) := by
        intro r hr s hs
        have hr1 := (Finset.mem_filter.mp hr).2
        have hs1 := (Finset.mem_filter.mp hs).2
        have hrs : M r s = -1 := by rw [hσ_M r s hr1.1 hs1.1, hr1.2, hs1.2]; norm_num
        exact mul_nonneg (mul_nonneg (le_of_lt hr1.1) (le_of_lt hs1.1))
          (coposR_tight_edge_kkt hcop (hdiag r) (hdiag s) hrs k)
      have hzero_r0 : ∑ s ∈ Sm, a r₀ * a s * (M r₀ k + M s k) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun r hr => Finset.sum_nonneg fun s hs => hterm_nn r hr s hs)).mp
          hdouble r₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀_pos, hσr₀⟩)
      have hzero_r0s0 : a r₀ * a s₀ * (M r₀ k + M s₀ k) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun s hs => hterm_nn r₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀_pos, hσr₀⟩) s hs)).mp
          hzero_r0 s₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, hs₀_pos, hσs₀⟩)
      exact (mul_eq_zero.mp hzero_r0s0).resolve_left (ne_of_gt (mul_pos hr₀_pos hs₀_pos))
    -- Note: `S ⊆ Z` because `a^T M a = ∑_k a_k (M a)_k = 0` and every `a_k (M a)_k ≥ 0`!
    have hS_in_Z : ∀ k : Fin N, 0 < a k → k ∈ Z := by
      intro k hk
      have hsum0 : ∑ i : Fin N, a i * (∑ j, M i j * a j) = 0 := by
        rw [← ha_zero]; unfold quadFormR
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have hk0 : a k * (∑ j, M k j * a j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (ha_mem.1 i) (hMa_ge i))).mp
          hsum0 k (Finset.mem_univ k)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, (mul_eq_zero.mp hk0).resolve_left (ne_of_gt hk)⟩
    have hi₀_in_Z : i₀ ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hMai₀_0⟩
    -- Note `Zᶜ` MUST be nonempty (else `(r₀, s₀)` is a zero-kernel tight edge of ALL of `M`!)
    have hZc_ne : Zᶜ.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
      exact hzk ⟨r₀, s₀, hr₀s₀, fun k => hZ_sub k (by rw [h]; exact Finset.mem_univ k)⟩
    -- Step 5: Analyze `M_Z` (principal submatrix on `Z`) and its 1x1 Schur complement `M'_Z` at `r₀`!
    let K := Z.card
    let eZ : Fin K ≃ Z := (Fintype.equivFinOfCardEq (Fintype.card_coe Z)).symm
    let fZ : Fin K ↪ Fin N := ⟨fun k => (eZ k).1, fun k1 k2 h => eZ.injective (Subtype.ext h)⟩
    let M_Z := principalSub fZ M
    let kr₀ : Fin K := eZ.symm ⟨r₀, hS_in_Z r₀ hr₀_pos⟩
    let ks₀ : Fin K := eZ.symm ⟨s₀, hS_in_Z s₀ hs₀_pos⟩
    let ki₀ : Fin K := eZ.symm ⟨i₀, hi₀_in_Z⟩
    have hfr₀ : fZ kr₀ = r₀ := by simp [fZ, kr₀]
    have hfs₀ : fZ ks₀ = s₀ := by simp [fZ, ks₀]
    have hfi₀ : fZ ki₀ = i₀ := by simp [fZ, ki₀]
    let M'_Z : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun p q => M_Z p q - M_Z p kr₀ * M_Z q kr₀
    have hM_Z_cop : IsCoposR M_Z := principalSub_copos fZ hcop
    have hM_Z_2 : HasInertiaTwoDecomp M_Z := principalSub_inertia_two fZ h2
    have hM_Z_r0r0 : M_Z kr₀ kr₀ = 1 := by simp [M_Z, principalSub, hfr₀, hdiag]
    have hM_Z_s0s0 : M_Z ks₀ ks₀ = 1 := by simp [M_Z, principalSub, hfs₀, hdiag]
    have hM_Z_ker : ∀ p : Fin K, M_Z ks₀ p = -M_Z kr₀ p := fun p => by
      simp only [M_Z, principalSub, Matrix.of_apply, hfr₀, hfs₀]
      linarith [hZ_sub (fZ p) (eZ p).2]
    have hM'_Z_sym : M'_Z.IsHermitian := by
      ext p q; simp only [M'_Z, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
        hermitian_symm hM_Z_cop.1 q p]; ring
    have hqM'_Z : ∀ v : Fin K → ℝ, quadFormR M'_Z v = quadFormR M_Z v - (∑ p, v p * M_Z p kr₀) ^ 2 := fun v => by
      unfold quadFormR
      simp only [M'_Z, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum, mul_sub, sub_mul, Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have hM'_Z_cop : IsCoposR M'_Z := by
      refine ⟨hM'_Z_sym, fun v hv => ?_⟩
      let c : ℝ := ∑ p, v p * M_Z p kr₀
      by_cases hc : c ≤ 0
      · let w : Fin K → ℝ := fun p => v p + (if p = kr₀ then -c else 0)
        have hqw := hM_Z_cop.2 w (fun p => by dsimp [w]; split_ifs <;> linarith [hv p])
        have hexp : quadFormR M_Z w = quadFormR M'_Z v := by
          dsimp [w]; rw [quadFormR_add hM_Z_cop.1, quadFormR_e1, hM_Z_r0r0, bilinFormR_symm hM_Z_cop.1, bilinFormR_e1_left]
          have hsum : ∑ p, M_Z kr₀ p * v p = c := by
            dsimp [c]; refine Finset.sum_congr rfl fun p _ => by rw [hermitian_symm hM_Z_cop.1 kr₀ p]; ring
          rw [hsum, hqM'_Z v]; ring
        linarith
      · let w : Fin K → ℝ := fun p => v p + (if p = ks₀ then c else 0)
        have hqw := hM_Z_cop.2 w (fun p => by dsimp [w]; split_ifs <;> linarith [hv p])
        have hexp : quadFormR M_Z w = quadFormR M'_Z v := by
          dsimp [w]; rw [quadFormR_add hM_Z_cop.1, quadFormR_e1, hM_Z_s0s0, bilinFormR_symm hM_Z_cop.1, bilinFormR_e1_left]
          have hsum : ∑ p, M_Z ks₀ p * v p = -c := by
            simp only [c, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun p _ => by rw [hM_Z_ker p, hermitian_symm hM_Z_cop.1 kr₀ p]; ring
          rw [hsum, hqM'_Z v]; ring
        linarith
    have hM'_Z_1 : HasInertiaOneDecomp M'_Z :=
      schur_complement_inertia_two_to_one hM_Z_cop.1 hM_Z_2 hM_Z_r0r0
    -- Key margin: `M'_Z ki₀ ki₀ = 1 - (M i₀ r₀)^2 > 0`!
    have hmargin_pos : 0 < M'_Z ki₀ ki₀ := by
      simp only [M'_Z, M_Z, principalSub, Matrix.of_apply, hfi₀, hfr₀, hdiag i₀]
      have hne_m1 : M i₀ r₀ ≠ -1 := hno_tight r₀
      have hne_p1 : M i₀ r₀ ≠ 1 := by
        intro h1
        have h0 := hZ_sub i₀ hi₀_in_Z
        rw [hermitian_symm hcop.1 r₀ i₀, h1] at h0
        exact hno_tight s₀ (by rw [hermitian_symm hcop.1 i₀ s₀]; linarith)
      have hge_m1 := coposR_unit_lower_bound hcop (hdiag i₀) (hdiag r₀)
      have hle_p1 : M i₀ r₀ ≤ 1 := by
        have h0 := hZ_sub i₀ hi₀_in_Z
        have hlb := coposR_unit_lower_bound hcop (hdiag s₀) (hdiag i₀)
        rw [hermitian_symm hcop.1 r₀ i₀] at h0; linarith
      have hlt1 : M i₀ r₀ < 1 := lt_of_le_of_ne hle_p1 hne_p1
      have hgt_m1 : -1 < M i₀ r₀ := lt_of_le_of_ne hge_m1 (Ne.symm hne_m1)
      have hprod : 0 < (1 - M i₀ r₀) * (1 + M i₀ r₀) := mul_pos (by linarith) (by linarith)
      linarith
    -- Step 6: Show `IsEntryNonnegR M'_Z`! (If `M'_Z = w w^T - W'_Z` had `w` of both signs,
    --         then `M_Z` would be Rank-2 PSD with a strictly positive zero on `S ∪ {p₀, q₀}`, forcing `IsPSDR M`!)
    have hM'_Z_nn : IsEntryNonnegR M'_Z := by
      rcases hM'_Z_1 with ⟨w, W', hW', hdec'⟩
      by_cases hboth : (∃ p₀ : Fin K, 0 < w p₀) ∧ (∃ q₀ : Fin K, w q₀ < 0)
      · -- Both signs occur -> `IsPSDR M'_Z` -> `M'_Z = c * w w^T` (`c > 0`) -> Rank-2 face zero -> `IsPSDR M`!
        exfalso
        have hM'_Z_psd : IsPSDR M'_Z := by
          rcases jargalsaikhan_inertia_one_real hM'_Z_cop ⟨w, W', hW', hdec'⟩ with hpsd' | hnn'
          · exact hpsd'
          · -- Wait: even if `M'_Z` happens to be entrywise nonnegative AND `w` has both signs,
            -- `jargalsaikhan` Case A actually proved `IsPSDR M'_Z` directly from `hboth`!
            -- Let's reprove the 10-line `IsPSDR M'_Z` from `hboth` directly!
            rcases hboth with ⟨⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩⟩
            have hq_ex : ∀ k : Fin K, ∃ u : Fin K → ℝ, (∀ l, 0 ≤ u l) ∧ 0 < u k ∧ ∑ l, w l * u l = 0 := by
              intro k
              by_cases hwk : 0 < w k
              · refine ⟨fun l => (if l = k then -w q₀ else 0) + (if l = q₀ then w k else 0),
                  fun l => by dsimp only; split_ifs <;> linarith, ?_, ?_⟩
                · have hne : k ≠ q₀ := fun h => by subst h; linarith
                  simp [hne]; linarith
                · simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
                    Finset.mem_univ, ↓reduceIte]; ring
              · by_cases hwk0 : w k = 0
                · refine ⟨fun l => if l = k then 1 else 0, fun l => by dsimp only; split_ifs <;> norm_num, by simp, by simp [hwk0]⟩
                · have hwkn : w k < 0 := lt_of_le_of_ne (not_lt.mp hwk) hwk0
                  refine ⟨fun l => (if l = p₀ then -w k else 0) + (if l = k then w p₀ else 0),
                    fun l => by dsimp only; split_ifs <;> linarith, ?_, ?_⟩
                  · have hne : k ≠ p₀ := fun h => by subst h; linarith
                    simp [hne]; linarith
                  · simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
                      Finset.mem_univ, ↓reduceIte]; ring
            choose u hu_nn hu_pos hu_orth using hq_ex
            let a0 : Fin K → ℝ := fun l => ∑ k, u k l
            have ha0_pos : ∀ l, 0 < a0 l := fun l =>
              lt_of_lt_of_le (hu_pos l) (Finset.single_le_sum (fun k _ => hu_nn k l) (Finset.mem_univ l))
            have ha0_orth : ∑ l, a0 l * w l = 0 := by
              simp only [a0, Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun k _ => by
                have := hu_orth k
                calc ∑ l, u k l * w l = ∑ l, w l * u k l := Finset.sum_congr rfl fun l _ => mul_comm _ _
                _ = 0 := this
            have ha0_zero : quadFormR M'_Z a0 = 0 := by
              have hge := hM'_Z_cop.2 a0 (fun l => le_of_lt (ha0_pos l))
              rw [quadFormR_rank1_sub hdec' a0, ha0_orth] at hge ⊢
              linarith [hW'.2 a0]
            exact copos_strict_interior_zero_implies_psd hM'_Z_cop ha0_pos ha0_zero
        -- Since `M'_Z = w w^T - W'` is PSD, `M'_Z = c * w w^T` where `c = M'_Z ki₀ ki₀ / (w ki₀)^2 > 0`!
        have hwi₀_ne : w ki₀ ≠ 0 := by
          intro hw0
          have h := hdec' ki₀ ki₀; rw [hw0] at h
          have hWnn : 0 ≤ W' ki₀ ki₀ := by
            have := hW'.2 (fun l => if l = ki₀ then 1 else 0); rw [quadFormR_e1] at this; linarith
          linarith
        let c : ℝ := M'_Z ki₀ ki₀ / (w ki₀) ^ 2
        have hc_pos : 0 < c := div_pos hmargin_pos (sq_pos_of_ne_zero hwi₀_ne)
        have hM'_Z_eq : ∀ p q : Fin K, M'_Z p q = c * (w p * w q) := by
          -- For any `p`, `u_p := w ki₀ * e_p - w p * e_{ki₀}` has `w · u_p = 0` => `M'_Z u_p = 0`!
          have hnull : ∀ u : Fin K → ℝ, ∑ l, u l * w l = 0 → ∀ v : Fin K → ℝ, bilinFormR M'_Z u v = 0 := by
            intro u hu v
            have hq0 : quadFormR M'_Z u = 0 := by
              have h1 := hM'_Z_psd.2 u
              rw [quadFormR_rank1_sub hdec' u, hu] at h1 ⊢
              linarith [hW'.2 u]
            exact psdR_null_orthog hM'_Z_psd hq0 v
          intro p q
          let up : Fin K → ℝ := fun l => (if l = p then w ki₀ else 0) + (if l = ki₀ then -w p else 0)
          have hup_w : ∑ l, up l * w l = 0 := by
            simp only [up, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]; ring
          have h1 := hnull up hup_w (fun l => if l = q then 1 else 0)
          rw [bilinFormR_symm hM'_Z_sym, bilinFormR_e1_left, one_mul] at h1
          simp only [up, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte] at h1
          have h2 := hnull up hup_w (fun l => if l = ki₀ then 1 else 0)
          rw [bilinFormR_symm hM'_Z_sym, bilinFormR_e1_left, one_mul] at h2
          simp only [up, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte] at h2
          let uq : Fin K → ℝ := fun l => (if l = q then w ki₀ else 0) + (if l = ki₀ then -w q else 0)
          have huq_w : ∑ l, uq l * w l = 0 := by
            simp only [uq, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]; ring
          have h3 := hnull uq huq_w (fun l => if l = ki₀ then 1 else 0)
          rw [bilinFormR_symm hM'_Z_sym, bilinFormR_e1_left, one_mul] at h3
          simp only [uq, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte] at h3
          rw [hermitian_symm hM'_Z_sym q p] at h1
          rw [hermitian_symm hM'_Z_sym ki₀ q] at h3
          dsimp [c]; field_simp [hwi₀_ne]
          linear_combination w ki₀ * h1 + w p * h3
        -- Hence `M_Z p q = (M_Z p kr₀)(M_Z q kr₀) + (√c w p)(√c w q)`!
        let mZ : Fin K → ℝ := fun p => M_Z p kr₀
        let wZ : Fin K → ℝ := fun p => Real.sqrt c * w p
        have hM_Z_r2 : ∀ p q : Fin K, M_Z p q = mZ p * mZ q + wZ p * wZ q := fun p q => by
          have h1 := hM'_Z_eq p q
          simp only [M'_Z, Matrix.of_apply] at h1
          have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt (le_of_lt hc_pos)
          dsimp [mZ, wZ]
          calc
            M_Z p q = M_Z p kr₀ * M_Z q kr₀ + c * (w p * w q) := by linarith
            _ = M_Z p kr₀ * M_Z q kr₀ + (Real.sqrt c * Real.sqrt c) * (w p * w q) := by rw [hsq]
            _ = _ := by ring
        -- Construct strictly positive zero `b*` of `M_Z` supported on `S' = {p : Fin K | 0 < a (fZ p)} ∪ {p₀, q₀}`!
        rcases hboth with ⟨⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩⟩
        -- Note `w p = 0` for all `p` with `0 < a (fZ p)` (since `M_Z` on `S` is `mZ mZ^T`!)
        have hw_on_S : ∀ p : Fin K, 0 < a (fZ p) → w p = 0 := fun p hp => by
          have hMpr0 : (M_Z p kr₀) ^ 2 = 1 := by
            simp only [M_Z, principalSub, Matrix.of_apply, hfr₀]
            rw [hσ_M (fZ p) r₀ hp hr₀_pos, hσr₀, mul_one]
            rcases hσ_pm (fZ p) hp with h1 | h1 <;> rw [h1] <;> norm_num
          have hdiagp := hM_Z_r2 p p
          have hMp : M_Z p p = 1 := by simp [M_Z, principalSub, hdiag]
          have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt (le_of_lt hc_pos)
          have hcwp : c * (w p) ^ 2 = 0 := by
            dsimp [mZ, wZ] at hdiagp
            have hsq_m : M_Z p kr₀ * M_Z p kr₀ = (M_Z p kr₀) ^ 2 := by ring
            have hsq_w : Real.sqrt c * w p * (Real.sqrt c * w p) = c * (w p) ^ 2 := by
              calc
                Real.sqrt c * w p * (Real.sqrt c * w p) = (Real.sqrt c * Real.sqrt c) * (w p) ^ 2 := by ring
                _ = c * (w p) ^ 2 := by rw [hsq]
            linarith only [hMpr0, hdiagp, hMp, hsq_m, hsq_w]
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hcwp).resolve_left (ne_of_gt hc_pos))
        -- Choose `ε > 0` tiny so `b_Z := a|_Z + ε((-w q₀) e_{p₀} + (w p₀) e_{q₀}) + δ_0 (e_{kr₀} - e_{ks₀})`
        -- has `b_Z ≥ 0`, `mZ · b_Z = 0`, `wZ · b_Z = 0`, and strictly positive on `{kr₀, p₀}`!
        let m_pert := (-w q₀) * mZ p₀ + w p₀ * mZ q₀
        let ε : ℝ := min (a r₀) (a s₀) / (|m_pert| + 1)
        have hε_pos : 0 < ε := div_pos (lt_min hr₀_pos hs₀_pos) (by positivity)
        let δ0 : ℝ := -ε * m_pert / 2
        have hδ0_lt_r : |δ0| < a r₀ := by
          have h1 : |δ0| = ε * |m_pert| / 2 := by
            dsimp [δ0]; rw [abs_div, abs_mul, abs_neg, abs_of_pos hε_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h2 : ε * |m_pert| < min (a r₀) (a s₀) := by
            dsimp [ε]
            have hden : (0 : ℝ) < |m_pert| + 1 := by positivity
            rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
            have hmin_pos : 0 < min (a r₀) (a s₀) := lt_min hr₀_pos hs₀_pos
            linarith
          have h3 : min (a r₀) (a s₀) ≤ a r₀ := min_le_left _ _
          linarith [abs_nonneg m_pert]
        have hδ0_lt_s : |δ0| < a s₀ := by
          have h1 : |δ0| = ε * |m_pert| / 2 := by
            dsimp [δ0]; rw [abs_div, abs_mul, abs_neg, abs_of_pos hε_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h2 : ε * |m_pert| < min (a r₀) (a s₀) := by
            dsimp [ε]
            have hden : (0 : ℝ) < |m_pert| + 1 := by positivity
            rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
            have hmin_pos : 0 < min (a r₀) (a s₀) := lt_min hr₀_pos hs₀_pos
            linarith
          have h3 : min (a r₀) (a s₀) ≤ a s₀ := min_le_right _ _
          linarith [abs_nonneg m_pert]
        have hr0s0_ne : kr₀ ≠ ks₀ := fun h => by
          have : M_Z kr₀ ks₀ = 1 := by rw [← h, hM_Z_r0r0]
          have : M_Z kr₀ ks₀ = -1 := by simp [M_Z, principalSub, hfr₀, hfs₀, hr₀s₀]
          linarith
        let b_Z : Fin K → ℝ := fun p =>
          a (fZ p) + (if p = p₀ then ε * (-w q₀) else 0) + (if p = q₀ then ε * w p₀ else 0) +
          (if p = kr₀ then δ0 else 0) + (if p = ks₀ then -δ0 else 0)
        have hb_nn : ∀ p, 0 ≤ b_Z p := fun p => by
          have ha_nn := ha_mem.1 (fZ p)
          have h1 : 0 ≤ (if p = p₀ then ε * (-w q₀) else 0) := by
            split_ifs; exact mul_nonneg (le_of_lt hε_pos) (by linarith); exact le_rfl
          have h2 : 0 ≤ (if p = q₀ then ε * w p₀ else 0) := by
            split_ifs; exact mul_nonneg (le_of_lt hε_pos) (le_of_lt hp₀); exact le_rfl
          dsimp [b_Z]
          by_cases hr : p = kr₀
          · subst hr; simp only [↓reduceIte, hr0s0_ne, add_zero, hfr₀]
            linarith [neg_abs_le δ0]
          · by_cases hs : p = ks₀
            · subst hs; simp only [hr, ↓reduceIte, add_zero, hfs₀]
              linarith [le_abs_self δ0]
            · simp only [hr, hs, ↓reduceIte, add_zero]; linarith
        have hbr0_pos : 0 < b_Z kr₀ := by
          dsimp [b_Z]; simp only [↓reduceIte, hr0s0_ne, add_zero, hfr₀]
          have h1 : 0 ≤ (if kr₀ = p₀ then ε * (-w q₀) else 0) := by
            split_ifs; exact mul_nonneg (le_of_lt hε_pos) (by linarith); exact le_rfl
          have h2 : 0 ≤ (if kr₀ = q₀ then ε * w p₀ else 0) := by
            split_ifs; exact mul_nonneg (le_of_lt hε_pos) (le_of_lt hp₀); exact le_rfl
          linarith [neg_abs_le δ0]
        have hbp0_pos : 0 < b_Z p₀ := by
          have hp0_not_r : p₀ ≠ kr₀ := fun h => by subst h; linarith [hw_on_S kr₀ (by rw [hfr₀]; exact hr₀_pos)]
          have hp0_not_s : p₀ ≠ ks₀ := fun h => by subst h; linarith [hw_on_S ks₀ (by rw [hfs₀]; exact hs₀_pos)]
          have hp0_not_q : p₀ ≠ q₀ := fun h => by subst h; linarith
          dsimp [b_Z]; simp only [↓reduceIte, hp0_not_r, hp0_not_s, hp0_not_q, add_zero]
          have hpos : 0 < ε * (-w q₀) := mul_pos hε_pos (by linarith)
          linarith [ha_mem.1 (fZ p₀)]
        have hamZ : ∑ p : Fin K, a (fZ p) * mZ p = 0 := by
          -- `a` is supported inside `Z`, and `quadFormR M_Z (a ∘ fZ) = quadFormR M a = 0`!
          have ha_lift : liftVec fZ (fun p => a (fZ p)) = a := by
            ext i
            by_cases hi : 0 < a i
            · let k := eZ.symm ⟨i, hS_in_Z i hi⟩
              have hfk : fZ k = i := by simp [fZ, k]
              rw [← hfk, liftVec_apply_mem]
            · have hi0 : a i = 0 := le_antisymm (not_lt.mp hi) (ha_mem.1 i)
              by_cases hiZ : i ∈ Z
              · let k := eZ.symm ⟨i, hiZ⟩
                have hfk : fZ k = i := by simp [fZ, k]
                rw [← hfk, liftVec_apply_mem]
              · rw [liftVec_apply_not_mem fZ _ (fun k hfk => hiZ (by rw [← hfk]; exact (eZ k).2)), hi0]
          have hq0 : quadFormR M_Z (fun p => a (fZ p)) = 0 := by
            rw [← quadFormR_liftVec, ha_lift]; exact ha_zero
          have hexp : quadFormR M_Z (fun p => a (fZ p)) =
              (∑ p, a (fZ p) * mZ p) ^ 2 + (∑ p, a (fZ p) * wZ p) ^ 2 :=
            quadFormR_rank2 hM_Z_r2 (fun p => a (fZ p))
          rw [hexp] at hq0
          exact sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (∑ p, a (fZ p) * wZ p)]) (sq_nonneg _))
        have hawZ : ∑ p : Fin K, a (fZ p) * wZ p = 0 := by
          refine Finset.sum_eq_zero fun p _ => ?_
          by_cases hp : 0 < a (fZ p)
          · dsimp [wZ]; rw [hw_on_S p hp]; ring
          · have : a (fZ p) = 0 := le_antisymm (not_lt.mp hp) (ha_mem.1 (fZ p)); simp [this]
        have hbm : ∑ p : Fin K, b_Z p * mZ p = 0 := by
          simp only [b_Z, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, hamZ, zero_add]
          have hmr : mZ kr₀ = 1 := hM_Z_r0r0
          have hms : mZ ks₀ = -1 := by
            dsimp [mZ]; rw [hM_Z_ker kr₀, hM_Z_r0r0]
          rw [hmr, hms]; dsimp [δ0, m_pert]; ring
        have hbw : ∑ p : Fin K, b_Z p * wZ p = 0 := by
          simp only [b_Z, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, hawZ, zero_add]
          have hwr : wZ kr₀ = 0 := by dsimp [wZ]; rw [hw_on_S kr₀ (by rw [hfr₀]; exact hr₀_pos), mul_zero]
          have hws : wZ ks₀ = 0 := by dsimp [wZ]; rw [hw_on_S ks₀ (by rw [hfs₀]; exact hs₀_pos), mul_zero]
          rw [hwr, hws]; dsimp [wZ]; ring
        -- Restrict `M` to the support `S' = {p : Fin K | 0 < b_Z p}` inside `Z` and call `rank2_face_zero_implies_all_psd`!
        let S' : Finset (Fin K) := Finset.univ.filter (fun p => 0 < b_Z p)
        let K' := S'.card
        let e' : Fin K' ≃ S' := (Fintype.equivFinOfCardEq (Fintype.card_coe S')).symm
        let f' : Fin K' ↪ Fin N := ⟨fun k => fZ (e' k).1, fun k1 k2 h => e'.injective (Subtype.ext (fZ.injective h))⟩
        let b_S' : Fin K' → ℝ := fun k => b_Z (e' k).1
        have hbS'_pos : ∀ k, 0 < b_S' k := fun k => (Finset.mem_filter.mp (e' k).2).2
        have hbS'_zero : quadFormR (principalSub f' M) b_S' = 0 := by
          have heq : quadFormR (principalSub f' M) b_S' = quadFormR M_Z b_Z := by
            unfold quadFormR principalSub
            simp only [M_Z, principalSub, Matrix.of_apply, f', b_S', Function.Embedding.coeFn_mk]
            have h1 : ∀ g : Fin K → ℝ, (∀ p, p ∉ S' → g p = 0) →
                ∑ k : Fin K', g (e' k).1 = ∑ p : Fin K, g p := fun g hg => by
              calc
                ∑ k : Fin K', g (e' k).1 = ∑ x : S', g x.1 := Equiv.sum_comp e' (fun x : S' => g x.1)
                _ = ∑ p ∈ S', g p := Finset.sum_coe_sort S' g
                _ = ∑ p : Fin K, g p := Finset.sum_subset (Finset.subset_univ _) fun p _ hp => hg p hp
            have hb0 : ∀ p, p ∉ S' → b_Z p = 0 := fun p hp => by
              simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
              exact le_antisymm hp (hb_nn p)
            rw [h1 (fun p => ∑ l : Fin K', b_Z p * M (fZ p) (fZ (e' l).1) * b_Z (e' l).1)
              (fun p hp => by simp [hb0 p hp])]
            refine Finset.sum_congr rfl fun p _ => ?_
            exact h1 (fun q => b_Z p * M (fZ p) (fZ q) * b_Z q) (fun q hq => by simp [hb0 q hq])
          rw [heq, quadFormR_rank2 hM_Z_r2 b_Z, hbm, hbw]; ring
        let kr' : Fin K' := e'.symm ⟨kr₀, Finset.mem_filter.mpr ⟨Finset.mem_univ kr₀, hbr0_pos⟩⟩
        let kp' : Fin K' := e'.symm ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hbp0_pos⟩⟩
        have hdet_mw : mZ (e' kr').1 * wZ (e' kp').1 - wZ (e' kr').1 * mZ (e' kp').1 ≠ 0 := by
          have h1 : (e' kr').1 = kr₀ := by simp [kr']
          have h2 : (e' kp').1 = p₀ := by simp [kp']
          rw [h1, h2]
          have hmr : mZ kr₀ = 1 := hM_Z_r0r0
          have hwr : wZ kr₀ = 0 := by dsimp [wZ]; rw [hw_on_S kr₀ (by rw [hfr₀]; exact hr₀_pos), mul_zero]
          have hwp : 0 < wZ p₀ := mul_pos (Real.sqrt_pos.mpr hc_pos) hp₀
          rw [hmr, hwr]; linarith
        rcases h2 with ⟨x, y, W, hW, hdec⟩
        exact hnotpsd (rank2_face_zero_implies_all_psd f' hcop hW hdec hbS'_pos hbS'_zero
          (fun k l => hM_Z_r2 (e' k).1 (e' l).1) hdet_mw)
      · -- `w` has one sign on `Z` => `IsEntryNonnegR M'_Z` directly by Jargalsaikhan Case B!
        refine ⟨hM'_Z_sym, fun p q => ?_⟩
        have hsame : 0 ≤ w p * w q := by
          by_cases hpos : ∃ p₀, 0 < w p₀
          · have hnn : ∀ k, 0 ≤ w k := fun k => by by_contra hlt; push_neg at hlt; exact hboth ⟨hpos, ⟨k, hlt⟩⟩
            exact mul_nonneg (hnn p) (hnn q)
          · have hnp : ∀ k, w k ≤ 0 := fun k => by by_contra hgt; push_neg at hgt; exact hpos ⟨k, hgt⟩
            exact mul_nonneg_of_nonpos_of_nonpos (hnp p) (hnp q)
        have hWp_le : W' p p ≤ w p ^ 2 := by
          have := copos_diag_nonneg hM'_Z_cop p; rw [hdec' p p] at this; linarith [show w p * w p = w p ^ 2 by ring]
        have hWq_le : W' q q ≤ w q ^ 2 := by
          have := copos_diag_nonneg hM'_Z_cop q; rw [hdec' q q] at this; linarith [show w q * w q = w q ^ 2 by ring]
        have hWp_nn : 0 ≤ W' p p := by have := hW'.2 (fun k => if k = p then 1 else 0); rw [quadFormR_e1] at this; linarith
        have hWq_nn : 0 ≤ W' q q := by have := hW'.2 (fun k => if k = q then 1 else 0); rw [quadFormR_e1] at this; linarith
        have hCS : W' p q ^ 2 ≤ W' p p * W' q q := by
          by_cases h0 : W' p p = 0
          · have hq0 : quadFormR W' (fun k => if k = p then 1 else 0) = 0 := by rw [quadFormR_e1, h0]; ring
            have horth := psdR_null_orthog hW' hq0 (fun k => if k = q then 1 else 0)
            rw [bilinFormR_e1_left, one_mul] at horth
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at horth
            rw [horth, h0]; norm_num
          · have hpos : 0 < W' p p := lt_of_le_of_ne hWp_nn (Ne.symm h0)
            have hv := hW'.2 (fun k => (if k = p then W' p q else 0) + (if k = q then -W' p p else 0))
            rw [quadFormR_e2 hW'.1 p q (W' p q) (-W' p p)] at hv
            have hfac : 0 ≤ W' p p * (W' p p * W' q q - W' p q ^ 2) := by linarith
            linarith [nonneg_of_mul_nonneg_right hfac hpos]
        have hsq : W' p q ^ 2 ≤ (w p * w q) ^ 2 := by
          have h1 := mul_le_mul hWp_le hWq_le hWq_nn (sq_nonneg (w p))
          have h2 : w p ^ 2 * w q ^ 2 = (w p * w q) ^ 2 := by ring
          linarith
        have hle_pq : W' p q ≤ w p * w q := by
          have h1 : |W' p q| ≤ |w p * w q| := sq_le_sq.mp hsq
          rw [abs_of_nonneg hsame] at h1
          exact le_trans (le_abs_self _) h1
        rw [hdec' p q]; linarith
    -- Step 7: Asymptotic contradiction along `seq (φ n) → a`!
    -- Split `v_n = vZ_n + vP_n` (`vZ_n` supported on `Z`, `vP_n` on `Zᶜ`):
    --   `vZ_n^T M vZ_n ≥ M'_Z(ki₀, ki₀) * (v_n i₀)^2` AND `2 vZ_n^T M vP_n + vP_n^T M vP_n ≥ 0` for large `n`!
    let vZ : ℕ → Fin N → ℝ := fun n k => if k ∈ Z then seq (φ n) k else 0
    let vP : ℕ → Fin N → ℝ := fun n k => if k ∈ Z then 0 else seq (φ n) k
    have hv_split : ∀ n, seq (φ n) = fun k => vZ n k + vP n k := fun n => by
      ext k; dsimp [vZ, vP]; split_ifs <;> ring
    have hvZ_tend : Filter.Tendsto vZ Filter.atTop (nhds a) := by
      rw [tendsto_pi_nhds]; intro k
      by_cases hk : k ∈ Z
      · simp only [vZ, hk, ↓reduceIte]; exact (tendsto_pi_nhds.mp hφ_tend) k
      · simp only [vZ, hk, ↓reduceIte]
        have hak0 : a k = 0 := by
          by_contra hne; exact hk (hS_in_Z k (lt_of_le_of_ne (ha_mem.1 k) (Ne.symm hne)))
        rw [hak0]; exact tendsto_const_nhds
    have hvP_tend : Filter.Tendsto vP Filter.atTop (nhds 0) := by
      rw [tendsto_pi_nhds]; intro k
      by_cases hk : k ∈ Z
      · simp only [vP, hk, ↓reduceIte]; exact tendsto_const_nhds
      · simp only [vP, hk, ↓reduceIte]
        have hak0 : a k = 0 := by
          by_contra hne; exact hk (hS_in_Z k (lt_of_le_of_ne (ha_mem.1 k) (Ne.symm hne)))
        change Filter.Tendsto (fun n => seq (φ n) k) Filter.atTop (nhds 0)
        rw [← hak0]; exact (tendsto_pi_nhds.mp hφ_tend) k
    -- For every `k ∈ Zᶜ`, `∑ j, M k j * (2 * vZ n j + vP n j) → 2 * (∑ j, M k j * a j) > 0`!
    have hev_k : ∀ k ∈ Zᶜ, ∀ᶠ n in Filter.atTop, 0 ≤ ∑ j, M k j * (2 * vZ n j + vP n j) := by
      intro k hk
      have hpos : 0 < 2 * ∑ j, M k j * a j := by
        have hnotZ : k ∉ Z := Finset.mem_compl.mp hk
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hnotZ
        linarith [lt_of_le_of_ne (hMa_ge k) (Ne.symm hnotZ)]
      have htend : Filter.Tendsto (fun n => ∑ j, M k j * (2 * vZ n j + vP n j)) Filter.atTop
          (nhds (2 * ∑ j, M k j * a j)) := by
        have hlim : 2 * ∑ j, M k j * a j = ∑ j, M k j * (2 * a j + 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hlim]
        refine tendsto_finset_sum _ fun j _ => ?_
        have h1 := ((tendsto_pi_nhds.mp hvZ_tend) j).const_mul 2
        have h2 := (tendsto_pi_nhds.mp hvP_tend) j
        exact (h1.add h2).const_mul (M k j)
      exact (htend.eventually (lt_mem_nhds hpos)).mono fun _ h => le_of_lt h
    have hev_all : ∀ᶠ n in Filter.atTop, ∀ k ∈ Zᶜ, 0 ≤ ∑ j, M k j * (2 * vZ n j + vP n j) :=
      (Filter.eventually_all_finset Zᶜ).mpr hev_k
    have hev_small : ∀ᶠ n in Filter.atTop, (1 / ((φ n : ℝ) + 1)) < M'_Z ki₀ ki₀ :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop).eventually (gt_mem_nhds hmargin_pos)
    obtain ⟨n, hn_pos_terms, hn_small⟩ := (hev_all.and hev_small).exists
    -- Lower bound `quadFormR M (seq (φ n))`!
    have hq_vZ : M'_Z ki₀ ki₀ * (seq (φ n) i₀) ^ 2 ≤ quadFormR M (vZ n) := by
      let uZ : Fin K → ℝ := fun p => seq (φ n) (fZ p)
      have hvZ_eq : vZ n = liftVec fZ uZ := by
        ext k
        by_cases hk : k ∈ Z
        · let p := eZ.symm ⟨k, hk⟩
          have hfp : fZ p = k := by simp [fZ, p]
          simp only [vZ, hk, ↓reduceIte]
          rw [← hfp, liftVec_apply_mem]
        · simp only [vZ, hk, ↓reduceIte]
          rw [liftVec_apply_not_mem fZ uZ (fun p hfp => hk (by rw [← hfp]; exact (eZ p).2))]
      rw [hvZ_eq, quadFormR_liftVec]
      have hq' := hqM'_Z uZ
      have hnn_sum : M'_Z ki₀ ki₀ * (uZ ki₀) ^ 2 ≤ quadFormR M'_Z uZ := by
        unfold quadFormR
        have huZ_nn : ∀ p : Fin K, 0 ≤ uZ p := fun p => (hseq_mem (φ n)).1 (fZ p)
        have hdiag_le : uZ ki₀ * M'_Z ki₀ ki₀ * uZ ki₀ ≤
            ∑ p : Fin K, ∑ q : Fin K, uZ p * M'_Z p q * uZ q := by
          have h1 : uZ ki₀ * M'_Z ki₀ ki₀ * uZ ki₀ ≤ ∑ q : Fin K, uZ ki₀ * M'_Z ki₀ q * uZ q :=
            Finset.single_le_sum (fun q _ => mul_nonneg (mul_nonneg (huZ_nn ki₀) (hM'_Z_nn.2 ki₀ q)) (huZ_nn q))
              (Finset.mem_univ ki₀)
          have h2 : ∑ q : Fin K, uZ ki₀ * M'_Z ki₀ q * uZ q ≤
              ∑ p : Fin K, ∑ q : Fin K, uZ p * M'_Z p q * uZ q :=
            Finset.single_le_sum (fun p _ => Finset.sum_nonneg fun q _ =>
              mul_nonneg (mul_nonneg (huZ_nn p) (hM'_Z_nn.2 p q)) (huZ_nn q))
              (Finset.mem_univ ki₀)
          linarith only [h1, h2]
        have : uZ ki₀ * M'_Z ki₀ ki₀ * uZ ki₀ = M'_Z ki₀ ki₀ * (uZ ki₀) ^ 2 := by ring
        linarith only [hdiag_le, this]
      have hui0 : uZ ki₀ = seq (φ n) i₀ := by simp [uZ, hfi₀]
      rw [hui0] at hnn_sum
      linarith only [hq', hnn_sum, sq_nonneg (∑ p, uZ p * M_Z p kr₀)]
    have hq_rest : 0 ≤ 2 * bilinFormR M (vZ n) (vP n) + quadFormR M (vP n) := by
      have heq : 2 * bilinFormR M (vZ n) (vP n) + quadFormR M (vP n) =
          ∑ k ∈ Zᶜ, seq (φ n) k * (∑ j, M k j * (2 * vZ n j + vP n j)) := by
        rw [bilinFormR_symm hcop.1 (vZ n) (vP n)]
        unfold bilinFormR quadFormR
        calc
          2 * (∑ k, ∑ j, vP n k * M k j * vZ n j) + ∑ k, ∑ j, vP n k * M k j * vP n j
            = ∑ k, vP n k * (∑ j, M k j * (2 * vZ n j + vP n j)) := by
                simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ k ∈ Zᶜ, seq (φ n) k * (∑ j, M k j * (2 * vZ n j + vP n j)) := by
                have hrew : ∀ k : Fin N, vP n k * (∑ j, M k j * (2 * vZ n j + vP n j)) =
                    if k ∈ Zᶜ then seq (φ n) k * (∑ j, M k j * (2 * vZ n j + vP n j)) else 0 := fun k => by
                  dsimp [vP]; by_cases hk : k ∈ Z <;> simp [hk]
                simp_rw [hrew]
                simp only [Finset.sum_ite_mem, Finset.univ_inter]
      rw [heq]
      exact Finset.sum_nonneg fun k hk => mul_nonneg ((hseq_mem (φ n)).1 k) (hn_pos_terms k hk)
    have hlt_n := hseq_lt (φ n)
    have htot : quadFormR M (seq (φ n)) =
        quadFormR M (vZ n) + 2 * bilinFormR M (vZ n) (vP n) + quadFormR M (vP n) := by
      conv_lhs => rw [hv_split n]
      exact quadFormR_add hcop.1 (vZ n) (vP n)
    have hvi_pos : 0 < (seq (φ n) i₀) ^ 2 := by
      have hge := hcop.2 (seq (φ n)) (hseq_mem (φ n)).1
      have hinv : 0 < 1 / ((φ n : ℝ) + 1) := by positivity
      exact pos_of_mul_pos_right (lt_of_le_of_lt hge hlt_n) (le_of_lt hinv)
    have hstrict : (1 / ((φ n : ℝ) + 1)) * (seq (φ n) i₀) ^ 2 < M'_Z ki₀ ki₀ * (seq (φ n) i₀) ^ 2 :=
      mul_lt_mul_of_pos_right hn_small hvi_pos
    linarith

end InertiaTwoMathlib
