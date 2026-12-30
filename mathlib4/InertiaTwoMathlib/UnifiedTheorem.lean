/-
  InertiaTwoMathlib.UnifiedTheorem
  ================================
  Single End-to-End Unified Mathlib4 Classification & Physical Lorentzian Theorem:

    Theorem A (copositive_inertia_two_classification_real):
      For EVERY N : ℕ and EVERY real symmetric copositive N × N matrix Y with
      at most two strictly positive eigenvalues (PosInertiaLeTwo hY),
        IsRankTwoPSDR Y ∨ IsRankOneSPNR Y  (and therefore IsSPNR Y).

    Theorem B (lorentzian_symanzik_all_N_spn_real):
      For EVERY N d : ℕ, ALL dual momenta (t, s) : Fin N → ℝ^{1,d}, and ALL masses
      m : Fin N → ℝ, if the physical Lorentzian 1-loop N-point Symanzik matrix
      Y = lorentzianSymanzikR d t s m is copositive, then Y ∈ SPN_N = PSD_N + N_N.
-/

import InertiaTwoMathlib.TangentElimination

open scoped Matrix BigOperators

namespace InertiaTwoMathlib

--------------------------------------------------------------------------------
-- 5. Grand Unified End-to-End Mathlib4 Classification & Physical Lorentzian Theorem
--------------------------------------------------------------------------------

/-- **Step 4–5 Standalone Helper (Unit-Diagonal Maximal Peel => Rank-1 SPN):**
    Combines `max_peel_unit_has_tight_or_zero_ker`, `two_d_halfplane_or_pos_span`,
    opposite-ray zero-kernel dispatch, rational orthogonal perturbation rotation,
    and `unit_tight_inertia_two_rank1_spn_real`. -/
theorem unit_max_peel_inertia_two_rank1_spn {N : ℕ} {M₁ : Matrix (Fin N) (Fin N) ℝ}
    (hM₁_cop : IsCoposR M₁) (hM₁_2 : HasInertiaTwoDecomp M₁) (hM₁_notpsd : ¬ IsPSDR M₁)
    (hM₁_diag : ∀ i, M₁ i i = 1)
    (hM₁_max : ∀ (i : Fin N) (ε : ℝ), 0 < ε →
      ¬ IsCoposR (M₁ - Matrix.diagonal (fun k => if k = i then ε else 0))) :
    IsRankOneSPNR M₁ := by
  rcases max_peel_unit_has_tight_or_zero_ker hM₁_cop hM₁_2 hM₁_notpsd hM₁_diag hM₁_max with
    ⟨r, s, _, hker⟩ | htight
  · exact zero_kernel_tight_edge_implies_rank1_spn_real hM₁_cop hM₁_2 hM₁_notpsd
      (hM₁_diag r) (hM₁_diag s) (fun k => by linarith only [hker k])
  · rcases hM₁_2 with ⟨x, y, W₁, hW₁, hdec₁⟩
    have hnz : ∀ i : Fin N, x i ≠ 0 ∨ y i ≠ 0 := fun i => by
      have hWnn : 0 ≤ W₁ i i := by
        have h1 := hW₁.2 (fun k => if k = i then 1 else 0); rw [quadFormR_e1] at h1
        have h2 : (1 : ℝ) ^ 2 * W₁ i i = W₁ i i := by ring
        linarith only [h1, h2]
      have hd := hdec₁ i i; rw [hM₁_diag i] at hd
      by_contra h; push_neg at h; rw [h.1, h.2] at hd
      have h0 : (0 : ℝ) * 0 + 0 * 0 = 0 := by ring
      linarith only [hd, hWnn, h0]
    rcases two_d_halfplane_or_pos_span N x y hnz with
      ⟨ux, uy, hu_ne, hhalf⟩ | ⟨⟨a0, ha0_pos, ha0_x, ha0_y⟩, _⟩
    · have hR2 : 0 < ux ^ 2 + uy ^ 2 := by
        rcases hu_ne with hx | hy
        · linarith only [sq_pos_of_ne_zero hx, sq_nonneg uy]
        · linarith only [sq_nonneg ux, sq_pos_of_ne_zero hy]
      let R := Real.sqrt (ux ^ 2 + uy ^ 2)
      have hR_pos : 0 < R := Real.sqrt_pos.mpr hR2
      have hR_sq : R ^ 2 = ux ^ 2 + uy ^ 2 := Real.sq_sqrt (le_of_lt hR2)
      let c := ux / R; let s := uy / R
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        have h1 : c ^ 2 + s ^ 2 = (ux ^ 2 + uy ^ 2) / R ^ 2 := by dsimp [c, s]; ring
        rw [h1, ← hR_sq, div_self (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hR_pos)))]
      let xr : Fin N → ℝ := fun i => c * x i + s * y i
      let yr : Fin N → ℝ := fun i => -s * x i + c * y i
      have hdec_r : ∀ i j, M₁ i j = xr i * xr j + yr i * yr j - W₁ i j := fun i j => by
        rw [hdec₁ i j]
        have hid := (fun c s xi yi xj yj : ℝ => by ring :
          ∀ c s xi yi xj yj : ℝ,
            (c * xi + s * yi) * (c * xj + s * yj) + (-s * xi + c * yi) * (-s * xj + c * yj) =
            (c ^ 2 + s ^ 2) * (xi * xj + yi * yj)) c s (x i) (y i) (x j) (y j)
        change _ = (c * x i + s * y i) * (c * x j + s * y j) + (-s * x i + c * y i) * (-s * x j + c * y j) - W₁ i j
        rw [hid, hcs, one_mul]
      have hxr_nn : ∀ i, 0 ≤ xr i := fun i => by
        have h1 : xr i = (ux * x i + uy * y i) / R := by dsimp [xr, c, s]; ring
        rw [h1]; exact div_nonneg (hhalf i) (le_of_lt hR_pos)
      by_cases hopp : (∃ a, xr a = 0 ∧ yr a < 0) ∧ (∃ b, xr b = 0 ∧ 0 < yr b)
      · rcases hopp with ⟨⟨a, hxa, hya⟩, ⟨b, hxb, hyb⟩⟩
        have ⟨_, hker⟩ := half_plane_opposite_rays_force_zero_kernel_edge_real
          hM₁_cop hW₁ hdec_r (hM₁_diag a) (hM₁_diag b) hxa hxb hya hyb
        exact zero_kernel_tight_edge_implies_rank1_spn_real hM₁_cop ⟨xr, yr, W₁, hW₁, hdec_r⟩
          hM₁_notpsd (hM₁_diag a) (hM₁_diag b) (fun k => by linarith only [hker k])
      · have hsame_bd : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ ∀ i, xr i = 0 → 0 < sgn * yr i := by
          have hnz_r : ∀ i, xr i = 0 → yr i ≠ 0 := fun i hxi => by
            have hWnn : 0 ≤ W₁ i i := by
              have h1 := hW₁.2 (fun k => if k = i then 1 else 0); rw [quadFormR_e1] at h1
              have h2 : (1 : ℝ) ^ 2 * W₁ i i = W₁ i i := by ring
              linarith only [h1, h2]
            have hd := hdec_r i i; rw [hM₁_diag i, hxi] at hd
            intro hy0; rw [hy0] at hd
            have h0 : (0 : ℝ) * 0 + 0 * 0 = 0 := by ring
            linarith only [hd, hWnn, h0]
          by_cases hneg : ∃ a, xr a = 0 ∧ yr a < 0
          · refine ⟨-1, Or.inr rfl, fun i hxi => ?_⟩
            have hy_le : yr i ≤ 0 := by
              by_contra hgt; push_neg at hgt; exact hopp ⟨hneg, ⟨i, hxi, hgt⟩⟩
            have hlt : yr i < 0 := lt_of_le_of_ne hy_le (hnz_r i hxi)
            linarith only [hlt]
          · refine ⟨1, Or.inl rfl, fun i hxi => ?_⟩
            have hy_ge : 0 ≤ yr i := by
              by_contra hlt; push_neg at hlt; exact hneg ⟨i, hxi, hlt⟩
            have hgt : 0 < yr i := lt_of_le_of_ne hy_ge (Ne.symm (hnz_r i hxi))
            linarith only [hgt]
        rcases hsame_bd with ⟨sgn, hsgn, hbd_pos⟩
        let y2 : Fin N → ℝ := fun i => sgn * yr i
        have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
        have hdec_2 : ∀ i j, M₁ i j = xr i * xr j + y2 i * y2 j - W₁ i j := fun i j => by
          rw [hdec_r i j]; dsimp [y2]
          have h1 := (fun s a b : ℝ => by ring : ∀ s a b : ℝ, s * a * (s * b) = s ^ 2 * (a * b)) sgn (yr i) (yr j)
          rw [h1, hsgn2, one_mul]
        let Ppos := Finset.univ.filter (fun i : Fin N => 0 < xr i)
        let t : ℝ :=
          if hne : Ppos.Nonempty then
            (Finset.inf' Ppos hne (fun i => xr i / (|y2 i| + 1))) / 2
          else 1
        have ht_pos : 0 < t := by
          dsimp only [t]; split_ifs with hne
          · have hinf : 0 < Ppos.inf' hne (fun i => xr i / (|y2 i| + 1)) := by
              rw [Finset.lt_inf'_iff]; intro i hi
              exact div_pos (Finset.mem_filter.mp hi).2 (by linarith only [abs_nonneg (y2 i)])
            linarith only [hinf]
          · norm_num
        let den := Real.sqrt (1 + t ^ 2)
        have h1t2_pos : 0 < 1 + t ^ 2 := by linarith only [sq_nonneg t]
        have hden_pos : 0 < den := Real.sqrt_pos.mpr h1t2_pos
        have hden_sq : den ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (le_of_lt h1t2_pos)
        let xf : Fin N → ℝ := fun i => (xr i + t * y2 i) / den
        let yf : Fin N → ℝ := fun i => (-t * xr i + y2 i) / den
        have hdec_f : ∀ i j, M₁ i j = xf i * xf j + yf i * yf j - W₁ i j := fun i j => by
          rw [hdec_2 i j]
          have hid := (fun a b u v t d (hd : d ≠ 0) => by field_simp [hd]; ring :
            ∀ a b u v t d : ℝ, d ≠ 0 →
              (a + t * b) / d * ((u + t * v) / d) + (-t * a + b) / d * ((-t * u + v) / d) =
              (1 + t ^ 2) / d ^ 2 * (a * u + b * v)) (xr i) (y2 i) (xr j) (y2 j) t den (ne_of_gt hden_pos)
          change _ = ((xr i + t * y2 i) / den) * ((xr j + t * y2 j) / den) +
                     ((-t * xr i + y2 i) / den) * ((-t * xr j + y2 j) / den) - W₁ i j
          rw [hid, hden_sq, div_self (ne_of_gt h1t2_pos), one_mul]
        have hxf_pos : ∀ i, 0 < xf i := fun i => by
          dsimp only [xf]; refine div_pos ?_ hden_pos
          by_cases hxi0 : xr i = 0
          · rw [hxi0, zero_add]; exact mul_pos ht_pos (hbd_pos i hxi0)
          · have hxi_pos : 0 < xr i := lt_of_le_of_ne (hxr_nn i) (Ne.symm hxi0)
            have hiP : i ∈ Ppos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi_pos⟩
            have hneP : Ppos.Nonempty := ⟨i, hiP⟩
            have ht_le : t ≤ xr i / (|y2 i| + 1) / 2 := by
              dsimp only [t]; rw [dif_pos hneP]
              exact div_le_div_of_nonneg_right (Finset.inf'_le (fun k => xr k / (|y2 k| + 1)) hiP) (by norm_num)
            have hden_y : (0 : ℝ) < |y2 i| + 1 := by linarith only [abs_nonneg (y2 i)]
            have hmul : t * (|y2 i| + 1) ≤ xr i / 2 := by
              have h1 := mul_le_mul_of_nonneg_right ht_le (le_of_lt hden_y)
              have hsimp : xr i / (|y2 i| + 1) / 2 * (|y2 i| + 1) = xr i / 2 :=
                (fun x d (hd : d ≠ 0) => by field_simp [hd]; ring :
                  ∀ x d : ℝ, d ≠ 0 → x / d / 2 * d = x / 2) (xr i) (|y2 i| + 1) (ne_of_gt hden_y)
              linarith only [h1, hsimp]
            have hy_abs : -(t * |y2 i|) ≤ t * y2 i := by
              have h1 := mul_le_mul_of_nonneg_left (neg_abs_le (y2 i)) (le_of_lt ht_pos)
              have h2 : t * -|y2 i| = -(t * |y2 i|) := by ring
              linarith only [h1, h2]
            have hsplit_t : t * (|y2 i| + 1) = t * |y2 i| + t := by ring
            have h1 : t * |y2 i| + t ≤ xr i / 2 := by rw [← hsplit_t]; exact hmul
            have h2 : t * |y2 i| ≤ xr i / 2 := by linarith only [h1, ht_pos]
            have h3 : -(xr i / 2) ≤ t * y2 i := by linarith only [h2, hy_abs]
            have h4 : xr i / 2 ≤ xr i + t * y2 i := by
              have hhalf_eq : xr i - xr i / 2 = xr i / 2 := by ring
              linarith only [h3, hhalf_eq]
            exact lt_of_lt_of_le (half_pos hxi_pos) h4
        exact unit_tight_inertia_two_rank1_spn_real hM₁_cop hW₁ hdec_f hM₁_diag hxf_pos htight
    · exact False.elim (hM₁_notpsd
        (full_plane_cone_inertia_two_implies_psd_real hM₁_cop hW₁ hdec₁ ha0_pos ha0_x ha0_y))

/-- **Grand Real Classification Theorem (Internal Decomposition Form — All `N : ℕ`):**
    Every real symmetric copositive `N × N` matrix `Y` admitting a rank-2 minus PSD
    representation `Y = x x^T + y y^T - W` (`W` PSD) satisfies
      `IsRankTwoPSDR Y ∨ IsRankOneSPNR Y`! -/
theorem copositive_inertia_two_classification_decomp :
    ∀ (N : ℕ) (Y : Matrix (Fin N) (Fin N) ℝ),
      IsCoposR Y → HasInertiaTwoDecomp Y → IsRankTwoPSDR Y ∨ IsRankOneSPNR Y
  | 0, Y, _, _ => Or.inl ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | N + 1, Y, hcop, h2 => by
    -- Step 0: PSD vs. Indefinite split
    by_cases hpsd : IsPSDR Y
    · exact Or.inl (psd_and_inertia_two_implies_rankTwoPSD hpsd h2)
    · right
      -- Step 1: Compact maximal diagonal peel `M = Y - diag(d*)`
      obtain ⟨d, hd_mem, hd_max⟩ := exists_max_trace_diag_peel hcop
      let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Y - Matrix.diagonal d
      have hM_cop : IsCoposR M := hd_mem.2
      have hM_notpsd : ¬ IsPSDR M := by
        intro hM_psd; apply hpsd
        refine ⟨hcop.1, fun v => ?_⟩
        have h1 := hM_psd.2 v
        have hdiag_nn : 0 ≤ quadFormR (Matrix.diagonal d) v := by
          unfold quadFormR
          have hpt : ∀ i j, v i * Matrix.diagonal d i j * v j = if i = j then d i * (v i) ^ 2 else 0 := fun i j => by
            by_cases h : i = j
            · subst h; simp; ring
            · simp [Matrix.diagonal_apply_ne _ h, h]
          simp only [hpt, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          exact Finset.sum_nonneg fun i _ => mul_nonneg (hd_mem.1 i) (sq_nonneg _)
        have hadd : quadFormR Y v = quadFormR M v + quadFormR (Matrix.diagonal d) v := by
          unfold quadFormR M
          simp only [Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]; ring
        linarith
      have hM_2 : HasInertiaTwoDecomp M := by
        rcases h2 with ⟨x, y, W, hW, hdec⟩
        refine ⟨x, y, W + Matrix.diagonal d, ?_, fun i j => ?_⟩
        · refine ⟨hW.1.add ?_, fun v => ?_⟩
          · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
            by_cases h : i = j <;> simp [h, eq_comm]
          · have h1 := hW.2 v
            have h2' : 0 ≤ quadFormR (Matrix.diagonal d) v := by
              unfold quadFormR
              have hpt : ∀ i j, v i * Matrix.diagonal d i j * v j = if i = j then d i * (v i) ^ 2 else 0 := fun i j => by
                by_cases h : i = j
                · subst h; simp; ring
                · simp [Matrix.diagonal_apply_ne _ h, h]
              simp only [hpt, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              exact Finset.sum_nonneg fun i _ => mul_nonneg (hd_mem.1 i) (sq_nonneg _)
            have hadd : quadFormR (W + Matrix.diagonal d) v = quadFormR W v + quadFormR (Matrix.diagonal d) v := by
              unfold quadFormR; simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
            linarith
        · simp only [M, Matrix.sub_apply, Matrix.add_apply, hdec i j]; ring
      -- Lifting `IsRankOneSPNR M` back to `IsRankOneSPNR Y` is 2 lines since `d ≥ 0`!
      suffices hM_spn : IsRankOneSPNR M by
        rcases hM_spn with ⟨u, hu⟩
        refine ⟨u, fun i j => ?_⟩
        have h1 := hu i j; simp only [M, Matrix.sub_apply] at h1
        have h2' : 0 ≤ Matrix.diagonal d i j := by
          by_cases h : i = j
          · subst h; simp [hd_mem.1 i]
          · simp [Matrix.diagonal_apply_ne _ h]
        linarith
      -- Step 2: Zero diagonal vs. strictly positive diagonal!
      by_cases hzero_diag : ∃ i₀ : Fin (N + 1), M i₀ i₀ = 0
      · rcases hzero_diag with ⟨i₀, hi₀⟩
        have hih := copositive_inertia_two_classification_decomp N
          (principalSub i₀.succAboveEmb M)
          (principalSub_copos i₀.succAboveEmb hM_cop)
          (principalSub_inertia_two i₀.succAboveEmb hM_2)
        exact zero_diag_reduction hM_cop hM_2 hM_notpsd hi₀ hih
      · push_neg at hzero_diag
        have hpos_diag : ∀ i : Fin (N + 1), 0 < M i i := fun i =>
          lt_of_le_of_ne (copos_diag_nonneg hM_cop i) (Ne.symm (hzero_diag i))
        -- Step 3: Normalize via `sqrtDiagNormalize M` to unit diagonal `M₁ i i = 1`!
        let M₁ := sqrtDiagNormalize M
        suffices hM₁_spn : IsRankOneSPNR M₁ from sqrtDiagNormalize_rankOneSPN_back hpos_diag hM₁_spn
        have hM₁_cop : IsCoposR M₁ := sqrtDiagNormalize_copos hM_cop hpos_diag
        have hM₁_diag : ∀ i, M₁ i i = 1 := sqrtDiagNormalize_diag hpos_diag
        have hM₁_notpsd : ¬ IsPSDR M₁ := by
          intro hpsd1; apply hM_notpsd
          refine ⟨hM_cop.1, fun v => ?_⟩
          let w : Fin (N + 1) → ℝ := fun i => v i * Real.sqrt (M i i)
          have hq : quadFormR M₁ w = quadFormR M v := by
            unfold quadFormR
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [M₁, sqrtDiagNormalize, Matrix.of_apply, w]
            have hi : Real.sqrt (M i i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpos_diag i))
            have hj : Real.sqrt (M j j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpos_diag j))
            field_simp [hi, hj]; ring
          rw [← hq]; exact hpsd1.2 w
        have hM₁_2 : HasInertiaTwoDecomp M₁ := by
          rcases hM_2 with ⟨x, y, W, hW, hdec⟩
          let W₁ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
            Matrix.of fun i j => W i j / (Real.sqrt (M i i) * Real.sqrt (M j j))
          have hW₁_sym : W₁.IsHermitian := by
            ext i j; simp only [W₁, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
              hermitian_symm hW.1 j i, mul_comm]
          have hW₁_psd : IsPSDR W₁ := by
            refine ⟨hW₁_sym, fun v => ?_⟩
            let w : Fin (N + 1) → ℝ := fun i => v i / Real.sqrt (M i i)
            have hq : quadFormR W₁ v = quadFormR W w := by
              unfold quadFormR
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              simp only [W₁, Matrix.of_apply, w]
              have hi : Real.sqrt (M i i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpos_diag i))
              have hj : Real.sqrt (M j j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpos_diag j))
              field_simp [hi, hj]
            rw [hq]; exact hW.2 w
          refine ⟨fun i => x i / Real.sqrt (M i i), fun i => y i / Real.sqrt (M i i), W₁, hW₁_psd, fun i j => ?_⟩
          simp only [M₁, sqrtDiagNormalize, W₁, Matrix.of_apply, hdec i j]
          have hi : Real.sqrt (M i i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpos_diag i))
          have hj : Real.sqrt (M j j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpos_diag j))
          field_simp [hi, hj]
        -- Maximality of `M` transfers directly to `M₁`:
        have hM₁_max : ∀ (i : Fin (N + 1)) (ε : ℝ), 0 < ε →
            ¬ IsCoposR (M₁ - Matrix.diagonal (fun k => if k = i then ε else 0)) := by
          intro i ε hε hcop1
          let d' : Fin (N + 1) → ℝ := fun k => if k = i then d i + ε * M i i else d k
          have hd'_nn : ∀ k, 0 ≤ d' k := fun k => by
            dsimp [d']; split_ifs
            · linarith [hd_mem.1 i, mul_pos hε (hpos_diag i)]
            · exact hd_mem.1 k
          have hd'_cop : IsCoposR (Y - Matrix.diagonal d') := by
            refine ⟨hcop.1.sub ?_, fun a ha => ?_⟩
            · ext r s; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
              by_cases h : r = s <;> simp [h, eq_comm]
            · let b : Fin (N + 1) → ℝ := fun k => a k * Real.sqrt (M k k)
              have hb_nn : ∀ k, 0 ≤ b k := fun k => mul_nonneg (ha k) (Real.sqrt_nonneg _)
              have hq : quadFormR (Y - Matrix.diagonal d') a =
                  quadFormR (M₁ - Matrix.diagonal (fun k => if k = i then ε else 0)) b := by
                unfold quadFormR
                refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
                have hr : Real.sqrt (M r r) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpos_diag r))
                have hs : Real.sqrt (M s s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpos_diag s))
                have hM_entry : (Y - Matrix.diagonal d') r s =
                    M r s - (if r = i ∧ s = i then ε * M i i else 0) := by
                  by_cases hrs : r = s
                  · subst hrs
                    by_cases hri : r = i
                    · subst hri; simp only [M, Matrix.sub_apply, Matrix.diagonal_apply_eq, d', ↓reduceIte, and_self]; ring
                    · simp only [M, Matrix.sub_apply, Matrix.diagonal_apply_eq, d', hri, ↓reduceIte, false_and, sub_zero]
                  · have hnot : ¬ (r = i ∧ s = i) := fun ⟨h1, h2⟩ => hrs (h1.trans h2.symm)
                    simp only [M, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hrs, hnot, ↓reduceIte, sub_zero]
                have hM₁_entry : (M₁ - Matrix.diagonal (fun k => if k = i then ε else 0)) r s =
                    M r s / (Real.sqrt (M r r) * Real.sqrt (M s s)) - (if r = i ∧ s = i then ε else 0) := by
                  simp only [M₁, sqrtDiagNormalize, Matrix.sub_apply, Matrix.of_apply]
                  by_cases hrs : r = s
                  · subst hrs; by_cases hri : r = i <;> simp [hri]
                  · have hnot : ¬ (r = i ∧ s = i) := fun ⟨h1, h2⟩ => hrs (h1.trans h2.symm)
                    simp [Matrix.diagonal_apply_ne _ hrs, hnot]
                rw [hM_entry, hM₁_entry]
                dsimp only [b]
                by_cases hri : r = i ∧ s = i
                · rcases hri with ⟨hr_eq, hs_eq⟩
                  rw [hr_eq, hs_eq]
                  simp only [and_self, ↓reduceIte]
                  have hi_ne : Real.sqrt (M i i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpos_diag i))
                  have hsq : Real.sqrt (M i i) * Real.sqrt (M i i) = M i i :=
                    Real.mul_self_sqrt (le_of_lt (hpos_diag i))
                  calc
                    a i * (M i i - ε * M i i) * a i
                      = a i * (M i i - ε * (Real.sqrt (M i i) * Real.sqrt (M i i))) * a i := by rw [hsq]
                    _ = a i * Real.sqrt (M i i) * (M i i / (Real.sqrt (M i i) * Real.sqrt (M i i)) - ε) *
                        (a i * Real.sqrt (M i i)) := by field_simp [hi_ne]; ring
                · simp only [hri, ↓reduceIte, sub_zero]
                  field_simp [hr, hs]; ring
              rw [hq]; exact hcop1.2 b hb_nn
          have hle := hd_max d' ⟨hd'_nn, hd'_cop⟩
          have hgt : ∑ k, d k < ∑ k, d' k := by
            have hdiff : (∑ k, d' k) - (∑ k, d k) = ε * M i i := by
              rw [← Finset.sum_sub_distrib]
              have : ∀ k, d' k - d k = if k = i then ε * M i i else 0 := fun k => by
                dsimp [d']; split_ifs with h
                · subst h; ring
                · ring
              simp [this]
            linarith [mul_pos hε (hpos_diag i)]
          linarith
        -- Step 4 & 5: Dispatch via `unit_max_peel_inertia_two_rank1_spn`!
        exact unit_max_peel_inertia_two_rank1_spn hM₁_cop hM₁_2 hM₁_notpsd hM₁_diag hM₁_max

/-- **HEADLINE THEOREM A (Real Positive-Inertia `<= 2` Copositive Classification — All `N : ℕ`):**
    Every real symmetric copositive `N × N` matrix `Y` with at most two strictly positive
    eigenvalues (`PosInertiaLeTwo hcop.1`) satisfies
      `IsRankTwoPSDR Y ∨ IsRankOneSPNR Y`. -/
theorem copositive_inertia_two_classification_real {N : ℕ} {Y : Matrix (Fin N) (Fin N) ℝ}
    (hcop : IsCoposR Y) (h_in : PosInertiaLeTwo hcop.1) :
    IsRankTwoPSDR Y ∨ IsRankOneSPNR Y :=
  copositive_inertia_two_classification_decomp N Y hcop
    (spectral_pos_inertia_le_two_decomp hcop.1 h_in)

/-- **HEADLINE COROLLARY A' (Zero Exceptional Horn Gap for `n_+(Y) <= 2` — All `N : ℕ`):**
    Every real symmetric copositive `N × N` matrix `Y` with `n_+(Y) <= 2` lies in
    `SPN_N = PSD_N + N_N`. -/
theorem copositive_inertia_two_spn_real {N : ℕ} {Y : Matrix (Fin N) (Fin N) ℝ}
    (hcop : IsCoposR Y) (h_in : PosInertiaLeTwo hcop.1) :
    IsSPNR Y := by
  rcases copositive_inertia_two_classification_real hcop h_in with hr2 | hr1
  · exact rankTwoPSD_subset_SPN hcop.1 hr2
  · exact rankOneSPN_subset_SPN hcop.1 hr1

/-- **HEADLINE THEOREM B (All-`N`, All-`d` Physical Lorentzian 1-Loop Symanzik Theorem over `ℝ`):**
    For EVERY `N : ℕ`, EVERY spatial dimension `d : ℕ`, ALL dual momenta `(t, s) : Fin N → ℝ^{1,d}`,
    and ALL real masses `m : Fin N → ℝ`:
    if the physical Lorentzian 1-loop `N`-point Symanzik matrix `Y = lorentzianSymanzikR d t s m`
    is copositive, then `Y ∈ PSD_N^(2) ∪ (PSD_N^(1) + N_N) ⊆ SPN_N`!
    (Zero exceptional Horn-type copositivity gap across all physical 1-loop Feynman integrals!) -/
theorem lorentzian_symanzik_all_N_spn_real {N : ℕ} (d : ℕ)
    (t : Fin N → ℝ) (s : Fin N → Fin d → ℝ) (m : Fin N → ℝ)
    (hcop : IsCoposR (lorentzianSymanzikR d t s m)) :
    (IsRankTwoPSDR (lorentzianSymanzikR d t s m) ∨
     IsRankOneSPNR (lorentzianSymanzikR d t s m)) ∧
    IsSPNR (lorentzianSymanzikR d t s m) := by
  have hcls := copositive_inertia_two_classification_decomp N (lorentzianSymanzikR d t s m)
    hcop (lorentzian_symanzik_has_inertia_two_decomp d t s m)
  refine ⟨hcls, ?_⟩
  rcases hcls with hr2 | hr1
  · exact rankTwoPSD_subset_SPN hcop.1 hr2
  · exact rankOneSPN_subset_SPN hcop.1 hr1

end InertiaTwoMathlib
