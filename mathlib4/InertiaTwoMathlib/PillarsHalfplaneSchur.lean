import InertiaTwoMathlib.PillarsBasic

open scoped Matrix BigOperators

namespace InertiaTwoMathlib

variable {N : ℕ}

/-- **Elementary 2D Half-Plane vs. Full Positive-Span Dichotomy (Zero Topology/Hahn-Banach!):**
    For any finite family of nonzero 2D vectors `(x_i, y_i) ≠ (0, 0)`:
      - EITHER they all lie in a closed half-plane (`∃ ux uy ≠ (0,0), ∀ i, 0 ≤ ux*x_i + uy*y_i`),
      - OR they strictly positively span all of `ℝ^2` (`∃ a > 0, ∑ a_i x_i = 0 ∧ ∑ a_i y_i = 0`
        AND `∃ r s, x_r y_s - y_r x_s ≠ 0`)! -/
theorem two_d_halfplane_or_pos_span :
    ∀ (N : ℕ) (x y : Fin N → ℝ), (∀ i, x i ≠ 0 ∨ y i ≠ 0) →
      (∃ ux uy : ℝ, (ux ≠ 0 ∨ uy ≠ 0) ∧ ∀ i, 0 ≤ ux * x i + uy * y i) ∨
      ((∃ a : Fin N → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i * x i = 0 ∧ ∑ i, a i * y i = 0) ∧
       (∃ r s : Fin N, x r * y s - y r * x s ≠ 0))
  | 0, _, _, _ => Or.inl ⟨1, 0, Or.inl one_ne_zero, fun i => Fin.elim0 i⟩
  | N + 1, x, y, hnz => by
    let x' : Fin N → ℝ := fun i => x i.castSucc
    let y' : Fin N → ℝ := fun i => y i.castSucc
    have ih := two_d_halfplane_or_pos_span N x' y' (fun i => hnz i.castSucc)
    rcases ih with ⟨ux, uy, hu_ne, hhalf⟩ | ⟨⟨a', ha'_pos, ha'_x, ha'_y⟩, ⟨r, s, hdet⟩⟩
    · -- First N vectors lie in `0 ≤ ux * x' + uy * y'`. Check last vector `last := Fin.last N`!
      let last : Fin (N + 1) := Fin.last N
      by_cases hlast : 0 ≤ ux * x last + uy * y last
      · left
        refine ⟨ux, uy, hu_ne, fun i => Fin.lastCases hlast hhalf i⟩
      · push_neg at hlast
        -- Rotate to coordinates `(u · p, u⊥ · p)` so `X_i = ux*x_i + uy*y_i ≥ 0` (`i < N`) and `X_last < 0`!
        let X : Fin (N + 1) → ℝ := fun i => ux * x i + uy * y i
        let Y : Fin (N + 1) → ℝ := fun i => -uy * x i + ux * y i
        have hR : 0 < ux ^ 2 + uy ^ 2 := by
          rcases hu_ne with hx | hy
          · linarith [sq_pos_of_ne_zero hx, sq_nonneg uy]
          · linarith [sq_nonneg ux, sq_pos_of_ne_zero hy]
        -- Cross product `C i := X last * Y i - Y last * X i = (ux^2+uy^2) * (x last * y i - y last * x i)`
        let C : Fin N → ℝ := fun i => X last * Y i.castSucc - Y last * X i.castSucc
        have hC_rel : ∀ i : Fin N,
            C i = (ux ^ 2 + uy ^ 2) * (x last * y i.castSucc - y last * x i.castSucc) := fun i => by
          dsimp [C, X, Y]; ring
        by_cases hall_ge : ∀ i : Fin N, 0 ≤ C i
        · -- Take normal `(-y last, x last)`!
          left
          refine ⟨-y last, x last, ?_, fun i => Fin.lastCases (by ring_nf; exact le_rfl) ?_ i⟩
          · rcases hnz last with hx | hy
            · exact Or.inr hx
            · exact Or.inl (neg_ne_zero.mpr hy)
          · intro j
            have h1 := hall_ge j; rw [hC_rel j] at h1
            have h2 : 0 ≤ x last * y j.castSucc - y last * x j.castSucc :=
              nonneg_of_mul_nonneg_right h1 hR
            linarith
        · by_cases hall_le : ∀ i : Fin N, C i ≤ 0
          · left
            refine ⟨y last, -x last, ?_, fun i => Fin.lastCases (by ring_nf; exact le_rfl) ?_ i⟩
            · rcases hnz last with hx | hy
              · exact Or.inr (neg_ne_zero.mpr hx)
              · exact Or.inl hy
            · intro j
              have h1 := hall_le j; rw [hC_rel j] at h1
              have h2 : x last * y j.castSucc - y last * x j.castSucc ≤ 0 :=
                nonpos_of_mul_nonpos_right h1 hR
              linarith
          · push_neg at hall_ge hall_le
            rcases hall_ge with ⟨s, hs_neg⟩   -- `C s < 0`
            rcases hall_le with ⟨r, hr_pos⟩   -- `C r > 0`
            have hCr : 0 < x last * y r.castSucc - y last * x r.castSucc := by
              rw [hC_rel r] at hr_pos; exact pos_of_mul_pos_right hr_pos (le_of_lt hR)
            have hCs : x last * y s.castSucc - y last * x s.castSucc < 0 := by
              rw [hC_rel s] at hs_neg
              have : 0 < (ux ^ 2 + uy ^ 2) * -(x last * y s.castSucc - y last * x s.castSucc) := by linarith
              linarith [pos_of_mul_pos_right this (le_of_lt hR)]
            -- Identity: `(-X last) * (X r * Y s - Y r * X s) = X r * (-C s) + X s * C r ≥ 0`!
            let Drs := X r.castSucc * Y s.castSucc - Y r.castSucc * X s.castSucc
            have hDrs_id : (-X last) * Drs = X r.castSucc * (-C s) + X s.castSucc * C r := by
              dsimp [Drs, C]; ring
            have hDrs_rel : Drs = (ux ^ 2 + uy ^ 2) * (x r.castSucc * y s.castSucc - y r.castSucc * x s.castSucc) := by
              dsimp [Drs, X, Y]; ring
            have hXr : 0 ≤ X r.castSucc := hhalf r
            have hXs : 0 ≤ X s.castSucc := hhalf s
            by_cases hDrs_pos : 0 < Drs
            · -- `{r, s, last}` strictly positively spans `ℝ^2`!
              right
              have hdet_rs : 0 < x r.castSucc * y s.castSucc - y r.castSucc * x s.castSucc := by
                rw [hDrs_rel] at hDrs_pos; exact pos_of_mul_pos_right hDrs_pos (le_of_lt hR)
              -- Build strictly positive zero on `{r, s, last}`, then add positive combinations for all other `k`!
              let αr := -(x last * y s.castSucc - y last * x s.castSucc)
              let αs := x last * y r.castSucc - y last * x r.castSucc
              let αl := x r.castSucc * y s.castSucc - y r.castSucc * x s.castSucc
              have hαr : 0 < αr := by dsimp [αr]; linarith
              have hαs : 0 < αs := hCr
              have hαl : 0 < αl := hdet_rs
              have h3x : αr * x r.castSucc + αs * x s.castSucc + αl * x last = 0 := by
                dsimp [αr, αs, αl]; ring
              have h3y : αr * y r.castSucc + αs * y s.castSucc + αl * y last = 0 := by
                dsimp [αr, αs, αl]; ring
              -- Express EVERY `-p_k` as a nonnegative linear combination of `{p_r, p_s, p_last}`!
              have hcover : ∀ k : Fin (N + 1), ∃ cr cs cl : ℝ,
                  0 ≤ cr ∧ 0 ≤ cs ∧ 0 ≤ cl ∧
                  cr * x r.castSucc + cs * x s.castSucc + cl * x last = -x k ∧
                  cr * y r.castSucc + cs * y s.castSucc + cl * y last = -y k := by
                intro k
                let u1 := (-x k * y s.castSucc - (-y k) * x s.castSucc) / αl
                let u2 := (x r.castSucc * (-y k) - y r.castSucc * (-x k)) / αl
                let K : ℝ := |u1| / αr + |u2| / αs + 1
                have hK : 0 ≤ K := by
                  have := div_nonneg (abs_nonneg u1) (le_of_lt hαr)
                  have := div_nonneg (abs_nonneg u2) (le_of_lt hαs)
                  dsimp [K]; linarith
                refine ⟨K * αr + u1, K * αs + u2, K * αl, ?_, ?_, by positivity, ?_, ?_⟩
                · have h1 : |u1| / αr ≤ K := by
                    have := div_nonneg (abs_nonneg u2) (le_of_lt hαs); dsimp [K]; linarith
                  have h2 := (div_le_iff₀ hαr).mp h1
                  linarith [neg_abs_le u1]
                · have h1 : |u2| / αs ≤ K := by
                    have := div_nonneg (abs_nonneg u1) (le_of_lt hαr); dsimp [K]; linarith
                  have h2 := (div_le_iff₀ hαs).mp h1
                  linarith [neg_abs_le u2]
                · calc
                    (K * αr + u1) * x r.castSucc + (K * αs + u2) * x s.castSucc + (K * αl) * x last
                      = K * (αr * x r.castSucc + αs * x s.castSucc + αl * x last) +
                        (u1 * x r.castSucc + u2 * x s.castSucc) := by ring
                    _ = -x k := by
                        rw [h3x, mul_zero, zero_add]
                        dsimp [u1, u2, αl]; field_simp [ne_of_gt hdet_rs]; ring
                · calc
                    (K * αr + u1) * y r.castSucc + (K * αs + u2) * y s.castSucc + (K * αl) * y last
                      = K * (αr * y r.castSucc + αs * y s.castSucc + αl * y last) +
                        (u1 * y r.castSucc + u2 * y s.castSucc) := by ring
                    _ = -y k := by
                        rw [h3y, mul_zero, zero_add]
                        dsimp [u1, u2, αl]; field_simp [ne_of_gt hdet_rs]; ring
              choose cr cs cl hcr hcs hcl hcx hcy using hcover
              let a : Fin (N + 1) → ℝ := fun i =>
                1 + (if i = r.castSucc then ∑ k, cr k else 0) +
                    (if i = s.castSucc then ∑ k, cs k else 0) +
                    (if i = last then ∑ k, cl k else 0)
              have ha_pos : ∀ i, 0 < a i := fun i => by
                have s1 : 0 ≤ ∑ k, cr k := Finset.sum_nonneg fun k _ => hcr k
                have s2 : 0 ≤ ∑ k, cs k := Finset.sum_nonneg fun k _ => hcs k
                have s3 : 0 ≤ ∑ k, cl k := Finset.sum_nonneg fun k _ => hcl k
                dsimp [a]; split_ifs <;> linarith only [s1, s2, s3]
              refine ⟨⟨a, ha_pos, ?_, ?_⟩, ⟨r.castSucc, s.castSucc, ne_of_gt hdet_rs⟩⟩
              · simp only [a, add_mul, one_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
                  Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                have htot : ∑ k : Fin (N + 1), (x k + cr k * x r.castSucc + cs k * x s.castSucc + cl k * x last) = 0 := by
                  refine Finset.sum_eq_zero fun k _ => by linarith only [hcx k]
                simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at htot
                linarith only [htot]
              · simp only [a, add_mul, one_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
                  Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                have htot : ∑ k : Fin (N + 1), (y k + cr k * y r.castSucc + cs k * y s.castSucc + cl k * y last) = 0 := by
                  refine Finset.sum_eq_zero fun k _ => by linarith only [hcy k]
                simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at htot
                linarith only [htot]
            · -- `Drs ≤ 0` forces `X r = 0` AND `X s = 0` (opposite boundary rays on `X = 0`!)
              have hDrs_le : Drs ≤ 0 := not_lt.mp hDrs_pos
              have hXl_neg : X last < 0 := hlast
              have hprod_le : (-X last) * Drs ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith only [hXl_neg]) hDrs_le
              have ht1_nn : 0 ≤ X r.castSucc * (-C s) := mul_nonneg hXr (by linarith only [hs_neg])
              have ht2_nn : 0 ≤ X s.castSucc * C r := mul_nonneg hXs (le_of_lt hr_pos)
              have hXr0 : X r.castSucc = 0 :=
                (mul_eq_zero.mp (by linarith only [hDrs_id, hprod_le, ht1_nn, ht2_nn] : X r.castSucc * (-C s) = 0)).resolve_right (by linarith only [hs_neg])
              have hXs0 : X s.castSucc = 0 :=
                (mul_eq_zero.mp (by linarith only [hDrs_id, hprod_le, ht1_nn, ht2_nn] : X s.castSucc * C r = 0)).resolve_right (ne_of_gt hr_pos)
              have hYr_neg : Y r.castSucc < 0 := by
                have h1 : C r = X last * Y r.castSucc := by dsimp [C]; rw [hXr0]; ring
                have h2 : 0 < (-X last) * (-Y r.castSucc) := by
                  have h3 : (-X last) * (-Y r.castSucc) = X last * Y r.castSucc := by ring
                  linarith only [hr_pos, h1, h3]
                linarith only [pos_of_mul_pos_right h2 (by linarith only [hXl_neg] : 0 ≤ -X last)]
              have hYs_pos : 0 < Y s.castSucc := by
                have h1 : C s = X last * Y s.castSucc := by dsimp [C]; rw [hXs0]; ring
                have h2 : 0 < (-X last) * Y s.castSucc := by
                  have h3 : (-X last) * Y s.castSucc = -(X last * Y s.castSucc) := by ring
                  linarith only [hs_neg, h1, h3]
                exact pos_of_mul_pos_right h2 (by linarith only [hXl_neg] : 0 ≤ -X last)
              by_cases hall_X0 : ∀ j : Fin N, X j.castSucc = 0
              · -- All first `N` vectors have `X = 0`, and `X last < 0` => take `(-ux, -uy)`!
                left
                refine ⟨-ux, -uy, ?_, fun i => Fin.lastCases (by linarith only [hlast]) ?_ i⟩
                · rcases hu_ne with hx | hy
                  · exact Or.inl (neg_ne_zero.mpr hx)
                  · exact Or.inr (neg_ne_zero.mpr hy)
                · intro j; have h0 := hall_X0 j; dsimp [X] at h0; linarith
              · -- There exists `t : Fin N` with `X t > 0`! Then `{r, s, t, last}` spans `ℝ^2`!
                push_neg at hall_X0
                rcases hall_X0 with ⟨t, ht_ne⟩
                have hXt_pos : 0 < X t.castSucc := lt_of_le_of_ne (hhalf t) (Ne.symm ht_ne)
                right
                -- Check `{t, last, r, s}` has a strictly positive zero AND `r, t` are non-collinear!
                have hdet_rt : X r.castSucc * Y t.castSucc - Y r.castSucc * X t.castSucc > 0 := by
                  rw [hXr0, zero_mul, zero_sub]
                  have hpos : 0 < (-Y r.castSucc) * X t.castSucc := mul_pos (by linarith only [hYr_neg]) hXt_pos
                  have h3 : -(Y r.castSucc * X t.castSucc) = (-Y r.castSucc) * X t.castSucc := by ring
                  linarith only [hpos, h3]
                have hdet_rt_xy : x r.castSucc * y t.castSucc - y r.castSucc * x t.castSucc ≠ 0 := by
                  have hrel : X r.castSucc * Y t.castSucc - Y r.castSucc * X t.castSucc =
                      (ux ^ 2 + uy ^ 2) * (x r.castSucc * y t.castSucc - y r.castSucc * x t.castSucc) := by
                    dsimp [X, Y]; ring
                  intro h0; rw [h0, mul_zero] at hrel; linarith only [hdet_rt, hrel]
                let M := X t.castSucc * Y last + (-X last) * Y t.castSucc
                let βt := -X last
                let βl := X t.castSucc
                let βr := (|M| + 1 + M) / (-Y r.castSucc)
                let βs := (|M| + 1) / Y s.castSucc
                have hβt : 0 < βt := by dsimp [βt]; linarith only [hXl_neg]
                have hβl : 0 < βl := hXt_pos
                have hβr : 0 < βr := div_pos (by linarith only [neg_abs_le M]) (by linarith only [hYr_neg])
                have hβs : 0 < βs := div_pos (by linarith only [abs_nonneg M]) hYs_pos
                have h4X : βr * X r.castSucc + βs * X s.castSucc + βt * X t.castSucc + βl * X last = 0 := by
                  rw [hXr0, hXs0]; dsimp [βt, βl]; ring
                have h4Y : βr * Y r.castSucc + βs * Y s.castSucc + βt * Y t.castSucc + βl * Y last = 0 := by
                  have h1 : βr * Y r.castSucc = -(|M| + 1 + M) := by
                    have hne : -Y r.castSucc ≠ 0 := by linarith only [hYr_neg]
                    have hfac : βr * Y r.castSucc = -(βr * (-Y r.castSucc)) := by ring
                    rw [hfac]; dsimp [βr]; rw [div_mul_cancel₀ _ hne]
                  have h2 : βs * Y s.castSucc = |M| + 1 := by
                    dsimp [βs]; exact div_mul_cancel₀ _ (ne_of_gt hYs_pos)
                  rw [h1, h2]; dsimp [M, βt, βl]; ring
                have h4x : βr * x r.castSucc + βs * x s.castSucc + βt * x t.castSucc + βl * x last = 0 := by
                  have hcomb : ux * (βr * X r.castSucc + βs * X s.castSucc + βt * X t.castSucc + βl * X last) -
                               uy * (βr * Y r.castSucc + βs * Y s.castSucc + βt * Y t.castSucc + βl * Y last) =
                               (ux ^ 2 + uy ^ 2) * (βr * x r.castSucc + βs * x s.castSucc + βt * x t.castSucc + βl * x last) := by
                    dsimp [X, Y]; ring
                  rw [h4X, h4Y, mul_zero, mul_zero, sub_self] at hcomb
                  exact (mul_eq_zero.mp hcomb.symm).resolve_left (ne_of_gt hR)
                have h4y : βr * y r.castSucc + βs * y s.castSucc + βt * y t.castSucc + βl * y last = 0 := by
                  have hcomb : uy * (βr * X r.castSucc + βs * X s.castSucc + βt * X t.castSucc + βl * X last) +
                               ux * (βr * Y r.castSucc + βs * Y s.castSucc + βt * Y t.castSucc + βl * Y last) =
                               (ux ^ 2 + uy ^ 2) * (βr * y r.castSucc + βs * y s.castSucc + βt * y t.castSucc + βl * y last) := by
                    dsimp [X, Y]; ring
                  rw [h4X, h4Y, mul_zero, mul_zero, add_zero] at hcomb
                  exact (mul_eq_zero.mp hcomb.symm).resolve_left (ne_of_gt hR)
                let D4 := x r.castSucc * y t.castSucc - y r.castSucc * x t.castSucc
                have hcover4 : ∀ k : Fin (N + 1), ∃ cr cs ct cl : ℝ,
                    0 ≤ cr ∧ 0 ≤ cs ∧ 0 ≤ ct ∧ 0 ≤ cl ∧
                    cr * x r.castSucc + cs * x s.castSucc + ct * x t.castSucc + cl * x last = -x k ∧
                    cr * y r.castSucc + cs * y s.castSucc + ct * y t.castSucc + cl * y last = -y k := by
                  intro k
                  let u1 := (-x k * y t.castSucc - (-y k) * x t.castSucc) / D4
                  let u2 := (x r.castSucc * (-y k) - y r.castSucc * (-x k)) / D4
                  let K : ℝ := |u1| / βr + |u2| / βt + 1
                  have hK : 0 ≤ K := by
                    have h1 := div_nonneg (abs_nonneg u1) (le_of_lt hβr)
                    have h2 := div_nonneg (abs_nonneg u2) (le_of_lt hβt)
                    dsimp [K]; linarith only [h1, h2]
                  refine ⟨K * βr + u1, K * βs, K * βt + u2, K * βl, ?_, mul_nonneg hK (le_of_lt hβs), ?_, mul_nonneg hK (le_of_lt hβl), ?_, ?_⟩
                  · have h1 : |u1| / βr ≤ K := by
                      have hd := div_nonneg (abs_nonneg u2) (le_of_lt hβt); dsimp [K]; linarith only [hd]
                    have h2 := (div_le_iff₀ hβr).mp h1
                    linarith only [h2, neg_abs_le u1]
                  · have h1 : |u2| / βt ≤ K := by
                      have hd := div_nonneg (abs_nonneg u1) (le_of_lt hβr); dsimp [K]; linarith only [hd]
                    have h2 := (div_le_iff₀ hβt).mp h1
                    linarith only [h2, neg_abs_le u2]
                  · calc
                      (K * βr + u1) * x r.castSucc + (K * βs) * x s.castSucc +
                        (K * βt + u2) * x t.castSucc + (K * βl) * x last
                        = K * (βr * x r.castSucc + βs * x s.castSucc + βt * x t.castSucc + βl * x last) +
                          (u1 * x r.castSucc + u2 * x t.castSucc) := by ring
                      _ = -x k := by
                          rw [h4x, mul_zero, zero_add]
                          dsimp [u1, u2, D4]; field_simp [hdet_rt_xy]; ring
                  · calc
                      (K * βr + u1) * y r.castSucc + (K * βs) * y s.castSucc +
                        (K * βt + u2) * y t.castSucc + (K * βl) * y last
                        = K * (βr * y r.castSucc + βs * y s.castSucc + βt * y t.castSucc + βl * y last) +
                          (u1 * y r.castSucc + u2 * y t.castSucc) := by ring
                      _ = -y k := by
                          rw [h4y, mul_zero, zero_add]
                          dsimp [u1, u2, D4]; field_simp [hdet_rt_xy]; ring
                choose cr cs ct cl hcr hcs hct hcl hcx hcy using hcover4
                let a : Fin (N + 1) → ℝ := fun i =>
                  1 + (if i = r.castSucc then ∑ k, cr k else 0) +
                      (if i = s.castSucc then ∑ k, cs k else 0) +
                      (if i = t.castSucc then ∑ k, ct k else 0) +
                      (if i = last then ∑ k, cl k else 0)
                have ha_pos : ∀ i, 0 < a i := fun i => by
                  have s1 : 0 ≤ ∑ k, cr k := Finset.sum_nonneg fun k _ => hcr k
                  have s2 : 0 ≤ ∑ k, cs k := Finset.sum_nonneg fun k _ => hcs k
                  have s3 : 0 ≤ ∑ k, ct k := Finset.sum_nonneg fun k _ => hct k
                  have s4 : 0 ≤ ∑ k, cl k := Finset.sum_nonneg fun k _ => hcl k
                  dsimp [a]; split_ifs <;> linarith only [s1, s2, s3, s4]
                refine ⟨⟨a, ha_pos, ?_, ?_⟩, ⟨r.castSucc, t.castSucc, hdet_rt_xy⟩⟩
                · simp only [a, add_mul, one_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
                    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                  have htot : ∑ k : Fin (N + 1),
                      (x k + cr k * x r.castSucc + cs k * x s.castSucc + ct k * x t.castSucc + cl k * x last) = 0 :=
                    Finset.sum_eq_zero fun k _ => by linarith only [hcx k]
                  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at htot
                  linarith only [htot]
                · simp only [a, add_mul, one_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
                    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                  have htot : ∑ k : Fin (N + 1),
                      (y k + cr k * y r.castSucc + cs k * y s.castSucc + ct k * y t.castSucc + cl k * y last) = 0 :=
                    Finset.sum_eq_zero fun k _ => by linarith only [hcy k]
                  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at htot
                  linarith only [htot]
    · -- First `N` vectors already positively span `ℝ^2`! Express `-p_last` using `pos_zero_and_noncollinear_spans_R2`!
      right
      obtain ⟨b', hb'_nn, hb'_x, hb'_y⟩ :=
        pos_zero_and_noncollinear_spans_R2 ha'_pos ha'_x ha'_y hdet (-x (Fin.last N)) (-y (Fin.last N))
      let a : Fin (N + 1) → ℝ := Fin.lastCases 1 (fun i => a' i + b' i)
      have ha_pos : ∀ i, 0 < a i := fun i =>
        Fin.lastCases (by simp [a])
          (fun j => by simp only [a, Fin.lastCases_castSucc]; linarith only [ha'_pos j, hb'_nn j]) i
      refine ⟨⟨a, ha_pos, ?_, ?_⟩, ⟨r.castSucc, s.castSucc, hdet⟩⟩
      · rw [Fin.sum_univ_castSucc]
        simp only [a, Fin.lastCases_last, Fin.lastCases_castSucc, one_mul, add_mul, Finset.sum_add_distrib]
        change (∑ i, a' i * x' i) + (∑ i, b' i * x' i) + x (Fin.last N) = 0
        rw [ha'_x, hb'_x]; ring
      · rw [Fin.sum_univ_castSucc]
        simp only [a, Fin.lastCases_last, Fin.lastCases_castSucc, one_mul, add_mul, Finset.sum_add_distrib]
        change (∑ i, a' i * y' i) + (∑ i, b' i * y' i) + y (Fin.last N) = 0
        rw [ha'_y, hb'_y]; ring

--------------------------------------------------------------------------------
-- 3. Real Pillar 3: Zero-Kernel Tight Edge => Rank-1 SPN (Determinant-Free Schur!)
--------------------------------------------------------------------------------

/-- **Determinant-Free 1x1 Schur Complement Inertia Drop:**
    If symmetric `M` satisfies `HasInertiaTwoDecomp M` and `M a a = 1`, then its
    1x1 Schur complement `M' i j := M i j - M i a * M j a` satisfies `HasInertiaOneDecomp M'`! -/
theorem schur_complement_inertia_two_to_one {M : Matrix (Fin N) (Fin N) ℝ}
    (_hM : M.IsHermitian) (h2 : HasInertiaTwoDecomp M) {a : Fin N} (hMaa : M a a = 1) :
    HasInertiaOneDecomp (Matrix.of fun i j => M i j - M i a * M j a) := by
  rcases h2 with ⟨x, y, W, hW, hdec⟩
  -- Congruence shift `v_shift(v) = v - (∑_k M_{ak} v_k) e_a` turns `M` into `M'`!
  -- Specifically, define shifted vectors `x̃ i := x i - M i a * x a`, `ỹ i := y i - M i a * y a`!
  -- Notice `x a ^ 2 + y a ^ 2 = M a a + W a a = 1 + W a a ≥ 1 > 0`!
  have hWaa : 0 ≤ W a a := by
    have h1 := hW.2 (fun k => if k = a then 1 else 0); rw [quadFormR_e1] at h1
    have h2 : (1 : ℝ) ^ 2 * W a a = W a a := by ring
    linarith only [h1, h2]
  have hR2 : 0 < x a ^ 2 + y a ^ 2 := by
    have h1 := hdec a a
    have h2 : x a * x a + y a * y a = x a ^ 2 + y a ^ 2 := by ring
    linarith only [h1, h2, hMaa, hWaa]
  let R : ℝ := Real.sqrt (x a ^ 2 + y a ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hR2
  have hR_sq : R ^ 2 = x a ^ 2 + y a ^ 2 := Real.sq_sqrt (le_of_lt hR2)
  let c : ℝ := x a / R
  let s : ℝ := y a / R
  let xhat : Fin N → ℝ := fun i => c * x i + s * y i
  let yhat : Fin N → ℝ := fun i => -s * x i + c * y i
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h1 : c ^ 2 + s ^ 2 = (x a ^ 2 + y a ^ 2) / R ^ 2 := by dsimp [c, s]; ring
    rw [h1, ← hR_sq, div_self (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hR_pos)))]
  have hhat_eq : ∀ i j, xhat i * xhat j + yhat i * yhat j = x i * x j + y i * y j := fun i j => by
    dsimp [xhat, yhat]
    calc
      (c * x i + s * y i) * (c * x j + s * y j) + (-s * x i + c * y i) * (-s * x j + c * y j)
        = (c ^ 2 + s ^ 2) * (x i * x j + y i * y j) := by ring
      _ = x i * x j + y i * y j := by rw [hcs, one_mul]
  have hxhat_a : xhat a = R := by
    have h1 : xhat a = (x a ^ 2 + y a ^ 2) / R := by dsimp [xhat, c, s]; ring
    rw [h1, ← hR_sq]; field_simp [ne_of_gt hR_pos]; ring
  have hyhat_a : yhat a = 0 := by
    dsimp [yhat, c, s]; ring
  -- Now for any `i`, set `λ i := (xhat i - M i a * R) / R` (linear coefficient on `e_a`!)
  -- Wait: for ANY vector `v`, let `u_0(v) := v - (∑_k M_{ka} v_k) e_a`, and let `t(v) := -(∑_k xhat_k u_0(v)_k) / R`!
  -- Let `u(v) := u_0(v) + t(v) e_a = v + (∑_k α_k v_k) e_a` where `α_k := -xhat_k / R`!!
  -- CHECK THAT!! Since `xhat_a = R`:
  --   `∑_k xhat_k (v_k + (∑_j (-xhat_j/R) v_j) δ_{ka}) = ∑_k xhat_k v_k - (∑_j xhat_j v_j) = 0`!
  --   `∑_k yhat_k (v_k + ... δ_{ka}) = ∑_k yhat_k v_k` (since `yhat_a = 0`!!)!
  -- AND compute `u^T M u` TWO WAYS:
  --   Way 1: `u = u_0 + (t_tot) e_a` where `t_tot = ∑_k (M_{ka} - xhat_k / R) v_k`?
  --     Wait: `u_0 = v - (∑ M_{ka} v_k) e_a` is `M`-orthogonal to `e_a`, so:
  --     `u^T M u = u_0^T M u_0 + (t_tot)^2 * M_{aa} = v^T M' v + (∑_k (M_{ka} - xhat_k / R) v_k)^2`!!
  --   Way 2 (`M = xhat xhat^T + yhat yhat^T - W` with `xhat · u = 0` and `yhat · u = yhat · v`):
  --     `u^T M u = (yhat · v)^2 - u^T W u`!!
  --   THEREFORE:
  --     `v^T M' v = (yhat · v)^2 - [ (∑_k (M_{ka} - xhat_k / R) v_k)^2 + u^T W u ]`!!
  --   OH!! ENTRYWISE THAT IS LITERALLY:
  --     `M' i j = yhat i * yhat j - W' i j` where
  --     `W' i j = (M i a - xhat i / R) * (M j a - xhat j / R) + (Q^T W Q) i j`!!
  let α : Fin N → ℝ := fun i => -xhat i / R
  let g : Fin N → ℝ := fun i => M i a - xhat i / R
  let W' : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
    g i * g j + (W i j + α i * W a j + α j * W i a + α i * α j * W a a)
  have hW_sym : ∀ i j, W i j = W j i := hermitian_symm hW.1
  have hW'_sym : W'.IsHermitian := by
    ext i j
    simp only [W', Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [hW_sym j i, hW_sym a i, hW_sym j a]; ring
  have hW'_psd : IsPSDR W' := by
    refine ⟨hW'_sym, fun v => ?_⟩
    let u : Fin N → ℝ := fun k => v k + (if k = a then ∑ r, α r * v r else 0)
    have hq : quadFormR W' v = (∑ i, v i * g i) ^ 2 + quadFormR W u := by
      have hWu : quadFormR W u =
          quadFormR W v + 2 * (∑ r, α r * v r) * (∑ j, W a j * v j) +
          (∑ r, α r * v r) ^ 2 * W a a := by
        change quadFormR W (fun k => v k + (if k = a then ∑ r, α r * v r else 0)) = _
        rw [quadFormR_add hW.1 v (fun k => if k = a then ∑ r, α r * v r else 0),
          quadFormR_e1, bilinFormR_symm hW.1, bilinFormR_e1_left]
        ring
      rw [hWu]
      unfold quadFormR
      simp only [W', Matrix.of_apply]
      have hsplit : ∑ i, ∑ j, v i * (g i * g j + (W i j + α i * W a j + α j * W i a + α i * α j * W a a)) * v j =
          (∑ i, ∑ j, (v i * g i) * (v j * g j)) +
          (∑ i, ∑ j, v i * W i j * v j) +
          (∑ i, ∑ j, (α i * v i) * (W a j * v j)) +
          (∑ i, ∑ j, (v i * W i a) * (α j * v j)) +
          (∑ i, ∑ j, (α i * v i) * (α j * v j) * W a a) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit]
      have hg2 : ∑ i, ∑ j, (v i * g i) * (v j * g j) = (∑ i, v i * g i) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hc1 : ∑ i, ∑ j, (α i * v i) * (W a j * v j) = (∑ i, α i * v i) * (∑ j, W a j * v j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hc2 : ∑ i, ∑ j, (v i * W i a) * (α j * v j) = (∑ j, α j * v j) * (∑ i, W a i * v i) := by
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [hW_sym i a]; ring
      have haa : ∑ i, ∑ j, (α i * v i) * (α j * v j) * W a a = (∑ i, α i * v i) ^ 2 * W a a := by
        rw [sq, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hg2, hc1, hc2, haa]; ring
    rw [hq]
    exact add_nonneg (sq_nonneg _) (hW.2 u)
  -- Verify entrywise identity `M i j - M i a * M j a = yhat i * yhat j - W' i j`!
  refine ⟨yhat, W', hW'_psd, fun i j => ?_⟩
  simp only [Matrix.of_apply, W', g, α]
  have hMij := hdec i j; rw [← hhat_eq i j] at hMij
  have hMia := hdec i a; rw [← hhat_eq i a, hxhat_a, hyhat_a] at hMia
  have hMja := hdec j a; rw [← hhat_eq j a, hxhat_a, hyhat_a] at hMja
  have hMaa' := hdec a a; rw [← hhat_eq a a, hxhat_a, hyhat_a] at hMaa'
  have hWaj : W a j = W j a := hW_sym a j
  have hRne : R ≠ 0 := ne_of_gt hR_pos
  rw [hMij, hWaj]
  have h1 : W i a = xhat i * R - M i a := by linarith only [hMia]
  have h2 : W j a = xhat j * R - M j a := by linarith only [hMja]
  have h3 : W a a = R ^ 2 - 1 := by
    have hsq : R * R = R ^ 2 := by ring
    linarith only [hMaa, hMaa', hsq]
  rw [h1, h2, h3]
  field_simp [hRne]
  ring

/-- **Real Pillar 3 (Zero-Kernel Tight Edge => Rank-1 SPN over `ℝ`, All `N`):**
    If indefinite copositive `M` with `HasInertiaTwoDecomp M` has a zero-kernel tight edge
    `M a a = 1`, `M b b = 1`, `∀ k, M b k = -M a k`, then `IsRankOneSPNR M`! -/
theorem zero_kernel_tight_edge_implies_rank1_spn_real {M : Matrix (Fin N) (Fin N) ℝ}
    (hcop : IsCoposR M) (h2 : HasInertiaTwoDecomp M) (hnotpsd : ¬ IsPSDR M)
    {a b : Fin N} (hMaa : M a a = 1) (hMbb : M b b = 1)
    (hker : ∀ k : Fin N, M b k = -M a k) :
    IsRankOneSPNR M := by
  let M' : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => M i j - M i a * M j a
  have hM'_sym : M'.IsHermitian := by
    ext i j
    simp only [M', Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, hermitian_symm hcop.1 j i]
    ring
  have hqM' : ∀ v : Fin N → ℝ, quadFormR M' v = quadFormR M v - (∑ i, v i * M i a) ^ 2 := by
    intro v
    unfold quadFormR
    simp only [M', Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum, mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  -- Part 1: `M'` is copositive via exact 2-case nonnegative lift!
  have hM'_cop : IsCoposR M' := by
    refine ⟨hM'_sym, fun v hv => ?_⟩
    let c : ℝ := ∑ i : Fin N, v i * M i a
    have hba : bilinFormR M (fun k => if k = a then 1 else 0) v = c := by
      rw [bilinFormR_e1_left, one_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [hermitian_symm hcop.1 a j]; ring
    have hbb : bilinFormR M (fun k => if k = b then 1 else 0) v = -c := by
      rw [bilinFormR_e1_left, one_mul]
      simp only [c, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by rw [hker j, hermitian_symm hcop.1 a j]; ring
    by_cases hc : c ≤ 0
    · let w : Fin N → ℝ := fun k => v k + (if k = a then -c else 0)
      have hw_nn : ∀ k, 0 ≤ w k := fun k => by dsimp [w]; split_ifs <;> linarith [hv k]
      have hqw := hcop.2 w hw_nn
      have hexp : quadFormR M w = quadFormR M' v := by
        dsimp [w]
        rw [quadFormR_add hcop.1 v (fun k => if k = a then -c else 0), quadFormR_e1, hMaa,
          bilinFormR_symm hcop.1, bilinFormR_e1_left]
        have hsum : ∑ j, M a j * v j = c := by
          dsimp [c]; refine Finset.sum_congr rfl fun j _ => by rw [hermitian_symm hcop.1 a j]; ring
        rw [hsum, hqM' v]; ring
      linarith
    · let w : Fin N → ℝ := fun k => v k + (if k = b then c else 0)
      have hw_nn : ∀ k, 0 ≤ w k := fun k => by dsimp [w]; split_ifs <;> linarith [hv k]
      have hqw := hcop.2 w hw_nn
      have hexp : quadFormR M w = quadFormR M' v := by
        dsimp [w]
        rw [quadFormR_add hcop.1 v (fun k => if k = b then c else 0), quadFormR_e1, hMbb,
          bilinFormR_symm hcop.1, bilinFormR_e1_left]
        have hsum : ∑ j, M b j * v j = -c := by
          simp only [c, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by rw [hker j, hermitian_symm hcop.1 a j]; ring
        rw [hsum, hqM' v]; ring
      linarith
  -- Part 2: `HasInertiaOneDecomp M'` and `¬ IsPSDR M'` -> `IsEntryNonnegR M'` by Jargalsaikhan!
  have h1 : HasInertiaOneDecomp M' := schur_complement_inertia_two_to_one hcop.1 h2 hMaa
  have hnotpsd' : ¬ IsPSDR M' := by
    intro hpsd'
    apply hnotpsd
    refine ⟨hcop.1, fun v => ?_⟩
    have h1 := hpsd'.2 v; rw [hqM' v] at h1
    linarith [sq_nonneg (∑ i, v i * M i a)]
  have hnn' : IsEntryNonnegR M' := by
    rcases jargalsaikhan_inertia_one_real hM'_cop h1 with hpsd' | hnn
    · exact False.elim (hnotpsd' hpsd')
    · exact hnn
  refine ⟨fun i => M i a, fun i j => ?_⟩
  have h := hnn'.2 i j
  simp only [M', Matrix.of_apply] at h
  linarith

end InertiaTwoMathlib
