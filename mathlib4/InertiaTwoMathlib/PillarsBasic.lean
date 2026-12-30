/-
  InertiaTwoMathlib.RealAlgebraicPillars
  ======================================
  Real-valued (`ℝ`) lift of all remaining determinant-free algebraic, combinatorial,
  and geometric pillars required to wire the single end-to-end Mathlib4 theorem
  `copositive_inertia_two_classification_real` and `lorentzian_symanzik_all_N_spn_real`.

  Contents:
    Section 1. Real Quadratic/Bilinear Primitives & 2x2/KKT Lemmas.
    Section 2. Determinant-Free 3-Vector 2D Kernel, Rank-2 PSD Extraction,
               and Elementary 2D Half-Plane vs. Positive-Span Dichotomy.
    Section 3. Real Pillar 3 — Zero-Kernel Tight Edge => Rank-1 SPN (via 1x1 Schur + Jargalsaikhan).
    Section 4. Real Pillars 4, 5, 6, 7 — 2-Path Non-Betweenness, 4x4 Axler Dichotomy,
               4x4 Lyapunov Sign Invariance, Opposite Boundary Rays, & Grand Unit-Tight Assembly.
-/

import InertiaTwoMathlib.RealInertiaTwo

open scoped Matrix BigOperators

namespace InertiaTwoMathlib

variable {N : ℕ}

--------------------------------------------------------------------------------
-- 1. Real Quadratic/Bilinear Primitives & 2x2/KKT Lemmas
--------------------------------------------------------------------------------

theorem hermitian_symm {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) (i j : Fin N) :
    M i j = M j i := by
  have := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A i j) hM
  simpa [Matrix.conjTranspose_apply, star_trivial] using this.symm

theorem bilinFormR_symm {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) (u v : Fin N → ℝ) :
    bilinFormR M u v = bilinFormR M v u := by
  unfold bilinFormR
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hermitian_symm hM j i]; ring

theorem quadFormR_add {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) (u v : Fin N → ℝ) :
    quadFormR M (fun i => u i + v i) =
    quadFormR M u + 2 * bilinFormR M u v + quadFormR M v := by
  have hba := bilinFormR_symm hM u v
  unfold quadFormR bilinFormR at hba ⊢
  calc
    ∑ i, ∑ j, (u i + v i) * M i j * (u j + v j)
      = (∑ i, ∑ j, u i * M i j * u j) +
        (∑ i, ∑ j, u i * M i j * v j) +
        (∑ i, ∑ j, v i * M i j * u j) +
        (∑ i, ∑ j, v i * M i j * v j) := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ i, ∑ j, u i * M i j * u j) + 2 * (∑ i, ∑ j, u i * M i j * v j) +
        (∑ i, ∑ j, v i * M i j * v j) := by
          rw [← hba]; ring

theorem quadFormR_scale (M : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (v : Fin N → ℝ) :
    quadFormR M (fun i => c * v i) = c ^ 2 * quadFormR M v := by
  unfold quadFormR
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem quadFormR_rank2_sub {M W : Matrix (Fin N) (Fin N) ℝ} {x y : Fin N → ℝ}
    (hdec : ∀ i j, M i j = x i * x j + y i * y j - W i j) (v : Fin N → ℝ) :
    quadFormR M v = (∑ i, v i * x i) ^ 2 + (∑ i, v i * y i) ^ 2 - quadFormR W v := by
  unfold quadFormR
  simp only [hdec, sq, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul, mul_sub, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1; congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem quadFormR_rank1_sub {M W : Matrix (Fin N) (Fin N) ℝ} {u : Fin N → ℝ}
    (hdec : ∀ i j, M i j = u i * u j - W i j) (v : Fin N → ℝ) :
    quadFormR M v = (∑ i, v i * u i) ^ 2 - quadFormR W v := by
  unfold quadFormR
  simp only [hdec, sq, Finset.sum_mul, Finset.mul_sum, mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem quadFormR_e1 (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (a : ℝ) :
    quadFormR M (fun k => if k = i then a else 0) = a ^ 2 * M i i := by
  unfold quadFormR
  simp [ite_mul, mul_ite, sq]
  ring

theorem bilinFormR_e1_left (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (a : ℝ) (v : Fin N → ℝ) :
    bilinFormR M (fun k => if k = i then a else 0) v = a * ∑ j : Fin N, M i j * v j := by
  unfold bilinFormR
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin N, ∑ k : Fin N, (if k = i then a else 0) * M k j * v j = a * (M i j * v j) := fun j => by
    have hpt : ∀ k : Fin N, (if k = i then a else 0) * M k j * v j = if k = i then a * (M i j * v j) else 0 := fun k => by
      by_cases h : k = i
      · subst h; simp only [↓reduceIte]; ring
      · simp only [h, ↓reduceIte, zero_mul]
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hinner, Finset.mul_sum]

theorem quadFormR_e2 {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    (i j : Fin N) (a b : ℝ) :
    quadFormR M (fun k => (if k = i then a else 0) + (if k = j then b else 0)) =
    a ^ 2 * M i i + 2 * a * b * M i j + b ^ 2 * M j j := by
  rw [quadFormR_add hM (fun k => if k = i then a else 0) (fun k => if k = j then b else 0)]
  rw [quadFormR_e1, quadFormR_e1, bilinFormR_e1_left]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

theorem quadFormR_e3 {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    (i j k : Fin N) (a b c : ℝ) :
    quadFormR M (fun p => (if p = i then a else 0) + (if p = j then b else 0) +
                          (if p = k then c else 0)) =
    a ^ 2 * M i i + b ^ 2 * M j j + c ^ 2 * M k k +
    2 * a * b * M i j + 2 * a * c * M i k + 2 * b * c * M j k := by
  let u12 : Fin N → ℝ := fun p => (if p = i then a else 0) + (if p = j then b else 0)
  let u3 : Fin N → ℝ := fun p => if p = k then c else 0
  change quadFormR M (fun p => u12 p + u3 p) = _
  rw [quadFormR_add hM u12 u3, quadFormR_e2 hM i j a b, quadFormR_e1,
    bilinFormR_symm hM u12 u3, bilinFormR_e1_left]
  simp only [u12, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hermitian_symm hM k i, hermitian_symm hM k j]
  ring

theorem quadFormR_e4 {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    (i0 i1 i2 i3 : Fin N) (a b c d : ℝ) :
    quadFormR M (fun p => (if p = i0 then a else 0) + (if p = i1 then b else 0) +
                          (if p = i2 then c else 0) + (if p = i3 then d else 0)) =
    a ^ 2 * M i0 i0 + b ^ 2 * M i1 i1 + c ^ 2 * M i2 i2 + d ^ 2 * M i3 i3 +
    2 * a * b * M i0 i1 + 2 * a * c * M i0 i2 + 2 * a * d * M i0 i3 +
    2 * b * c * M i1 i2 + 2 * b * d * M i1 i3 + 2 * c * d * M i2 i3 := by
  let u123 : Fin N → ℝ := fun p =>
    (if p = i0 then a else 0) + (if p = i1 then b else 0) + (if p = i2 then c else 0)
  let u4 : Fin N → ℝ := fun p => if p = i3 then d else 0
  change quadFormR M (fun p => u123 p + u4 p) = _
  rw [quadFormR_add hM u123 u4, quadFormR_e3 hM i0 i1 i2 a b c, quadFormR_e1,
    bilinFormR_symm hM u123 u4, bilinFormR_e1_left]
  simp only [u123, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hermitian_symm hM i3 i0, hermitian_symm hM i3 i1, hermitian_symm hM i3 i2]
  ring

theorem coposR_zero_diag_nonneg {M : Matrix (Fin N) (Fin N) ℝ} (hcop : IsCoposR M)
    {i : Fin N} (hi : M i i = 0) (j : Fin N) : 0 ≤ M i j := by
  by_contra hlt
  push_neg at hlt
  let t : ℝ := (|M j j| + 1) / (-M i j)
  have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
  have hnn : ∀ k : Fin N, 0 ≤ (if k = i then t else 0) + (if k = j then 1 else 0) := fun k => by
    split_ifs <;> linarith
  have hq := hcop.2 _ hnn
  rw [quadFormR_e2 hcop.1 i j t 1, hi] at hq
  have hcalc : 2 * t * 1 * M i j = -2 * (|M j j| + 1) := by
    have hne : -M i j ≠ 0 := by linarith
    have hfac : 2 * t * 1 * M i j = -2 * (t * (-M i j)) := by ring
    rw [hfac]; dsimp [t]; rw [div_mul_cancel₀ _ hne]
  have habs : M j j ≤ |M j j| := le_abs_self _
  have hq' : 0 ≤ 2 * t * 1 * M i j + M j j := by linarith [show t ^ 2 * 0 + 2 * t * 1 * M i j + 1 ^ 2 * M j j = 2 * t * 1 * M i j + M j j by ring]
  linarith [abs_nonneg (M j j)]

theorem coposR_unit_lower_bound {M : Matrix (Fin N) (Fin N) ℝ} (hcop : IsCoposR M)
    {i j : Fin N} (hdi : M i i = 1) (hdj : M j j = 1) : -1 ≤ M i j := by
  have hnn : ∀ k : Fin N, 0 ≤ (if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0) :=
    fun k => by split_ifs <;> norm_num
  have hq := hcop.2 _ hnn
  rw [quadFormR_e2 hcop.1 i j 1 1, hdi, hdj] at hq
  linarith

theorem coposR_tight_edge_kkt {M : Matrix (Fin N) (Fin N) ℝ} (hcop : IsCoposR M)
    {i j : Fin N} (hdi : M i i = 1) (hdj : M j j = 1) (hij : M i j = -1) (k : Fin N) :
    0 ≤ M i k + M j k := by
  by_contra hlt
  push_neg at hlt
  let t : ℝ := (|M k k| + 1) / (-(M i k + M j k))
  have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
  have hnn : ∀ p : Fin N,
      0 ≤ (if p = i then t else 0) + (if p = j then t else 0) + (if p = k then 1 else 0) :=
    fun p => by split_ifs <;> linarith
  have hq := hcop.2 _ hnn
  rw [quadFormR_e3 hcop.1 i j k t t 1, hdi, hdj, hij] at hq
  have hcalc : 2 * t * 1 * M i k + 2 * t * 1 * M j k = -2 * (|M k k| + 1) := by
    have hne : -(M i k + M j k) ≠ 0 := by linarith
    have hfac : 2 * t * 1 * M i k + 2 * t * 1 * M j k = -2 * (t * (-(M i k + M j k))) := by ring
    rw [hfac]; dsimp [t]; rw [div_mul_cancel₀ _ hne]
  have habs : M k k ≤ |M k k| := le_abs_self _
  have hq' : 0 ≤ M k k + (2 * t * 1 * M i k + 2 * t * 1 * M j k) := by
    have hsimp : t ^ 2 * 1 + t ^ 2 * 1 + 1 ^ 2 * M k k + 2 * t * t * -1 + 2 * t * 1 * M i k + 2 * t * 1 * M j k =
        M k k + (2 * t * 1 * M i k + 2 * t * 1 * M j k) := by ring
    linarith
  linarith [abs_nonneg (M k k)]

--------------------------------------------------------------------------------
-- 2. 3-Vector 2D Kernel, Rank-2 PSD Extraction, & 2D Half-Plane Dichotomy
--------------------------------------------------------------------------------

/-- Elementary 3-vector 2D kernel over `ℝ`: any 3 vectors in `ℝ^2` are linearly dependent. -/
theorem three_vec_2d_kernel_real (a0 b0 a1 b1 a2 b2 : ℝ) :
    ∃ c0 c1 c2 : ℝ, (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) ∧
      c0 * a0 + c1 * a1 + c2 * a2 = 0 ∧
      c0 * b0 + c1 * b1 + c2 * b2 = 0 := by
  let d0 := a1 * b2 - b1 * a2
  let d1 := a2 * b0 - b2 * a0
  let d2 := a0 * b1 - b0 * a1
  by_cases h0 : d0 ≠ 0 ∨ d1 ≠ 0 ∨ d2 ≠ 0
  · exact ⟨d0, d1, d2, h0, by dsimp [d0, d1, d2]; ring, by dsimp [d0, d1, d2]; ring⟩
  · push_neg at h0
    by_cases ha0 : a0 = 0 ∧ b0 = 0
    · exact ⟨1, 0, 0, Or.inl one_ne_zero, by simp [ha0.1], by simp [ha0.2]⟩
    · by_cases ha0' : a0 ≠ 0
      · refine ⟨a1, -a0, 0, Or.inr (Or.inl (neg_ne_zero.mpr ha0')), by ring, ?_⟩
        have hd2 : a0 * b1 - b0 * a1 = 0 := h0.2.2
        linarith
      · push_neg at ha0'
        have hb0 : b0 ≠ 0 := fun hb => ha0 ⟨ha0', hb⟩
        refine ⟨b1, -b0, 0, Or.inr (Or.inl (neg_ne_zero.mpr hb0)), ?_, by ring⟩
        have hd2 : a0 * b1 - b0 * a1 = 0 := h0.2.2
        rw [ha0'] at hd2 ⊢; linarith

/-- **Real Spectral Rank-2 Extraction:**
    Any symmetric PSD matrix `Y` satisfying `HasInertiaTwoDecomp Y` has rank `<= 2`,
    i.e., `IsRankTwoPSDR Y`! -/
theorem psd_and_inertia_two_implies_rankTwoPSD {Y : Matrix (Fin N) (Fin N) ℝ}
    (hpsd : IsPSDR Y) (h2 : HasInertiaTwoDecomp Y) : IsRankTwoPSDR Y := by
  classical
  rcases h2 with ⟨x, y, W, hW, hdec⟩
  have hY := hpsd.1
  let U : Matrix (Fin N) (Fin N) ℝ := hY.eigenvectorUnitary
  -- Step 1: Orthonormality of columns of `U`: `U^T * U = 1`
  have hUtU : Uᵀ * U = 1 := by
    have hmem := hY.eigenvectorUnitary.2.1
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmem
  have hcol_orth : ∀ k l : Fin N, ∑ i : Fin N, U i k * U i l = if k = l then 1 else 0 := by
    intro k l
    have h := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A k l) hUtU
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  -- Evaluate `quadFormR Y` on a linear combination of eigenvectors `v i = ∑ k, c k * U i k`
  have hquad_eig : ∀ c : Fin N → ℝ,
      quadFormR Y (fun i => ∑ k : Fin N, c k * U i k) =
      ∑ k : Fin N, hY.eigenvalues k * (c k) ^ 2 := by
    intro c
    unfold quadFormR
    have hinner : ∀ i j : Fin N,
        (∑ k, c k * U i k) * Y i j * (∑ l, c l * U j l) =
        ∑ r : Fin N, hY.eigenvalues r *
          ((∑ k, c k * U i k) * U i r) * ((∑ l, c l * U j l) * U j r) := by
      intro i j
      let L := ∑ k : Fin N, c k * U i k
      let R := ∑ l : Fin N, c l * U j l
      change L * Y i j * R = ∑ r : Fin N, hY.eigenvalues r * (L * U i r) * (R * U j r)
      calc
        L * Y i j * R
          = L * (∑ r : Fin N, hY.eigenvalues r * U i r * U j r) * R := by
              rw [hermitian_entry_spectral_sum hY i j]
        _ = (∑ r : Fin N, L * (hY.eigenvalues r * U i r * U j r)) * R := by
              congr 1; exact Finset.mul_sum Finset.univ (fun r => hY.eigenvalues r * U i r * U j r) L
        _ = ∑ r : Fin N, L * (hY.eigenvalues r * U i r * U j r) * R := by
              exact Finset.sum_mul Finset.univ (fun r => L * (hY.eigenvalues r * U i r * U j r)) R
        _ = ∑ r : Fin N, hY.eigenvalues r * (L * U i r) * (R * U j r) :=
              Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hinner]
    calc
      ∑ i, ∑ j, ∑ r, hY.eigenvalues r * ((∑ k, c k * U i k) * U i r) * ((∑ l, c l * U j l) * U j r)
        = ∑ i, ∑ r, ∑ j, hY.eigenvalues r * ((∑ k, c k * U i k) * U i r) * ((∑ l, c l * U j l) * U j r) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r, ∑ i, ∑ j, hY.eigenvalues r * ((∑ k, c k * U i k) * U i r) * ((∑ l, c l * U j l) * U j r) :=
            Finset.sum_comm
      _ = ∑ r, hY.eigenvalues r *
            ((∑ i, (∑ k, c k * U i k) * U i r) * (∑ j, (∑ l, c l * U j l) * U j r)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            let f : Fin N → ℝ := fun i => (∑ k : Fin N, c k * U i k) * U i r
            change ∑ i, ∑ j, hY.eigenvalues r * f i * f j = hY.eigenvalues r * ((∑ i, f i) * (∑ j, f j))
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ r, hY.eigenvalues r * (c r) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have hdot : ∀ d : Fin N → ℝ, ∑ i : Fin N, (∑ k : Fin N, d k * U i k) * U i r = d r := by
              intro d
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              have hterm : ∀ k : Fin N, ∑ i : Fin N, d k * U i k * U i r = d k * (if k = r then 1 else 0) := by
                intro k
                calc
                  ∑ i, d k * U i k * U i r = d k * ∑ i, U i k * U i r := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
                  _ = d k * (if k = r then 1 else 0) := by rw [hcol_orth k r]
              simp [hterm]
            rw [hdot c, sq]
  -- Step 2: Every eigenvalue is `≥ 0`
  have heig_nn : ∀ k : Fin N, 0 ≤ hY.eigenvalues k := by
    intro k
    have h := hpsd.2 (fun i => ∑ r : Fin N, (if r = k then (1 : ℝ) else 0) * U i r)
    rw [hquad_eig] at h
    simpa using h
  -- Step 3: At most 2 eigenvalues are strictly positive (`S.card ≤ 2`)!
  let S : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => 0 < hY.eigenvalues k)
  have hcard : S.card ≤ 2 := by
    by_contra hgt
    push_neg at hgt
    have h3 : 3 ≤ S.card := hgt
    obtain ⟨k0, hk0, S1, hS1_sub, hk0_not, hS1_card⟩ :
        ∃ k0 ∈ S, ∃ S1 ⊆ S, k0 ∉ S1 ∧ S1.card = S.card - 1 := by
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨k0, hk0⟩ := hne
      exact ⟨k0, hk0, S.erase k0, Finset.erase_subset k0 S, Finset.not_mem_erase k0 S,
        Finset.card_erase_of_mem hk0⟩
    have hne1 : S1.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨k1, hk1⟩ := hne1
    let S2 := S1.erase k1
    have hS2_card : S2.card = S1.card - 1 := Finset.card_erase_of_mem hk1
    have hne2 : S2.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨k2, hk2⟩ := hne2
    have hne01 : k0 ≠ k1 := fun h => hk0_not (h ▸ hk1)
    have hne12 : k1 ≠ k2 := (Finset.ne_of_mem_erase hk2).symm
    have hne02 : k0 ≠ k2 := fun h => hk0_not (h ▸ (Finset.erase_subset k1 S1 hk2))
    have hk0_pos : 0 < hY.eigenvalues k0 := (Finset.mem_filter.mp hk0).2
    have hk1_pos : 0 < hY.eigenvalues k1 := (Finset.mem_filter.mp (hS1_sub hk1)).2
    have hk2_pos : 0 < hY.eigenvalues k2 :=
      (Finset.mem_filter.mp (hS1_sub (Finset.erase_subset k1 S1 hk2))).2
    -- Apply `three_vec_2d_kernel_real` to `(U_k . x, U_k . y)` for `k0, k1, k2`!
    let a0 := ∑ i : Fin N, U i k0 * x i
    let b0 := ∑ i : Fin N, U i k0 * y i
    let a1 := ∑ i : Fin N, U i k1 * x i
    let b1 := ∑ i : Fin N, U i k1 * y i
    let a2 := ∑ i : Fin N, U i k2 * x i
    let b2 := ∑ i : Fin N, U i k2 * y i
    obtain ⟨c0, c1, c2, hne_c, hkx, hky⟩ := three_vec_2d_kernel_real a0 b0 a1 b1 a2 b2
    let c : Fin N → ℝ := fun k =>
      (if k = k0 then c0 else 0) + (if k = k1 then c1 else 0) + (if k = k2 then c2 else 0)
    let v : Fin N → ℝ := fun i => ∑ k : Fin N, c k * U i k
    have hv_eq : ∀ i, v i = c0 * U i k0 + c1 * U i k1 + c2 * U i k2 := fun i => by
      simp only [v, c, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hvx : ∑ i : Fin N, v i * x i = 0 := by
      simp_rw [hv_eq]
      calc
        ∑ i, (c0 * U i k0 + c1 * U i k1 + c2 * U i k2) * x i
          = c0 * a0 + c1 * a1 + c2 * a2 := by
              simp only [a0, a1, a2, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1; congr 1
              · refine Finset.sum_congr rfl fun i _ => by ring
              · refine Finset.sum_congr rfl fun i _ => by ring
              · refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := hkx
    have hvy : ∑ i : Fin N, v i * y i = 0 := by
      simp_rw [hv_eq]
      calc
        ∑ i, (c0 * U i k0 + c1 * U i k1 + c2 * U i k2) * y i
          = c0 * b0 + c1 * b1 + c2 * b2 := by
              simp only [b0, b1, b2, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1; congr 1
              · refine Finset.sum_congr rfl fun i _ => by ring
              · refine Finset.sum_congr rfl fun i _ => by ring
              · refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := hky
    have hq_le : quadFormR Y v ≤ 0 := by
      rw [quadFormR_rank2_sub hdec v, hvx, hvy]
      have hWnn := hW.2 v; linarith
    have hq_val : quadFormR Y v =
        hY.eigenvalues k0 * c0 ^ 2 + hY.eigenvalues k1 * c1 ^ 2 + hY.eigenvalues k2 * c2 ^ 2 := by
      rw [hquad_eig c]
      have hsum : ∀ k : Fin N, hY.eigenvalues k * (c k) ^ 2 =
          (if k = k0 then hY.eigenvalues k0 * c0 ^ 2 else 0) +
          (if k = k1 then hY.eigenvalues k1 * c1 ^ 2 else 0) +
          (if k = k2 then hY.eigenvalues k2 * c2 ^ 2 else 0) := fun k => by
        by_cases h0 : k = k0
        · subst h0; simp [c, hne01, hne02]
        · by_cases h1 : k = k1
          · subst h1; simp [c, Ne.symm hne01, hne12]
          · by_cases h2 : k = k2
            · subst h2; simp [c, Ne.symm hne02, Ne.symm hne12]
            · simp [c, h0, h1, h2]
      simp_rw [hsum]
      simp [Finset.sum_add_distrib]
    have hq_pos : 0 < quadFormR Y v := by
      rw [hq_val]
      rcases hne_c with hc0 | hc1 | hc2
      · have : 0 < hY.eigenvalues k0 * c0 ^ 2 := mul_pos hk0_pos (sq_pos_of_ne_zero hc0)
        have : 0 ≤ hY.eigenvalues k1 * c1 ^ 2 := mul_nonneg (le_of_lt hk1_pos) (sq_nonneg _)
        have : 0 ≤ hY.eigenvalues k2 * c2 ^ 2 := mul_nonneg (le_of_lt hk2_pos) (sq_nonneg _)
        linarith
      · have : 0 ≤ hY.eigenvalues k0 * c0 ^ 2 := mul_nonneg (le_of_lt hk0_pos) (sq_nonneg _)
        have : 0 < hY.eigenvalues k1 * c1 ^ 2 := mul_pos hk1_pos (sq_pos_of_ne_zero hc1)
        have : 0 ≤ hY.eigenvalues k2 * c2 ^ 2 := mul_nonneg (le_of_lt hk2_pos) (sq_nonneg _)
        linarith
      · have : 0 ≤ hY.eigenvalues k0 * c0 ^ 2 := mul_nonneg (le_of_lt hk0_pos) (sq_nonneg _)
        have : 0 ≤ hY.eigenvalues k1 * c1 ^ 2 := mul_nonneg (le_of_lt hk1_pos) (sq_nonneg _)
        have : 0 < hY.eigenvalues k2 * c2 ^ 2 := mul_pos hk2_pos (sq_pos_of_ne_zero hc2)
        linarith
    linarith
  -- Step 4: Since `hY.eigenvalues k = 0` for `k ∉ S`, `Y` is a sum of at most 2 rank-1 PSD terms!
  have hY_sum : ∀ i j : Fin N, Y i j = ∑ k ∈ S, hY.eigenvalues k * U i k * U j k := by
    intro i j
    rw [hermitian_entry_spectral_sum hY i j, ← Finset.sum_add_sum_compl S]
    have hzero : ∑ k ∈ Sᶜ, hY.eigenvalues k * U i k * U j k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hle : hY.eigenvalues k ≤ 0 := by
        have hnot : k ∉ S := Finset.mem_compl.mp hk
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact hnot
      have heq0 : hY.eigenvalues k = 0 := le_antisymm hle (heig_nn k)
      simp [heq0]
    rw [hzero, add_zero]
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · refine ⟨fun _ => 0, fun _ => 0, fun i j => ?_⟩
    rw [hY_sum i j, Finset.card_eq_zero.mp h0, Finset.sum_empty]; ring
  · rcases Finset.card_eq_one.mp h1 with ⟨k0, hSk⟩
    have hm0 : k0 ∈ S := by rw [hSk]; simp
    have hk0 : 0 < hY.eigenvalues k0 := (Finset.mem_filter.mp hm0).2
    refine ⟨fun i => Real.sqrt (hY.eigenvalues k0) * U i k0, fun _ => 0, fun i j => ?_⟩
    rw [hY_sum i j, hSk, Finset.sum_singleton]
    have hsq := Real.mul_self_sqrt (le_of_lt hk0)
    calc
      hY.eigenvalues k0 * U i k0 * U j k0
        = (Real.sqrt (hY.eigenvalues k0) * Real.sqrt (hY.eigenvalues k0)) * U i k0 * U j k0 := by rw [hsq]
      _ = Real.sqrt (hY.eigenvalues k0) * U i k0 * (Real.sqrt (hY.eigenvalues k0) * U j k0) + 0 * 0 := by ring
  · rcases Finset.card_eq_two.mp h2 with ⟨k0, k1, hne, hSk⟩
    have hm0 : k0 ∈ S := by rw [hSk]; simp
    have hm1 : k1 ∈ S := by rw [hSk]; simp
    have hk0 : 0 < hY.eigenvalues k0 := (Finset.mem_filter.mp hm0).2
    have hk1 : 0 < hY.eigenvalues k1 := (Finset.mem_filter.mp hm1).2
    refine ⟨fun i => Real.sqrt (hY.eigenvalues k0) * U i k0,
            fun i => Real.sqrt (hY.eigenvalues k1) * U i k1, fun i j => ?_⟩
    rw [hY_sum i j, hSk, Finset.sum_pair hne]
    have hsq0 := Real.mul_self_sqrt (le_of_lt hk0)
    have hsq1 := Real.mul_self_sqrt (le_of_lt hk1)
    calc
      hY.eigenvalues k0 * U i k0 * U j k0 + hY.eigenvalues k1 * U i k1 * U j k1
        = (Real.sqrt (hY.eigenvalues k0) * Real.sqrt (hY.eigenvalues k0)) * U i k0 * U j k0 +
          (Real.sqrt (hY.eigenvalues k1) * Real.sqrt (hY.eigenvalues k1)) * U i k1 * U j k1 := by rw [hsq0, hsq1]
      _ = Real.sqrt (hY.eigenvalues k0) * U i k0 * (Real.sqrt (hY.eigenvalues k0) * U j k0) +
          Real.sqrt (hY.eigenvalues k1) * U i k1 * (Real.sqrt (hY.eigenvalues k1) * U j k1) := by ring

/-- Helper: If `a > 0` satisfies `∑ a_i p_i = 0` AND `{p_i}` contains two linearly independent
    vectors `(r, s)`, then `{p_i}` positively spans all of `ℝ^2`! -/
theorem pos_zero_and_noncollinear_spans_R2 {x y : Fin N → ℝ}
    {a : Fin N → ℝ} (ha : ∀ i, 0 < a i)
    (hax : ∑ i, a i * x i = 0) (hay : ∑ i, a i * y i = 0)
    {r s : Fin N} (hdet : x r * y s - y r * x s ≠ 0) (X Z : ℝ) :
    ∃ b : Fin N → ℝ, (∀ i, 0 ≤ b i) ∧ ∑ i, b i * x i = X ∧ ∑ i, b i * y i = Z := by
  let D := x r * y s - y r * x s
  let c1 := (X * y s - Z * x s) / D
  let c2 := (x r * Z - y r * X) / D
  have hne : r ≠ s := fun h => by subst h; exact hdet (by ring)
  let K : ℝ := (|c1| / a r) + (|c2| / a s) + 1
  have hK_nn : 0 ≤ K := by
    have h1 : 0 ≤ |c1| / a r := div_nonneg (abs_nonneg _) (le_of_lt (ha r))
    have h2 : 0 ≤ |c2| / a s := div_nonneg (abs_nonneg _) (le_of_lt (ha s))
    dsimp [K]; linarith
  let b : Fin N → ℝ := fun i => K * a i + (if i = r then c1 else 0) + (if i = s then c2 else 0)
  have hb_nn : ∀ i, 0 ≤ b i := fun i => by
    dsimp [b]
    by_cases hr : i = r
    · subst hr
      simp only [↓reduceIte, hne, add_zero]
      have h1 : |c1| ≤ K * a i := by
        have hdiv : |c1| / a i ≤ K := by
          have h2 : 0 ≤ |c2| / a s := div_nonneg (abs_nonneg _) (le_of_lt (ha s))
          dsimp [K]; linarith
        exact (div_le_iff₀ (ha i)).mp hdiv
      linarith [neg_abs_le c1]
    · by_cases hs : i = s
      · subst hs
        simp only [hr, ↓reduceIte, add_zero]
        have h1 : |c2| ≤ K * a i := by
          have hdiv : |c2| / a i ≤ K := by
            have h2 : 0 ≤ |c1| / a r := div_nonneg (abs_nonneg _) (le_of_lt (ha r))
            dsimp [K]; linarith
          exact (div_le_iff₀ (ha i)).mp hdiv
        linarith [neg_abs_le c2]
      · simp only [hr, hs, ↓reduceIte, add_zero]
        exact mul_nonneg hK_nn (le_of_lt (ha i))
  refine ⟨b, hb_nn, ?_, ?_⟩
  · simp only [b, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hKa : ∑ i, K * a i * x i = K * ∑ i, a i * x i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hKa, hax, mul_zero, zero_add]
    dsimp [c1, c2, D]; field_simp [hdet]; ring
  · simp only [b, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hKa : ∑ i, K * a i * y i = K * ∑ i, a i * y i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hKa, hay, mul_zero, zero_add]
    dsimp [c1, c2, D]; field_simp [hdet]; ring

end InertiaTwoMathlib
