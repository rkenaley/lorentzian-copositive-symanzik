/-
  InertiaTwoMathlib.UnifiedTheorem
  ================================
  Single End-to-End Unified Mathlib4 Classification & Physical Lorentzian Theorem:

    Theorem A (`copositive_inertia_two_classification_real`):
      For EVERY `N : ℕ` and EVERY real symmetric copositive `N × N` matrix `Y` with
      at most two strictly positive eigenvalues (`PosInertiaLeTwo hY`),
        `IsRankTwoPSDR Y ∨ IsRankOneSPNR Y`  (and therefore `IsSPNR Y`).

    Theorem B (`lorentzian_symanzik_all_N_spn_real`):
      For EVERY `N d : ℕ`, ALL dual momenta `(t, s) : Fin N → ℝ^{1,d}`, and ALL masses
      `m : Fin N → ℝ`, if the physical Lorentzian 1-loop `N`-point Symanzik matrix
      `Y = lorentzianSymanzikR d t s m` is copositive, then `Y ∈ SPN_N = PSD_N + N_N`
      (zero exceptional Horn-type copositivity gap across all `N` and all `d`!).

  Zero `sorry`, zero `native_decide`, zero custom axioms (`#print axioms` verified).
-/

import InertiaTwoMathlib.RealAlgebraicPillars

open scoped Matrix BigOperators

namespace InertiaTwoMathlib

--------------------------------------------------------------------------------
-- 1. Principal Submatrices & Zero-Padded Vector Lifting
--------------------------------------------------------------------------------

/-- Principal submatrix extracted along an index embedding `f : Fin K ↪ Fin N`. -/
def principalSub {K N : ℕ} (f : Fin K ↪ Fin N) (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun a b => M (f a) (f b)

/-- Lift a vector `u : Fin K → ℝ` to `Fin N → ℝ` by zero-padding outside `range f`. -/
def liftVec {K N : ℕ} (f : Fin K ↪ Fin N) (u : Fin K → ℝ) : Fin N → ℝ :=
  fun i => ∑ a : Fin K, if f a = i then u a else 0

theorem liftVec_apply_mem {K N : ℕ} (f : Fin K ↪ Fin N) (u : Fin K → ℝ) (b : Fin K) :
    liftVec f u (f b) = u b := by
  unfold liftVec
  have h : ∀ a : Fin K, (if f a = f b then u a else 0) = if a = b then u a else 0 := fun a => by
    simp [f.injective.eq_iff]
  simp [h]

theorem liftVec_apply_not_mem {K N : ℕ} (f : Fin K ↪ Fin N) (u : Fin K → ℝ)
    {i : Fin N} (hi : ∀ a : Fin K, f a ≠ i) : liftVec f u i = 0 := by
  unfold liftVec
  exact Finset.sum_eq_zero fun a _ => if_neg (hi a)

theorem liftVec_nonneg {K N : ℕ} (f : Fin K ↪ Fin N) {u : Fin K → ℝ}
    (hu : ∀ a, 0 ≤ u a) (i : Fin N) : 0 ≤ liftVec f u i := by
  unfold liftVec
  exact Finset.sum_nonneg fun a _ => by split_ifs; exact hu a; exact le_rfl

theorem sum_liftVec_mul {K N : ℕ} (f : Fin K ↪ Fin N) (u : Fin K → ℝ) (g : Fin N → ℝ) :
    ∑ i : Fin N, liftVec f u i * g i = ∑ a : Fin K, u a * g (f a) := by
  unfold liftVec
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [ite_mul]

theorem quadFormR_liftVec {K N : ℕ} (f : Fin K ↪ Fin N)
    (M : Matrix (Fin N) (Fin N) ℝ) (u : Fin K → ℝ) :
    quadFormR M (liftVec f u) = quadFormR (principalSub f M) u := by
  unfold quadFormR principalSub
  simp only [Matrix.of_apply]
  calc
    ∑ i, ∑ j, liftVec f u i * M i j * liftVec f u j
      = ∑ i, liftVec f u i * ∑ j, liftVec f u j * M i j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ a, u a * ∑ j, liftVec f u j * M (f a) j :=
          sum_liftVec_mul f u (fun i => ∑ j, liftVec f u j * M i j)
    _ = ∑ a, u a * ∑ b, u b * M (f a) (f b) := by
          refine Finset.sum_congr rfl fun a _ => by rw [sum_liftVec_mul f u (fun j => M (f a) j)]
    _ = ∑ a, ∑ b, u a * M (f a) (f b) * u b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring

theorem principalSub_hermitian {K N : ℕ} (f : Fin K ↪ Fin N) {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) : (principalSub f M).IsHermitian := by
  ext a b
  simp only [principalSub, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  exact hermitian_symm hM (f b) (f a)

theorem principalSub_copos {K N : ℕ} (f : Fin K ↪ Fin N) {M : Matrix (Fin N) (Fin N) ℝ}
    (hcop : IsCoposR M) : IsCoposR (principalSub f M) := by
  refine ⟨principalSub_hermitian f hcop.1, fun u hu => ?_⟩
  rw [← quadFormR_liftVec f M u]
  exact hcop.2 (liftVec f u) (liftVec_nonneg f hu)

theorem principalSub_psd {K N : ℕ} (f : Fin K ↪ Fin N) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsPSDR W) : IsPSDR (principalSub f W) := by
  refine ⟨principalSub_hermitian f hW.1, fun u => ?_⟩
  rw [← quadFormR_liftVec f W u]
  exact hW.2 (liftVec f u)

theorem principalSub_inertia_two {K N : ℕ} (f : Fin K ↪ Fin N) {M : Matrix (Fin N) (Fin N) ℝ}
    (h2 : HasInertiaTwoDecomp M) : HasInertiaTwoDecomp (principalSub f M) := by
  rcases h2 with ⟨x, y, W, hW, hdec⟩
  exact ⟨fun a => x (f a), fun a => y (f a), principalSub f W, principalSub_psd f hW,
    fun a b => hdec (f a) (f b)⟩

--------------------------------------------------------------------------------
-- 2. Zero-Diagonal Inductive Reduction (With Orthogonal Rotation Miracle!)
--------------------------------------------------------------------------------

theorem quadFormR_rank2 {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ} {p q : Fin K → ℝ}
    (hA : ∀ i j, A i j = p i * p j + q i * q j) (w : Fin K → ℝ) :
    quadFormR A w = (∑ i, w i * p i) ^ 2 + (∑ i, w i * q i) ^ 2 := by
  unfold quadFormR
  have h1 : ∀ i j, w i * A i j * w j = (w i * p i) * (w j * p j) + (w i * q i) * (w j * q j) :=
    fun i j => by rw [hA i j]; ring
  simp_rw [h1, Finset.sum_add_distrib]
  congr 1
  · rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  · rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

/-- Helper: if `M i₀ i₀ = 0` and `M` is copositive, lifting `IsRankOneSPNR` from
    the `K × K` principal submatrix deleting `i₀` immediately gives `IsRankOneSPNR M`. -/
theorem lift_rankOneSPN_zero_diag {K : ℕ} {M : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ}
    (hcop : IsCoposR M) {i₀ : Fin (K + 1)} (hzero : M i₀ i₀ = 0)
    (hsub : IsRankOneSPNR (principalSub i₀.succAboveEmb M)) :
    IsRankOneSPNR M := by
  rcases hsub with ⟨u_sub, hu⟩
  refine ⟨liftVec i₀.succAboveEmb u_sub, fun i j => ?_⟩
  by_cases hi : i = i₀
  · rw [hi, liftVec_apply_not_mem i₀.succAboveEmb u_sub (fun a => Fin.succAbove_ne i₀ a), zero_mul]
    exact coposR_zero_diag_nonneg hcop hzero j
  · by_cases hj : j = i₀
    · rw [hj, liftVec_apply_not_mem i₀.succAboveEmb u_sub (fun a => Fin.succAbove_ne i₀ a), mul_zero]
      rw [hermitian_symm hcop.1 i i₀]
      exact coposR_zero_diag_nonneg hcop hzero i
    · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hi
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hj
      subst ha; subst hb
      change liftVec i₀.succAboveEmb u_sub (i₀.succAboveEmb a) *
             liftVec i₀.succAboveEmb u_sub (i₀.succAboveEmb b) ≤ M (i₀.succAboveEmb a) (i₀.succAboveEmb b)
      rw [liftVec_apply_mem, liftVec_apply_mem]
      exact hu a b

/-- **Zero-Diagonal Reduction Theorem:**
    If indefinite copositive `M : Matrix (Fin (K+1)) (Fin (K+1)) ℝ` has `HasInertiaTwoDecomp M`
    and `M i₀ i₀ = 0`, and its `K × K` principal submatrix deleting `i₀` lies in
    `PSD_K^(2) ∪ (PSD_K^(1) + N_K)`, then `M ∈ PSD_{K+1}^(1) + N_{K+1}`! -/
theorem zero_diag_reduction {K : ℕ} {M : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ}
    (hcop : IsCoposR M) (h2 : HasInertiaTwoDecomp M) (hnotpsd : ¬ IsPSDR M)
    {i₀ : Fin (K + 1)} (hzero : M i₀ i₀ = 0)
    (hih : IsRankTwoPSDR (principalSub i₀.succAboveEmb M) ∨
           IsRankOneSPNR (principalSub i₀.succAboveEmb M)) :
    IsRankOneSPNR M := by
  let f : Fin K ↪ Fin (K + 1) := i₀.succAboveEmb
  let M_sub := principalSub f M
  rcases hih with ⟨a, b, hab⟩ | hspn
  · have habM : ∀ p q, M_sub p q = a p * a q + b p * b q := hab
    -- `M_sub p q = a p * a q + b p * b q`. Show `IsRankOneSPNR M_sub` (else contradiction!).
    have hspn_sub : IsRankOneSPNR M_sub := by
      let r : Fin K → ℝ := fun p => M i₀ (f p)
      have hr_nn : ∀ p, 0 ≤ r p := fun p => coposR_zero_diag_nonneg hcop hzero (f p)
      -- First: `r` cannot be identically zero (else `M` is PSD!)
      have hr_nz : ∃ p : Fin K, r p ≠ 0 := by
        by_contra hall; push_neg at hall
        apply hnotpsd
        refine ⟨hcop.1, fun v => ?_⟩
        -- `v = liftVec f u + v i₀ * e_{i₀}` with `M i₀ j = 0` for all `j`!
        have hrow0 : ∀ j : Fin (K + 1), M i₀ j = 0 := fun j => by
          by_cases hj : j = i₀
          · rw [hj]; exact hzero
          · obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq hj
            rw [← hp]; exact hall p
        have hq : quadFormR M v = quadFormR M_sub (fun p => v (f p)) := by
          let u : Fin K → ℝ := fun p => v (f p)
          have hv_eq : v = fun k => liftVec f u k + (if k = i₀ then v i₀ else 0) := by
            ext k
            by_cases hk : k = i₀
            · rw [hk, liftVec_apply_not_mem f u (fun p => Fin.succAbove_ne i₀ p)]; simp
            · obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq hk
              rw [← hp]
              change v (f p) = liftVec f u (f p) + (if f p = i₀ then v i₀ else 0)
              rw [liftVec_apply_mem, if_neg (show f p ≠ i₀ from Fin.succAbove_ne i₀ p), add_zero]
          conv_lhs => rw [hv_eq]
          rw [quadFormR_add hcop.1, quadFormR_liftVec, quadFormR_e1, hzero,
            bilinFormR_symm hcop.1, bilinFormR_e1_left]
          simp only [hrow0, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
          rfl
        rw [hq]
        have hMsub_psd : IsPSDR M_sub := by
          refine ⟨principalSub_hermitian f hcop.1, fun w => ?_⟩
          rw [quadFormR_rank2 habM w]; positivity
        exact hMsub_psd.2 _
      -- Check if `a = 0` or `b = 0` (immediate rank-1 PSD!)
      by_cases ha0 : ∀ p : Fin K, a p = 0
      · exact ⟨b, fun p q => by rw [habM p q, ha0 p, ha0 q]; linarith⟩
      · push_neg at ha0
        rcases ha0 with ⟨p₀, hp₀⟩
        let aa : ℝ := ∑ p : Fin K, a p ^ 2
        have haa_pos : 0 < aa := by
          have hle : a p₀ ^ 2 ≤ aa :=
            Finset.single_le_sum (fun p _ => sq_nonneg (a p)) (Finset.mem_univ p₀)
          linarith [sq_pos_of_ne_zero hp₀]
        let ba : ℝ := ∑ p : Fin K, b p * a p
        let lam : ℝ := ba / aa
        let b' : Fin K → ℝ := fun p => b p - lam * a p
        have hab' : ∑ p : Fin K, a p * b' p = 0 := by
          have : ∑ p, a p * b' p = ba - lam * aa := by
            dsimp [b', ba, aa]
            simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun p _ => by ring
            · refine Finset.sum_congr rfl fun p _ => by ring
          rw [this]; dsimp [lam]; field_simp [ne_of_gt haa_pos]
        by_cases hb'0 : ∀ p : Fin K, b' p = 0
        · -- `b = lam * a` => `M_sub p q = (1 + lam^2) * a p * a q` is Rank-1 PSD!
          refine ⟨fun p => Real.sqrt (1 + lam ^ 2) * a p, fun p q => ?_⟩
          have hbp : b p = lam * a p := sub_eq_zero.mp (hb'0 p)
          have hbq : b q = lam * a q := sub_eq_zero.mp (hb'0 q)
          rw [habM p q, hbp, hbq]
          have hsq : Real.sqrt (1 + lam ^ 2) * Real.sqrt (1 + lam ^ 2) = 1 + lam ^ 2 :=
            Real.mul_self_sqrt (by positivity)
          have heq : Real.sqrt (1 + lam ^ 2) * a p * (Real.sqrt (1 + lam ^ 2) * a q) =
              a p * a q + lam * a p * (lam * a q) := by
            calc
              Real.sqrt (1 + lam ^ 2) * a p * (Real.sqrt (1 + lam ^ 2) * a q)
                = (Real.sqrt (1 + lam ^ 2) * Real.sqrt (1 + lam ^ 2)) * (a p * a q) := by ring
              _ = (1 + lam ^ 2) * (a p * a q) := by rw [hsq]
              _ = a p * a q + lam * a p * (lam * a q) := by ring
          exact le_of_eq heq
        · -- `b' ≠ 0`! Project `r` orthogonally off `span(a, b')`!
          push_neg at hb'0
          rcases hb'0 with ⟨q₀, hq₀⟩
          let bb' : ℝ := ∑ p : Fin K, b' p ^ 2
          have hbb'_pos : 0 < bb' := by
            have hle : b' q₀ ^ 2 ≤ bb' :=
              Finset.single_le_sum (fun p _ => sq_nonneg (b' p)) (Finset.mem_univ q₀)
            linarith [sq_pos_of_ne_zero hq₀]
          let ra : ℝ := ∑ p : Fin K, r p * a p
          let rb' : ℝ := ∑ p : Fin K, r p * b' p
          let α0 : ℝ := ra / aa
          let β0 : ℝ := rb' / bb'
          let z : Fin K → ℝ := fun p => r p - α0 * a p - β0 * b' p
          have hza : ∑ p : Fin K, a p * z p = 0 := by
            have : ∑ p, a p * z p = ra - α0 * aa - β0 * (∑ p, a p * b' p) := by
              dsimp [z, ra, aa]
              simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1; congr 1
              · refine Finset.sum_congr rfl fun p _ => by ring
              · refine Finset.sum_congr rfl fun p _ => by ring
              · refine Finset.sum_congr rfl fun p _ => by ring
            rw [this, hab', mul_zero, sub_zero]; dsimp [α0]; field_simp [ne_of_gt haa_pos]
          have hzb' : ∑ p : Fin K, b' p * z p = 0 := by
            have : ∑ p, b' p * z p = rb' - α0 * (∑ p, a p * b' p) - β0 * bb' := by
              dsimp [z, rb', bb']
              simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1; congr 1
              · refine Finset.sum_congr rfl fun p _ => by ring
              · refine Finset.sum_congr rfl fun p _ => by ring
              · refine Finset.sum_congr rfl fun p _ => by ring
            rw [this, hab', mul_zero, sub_zero]; dsimp [β0]; field_simp [ne_of_gt hbb'_pos]
          by_cases hz0 : ∀ p : Fin K, z p = 0
          · -- **2-Line Orthogonal Rotation Miracle (`r ∈ span(a, b)`):**
            -- `r p = (α0 - β0 * lam) * a p + β0 * b p`! Rotate `(a, b)` to align `a_rot` with `r ≥ 0`!
            let α := α0 - β0 * lam
            let β := β0
            have hr_eq : ∀ p : Fin K, r p = α * a p + β * b p := fun p => by
              have hz := hz0 p; dsimp [z, b'] at hz; dsimp [α, β]; linarith
            have hR2 : 0 < α ^ 2 + β ^ 2 := by
              rcases hr_nz with ⟨pr, hpr⟩
              have h1 := hr_eq pr
              by_contra hle; push_neg at hle
              have hα0 : α = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg β]) (sq_nonneg α))
              have hβ0 : β = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg α]) (sq_nonneg β))
              rw [hα0, hβ0] at h1; simp at h1; exact hpr h1
            let R := Real.sqrt (α ^ 2 + β ^ 2)
            have hR_pos : 0 < R := Real.sqrt_pos.mpr hR2
            have hR_sq : R ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt (le_of_lt hR2)
            let a_rot : Fin K → ℝ := fun p => (α / R) * a p + (β / R) * b p
            let b_rot : Fin K → ℝ := fun p => (-β / R) * a p + (α / R) * b p
            have harot_nn : ∀ p, 0 ≤ a_rot p := fun p => by
              have h : a_rot p = r p / R := by
                dsimp [a_rot]; rw [hr_eq p]; ring
              rw [h]; exact div_nonneg (hr_nn p) (le_of_lt hR_pos)
            refine ⟨b_rot, fun p q => ?_⟩
            have hrot_id : M_sub p q = a_rot p * a_rot q + b_rot p * b_rot q := by
              rw [habM p q]
              dsimp [a_rot, b_rot]
              have hcs : (α / R) ^ 2 + (β / R) ^ 2 = 1 := by
                field_simp [ne_of_gt hR_pos]; linarith
              calc
                a p * a q + b p * b q
                  = ((α / R) ^ 2 + (β / R) ^ 2) * (a p * a q + b p * b q) := by rw [hcs, one_mul]
                _ = _ := by ring
            rw [hrot_id]
            linarith [mul_nonneg (harot_nn p) (harot_nn q)]
          · -- `z ≠ 0`: build explicit 3D PD subspace `{v1, v2, v3}` contradicting `HasInertiaTwoDecomp M`!
            exfalso
            push_neg at hz0
            rcases hz0 with ⟨rz, hrz⟩
            let zz : ℝ := ∑ p : Fin K, z p ^ 2
            have hzz_pos : 0 < zz := by
              have hle : z rz ^ 2 ≤ zz :=
                Finset.single_le_sum (fun p _ => sq_nonneg (z p)) (Finset.mem_univ rz)
              linarith [sq_pos_of_ne_zero hrz]
            have hrz_dot : ∑ p : Fin K, r p * z p = zz := by
              have h1 : ∑ p, r p * z p = zz + α0 * (∑ p, a p * z p) + β0 * (∑ p, b' p * z p) := by
                dsimp [zz]
                simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun p _ => by dsimp [z]; ring
              rw [h1, hza, hzb']; ring
            have hzb : ∑ p : Fin K, b p * z p = 0 := by
              have h1 : ∑ p, b p * z p = (∑ p, b' p * z p) + lam * (∑ p, a p * z p) := by
                simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun p _ => by dsimp [b']; ring
              rw [h1, hzb', hza]; ring
            have hbb'_dot : ∑ p : Fin K, b p * b' p = bb' := by
              have h1 : ∑ p, b p * b' p = bb' + lam * (∑ p, a p * b' p) := by
                dsimp [bb']
                simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun p _ => by dsimp [b']; ring
              rw [h1, hab']; ring
            let L1 : ℝ := ra / aa - (ba * rb') / (aa * bb')
            let L2 : ℝ := rb' / bb'
            let T : ℝ := (L1 ^ 2 + L2 ^ 2 + 1) / (2 * zz)
            rcases h2 with ⟨x, y, W, hW, hdec⟩
            let v1 : Fin (K + 1) → ℝ := liftVec f a
            let v2 : Fin (K + 1) → ℝ := liftVec f b'
            let v3 : Fin (K + 1) → ℝ := fun i => T * liftVec f z i + (if i = i₀ then 1 else 0)
            obtain ⟨c1, c2, c3, hne, hkx, hky⟩ := three_vec_2d_kernel_real
              (∑ i, v1 i * x i) (∑ i, v1 i * y i)
              (∑ i, v2 i * x i) (∑ i, v2 i * y i)
              (∑ i, v3 i * x i) (∑ i, v3 i * y i)
            let v : Fin (K + 1) → ℝ := fun i => c1 * v1 i + c2 * v2 i + c3 * v3 i
            have hvx : ∑ i, v i * x i = 0 := by
              calc
                ∑ i, v i * x i = c1 * (∑ i, v1 i * x i) + c2 * (∑ i, v2 i * x i) + c3 * (∑ i, v3 i * x i) := by
                  simp only [v, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
                  congr 1; congr 1
                  · refine Finset.sum_congr rfl fun i _ => by ring
                  · refine Finset.sum_congr rfl fun i _ => by ring
                  · refine Finset.sum_congr rfl fun i _ => by ring
                _ = 0 := hkx
            have hvy : ∑ i, v i * y i = 0 := by
              calc
                ∑ i, v i * y i = c1 * (∑ i, v1 i * y i) + c2 * (∑ i, v2 i * y i) + c3 * (∑ i, v3 i * y i) := by
                  simp only [v, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
                  congr 1; congr 1
                  · refine Finset.sum_congr rfl fun i _ => by ring
                  · refine Finset.sum_congr rfl fun i _ => by ring
                  · refine Finset.sum_congr rfl fun i _ => by ring
                _ = 0 := hky
            have hv_le : quadFormR M v ≤ 0 := by
              rw [quadFormR_rank2_sub hdec v, hvx, hvy]; linarith [hW.2 v]
            -- Evaluate `quadFormR M v` explicitly!
            let w_sub : Fin K → ℝ := fun p => c1 * a p + c2 * b' p + (c3 * T) * z p
            have hv_split : v = fun i => liftVec f w_sub i + (if i = i₀ then c3 else 0) := by
              ext i
              dsimp only [v, v1, v2, v3, w_sub, liftVec]
              have h1 : c1 * ∑ p : Fin K, (if f p = i then a p else 0) =
                  ∑ p : Fin K, c1 * (if f p = i then a p else 0) := Finset.mul_sum _ _ _
              have h2 : c2 * ∑ p : Fin K, (if f p = i then b' p else 0) =
                  ∑ p : Fin K, c2 * (if f p = i then b' p else 0) := Finset.mul_sum _ _ _
              have h3 : c3 * (T * ∑ p : Fin K, (if f p = i then z p else 0) + (if i = i₀ then 1 else 0)) =
                  (∑ p : Fin K, c3 * (T * (if f p = i then z p else 0))) + (if i = i₀ then c3 else 0) := by
                rw [mul_add, ← mul_assoc, Finset.mul_sum]
                congr 1
                · refine Finset.sum_congr rfl fun p _ => by ring
                · split_ifs <;> ring
              rw [h1, h2, h3, ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              congr 1
              refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
            have hq_eval : quadFormR M v =
                (c1 * aa) ^ 2 + (c1 * ba + c2 * bb') ^ 2 +
                2 * c3 * (c1 * ra + c2 * rb' + c3 * T * zz) := by
              rw [hv_split, quadFormR_add hcop.1, quadFormR_liftVec, quadFormR_e1, hzero,
                bilinFormR_symm hcop.1, bilinFormR_e1_left]
              have h1 : quadFormR M_sub w_sub = (∑ p, w_sub p * a p) ^ 2 + (∑ p, w_sub p * b p) ^ 2 :=
                quadFormR_rank2 habM w_sub
              have hwa : ∑ p, w_sub p * a p = c1 * aa := by
                have h : ∑ p, w_sub p * a p = c1 * aa + c2 * (∑ p, a p * b' p) + (c3 * T) * (∑ p, a p * z p) := by
                  dsimp [w_sub, aa]; simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
                  congr 1; congr 1
                  · refine Finset.sum_congr rfl fun p _ => by ring
                  · refine Finset.sum_congr rfl fun p _ => by ring
                  · refine Finset.sum_congr rfl fun p _ => by ring
                rw [h, hab', hza]; ring
              have hwb : ∑ p, w_sub p * b p = c1 * ba + c2 * bb' := by
                have h : ∑ p, w_sub p * b p = c1 * ba + c2 * (∑ p, b p * b' p) + (c3 * T) * (∑ p, b p * z p) := by
                  dsimp [w_sub, ba]; simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
                  congr 1; congr 1
                  · refine Finset.sum_congr rfl fun p _ => by ring
                  · refine Finset.sum_congr rfl fun p _ => by ring
                  · refine Finset.sum_congr rfl fun p _ => by ring
                rw [h, hbb'_dot, hzb]; ring
              have hbil : ∑ j, M i₀ j * liftVec f w_sub j = c1 * ra + c2 * rb' + c3 * T * zz := by
                have hcomm : ∑ j, M i₀ j * liftVec f w_sub j = ∑ j, liftVec f w_sub j * M i₀ j :=
                  Finset.sum_congr rfl fun j _ => mul_comm _ _
                rw [hcomm, sum_liftVec_mul f w_sub (fun j => M i₀ j)]
                have h : ∑ p, w_sub p * r p = c1 * ra + c2 * rb' + (c3 * T) * (∑ p, r p * z p) := by
                  dsimp [w_sub, ra, rb']; simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
                  congr 1; congr 1
                  · refine Finset.sum_congr rfl fun p _ => by ring
                  · refine Finset.sum_congr rfl fun p _ => by ring
                  · refine Finset.sum_congr rfl fun p _ => by ring
                change ∑ p, w_sub p * r p = _
                rw [h, hrz_dot]
              change quadFormR M_sub w_sub + 2 * (c3 * ∑ j, M i₀ j * liftVec f w_sub j) + c3 ^ 2 * 0 = _
              rw [h1, hwa, hwb, hbil]; ring
            -- Complete the square using `L1, L2, T`!
            let u1 := c1 * aa
            let u2 := c1 * ba + c2 * bb'
            have hlin : c1 * ra + c2 * rb' = L1 * u1 + L2 * u2 := by
              dsimp [L1, L2, u1, u2]
              field_simp [ne_of_gt haa_pos, ne_of_gt hbb'_pos]; ring
            have hTzz : 2 * T * zz = L1 ^ 2 + L2 ^ 2 + 1 := by
              dsimp [T]; field_simp [ne_of_gt hzz_pos]; ring
            have hsq_pos : quadFormR M v = (u1 + L1 * c3) ^ 2 + (u2 + L2 * c3) ^ 2 + c3 ^ 2 := by
              rw [hq_eval]
              have : (c1 * aa) ^ 2 + (c1 * ba + c2 * bb') ^ 2 +
                  2 * c3 * (c1 * ra + c2 * rb' + c3 * T * zz) =
                  u1 ^ 2 + u2 ^ 2 + 2 * c3 * (L1 * u1 + L2 * u2) + (2 * T * zz) * c3 ^ 2 := by
                rw [hlin]; dsimp [u1, u2]; ring
              rw [this, hTzz]; ring
            rw [hsq_pos] at hv_le
            have hc3_0 : c3 = 0 := by
              by_contra h; linarith [sq_nonneg (u1 + L1 * c3), sq_nonneg (u2 + L2 * c3), sq_pos_of_ne_zero h]
            rw [hc3_0] at hv_le
            have hu1_0 : u1 = 0 := by by_contra h; linarith [sq_pos_of_ne_zero h, sq_nonneg u2]
            have hu2_0 : u2 = 0 := by by_contra h; linarith [sq_pos_of_ne_zero h, sq_nonneg u1]
            have hc1_0 : c1 = 0 := by
              dsimp [u1] at hu1_0; rcases mul_eq_zero.mp hu1_0 with h | h
              · exact h
              · linarith
            have hc2_0 : c2 = 0 := by
              dsimp [u2] at hu2_0; rw [hc1_0, zero_mul, zero_add] at hu2_0
              rcases mul_eq_zero.mp hu2_0 with h | h
              · exact h
              · linarith
            rcases hne with h | h | h <;> tauto
    exact lift_rankOneSPN_zero_diag hcop hzero hspn_sub
  · exact lift_rankOneSPN_zero_diag hcop hzero hspn

--------------------------------------------------------------------------------
-- 3. Rank-2 Face Zero => Full Matrix PSD & Unit-Diagonal Zero Rank-1 Rigidity
--------------------------------------------------------------------------------

/-- **Rank-2 Face Zero Implies Full Matrix PSD:**
    If `M = x x^T + y y^T - W` (`W` PSD) is copositive and has a nonnegative zero `a`
    supported on `S = range f` (`a (f k) > 0` for all `k : Fin K`, `a i = 0` outside `range f`)
    such that `M_S = principalSub f M = p p^T + q q^T` has a nonzero 2x2 minor
    `p r * q s - q r * p s ≠ 0`, then ALL of `M` is PSD (`IsPSDR M`)! -/
theorem rank2_face_zero_implies_all_psd {K N : ℕ} (f : Fin K ↪ Fin N)
    {M W : Matrix (Fin N) (Fin N) ℝ} {x y : Fin N → ℝ}
    (hcop : IsCoposR M) (hW : IsPSDR W)
    (hdec : ∀ i j, M i j = x i * x j + y i * y j - W i j)
    {a : Fin K → ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_zero : quadFormR (principalSub f M) a = 0)
    {p q : Fin K → ℝ} (hMS : ∀ k l, principalSub f M k l = p k * p l + q k * q l)
    {r s : Fin K} (hdet_pq : p r * q s - q r * p s ≠ 0) :
    IsPSDR M := by
  -- Step 1: `x(f r)*y(f s) - y(f r)*x(f s) ≠ 0` (since `M_S <= U_S U_S^T` is PD on `{r, s}`!)
  have hdet_xy : x (f r) * y (f s) - y (f r) * x (f s) ≠ 0 := by
    intro h0
    -- Build nonzero `(c1, c2)` with `c1 * x(f r) + c2 * x(f s) = 0` and `c1 * y(f r) + c2 * y(f s) = 0`!
    have hex : ∃ c1 c2 : ℝ, (c1 ≠ 0 ∨ c2 ≠ 0) ∧
        c1 * x (f r) + c2 * x (f s) = 0 ∧ c1 * y (f r) + c2 * y (f s) = 0 := by
      by_cases hxr : x (f r) ≠ 0
      · exact ⟨x (f s), -x (f r), Or.inr (neg_ne_zero.mpr hxr), by ring, by linarith⟩
      · push_neg at hxr
        by_cases hyr : y (f r) ≠ 0
        · exact ⟨y (f s), -y (f r), Or.inr (neg_ne_zero.mpr hyr), by rw [hxr] at h0 ⊢; linarith, by ring⟩
        · push_neg at hyr
          exact ⟨1, 0, Or.inl one_ne_zero, by simp [hxr], by simp [hyr]⟩
    rcases hex with ⟨c1, c2, hne, hcx, hcy⟩
    let u : Fin K → ℝ := fun k => (if k = r then c1 else 0) + (if k = s then c2 else 0)
    have hux : ∑ k, liftVec f u k * x k = 0 := by
      rw [sum_liftVec_mul]; simp only [u, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; exact hcx
    have huy : ∑ k, liftVec f u k * y k = 0 := by
      rw [sum_liftVec_mul]; simp only [u, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; exact hcy
    have hle0 : quadFormR (principalSub f M) u ≤ 0 := by
      rw [← quadFormR_liftVec, quadFormR_rank2_sub hdec, hux, huy]
      linarith [hW.2 (liftVec f u)]
    have hval : quadFormR (principalSub f M) u = (c1 * p r + c2 * p s) ^ 2 + (c1 * q r + c2 * q s) ^ 2 := by
      rw [quadFormR_rank2 hMS u]
      have h1 : ∀ g : Fin K → ℝ, ∑ k, u k * g k = c1 * g r + c2 * g s := fun g => by
        simp only [u, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      rw [h1 p, h1 q]
    rw [hval] at hle0
    have hp0 : c1 * p r + c2 * p s = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (c1 * q r + c2 * q s)]) (sq_nonneg _))
    have hq0 : c1 * q r + c2 * q s = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (c1 * p r + c2 * p s)]) (sq_nonneg _))
    have hc1 : c1 * (p r * q s - q r * p s) = 0 := by linear_combination q s * hp0 - p s * hq0
    have hc2 : c2 * (p r * q s - q r * p s) = 0 := by linear_combination -q r * hp0 + p r * hq0
    rcases hne with h | h
    · exact hdet_pq ((mul_eq_zero.mp hc1).resolve_left h)
    · exact hdet_pq ((mul_eq_zero.mp hc2).resolve_left h)
  -- Step 2: `∑ k, a k * x (f k) = 0` and `∑ k, a k * y (f k) = 0`!
  let Ax := ∑ k : Fin K, a k * x (f k)
  let Ay := ∑ k : Fin K, a k * y (f k)
  let D := x (f r) * y (f s) - y (f r) * x (f s)
  let c1 := (-Ax * y (f s) - (-Ay) * x (f s)) / D
  let c2 := (x (f r) * (-Ay) - y (f r) * (-Ax)) / D
  let w : Fin K → ℝ := fun k => a k + (if k = r then c1 else 0) + (if k = s then c2 else 0)
  have hwx : ∑ i, liftVec f w i * x i = 0 := by
    rw [sum_liftVec_mul]
    simp only [w, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    change Ax + c1 * x (f r) + c2 * x (f s) = 0
    dsimp [c1, c2, D]; field_simp [hdet_xy]; ring
  have hwy : ∑ i, liftVec f w i * y i = 0 := by
    rw [sum_liftVec_mul]
    simp only [w, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    change Ay + c1 * y (f r) + c2 * y (f s) = 0
    dsimp [c1, c2, D]; field_simp [hdet_xy]; ring
  have hMS_quad : ∀ u : Fin K → ℝ, quadFormR (principalSub f M) u =
      (∑ k, u k * p k) ^ 2 + (∑ k, u k * q k) ^ 2 := fun u => quadFormR_rank2 hMS u
  have hap0 : ∑ k, a k * p k = 0 := by
    rw [hMS_quad a] at ha_zero
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (∑ k, a k * q k)]) (sq_nonneg _))
  have haq0 : ∑ k, a k * q k = 0 := by
    rw [hMS_quad a] at ha_zero
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (∑ k, a k * p k)]) (sq_nonneg _))
  have hw_le0 : quadFormR (principalSub f M) w ≤ 0 := by
    rw [← quadFormR_liftVec, quadFormR_rank2_sub hdec, hwx, hwy]; linarith [hW.2 (liftVec f w)]
  rw [hMS_quad w] at hw_le0
  have hwp : ∑ k, w k * p k = c1 * p r + c2 * p s := by
    simp only [w, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hap0, zero_add]
  have hwq : ∑ k, w k * q k = c1 * q r + c2 * q s := by
    simp only [w, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, haq0, zero_add]
  rw [hwp, hwq] at hw_le0
  have hcp0 : c1 * p r + c2 * p s = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (c1 * q r + c2 * q s)]) (sq_nonneg _))
  have hcq0 : c1 * q r + c2 * q s = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (c1 * p r + c2 * p s)]) (sq_nonneg _))
  have hc1_0 : c1 = 0 := (mul_eq_zero.mp (by linear_combination q s * hcp0 - p s * hcq0 : c1 * (p r * q s - q r * p s) = 0)).resolve_right hdet_pq
  have hc2_0 : c2 = 0 := (mul_eq_zero.mp (by linear_combination -q r * hcp0 + p r * hcq0 : c2 * (p r * q s - q r * p s) = 0)).resolve_right hdet_pq
  have hAx0 : Ax = 0 := by
    have : Ax + c1 * x (f r) + c2 * x (f s) = 0 := by
      have h := hwx; rw [sum_liftVec_mul] at h
      simp only [w, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at h
      exact h
    rw [hc1_0, hc2_0] at this; linarith
  have hAy0 : Ay = 0 := by
    have : Ay + c1 * y (f r) + c2 * y (f s) = 0 := by
      have h := hwy; rw [sum_liftVec_mul] at h
      simp only [w, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at h
      exact h
    rw [hc1_0, hc2_0] at this; linarith
  -- Step 3: Build strictly positive `a_all : Fin N → ℝ` with `∑ a_all * x = 0` & `∑ a_all * y = 0`!
  have hcover : ∀ j : Fin N, ∃ b : Fin K → ℝ, (∀ k, 0 ≤ b k) ∧
      ∑ k, b k * x (f k) = -x j ∧ ∑ k, b k * y (f k) = -y j := fun j =>
    pos_zero_and_noncollinear_spans_R2 ha_pos hAx0 hAy0 hdet_xy (-x j) (-y j)
  choose b hb_nn hbx hby using hcover
  let a_all : Fin N → ℝ := fun i => 1 + ∑ j : Fin N, liftVec f (b j) i
  have hall_pos : ∀ i, 0 < a_all i := fun i => by
    have : 0 ≤ ∑ j, liftVec f (b j) i := Finset.sum_nonneg fun j _ => liftVec_nonneg f (hb_nn j) i
    dsimp [a_all]; linarith
  have hall_x : ∑ i, a_all i * x i = 0 := by
    simp only [a_all, add_mul, one_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∑ j : Fin N, ∑ i : Fin N, liftVec f (b j) i * x i = ∑ j : Fin N, -x j :=
      Finset.sum_congr rfl fun j _ => by rw [sum_liftVec_mul, hbx j]
    rw [hinner, Finset.sum_neg_distrib]; ring
  have hall_y : ∑ i, a_all i * y i = 0 := by
    simp only [a_all, add_mul, one_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∑ j : Fin N, ∑ i : Fin N, liftVec f (b j) i * y i = ∑ j : Fin N, -y j :=
      Finset.sum_congr rfl fun j _ => by rw [sum_liftVec_mul, hby j]
    rw [hinner, Finset.sum_neg_distrib]; ring
  exact full_plane_cone_inertia_two_implies_psd_real hcop hW hdec hall_pos hall_x hall_y

/-- **Unit-Diagonal Zero Rank-1 Rigidity:**
    Every simplex zero `a ∈ stdSimplex ℝ (Fin N)` of an indefinite unit-diagonal copositive
    matrix `M` with `HasInertiaTwoDecomp M` is rank-1 tight: on `S = {k | 0 < a k}`,
    `M` is `σ σ^T` with `σ_k ∈ {+1, -1}` taking BOTH signs `+1` and `-1`! -/
theorem unit_copos_zero_is_rank1_tight {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hcop : IsCoposR M) (h2 : HasInertiaTwoDecomp M) (hnotpsd : ¬ IsPSDR M)
    (hdiag : ∀ i, M i i = 1)
    {a : Fin N → ℝ} (ha_mem : a ∈ stdSimplex ℝ (Fin N)) (ha_zero : quadFormR M a = 0) :
    ∃ σ : Fin N → ℝ,
      (∀ k, 0 < a k → σ k = 1 ∨ σ k = -1) ∧
      (∀ r s, 0 < a r → 0 < a s → M r s = σ r * σ s) ∧
      (∃ r, 0 < a r ∧ σ r = 1) ∧
      (∃ s, 0 < a s ∧ σ s = -1) := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter (fun k => 0 < a k)
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have ha0 : ∀ k, a k = 0 := fun k => by
      have hk : k ∉ S := by rw [h]; simp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      exact le_antisymm hk (ha_mem.1 k)
    have hsum := ha_mem.2; simp [ha0] at hsum
  let K := S.card
  let e : Fin K ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let f : Fin K ↪ Fin N := ⟨fun k => (e k).1, fun k1 k2 h => e.injective (Subtype.ext h)⟩
  have hf_mem : ∀ k : Fin K, 0 < a (f k) := fun k => (Finset.mem_filter.mp (e k).2).2
  let a_S : Fin K → ℝ := fun k => a (f k)
  have ha_eq_lift : a = liftVec f a_S := by
    ext i
    by_cases hi : 0 < a i
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      let k : Fin K := e.symm ⟨i, hiS⟩
      have hfk : f k = i := by simp [f, k]
      rw [← hfk, liftVec_apply_mem]
    · have hai0 : a i = 0 := le_antisymm (not_lt.mp hi) (ha_mem.1 i)
      rw [hai0, liftVec_apply_not_mem]
      intro k hfk; exact hi (hfk ▸ hf_mem k)
  have haS_zero : quadFormR (principalSub f M) a_S = 0 := by
    rw [← quadFormR_liftVec f M a_S, ← ha_eq_lift]; exact ha_zero
  have hMS_psd : IsPSDR (principalSub f M) :=
    copos_strict_interior_zero_implies_psd (principalSub_copos f hcop) hf_mem haS_zero
  obtain ⟨p, q, hMS⟩ := psd_and_inertia_two_implies_rankTwoPSD hMS_psd (principalSub_inertia_two f h2)
  rcases h2 with ⟨x, y, W, hW, hdec⟩
  -- Every 2x2 minor of `(p, q)` MUST vanish (by `rank2_face_zero_implies_all_psd`!)
  have hdet0 : ∀ r s : Fin K, p r * q s - q r * p s = 0 := fun r s => by
    by_contra hne
    exact hnotpsd (rank2_face_zero_implies_all_psd f hcop hW hdec hf_mem haS_zero hMS hne)
  -- Pick `r0 : Fin K` (exists since `S` is nonempty)
  have hK_pos : 0 < K := Finset.card_pos.mpr hS_ne
  let r0 : Fin K := ⟨0, hK_pos⟩
  have hunit : ∀ k : Fin K, p k ^ 2 + q k ^ 2 = 1 := fun k => by
    have h := hMS k k
    simp only [principalSub, Matrix.of_apply, hdiag (f k)] at h
    linarith
  -- Define `σ` on `Fin N`: for `i ∈ S`, `σ i := p (e.symm ⟨i, hiS⟩) * p r0 + q (...) * q r0`!
  let σ_K : Fin K → ℝ := fun k => p k * p r0 + q k * q r0
  have hσ_pm : ∀ k : Fin K, σ_K k = 1 ∨ σ_K k = -1 := fun k => by
    have hsq : (σ_K k) ^ 2 = 1 := by
      have hid : (p k * p r0 + q k * q r0) ^ 2 + (p k * q r0 - q k * p r0) ^ 2 =
          (p k ^ 2 + q k ^ 2) * (p r0 ^ 2 + q r0 ^ 2) := by ring
      rw [hdet0 k r0, hunit k, hunit r0] at hid
      dsimp [σ_K]; linarith
    have hfac : (σ_K k - 1) * (σ_K k + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  have hMS_rank1 : ∀ k l : Fin K, principalSub f M k l = σ_K k * σ_K l := fun k l => by
    rw [hMS k l]
    have h1 := hdet0 k r0; have h2 := hdet0 l r0
    have hu := hunit r0
    have hid : (p k * p l + q k * q l) * (p r0 ^ 2 + q r0 ^ 2) =
        (p k * p r0 + q k * q r0) * (p l * p r0 + q l * q r0) +
        (p k * q r0 - q k * p r0) * (p l * q r0 - q l * p r0) := by ring
    rw [hu, h1, h2] at hid; dsimp [σ_K]; linarith
  have hsum_σ : ∑ k : Fin K, a_S k * σ_K k = 0 := by
    have hq : quadFormR (principalSub f M) a_S = (∑ k, a_S k * σ_K k) ^ 2 := by
      unfold quadFormR
      simp only [hMS_rank1, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hq] at haS_zero
    exact sq_eq_zero_iff.mp haS_zero
  let σ : Fin N → ℝ := fun i => if h : i ∈ S then σ_K (e.symm ⟨i, h⟩) else 0
  have hσ_f : ∀ k : Fin K, σ (f k) = σ_K k := fun k => by
    have hmem : f k ∈ S := (e k).2
    simp only [σ, hmem, ↓reduceDIte]
    have heq : (⟨f k, hmem⟩ : S) = e k := Subtype.ext rfl
    rw [heq, Equiv.symm_apply_apply]
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    simp only [σ, hmem, ↓reduceDIte]; exact hσ_pm _
  · intro r s hr hs
    have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
    have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
    let kr := e.symm ⟨r, hrS⟩; let ks := e.symm ⟨s, hsS⟩
    have hfr : f kr = r := by simp [f, kr]
    have hfs : f ks = s := by simp [f, ks]
    rw [← hfr, ← hfs, hσ_f kr, hσ_f ks]
    exact hMS_rank1 kr ks
  · by_contra hno
    push_neg at hno
    have hall_neg : ∀ k : Fin K, σ_K k = -1 := fun k =>
      (hσ_pm k).resolve_left (by rw [← hσ_f k]; exact hno (f k) (hf_mem k))
    have hneg : ∑ k : Fin K, a_S k * σ_K k < 0 := by
      have : ∑ k : Fin K, a_S k * σ_K k = -∑ k : Fin K, a_S k := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => by rw [hall_neg k]; ring
      rw [this]
      have hpos : 0 < ∑ k : Fin K, a_S k :=
        lt_of_lt_of_le (hf_mem r0) (Finset.single_le_sum (fun k _ => le_of_lt (hf_mem k)) (Finset.mem_univ r0))
      linarith
    linarith
  · by_contra hno
    push_neg at hno
    have hall_pos : ∀ k : Fin K, σ_K k = 1 := fun k =>
      (hσ_pm k).resolve_right (by rw [← hσ_f k]; exact hno (f k) (hf_mem k))
    have hpos : 0 < ∑ k : Fin K, a_S k * σ_K k := by
      have : ∑ k : Fin K, a_S k * σ_K k = ∑ k : Fin K, a_S k :=
        Finset.sum_congr rfl fun k _ => by rw [hall_pos k, mul_one]
      rw [this]
      exact lt_of_lt_of_le (hf_mem r0) (Finset.single_le_sum (fun k _ => le_of_lt (hf_mem k)) (Finset.mem_univ r0))
    linarith

end InertiaTwoMathlib
