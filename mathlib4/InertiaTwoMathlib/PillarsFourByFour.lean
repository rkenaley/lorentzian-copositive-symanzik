import InertiaTwoMathlib.PillarsBasic

open scoped Matrix BigOperators

namespace InertiaTwoMathlib

variable {N : ℕ}

--------------------------------------------------------------------------------
-- 4. Real Pillars 4, 5, 6, 7: 2-Path, 4x4 Dichotomy, Lyapunov, & Grand Assembly
--------------------------------------------------------------------------------

/-- 2D cross product over `ℝ`. -/
def cross2R (x y : Fin N → ℝ) (i j : Fin N) : ℝ :=
  x i * y j - y i * x j

/-- **Real Pillar 4 (2-Path Tight Edge KKT & Angle Non-Betweenness over `ℝ`):** -/
theorem two_path_tight_edge_real {M W : Matrix (Fin N) (Fin N) ℝ} {x y : Fin N → ℝ}
    (hcop : IsCoposR M) (hW : IsPSDR W)
    (hdec : ∀ a b, M a b = x a * x b + y a * y b - W a b)
    {i j k : Fin N} (hdi : M i i = 1) (hdj : M j j = 1) (hdk : M k k = 1)
    (hij : M i j = -1) (hjk : M j k = -1) :
    1 ≤ M i k ∧
    (∀ α β γ : ℝ, 0 < α → 0 < β → 0 < γ →
      γ * x j = α * x i + β * x k → γ * y j = α * y i + β * y k → False) := by
  have hMik : 1 ≤ M i k := by
    have := coposR_tight_edge_kkt hcop hdi hdj hij k; linarith
  refine ⟨hMik, fun α β γ hα hβ hγ hxe hye => ?_⟩
  let z : Fin N → ℝ := fun p =>
    (if p = i then α else 0) + (if p = j then -γ else 0) + (if p = k then β else 0)
  have hzx : ∑ p, z p * x p = 0 := by
    simp only [z, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; linarith
  have hzy : ∑ p, z p * y p = 0 := by
    simp only [z, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; linarith
  have hz_le : quadFormR M z ≤ 0 := by
    rw [quadFormR_rank2_sub hdec z, hzx, hzy]; linarith [hW.2 z]
  have hz_val : quadFormR M z = (α + β + γ) ^ 2 + 2 * (M i k - 1) * (α * β) := by
    dsimp [z]; rw [quadFormR_e3 hcop.1 i j k α (-γ) β, hdi, hdj, hdk, hij, hjk]; ring
  have h1 : 0 < (α + β + γ) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have h2 : 0 ≤ (M i k - 1) * (α * β) := mul_nonneg (by linarith) (le_of_lt (mul_pos hα hβ))
  linarith

/-- Explicit 4x4 tight-edge block quadratic form over `ℝ` (`s = 1`). -/
def quad4R (p q r t z0 z1 z2 z3 : ℝ) : ℝ :=
  (z0 - z1) ^ 2 + (z2 - z3) ^ 2 +
  2 * (p * z0 * z2 + q * z0 * z3 + r * z1 * z2 + t * z1 * z3)

/-- **Real Pillar 5 (Universal 4x4 Determinant-Free Axler Dichotomy over `ℝ`):** -/
theorem four_by_four_tight_block_dichotomy_real
    (p q r t : ℝ)
    (hp_lb : -1 ≤ p) (hq_lb : -1 ≤ q) (hr_lb : -1 ≤ r) (ht_lb : -1 ≤ t)
    (hkkt_pr : 0 ≤ p + r) (hkkt_qt : 0 ≤ q + t)
    (hkkt_pq : 0 ≤ p + q) (hkkt_rt : 0 ≤ r + t)
    (hS : 0 < p + q + r + t)
    (x0 y0 x1 y1 x2 y2 x3 y3 : ℝ)
    (hle : ∀ z0 z1 z2 z3 : ℝ,
      quad4R p q r t z0 z1 z2 z3 ≤
      (z0 * x0 + z1 * x1 + z2 * x2 + z3 * x3) ^ 2 +
      (z0 * y0 + z1 * y1 + z2 * y2 + z3 * y3) ^ 2) :
    let S := p + q + r + t
    let D := p * t - q * r
    (S ≤ D ∨ S ≤ -D) ∧ D ≠ 0 ∧ (0 < D → 1 ≤ p ∧ 1 ≤ t) ∧ (D < 0 → 1 ≤ q ∧ 1 ≤ r) := by
  intro S D
  have hS' : 0 < S := hS
  let A1 := (p + q) - (r + t)
  let A2 := (p + r) - (q + t)
  obtain ⟨c0, c1, c2, hne, hkx, hky⟩ := three_vec_2d_kernel_real
    (x0 + x1 + x2 + x3) (y0 + y1 + y2 + y3)
    ((S - A1) * x0 + (-S - A1) * x1) ((S - A1) * y0 + (-S - A1) * y1)
    ((S - A2) * x2 + (-S - A2) * x3) ((S - A2) * y2 + (-S - A2) * y3)
  let u1 := S - A1
  let v1 := -S - A1
  let u2 := S - A2
  let v2 := -S - A2
  let z0 := c0 + c1 * u1
  let z1 := c0 + c1 * v1
  let z2 := c0 + c2 * u2
  let z3 := c0 + c2 * v2
  have hzx : z0 * x0 + z1 * x1 + z2 * x2 + z3 * x3 = 0 := by
    have hid : ∀ (c0 c1 c2 u1 v1 u2 v2 x0 x1 x2 x3 : ℝ),
        (c0 + c1 * u1) * x0 + (c0 + c1 * v1) * x1 + (c0 + c2 * u2) * x2 + (c0 + c2 * v2) * x3 =
        c0 * (x0 + x1 + x2 + x3) + c1 * (u1 * x0 + v1 * x1) + c2 * (u2 * x2 + v2 * x3) := by
      intros; ring
    rw [hid c0 c1 c2 u1 v1 u2 v2 x0 x1 x2 x3]; exact hkx
  have hzy : z0 * y0 + z1 * y1 + z2 * y2 + z3 * y3 = 0 := by
    have hid : ∀ (c0 c1 c2 u1 v1 u2 v2 y0 y1 y2 y3 : ℝ),
        (c0 + c1 * u1) * y0 + (c0 + c1 * v1) * y1 + (c0 + c2 * u2) * y2 + (c0 + c2 * v2) * y3 =
        c0 * (y0 + y1 + y2 + y3) + c1 * (u1 * y0 + v1 * y1) + c2 * (u2 * y2 + v2 * y3) := by
      intros; ring
    rw [hid c0 c1 c2 u1 v1 u2 v2 y0 y1 y2 y3]; exact hky
  have hq_le : quad4R p q r t z0 z1 z2 z3 ≤ 0 := by
    have h := hle z0 z1 z2 z3; rw [hzx, hzy] at h; simpa using h
  have hG3 : quad4R p q r t z0 z1 z2 z3 =
      2 * S * c0 ^ 2 + 4 * S * (S * c1 ^ 2 + 2 * D * c1 * c2 + S * c2 ^ 2) := by
    have hstep1 : ∀ (p q r t c0 c1 c2 u1 v1 u2 v2 : ℝ),
        quad4R p q r t (c0 + c1 * u1) (c0 + c1 * v1) (c0 + c2 * u2) (c0 + c2 * v2) =
        2 * (p + q + r + t) * c0 ^ 2 +
        (u1 - v1) ^ 2 * c1 ^ 2 + (u2 - v2) ^ 2 * c2 ^ 2 +
        2 * ((p + q) * u1 + (r + t) * v1) * c0 * c1 +
        2 * ((p + r) * u2 + (q + t) * v2) * c0 * c2 +
        2 * (p * u1 * u2 + q * u1 * v2 + r * v1 * u2 + t * v1 * v2) * c1 * c2 := by
      intros; unfold quad4R; ring
    have hu1v1 : u1 - v1 = 2 * S := by
      exact (fun s a : ℝ => by ring : ∀ s a : ℝ, (s - a) - (-s - a) = 2 * s) S A1
    have hu2v2 : u2 - v2 = 2 * S := by
      exact (fun s a : ℝ => by ring : ∀ s a : ℝ, (s - a) - (-s - a) = 2 * s) S A2
    have hu1' : u1 = 2 * (r + t) := by dsimp [u1, A1, S]; ring
    have hv1' : v1 = -2 * (p + q) := by dsimp [v1, A1, S]; ring
    have hu2' : u2 = 2 * (q + t) := by dsimp [u2, A2, S]; ring
    have hv2' : v2 = -2 * (p + r) := by dsimp [v2, A2, S]; ring
    have hc01 : (p + q) * u1 + (r + t) * v1 = 0 := by rw [hu1', hv1']; ring
    have hc02 : (p + r) * u2 + (q + t) * v2 = 0 := by rw [hu2', hv2']; ring
    have hc12 : p * u1 * u2 + q * u1 * v2 + r * v1 * u2 + t * v1 * v2 = 4 * S * D := by
      rw [hu1', hv1', hu2', hv2']; dsimp [S, D]; ring
    have hmain := hstep1 p q r t c0 c1 c2 u1 v1 u2 v2
    change quad4R p q r t z0 z1 z2 z3 = _ at hmain
    rw [hmain, hu1v1, hu2v2, hc01, hc02, hc12]
    exact (fun s d c0 c1 c2 : ℝ => by ring :
      ∀ s d c0 c1 c2 : ℝ,
        2 * s * c0 ^ 2 + (2 * s) ^ 2 * c1 ^ 2 + (2 * s) ^ 2 * c2 ^ 2 +
        2 * 0 * c0 * c1 + 2 * 0 * c0 * c2 + 2 * (4 * s * d) * c1 * c2 =
        2 * s * c0 ^ 2 + 4 * s * (s * c1 ^ 2 + 2 * d * c1 * c2 + s * c2 ^ 2)) S D c0 c1 c2
  have habs : S ≤ D ∨ S ≤ -D := by
    by_contra hnot
    push_neg at hnot
    have hdiff : 0 < S ^ 2 - D ^ 2 := by
      have hprod : 0 < (S - D) * (S + D) := mul_pos (by linarith only [hnot.1]) (by linarith only [hnot.2])
      have hid := (fun s d : ℝ => by ring : ∀ s d : ℝ, (s - d) * (s + d) = s ^ 2 - d ^ 2) S D
      linarith only [hprod, hid]
    have hid1 := (fun s d a b : ℝ => by ring :
      ∀ s d a b : ℝ, s * (s * a ^ 2 + 2 * d * a * b + s * b ^ 2) =
        (s * a + d * b) ^ 2 + (s ^ 2 - d ^ 2) * b ^ 2) S D c1 c2
    have hid2 := (fun s d a b : ℝ => by ring :
      ∀ s d a b : ℝ, s * (s * a ^ 2 + 2 * d * a * b + s * b ^ 2) =
        (d * a + s * b) ^ 2 + (s ^ 2 - d ^ 2) * a ^ 2) S D c1 c2
    have h2d_nn : 0 ≤ S * c1 ^ 2 + 2 * D * c1 * c2 + S * c2 ^ 2 := by
      have hprod : 0 ≤ S * (S * c1 ^ 2 + 2 * D * c1 * c2 + S * c2 ^ 2) := by
        rw [hid1]; exact add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hdiff) (sq_nonneg _))
      exact nonneg_of_mul_nonneg_right hprod hS
    rw [hG3] at hq_le
    rcases hne with hc0 | hc1 | hc2
    · have h1 : 0 < 2 * S * c0 ^ 2 := mul_pos (by linarith only [hS']) (sq_pos_of_ne_zero hc0)
      have h2 : 0 ≤ 4 * S * (S * c1 ^ 2 + 2 * D * c1 * c2 + S * c2 ^ 2) := mul_nonneg (by linarith only [hS']) h2d_nn
      linarith only [hq_le, h1, h2]
    · have hprod : 0 < S * (S * c1 ^ 2 + 2 * D * c1 * c2 + S * c2 ^ 2) := by
        rw [hid2]; linarith only [sq_nonneg (D * c1 + S * c2), mul_pos hdiff (sq_pos_of_ne_zero hc1)]
      have h2d_pos : 0 < S * c1 ^ 2 + 2 * D * c1 * c2 + S * c2 ^ 2 := pos_of_mul_pos_right hprod (le_of_lt hS')
      have h1 : 0 ≤ 2 * S * c0 ^ 2 := mul_nonneg (by linarith only [hS']) (sq_nonneg c0)
      have h2 : 0 < 4 * S * (S * c1 ^ 2 + 2 * D * c1 * c2 + S * c2 ^ 2) := mul_pos (by linarith only [hS']) h2d_pos
      linarith only [hq_le, h1, h2]
    · have hprod : 0 < S * (S * c1 ^ 2 + 2 * D * c1 * c2 + S * c2 ^ 2) := by
        rw [hid1]; linarith only [sq_nonneg (S * c1 + D * c2), mul_pos hdiff (sq_pos_of_ne_zero hc2)]
      have h2d_pos : 0 < S * c1 ^ 2 + 2 * D * c1 * c2 + S * c2 ^ 2 := pos_of_mul_pos_right hprod (le_of_lt hS')
      have h1 : 0 ≤ 2 * S * c0 ^ 2 := mul_nonneg (by linarith only [hS']) (sq_nonneg c0)
      have h2 : 0 < 4 * S * (S * c1 ^ 2 + 2 * D * c1 * c2 + S * c2 ^ 2) := mul_pos (by linarith only [hS']) h2d_pos
      linarith only [hq_le, h1, h2]
  have hD_ne : D ≠ 0 := by
    rcases habs with h1 | h2
    · linarith only [h1, hS']
    · linarith only [h2, hS']
  refine ⟨habs, hD_ne, ?_, ?_⟩
  · intro hDpos
    have hge : S ≤ D := by
      rcases habs with h1 | h2
      · exact h1
      · linarith only [h2, hDpos, hS']
    have hfac : (q + 1) * (r + 1) ≤ (p - 1) * (t - 1) := by
      have hid : (p - 1) * (t - 1) - (q + 1) * (r + 1) = D - S := by dsimp [D, S]; ring
      linarith only [hge, hid]
    have hgap : (q + 1) * (r + 1) - (1 - p) * (1 - t) = (p + q) * (r + 1) + (1 - p) * (r + t) := by ring
    have hqr_nn : 0 ≤ (q + 1) * (r + 1) := mul_nonneg (by linarith only [hq_lb]) (by linarith only [hr_lb])
    have hnot_plt : ¬ p < 1 := by
      intro hp
      have hgap_pos : 0 < (p + q) * (r + 1) + (1 - p) * (r + t) := by
        by_cases hrt0 : r + t = 0
        · have hpq_pos : 0 < p + q := by linarith only [hS, hrt0]
          by_cases hr0 : r + 1 = 0
          · linarith only [hr0, hkkt_pr, hp]
          · have hr_pos : 0 < r + 1 := lt_of_le_of_ne (by linarith only [hr_lb]) (Ne.symm hr0)
            have h1 := mul_pos hpq_pos hr_pos
            have h2 := mul_nonneg (show 0 ≤ 1 - p by linarith only [hp]) hkkt_rt
            linarith only [h1, h2]
        · have hrt_pos : 0 < r + t := lt_of_le_of_ne hkkt_rt (Ne.symm hrt0)
          have h1 := mul_nonneg hkkt_pq (show 0 ≤ r + 1 by linarith only [hr_lb])
          have h2 := mul_pos (show 0 < 1 - p by linarith only [hp]) hrt_pos
          linarith only [h1, h2]
      have hsym : (p - 1) * (t - 1) = (1 - p) * (1 - t) := by ring
      linarith only [hfac, hgap, hgap_pos, hsym]
    have hp : 1 ≤ p := not_lt.mp hnot_plt
    refine ⟨hp, ?_⟩
    by_contra ht; push_neg at ht
    have hpeq : p = 1 := by
      by_contra hne_p
      have hpgt : 0 < p - 1 := by linarith only [lt_of_le_of_ne hp (Ne.symm hne_p)]
      have htlt : 0 < 1 - t := by linarith only [ht]
      have hneg : (p - 1) * (t - 1) = -((p - 1) * (1 - t)) := by ring
      linarith only [hfac, hqr_nn, hneg, mul_pos hpgt htlt]
    rw [hpeq] at hfac
    have h0 : (q + 1) * (r + 1) = 0 := by
      have hz : (1 - 1) * (t - 1) = (0 : ℝ) := by ring
      linarith only [hfac, hqr_nn, hz]
    rcases mul_eq_zero.mp h0 with hq0 | hr0
    · linarith only [hq0, hkkt_qt, ht]
    · linarith only [hr0, hkkt_rt, ht]
  · intro hDneg
    have hge : S ≤ -D := by
      rcases habs with h1 | h2
      · linarith only [h1, hDneg, hS']
      · exact h2
    have hfac : (p + 1) * (t + 1) ≤ (q - 1) * (r - 1) := by
      have hid : (q - 1) * (r - 1) - (p + 1) * (t + 1) = -D - S := by dsimp [D, S]; ring
      linarith only [hge, hid]
    have hgap : (p + 1) * (t + 1) - (1 - q) * (1 - r) = (p + q) * (t + 1) + (1 - q) * (r + t) := by ring
    have hpt_nn : 0 ≤ (p + 1) * (t + 1) := mul_nonneg (by linarith only [hp_lb]) (by linarith only [ht_lb])
    have hnot_qlt : ¬ q < 1 := by
      intro hq
      have hgap_pos : 0 < (p + q) * (t + 1) + (1 - q) * (r + t) := by
        by_cases hrt0 : r + t = 0
        · have hpq_pos : 0 < p + q := by linarith only [hS, hrt0]
          by_cases ht0 : t + 1 = 0
          · linarith only [ht0, hkkt_qt, hq]
          · have ht_pos : 0 < t + 1 := lt_of_le_of_ne (by linarith only [ht_lb]) (Ne.symm ht0)
            have h1 := mul_pos hpq_pos ht_pos
            have h2 := mul_nonneg (show 0 ≤ 1 - q by linarith only [hq]) hkkt_rt
            linarith only [h1, h2]
        · have hrt_pos : 0 < r + t := lt_of_le_of_ne hkkt_rt (Ne.symm hrt0)
          have h1 := mul_nonneg hkkt_pq (show 0 ≤ t + 1 by linarith only [ht_lb])
          have h2 := mul_pos (show 0 < 1 - q by linarith only [hq]) hrt_pos
          linarith only [h1, h2]
      have hsym : (q - 1) * (r - 1) = (1 - q) * (1 - r) := by ring
      linarith only [hfac, hgap, hgap_pos, hsym]
    have hq : 1 ≤ q := not_lt.mp hnot_qlt
    refine ⟨hq, ?_⟩
    by_contra hr; push_neg at hr
    have hqeq : q = 1 := by
      by_contra hne_q
      have hqgt : 0 < q - 1 := by linarith only [lt_of_le_of_ne hq (Ne.symm hne_q)]
      have hrlt : 0 < 1 - r := by linarith only [hr]
      have hneg : (q - 1) * (r - 1) = -((q - 1) * (1 - r)) := by ring
      linarith only [hfac, hpt_nn, hneg, mul_pos hqgt hrlt]
    rw [hqeq] at hfac
    have h0 : (p + 1) * (t + 1) = 0 := by
      have hz : (1 - 1) * (r - 1) = (0 : ℝ) := by ring
      linarith only [hfac, hpt_nn, hz]
    rcases mul_eq_zero.mp h0 with hp0 | ht0
    · linarith only [hp0, hkkt_pr, hr]
    · linarith only [ht0, hkkt_rt, hr]

/-- Elementary 2x2 Lyapunov determinant lemma over `ℝ`. -/
theorem mat2_symm_psd_det_nonneg_real (a b c d : ℝ)
    (hpsd : ∀ u v : ℝ, 0 ≤ 2 * a * u ^ 2 + 2 * (b + c) * u * v + 2 * d * v ^ 2) :
    0 ≤ a * d - b * c := by
  have ha : 0 ≤ a := by have := hpsd 1 0; linarith
  have hd : 0 ≤ d := by have := hpsd 0 1; linarith
  have hdet_sym : (b + c) ^ 2 ≤ 4 * a * d := by
    by_cases ha0 : a = 0
    · have hbc0 : b + c = 0 := by
        by_contra hne
        have := hpsd (-(d + 1) / (b + c)) 1
        rw [ha0] at this
        have hcalc : 2 * 0 * (-(d + 1) / (b + c)) ^ 2 + 2 * (b + c) * (-(d + 1) / (b + c)) * 1 + 2 * d * 1 ^ 2 = -2 := by
          field_simp [hne]; ring
        linarith
      rw [ha0, hbc0]; norm_num
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have := hpsd (-(b + c)) (2 * a)
      have hid : 2 * a * (-(b + c)) ^ 2 + 2 * (b + c) * (-(b + c)) * (2 * a) + 2 * d * (2 * a) ^ 2 =
          (2 * a) * (4 * a * d - (b + c) ^ 2) := by ring
      have hnn : 0 ≤ (2 * a) * (4 * a * d - (b + c) ^ 2) := by linarith
      linarith [nonneg_of_mul_nonneg_right hnn (show 0 < 2 * a by linarith)]
  have hid : 4 * (a * d - b * c) = (4 * a * d - (b + c) ^ 2) + (b - c) ^ 2 := by ring
  linarith [sq_nonneg (b - c)]

/-- **Real Pillar 6 (Universal 4x4 Exact Lyapunov Sign-Invariance over `ℝ`):** -/
theorem four_by_four_lyapunov_sign_invariance_real
    (p q r t : ℝ) (hS : 0 < p + q + r + t) (hD_ne : p * t - q * r ≠ 0)
    (x0 y0 x1 y1 x2 y2 x3 y3 : ℝ)
    (hle : ∀ z0 z1 z2 z3 : ℝ,
      quad4R p q r t z0 z1 z2 z3 ≤
      (z0 * x0 + z1 * x1 + z2 * x2 + z3 * x3) ^ 2 +
      (z0 * y0 + z1 * y1 + z2 * y2 + z3 * y3) ^ 2) :
    let d01 := x0 * y1 - y0 * x1
    let d23 := x2 * y3 - y2 * x3
    d01 ≠ 0 ∧ d23 ≠ 0 ∧ 0 < d01 * d23 * (p * t - q * r) := by
  intro d01 d23
  have hd01_ne : d01 ≠ 0 := by
    intro hd0
    have hx01 : x0 + x1 = 0 := by
      have h := hle x1 (-x0) 0 0
      have hux : x1 * x0 + (-x0) * x1 + 0 * x2 + 0 * x3 = 0 := by ring
      have huy : x1 * y0 + (-x0) * y1 + 0 * y2 + 0 * y3 = 0 := by dsimp [d01] at hd0; linarith
      rw [hux, huy] at h
      have hq0 : quad4R p q r t x1 (-x0) 0 0 = (x0 + x1) ^ 2 := by dsimp [quad4R]; ring
      rw [hq0] at h
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have hy01 : y0 + y1 = 0 := by
      have h := hle y1 (-y0) 0 0
      have hux : y1 * x0 + (-y0) * x1 + 0 * x2 + 0 * x3 = 0 := by dsimp [d01] at hd0; linarith
      have huy : y1 * y0 + (-y0) * y1 + 0 * y2 + 0 * y3 = 0 := by ring
      rw [hux, huy] at h
      have hq0 : quad4R p q r t y1 (-y0) 0 0 = (y0 + y1) ^ 2 := by dsimp [quad4R]; ring
      rw [hq0] at h
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    let R := (x2 + x3) ^ 2 + (y2 + y3) ^ 2
    let K := (R + 1) / (p + q + r + t)
    have hK := hle K K 1 1
    have hux : K * x0 + K * x1 + 1 * x2 + 1 * x3 = x2 + x3 := by linear_combination K * hx01
    have huy : K * y0 + K * y1 + 1 * y2 + 1 * y3 = y2 + y3 := by linear_combination K * hy01
    rw [hux, huy] at hK
    have hq : quad4R p q r t K K 1 1 = 2 * K * (p + q + r + t) := by dsimp [quad4R]; ring
    have hcalc : 2 * K * (p + q + r + t) = 2 * (R + 1) := by
      dsimp [K]; field_simp [ne_of_gt hS]
    dsimp [R] at hcalc
    linarith only [hK, hq, hcalc, sq_nonneg (x2 + x3), sq_nonneg (y2 + y3)]
  have hd23_ne : d23 ≠ 0 := by
    intro hd0
    have hx23 : x2 + x3 = 0 := by
      have h := hle 0 0 x3 (-x2)
      have hux : 0 * x0 + 0 * x1 + x3 * x2 + (-x2) * x3 = 0 := by ring
      have huy : 0 * y0 + 0 * y1 + x3 * y2 + (-x2) * y3 = 0 := by dsimp [d23] at hd0; linarith
      rw [hux, huy] at h
      have hq0 : quad4R p q r t 0 0 x3 (-x2) = (x2 + x3) ^ 2 := by dsimp [quad4R]; ring
      rw [hq0] at h
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have hy23 : y2 + y3 = 0 := by
      have h := hle 0 0 y3 (-y2)
      have hux : 0 * x0 + 0 * x1 + y3 * x2 + (-y2) * x3 = 0 := by dsimp [d23] at hd0; linarith
      have huy : 0 * y0 + 0 * y1 + y3 * y2 + (-y2) * y3 = 0 := by ring
      rw [hux, huy] at h
      have hq0 : quad4R p q r t 0 0 y3 (-y2) = (y2 + y3) ^ 2 := by dsimp [quad4R]; ring
      rw [hq0] at h
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    let R := (x0 + x1) ^ 2 + (y0 + y1) ^ 2
    let K := (R + 1) / (p + q + r + t)
    have hK := hle 1 1 K K
    have hux : 1 * x0 + 1 * x1 + K * x2 + K * x3 = x0 + x1 := by linear_combination K * hx23
    have huy : 1 * y0 + 1 * y1 + K * y2 + K * y3 = y0 + y1 := by linear_combination K * hy23
    rw [hux, huy] at hK
    have hq : quad4R p q r t 1 1 K K = 2 * K * (p + q + r + t) := by dsimp [quad4R]; ring
    have hcalc : 2 * K * (p + q + r + t) = 2 * (R + 1) := by
      dsimp [K]; field_simp [ne_of_gt hS]
    dsimp [R] at hcalc
    linarith only [hK, hq, hcalc, sq_nonneg (x0 + x1), sq_nonneg (y0 + y1)]
  let detP1 := -2 * d01
  let q11 := (y0 - y1) * (x2 + x3) - (x0 - x1) * (y2 + y3)
  let q12 := (y0 - y1) * (x2 - x3) - (x0 - x1) * (y2 - y3)
  let q21 := -(y0 + y1) * (x2 + x3) + (x0 + x1) * (y2 + y3)
  let q22 := -(y0 + y1) * (x2 - x3) + (x0 + x1) * (y2 - y3)
  let c11 := p + q + r + t
  let c12 := p - q + r - t
  let c21 := p + q - r - t
  let c22 := p - q - r + t
  let X11 := detP1 * (q11 * c11 + q21 * c21)
  let X12 := detP1 * (q11 * c12 + q21 * c22)
  let X21 := detP1 * (q12 * c11 + q22 * c21)
  let X22 := detP1 * (q12 * c12 + q22 * c22)
  have hLyap : ∀ u v : ℝ, 0 ≤ 2 * X11 * u ^ 2 + 2 * (X12 + X21) * u * v + 2 * X22 * v ^ 2 := by
    intro u v
    let a1 := -(q11 * u + q12 * v)
    let b1 := -(q21 * u + q22 * v)
    let a2 := detP1 * u
    let b2 := detP1 * v
    let z0 := a1 + b1; let z1 := a1 - b1; let z2 := a2 + b2; let z3 := a2 - b2
    have hzx : z0 * x0 + z1 * x1 + z2 * x2 + z3 * x3 = 0 := by
      have h1 := (fun u v detP1 q11 q12 q21 q22 x0 x1 x2 x3 : ℝ => by ring :
        ∀ u v detP1 q11 q12 q21 q22 x0 x1 x2 x3 : ℝ,
          (-(q11 * u + q12 * v) + -(q21 * u + q22 * v)) * x0 +
          (-(q11 * u + q12 * v) - -(q21 * u + q22 * v)) * x1 +
          (detP1 * u + detP1 * v) * x2 + (detP1 * u - detP1 * v) * x3 =
          u * (-(q11 * (x0 + x1) + q21 * (x0 - x1)) + detP1 * (x2 + x3)) +
          v * (-(q12 * (x0 + x1) + q22 * (x0 - x1)) + detP1 * (x2 - x3)))
        u v detP1 q11 q12 q21 q22 x0 x1 x2 x3
      have h2 : q11 * (x0 + x1) + q21 * (x0 - x1) = detP1 * (x2 + x3) := by
        dsimp [q11, q21, detP1, d01]; ring
      have h3 : q12 * (x0 + x1) + q22 * (x0 - x1) = detP1 * (x2 - x3) := by
        dsimp [q12, q22, detP1, d01]; ring
      change _ = 0
      rw [h1, h2, h3]; ring
    have hzy : z0 * y0 + z1 * y1 + z2 * y2 + z3 * y3 = 0 := by
      have h1 := (fun u v detP1 q11 q12 q21 q22 y0 y1 y2 y3 : ℝ => by ring :
        ∀ u v detP1 q11 q12 q21 q22 y0 y1 y2 y3 : ℝ,
          (-(q11 * u + q12 * v) + -(q21 * u + q22 * v)) * y0 +
          (-(q11 * u + q12 * v) - -(q21 * u + q22 * v)) * y1 +
          (detP1 * u + detP1 * v) * y2 + (detP1 * u - detP1 * v) * y3 =
          u * (-(q11 * (y0 + y1) + q21 * (y0 - y1)) + detP1 * (y2 + y3)) +
          v * (-(q12 * (y0 + y1) + q22 * (y0 - y1)) + detP1 * (y2 - y3)))
        u v detP1 q11 q12 q21 q22 y0 y1 y2 y3
      have h2 : q11 * (y0 + y1) + q21 * (y0 - y1) = detP1 * (y2 + y3) := by
        dsimp [q11, q21, detP1, d01]; ring
      have h3 : q12 * (y0 + y1) + q22 * (y0 - y1) = detP1 * (y2 - y3) := by
        dsimp [q12, q22, detP1, d01]; ring
      change _ = 0
      rw [h1, h2, h3]; ring
    have hq_le : quad4R p q r t z0 z1 z2 z3 ≤ 0 := by
      have h := hle z0 z1 z2 z3; rw [hzx, hzy] at h; simpa using h
    have hexp : quad4R p q r t z0 z1 z2 z3 =
        4 * b1 ^ 2 + 4 * b2 ^ 2 - (2 * X11 * u ^ 2 + 2 * (X12 + X21) * u * v + 2 * X22 * v ^ 2) := by
      have hblk := (fun p q r t a1 b1 a2 b2 : ℝ => by unfold quad4R; ring :
        ∀ p q r t a1 b1 a2 b2 : ℝ,
          quad4R p q r t (a1 + b1) (a1 - b1) (a2 + b2) (a2 - b2) =
          4 * b1 ^ 2 + 4 * b2 ^ 2 +
          2 * (a1 * ((p + q + r + t) * a2 + (p - q + r - t) * b2) +
               b1 * ((p + q - r - t) * a2 + (p - q - r + t) * b2))) p q r t a1 b1 a2 b2
      have hcross := (fun u v detP1 q11 q12 q21 q22 c11 c12 c21 c22 : ℝ => by ring :
        ∀ u v detP1 q11 q12 q21 q22 c11 c12 c21 c22 : ℝ,
          2 * (-(q11 * u + q12 * v) * (c11 * (detP1 * u) + c12 * (detP1 * v)) +
               -(q21 * u + q22 * v) * (c21 * (detP1 * u) + c22 * (detP1 * v))) =
          -(2 * (detP1 * (q11 * c11 + q21 * c21)) * u ^ 2 +
            2 * (detP1 * (q11 * c12 + q21 * c22) + detP1 * (q12 * c11 + q22 * c21)) * u * v +
            2 * (detP1 * (q12 * c12 + q22 * c22)) * v ^ 2))
        u v detP1 q11 q12 q21 q22 c11 c12 c21 c22
      have hfinal := (fun A B C : ℝ => by ring : ∀ A B C : ℝ, A + (-C) = A - C)
        (4 * b1 ^ 2 + 4 * b2 ^ 2) 0 (2 * X11 * u ^ 2 + 2 * (X12 + X21) * u * v + 2 * X22 * v ^ 2)
      calc
        quad4R p q r t z0 z1 z2 z3
          = 4 * b1 ^ 2 + 4 * b2 ^ 2 +
            2 * (a1 * (c11 * a2 + c12 * b2) + b1 * (c21 * a2 + c22 * b2)) := hblk
        _ = 4 * b1 ^ 2 + 4 * b2 ^ 2 +
            -(2 * X11 * u ^ 2 + 2 * (X12 + X21) * u * v + 2 * X22 * v ^ 2) := by rw [hcross]
        _ = 4 * b1 ^ 2 + 4 * b2 ^ 2 -
            (2 * X11 * u ^ 2 + 2 * (X12 + X21) * u * v + 2 * X22 * v ^ 2) := hfinal
    linarith only [hq_le, hexp, sq_nonneg b1, sq_nonneg b2]
  have hdetX := mat2_symm_psd_det_nonneg_real X11 X12 X21 X22 hLyap
  have hdet_Q : q11 * q22 - q12 * q21 = 4 * d01 * d23 := by
    dsimp [q11, q12, q21, q22, d01, d23]; ring
  have hdet_C : c11 * c22 - c12 * c21 = 4 * (p * t - q * r) := by
    dsimp [c11, c12, c21, c22]; ring
  have hdetX_fac : X11 * X22 - X12 * X21 =
      detP1 ^ 2 * ((q11 * q22 - q12 * q21) * (c11 * c22 - c12 * c21)) :=
    (fun dp q11 q12 q21 q22 c11 c12 c21 c22 : ℝ => by ring :
      ∀ dp q11 q12 q21 q22 c11 c12 c21 c22 : ℝ,
        (dp * (q11 * c11 + q21 * c21)) * (dp * (q12 * c12 + q22 * c22)) -
        (dp * (q11 * c12 + q21 * c22)) * (dp * (q12 * c11 + q22 * c21)) =
        dp ^ 2 * ((q11 * q22 - q12 * q21) * (c11 * c22 - c12 * c21)))
      detP1 q11 q12 q21 q22 c11 c12 c21 c22
  have hdet_fac : X11 * X22 - X12 * X21 = 64 * d01 ^ 2 * (d01 * d23 * (p * t - q * r)) := by
    rw [hdetX_fac, hdet_Q, hdet_C]
    exact (fun d1 d2 D : ℝ => by ring :
      ∀ d1 d2 D : ℝ, (-2 * d1) ^ 2 * (4 * d1 * d2 * (4 * D)) = 64 * d1 ^ 2 * (d1 * d2 * D))
      d01 d23 (p * t - q * r)
  rw [hdet_fac] at hdetX
  have hd01_sq : 0 < 64 * d01 ^ 2 := by positivity
  have hprod_ne : d01 * d23 * (p * t - q * r) ≠ 0 := mul_ne_zero (mul_ne_zero hd01_ne hd23_ne) hD_ne
  refine ⟨hd01_ne, hd23_ne, lt_of_le_of_ne (nonneg_of_mul_nonneg_right hdetX hd01_sq) (Ne.symm hprod_ne)⟩

/-- **Real Auxiliary Lemma 7a:** Opposite boundary rays on `x = 0` force a zero-kernel tight edge! -/
theorem half_plane_opposite_rays_force_zero_kernel_edge_real
    {M W : Matrix (Fin N) (Fin N) ℝ} {x y : Fin N → ℝ}
    (hcop : IsCoposR M) (hW : IsPSDR W)
    (hdec : ∀ i j, M i j = x i * x j + y i * y j - W i j)
    {a b : Fin N} (hda : M a a = 1) (hdb : M b b = 1)
    (hxa : x a = 0) (hxb : x b = 0) (hya : y a < 0) (hyb : 0 < y b) :
    M a b = -1 ∧ ∀ k : Fin N, M a k + M b k = 0 := by
  let z : Fin N → ℝ := fun p => (if p = a then y b else 0) + (if p = b then -y a else 0)
  have hz_nn : ∀ p, 0 ≤ z p := fun p => by dsimp [z]; split_ifs <;> linarith
  have hzx : ∑ p, z p * x p = 0 := by
    simp only [z, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hxa, hxb]; ring
  have hzy : ∑ p, z p * y p = 0 := by
    simp only [z, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hzW0 : quadFormR W z = 0 := by
    have h1 := hcop.2 z hz_nn
    rw [quadFormR_rank2_sub hdec z, hzx, hzy] at h1
    linarith [hW.2 z]
  have hMz0 : ∀ k : Fin N, y b * M a k + (-y a) * M b k = 0 := by
    intro k
    have hWk := psdR_null_orthog hW hzW0 (fun p => if p = k then 1 else 0)
    rw [bilinFormR_symm hW.1, bilinFormR_e1_left, one_mul] at hWk
    have hMk : ∑ j, M k j * z j = 0 := by
      calc
        ∑ j, M k j * z j
          = x k * (∑ j, z j * x j) + y k * (∑ j, z j * y j) - ∑ j, W k j * z j := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by rw [hdec k j]; ring
        _ = 0 := by rw [hzx, hzy, hWk]; ring
    simp only [z, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hMk
    rw [hermitian_symm hcop.1 k a, hermitian_symm hcop.1 k b] at hMk
    linarith
  have hka := hMz0 a; rw [hda, hermitian_symm hcop.1 b a] at hka
  have hkb := hMz0 b; rw [hdb] at hkb
  have hsum_eq : (y b - y a) * (1 + M a b) = 0 := by linarith
  have hMab : M a b = -1 := by
    rcases mul_eq_zero.mp hsum_eq with h1 | h2 <;> linarith
  have hy_eq : y b = -y a := by rw [hMab] at hka; linarith
  refine ⟨hMab, fun k => ?_⟩
  have h1 := hMz0 k; rw [← hy_eq] at h1
  have h2 : y b * (M a k + M b k) = 0 := by linarith
  exact (mul_eq_zero.mp h2).resolve_left (ne_of_gt hyb)

/-- **Real Auxiliary Lemma 7b:** `S_{++} = 0` on a 4x4 tight block with `x_0, x_1 > 0` forces `p = ±1`! -/
theorem four_by_four_Szero_forces_tight_real
    (p : ℝ) (hp_lo : -1 ≤ p) (hp_hi : p ≤ 1)
    (x0 y0 x1 y1 x2 y2 x3 y3 : ℝ) (hx0 : 0 < x0) (hx1 : 0 < x1)
    (hle : ∀ z0 z1 z2 z3 : ℝ,
      quad4R p (-p) (-p) p z0 z1 z2 z3 ≤
      (z0 * x0 + z1 * x1 + z2 * x2 + z3 * x3) ^ 2 +
      (z0 * y0 + z1 * y1 + z2 * y2 + z3 * y3) ^ 2) :
    p = 1 ∨ p = -1 := by
  by_contra hnot
  push_neg at hnot
  have hdiff : 0 < 1 - p ^ 2 := by
    have h1 : p < 1 := lt_of_le_of_ne hp_hi hnot.1
    have h2 : -1 < p := lt_of_le_of_ne hp_lo (Ne.symm hnot.2)
    have hprod : 0 < (1 - p) * (1 + p) := mul_pos (by linarith) (by linarith)
    linarith
  obtain ⟨c0, c1, c2, hne, hkx, hky⟩ :=
    three_vec_2d_kernel_real (x0 + x1) (y0 + y1) (x0 - x1) (y0 - y1) (x2 - x3) (y2 - y3)
  let z0 := c0 + c1; let z1 := c0 - c1; let z2 := c2; let z3 := -c2
  have hzx : z0 * x0 + z1 * x1 + z2 * x2 + z3 * x3 = 0 := by dsimp [z0, z1, z2, z3]; linarith
  have hzy : z0 * y0 + z1 * y1 + z2 * y2 + z3 * y3 = 0 := by dsimp [z0, z1, z2, z3]; linarith
  have hq : quad4R p (-p) (-p) p z0 z1 z2 z3 ≤ 0 := by
    have h := hle z0 z1 z2 z3; rw [hzx, hzy] at h; linarith
  have hid : quad4R p (-p) (-p) p z0 z1 z2 z3 = 4 * ((p * c1 + c2) ^ 2 + (1 - p ^ 2) * c1 ^ 2) := by
    dsimp [quad4R, z0, z1, z2, z3]; ring
  rw [hid] at hq
  have hc1 : c1 = 0 := by
    by_contra h
    have h1 : 0 < (1 - p ^ 2) * c1 ^ 2 := mul_pos hdiff (sq_pos_of_ne_zero h)
    linarith [sq_nonneg (p * c1 + c2)]
  have hc2 : c2 = 0 := by
    rw [hc1] at hq
    have hq' : 4 * c2 ^ 2 ≤ 0 := by linarith [show 4 * ((p * 0 + c2) ^ 2 + (1 - p ^ 2) * 0 ^ 2) = 4 * c2 ^ 2 by ring]
    by_contra h; linarith [sq_pos_of_ne_zero h]
  rw [hc1, hc2] at hkx
  have hc0 : c0 ≠ 0 := by rcases hne with h | h | h <;> tauto
  have : c0 * (x0 + x1) = 0 := by linarith only [hkx]
  rcases mul_eq_zero.mp this with h1 | h2
  · exact hc0 h1
  · linarith only [h2, hx0, hx1]

/-- **Real Pillar 7 (Grand Universal All-`N` Unit-Tight Rank-1 SPN Assembly over `ℝ`):**
    For EVERY `N`, every unit-diagonal (`M i i = 1`) symmetric copositive `M = x x^T + y y^T - W`
    (`W` PSD) with strictly pointed 2D cone (`∀ i, 0 < x i`) and full tight-edge cover
    (`∀ i, ∃ j, M i j = -1`) satisfies `IsRankOneSPNR M`! -/
theorem unit_tight_inertia_two_rank1_spn_real {M W : Matrix (Fin N) (Fin N) ℝ} {x y : Fin N → ℝ}
    (hcop : IsCoposR M) (hW : IsPSDR W)
    (hdec : ∀ i j, M i j = x i * x j + y i * y j - W i j)
    (hdiag : ∀ i, M i i = 1)
    (hx_pos : ∀ i, 0 < x i)
    (htight : ∀ i, ∃ j, M i j = -1) :
    IsRankOneSPNR M := by
  classical
  have hcross_ne : ∀ i j, M i j = -1 → cross2R x y i j ≠ 0 := by
    intro i j hij hcr0
    let z : Fin N → ℝ := fun p => (if p = i then x j else 0) + (if p = j then -x i else 0)
    have hzx : ∑ p, z p * x p = 0 := by
      simp only [z, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have hzy : ∑ p, z p * y p = 0 := by
      simp only [z, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp [cross2R] at hcr0; linarith
    have hzM : quadFormR M z ≤ 0 := by
      rw [quadFormR_rank2_sub hdec z, hzx, hzy]; linarith [hW.2 z]
    have hev : quadFormR M z = (x i + x j) ^ 2 := by
      dsimp [z]; rw [quadFormR_e2 hcop.1 i j (x j) (-x i), hdiag i, hdiag j, hij]; ring
    have hpos : 0 < (x i + x j) ^ 2 := sq_pos_of_ne_zero (by linarith [hx_pos i, hx_pos j])
    linarith
  have hno_chain : ∀ i j k, M i j = -1 → M j k = -1 →
      0 < cross2R x y i j → 0 < cross2R x y j k → False := by
    intro i j k hij hjk hcij hcjk
    have hcik : 0 < cross2R x y i k := by
      have hid : x j * cross2R x y i k = x k * cross2R x y i j + x i * cross2R x y j k := by
        dsimp [cross2R]; ring
      have hprod : 0 < x j * cross2R x y i k := by
        linarith [mul_pos (hx_pos k) hcij, mul_pos (hx_pos i) hcjk]
      exact pos_of_mul_pos_right hprod (le_of_lt (hx_pos j))
    exact (two_path_tight_edge_real hcop hW hdec (hdiag i) (hdiag j) (hdiag k) hij hjk).2
      (cross2R x y j k) (cross2R x y i j) (cross2R x y i k) hcjk hcij hcik
      (by dsimp [cross2R]; ring) (by dsimp [cross2R]; ring)
  have hcross_anti : ∀ a b, cross2R x y b a = -cross2R x y a b := fun a b => by dsimp [cross2R]; ring
  let isLower : Fin N → Prop := fun i => ∃ j, M i j = -1 ∧ 0 < cross2R x y i j
  let v : Fin N → ℝ := fun i => if isLower i then 1 else -1
  have hv_pm : ∀ i, v i = 1 ∨ v i = -1 := fun i => by dsimp [v]; split_ifs <;> simp
  have hv_pos_partner : ∀ i, v i = 1 → ∃ j, M i j = -1 ∧ 0 < cross2R x y i j := by
    intro i hvi; dsimp [v] at hvi; split_ifs at hvi with h
    · exact h
    · norm_num at hvi
  have hv_neg_partner : ∀ i, v i = -1 → ∃ j, M i j = -1 ∧ 0 < cross2R x y j i := by
    intro i hvi
    have hnot : ¬ isLower i := by intro h; dsimp [v] at hvi; simp [h] at hvi; norm_num at hvi
    rcases htight i with ⟨j, hij⟩
    have hne := hcross_ne i j hij
    have hle : cross2R x y i j ≤ 0 := by
      by_contra hgt; push_neg at hgt; exact hnot ⟨j, hij, hgt⟩
    exact ⟨j, hij, by rw [hcross_anti i j]; linarith [lt_of_le_of_ne hle hne]⟩
  have hsame_not_tight : ∀ a b, v a = v b → M a b ≠ -1 := by
    intro a b hveq hab
    rcases hv_pm a with hva | hva
    · have hvb : v b = 1 := by linarith
      rcases hv_pos_partner a hva with ⟨c, hac, hcac⟩
      rcases hv_pos_partner b hvb with ⟨d, hbd, hcbd⟩
      have hne := hcross_ne a b hab
      by_cases hgt : 0 < cross2R x y a b
      · exact hno_chain a b d hab hbd hgt hcbd
      · exact hno_chain b a c (by rw [hermitian_symm hcop.1 b a]; exact hab) hac
          (by rw [hcross_anti a b]; linarith [lt_of_le_of_ne (not_lt.mp hgt) hne]) hcac
    · have hvb : v b = -1 := by linarith
      rcases hv_neg_partner a hva with ⟨c, hac, hcca⟩
      rcases hv_neg_partner b hvb with ⟨d, hbd, hcdb⟩
      have hne := hcross_ne a b hab
      by_cases hgt : 0 < cross2R x y a b
      · exact hno_chain c a b (by rw [hermitian_symm hcop.1 c a]; exact hac) hab hcca hgt
      · exact hno_chain d b a (by rw [hermitian_symm hcop.1 d b]; exact hbd)
          (by rw [hermitian_symm hcop.1 b a]; exact hab) hcdb
          (by rw [hcross_anti a b]; linarith [lt_of_le_of_ne (not_lt.mp hgt) hne])
  have h4_dom : ∀ i0 i1 i2 i3 : Fin N, M i0 i1 = -1 → M i2 i3 = -1 →
      ∀ z0 z1 z2 z3 : ℝ,
        quad4R (M i0 i2) (M i0 i3) (M i1 i2) (M i1 i3) z0 z1 z2 z3 ≤
        (z0 * x i0 + z1 * x i1 + z2 * x i2 + z3 * x i3) ^ 2 +
        (z0 * y i0 + z1 * y i1 + z2 * y i2 + z3 * y i3) ^ 2 := by
    intro i0 i1 i2 i3 h01 h23 z0 z1 z2 z3
    let z : Fin N → ℝ := fun k =>
      (if k = i0 then z0 else 0) + (if k = i1 then z1 else 0) +
      (if k = i2 then z2 else 0) + (if k = i3 then z3 else 0)
    have hqM : quadFormR M z = quad4R (M i0 i2) (M i0 i3) (M i1 i2) (M i1 i3) z0 z1 z2 z3 := by
      dsimp [z, quad4R]
      rw [quadFormR_e4 hcop.1 i0 i1 i2 i3 z0 z1 z2 z3, hdiag i0, hdiag i1, hdiag i2, hdiag i3, h01, h23]
      ring
    have hzx : ∑ k, z k * x k = z0 * x i0 + z1 * x i1 + z2 * x i2 + z3 * x i3 := by
      simp only [z, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hzy : ∑ k, z k * y k = z0 * y i0 + z1 * y i1 + z2 * y i2 + z3 * y i3 := by
      simp only [z, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdec_z := quadFormR_rank2_sub hdec z
    rw [hqM, hzx, hzy] at hdec_z
    linarith [hW.2 z]
  have hpair_ge : ∀ i0 i1 i2 i3 : Fin N,
      M i0 i1 = -1 → M i2 i3 = -1 →
      0 < cross2R x y i0 i1 → 0 < cross2R x y i2 i3 →
      v i0 = v i2 → v i1 = v i3 → 1 ≤ M i0 i2 ∧ 1 ≤ M i1 i3 := by
    intro i0 i1 i2 i3 h01 h23 hc01 hc23 hv02 hv13
    by_cases h02 : i0 = i2
    · subst h02
      refine ⟨by linarith [hdiag i0], (two_path_tight_edge_real hcop hW hdec (hdiag i1) (hdiag i0)
        (hdiag i3) (by rw [hermitian_symm hcop.1 i1 i0]; exact h01) h23).1⟩
    · by_cases h13 : i1 = i3
      · subst h13
        refine ⟨(two_path_tight_edge_real hcop hW hdec (hdiag i0) (hdiag i1) (hdiag i2)
          h01 (by rw [hermitian_symm hcop.1 i1 i2]; exact h23)).1, by linarith [hdiag i1]⟩
      · let p := M i0 i2; let q := M i0 i3; let r := M i1 i2; let t := M i1 i3
        have hp_lb := coposR_unit_lower_bound hcop (hdiag i0) (hdiag i2)
        have hq_lb := coposR_unit_lower_bound hcop (hdiag i0) (hdiag i3)
        have hr_lb := coposR_unit_lower_bound hcop (hdiag i1) (hdiag i2)
        have ht_lb := coposR_unit_lower_bound hcop (hdiag i1) (hdiag i3)
        have hkkt_pr := coposR_tight_edge_kkt hcop (hdiag i0) (hdiag i1) h01 i2
        have hkkt_qt := coposR_tight_edge_kkt hcop (hdiag i0) (hdiag i1) h01 i3
        have hkkt_pq : 0 ≤ p + q := by
          have := coposR_tight_edge_kkt hcop (hdiag i2) (hdiag i3) h23 i0
          rw [hermitian_symm hcop.1 i2 i0, hermitian_symm hcop.1 i3 i0] at this; exact this
        have hkkt_rt : 0 ≤ r + t := by
          have := coposR_tight_edge_kkt hcop (hdiag i2) (hdiag i3) h23 i1
          rw [hermitian_symm hcop.1 i2 i1, hermitian_symm hcop.1 i3 i1] at this; exact this
        have hdom := h4_dom i0 i1 i2 i3 h01 h23
        by_cases hS0 : p + q + r + t = 0
        · have hq_eq : q = -p := by linarith
          have hr_eq : r = -p := by linarith
          have ht_eq : t = p := by linarith
          have hp_hi : p ≤ 1 := by linarith
          have hdom' : ∀ z0 z1 z2 z3, quad4R p (-p) (-p) p z0 z1 z2 z3 ≤
              (z0 * x i0 + z1 * x i1 + z2 * x i2 + z3 * x i3) ^ 2 +
              (z0 * y i0 + z1 * y i1 + z2 * y i2 + z3 * y i3) ^ 2 := fun z0 z1 z2 z3 => by
            have := hdom z0 z1 z2 z3; change quad4R p q r t z0 z1 z2 z3 ≤ _ at this
            rw [hq_eq, hr_eq, ht_eq] at this; exact this
          rcases four_by_four_Szero_forces_tight_real p hp_lb hp_hi
              (x i0) (y i0) (x i1) (y i1) (x i2) (y i2) (x i3) (y i3)
              (hx_pos i0) (hx_pos i1) hdom' with hp1 | hpm1
          · exact ⟨by linarith, by linarith⟩
          · exact False.elim (hsame_not_tight i0 i2 hv02 hpm1)
        · have hSpos : 0 < p + q + r + t := lt_of_le_of_ne (by linarith) (Ne.symm hS0)
          have hdich := four_by_four_tight_block_dichotomy_real p q r t
            hp_lb hq_lb hr_lb ht_lb hkkt_pr hkkt_qt hkkt_pq hkkt_rt hSpos
            (x i0) (y i0) (x i1) (y i1) (x i2) (y i2) (x i3) (y i3) hdom
          have hlyap := four_by_four_lyapunov_sign_invariance_real p q r t hSpos hdich.2.1
            (x i0) (y i0) (x i1) (y i1) (x i2) (y i2) (x i3) (y i3) hdom
          have hcc : 0 < (x i0 * y i1 - y i0 * x i1) * (x i2 * y i3 - y i2 * x i3) :=
            mul_pos hc01 hc23
          have hDpos : 0 < p * t - q * r := pos_of_mul_pos_right hlyap.2.2 (le_of_lt hcc)
          exact hdich.2.2.1 hDpos
  refine ⟨v, fun i j => ?_⟩
  by_cases hveq : v i = v j
  · have hvprod : v i * v j = 1 := by
      rcases hv_pm i with h | h <;> rw [h] at hveq ⊢ <;> rw [← hveq] <;> norm_num
    rw [hvprod]
    rcases hv_pm i with hvi | hvi
    · have hvj : v j = 1 := by linarith
      rcases hv_pos_partner i hvi with ⟨a, hia, hcia⟩
      rcases hv_pos_partner j hvj with ⟨b, hjb, hcjb⟩
      have hva : v a = -1 := by
        rcases hv_pm a with h | h
        · rcases hv_pos_partner a h with ⟨c, hac, hcac⟩
          exact False.elim (hno_chain i a c hia hac hcia hcac)
        · exact h
      have hvb : v b = -1 := by
        rcases hv_pm b with h | h
        · rcases hv_pos_partner b h with ⟨c, hbc, hcbc⟩
          exact False.elim (hno_chain j b c hjb hbc hcjb hcbc)
        · exact h
      exact (hpair_ge i a j b hia hjb hcia hcjb (by linarith) (by linarith)).1
    · have hvj : v j = -1 := by linarith
      rcases hv_neg_partner i hvi with ⟨a, hia, hcai⟩
      rcases hv_neg_partner j hvj with ⟨b, hjb, hcbj⟩
      have hva : v a = 1 := by
        have hl : isLower a := ⟨i, by rw [hermitian_symm hcop.1 a i]; exact hia, hcai⟩
        dsimp [v]; simp [hl]
      have hvb : v b = 1 := by
        have hl : isLower b := ⟨j, by rw [hermitian_symm hcop.1 b j]; exact hjb, hcbj⟩
        dsimp [v]; simp [hl]
      exact (hpair_ge a i b j (by rw [hermitian_symm hcop.1 a i]; exact hia)
        (by rw [hermitian_symm hcop.1 b j]; exact hjb) hcai hcbj (by linarith) (by linarith)).2
  · have hvprod : v i * v j = -1 := by
      rcases hv_pm i with h1 | h1 <;> rcases hv_pm j with h2 | h2 <;>
        rw [h1, h2] at hveq ⊢ <;> norm_num at hveq ⊢
    rw [hvprod]
    exact coposR_unit_lower_bound hcop (hdiag i) (hdiag j)

end InertiaTwoMathlib
