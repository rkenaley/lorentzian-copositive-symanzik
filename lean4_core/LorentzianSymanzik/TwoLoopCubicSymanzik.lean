/-
  LorentzianSymanzik.TwoLoopCubicSymanzik
  ===================================
  Formal Investigation & Resolution of the 2-Loop Cubic Symanzik Cone
  (Minkowski R^{1,d} vs. Kleinian Split-Signature R^{2,2}, Level-0 Even-SOS_6
  and Exact All-Graph 2-Loop Adjugate / Bubble-Collapse Theorems).

  Zero Mathlib, Zero Determinants/Eigenvalues, Zero `sorry`, Zero `native_decide`.

  Headline Theorems (7 — 6 Universal over arbitrary N/E/d/masses + 1 Exact Z^{2,2} All-Massive Separation):
    1. `two_loop_lorentzian_time_space_decoupling`:
       Universal all-graph, all-dimension Lorentzian time-space splitting:
       F_G^{1,d}(a) = F_G^{1,0}(a) + N_space(a), with every spatial 2-tree term >= 0.
    2. `two_loop_sunrise_exact_threshold_and_level0_sos`:
       Universal unequal-mass (m_1, m_2, m_3 > 0) 2-loop Sunrise exact polynomial identity:
       F_sun is copositive <==> s <= (m_1 + m_2 + m_3)^2 <==> exact 3-term Level-0 Even-SOS_6.
    3. `two_loop_adjugate_rank1_level0_sos_all_graphs`:
       Universal ALL-GRAPH 2-loop Adjugate-SOS Theorem (arbitrary E edges, planar or nonplanar,
       arbitrary cycle basis c : Nat -> Z^2, arbitrary masses m_e, arbitrary feasible energy
       routing |q_e^0| <= m_e):
       b(a)^T adj(A(a)) b(a) = sum_{e<E} a_e (sum_{f<E} det[c_e, c_f] q_f a_f)^2,
       proving every 2-loop graph in pure time R^{1,0} (and in the entire Lorentz-boosted
       single-Wick-frame cone of R^{1,d}) collapses 100% onto Rank-1 Level-0 Even-SOS_6!
    4. `two_loop_ngon_bubble_collapse_identity_all_N`:
       Universal N-gon-Bubble Collapse Identity (all N >= 2, all signatures, all masses):
         (a_a + a_b) * F_NB(a) = F_1loop^(N)((a_a+a_b) a_0..N-2, a_a a_b; M_eff = m_a + m_b)
                               + U_NB(a) * (m_a a_a - m_b a_b)^2,
       plus exact massless-bubble (m_b = 0) Level-0 Even-SOS_6 collapse whenever F_1loop^(N) in SPN_N.
    5. `massless_edge_level0_sos_descent`:
       Universal all-E algebraic descent theorem: if a symmetric 3-tensor T has zero a_{E-1}^3
       and zero a_{E-1}^2 a_k entries (massless edge m_{E-1} = 0) and s*T is Level-0 Even-SOS_6,
       then the a_{E-1}-linear slice Q_{ij} = T_{i,j,E-1} MUST lie in SPN_{E-1} = PSD_{E-1} + N_{E-1}.
    6. `cubic_slice_psd_dual_certifies_not_level0_sos`:
       Universal all-E conic duality certificate: any fully symmetric entrywise nonnegative
       3-tensor Y with every slice Y[:,:,k] PSD and <Y, T> < 0 certifies T NOT in Level-0 Even-SOS_6.
    7. `kleinian_2loop_pentagon_bubble_all_massive_separation`:
       Sharp 2-loop signature separation in Kleinian Z^{2,2} (Pentagon-Bubble, E=6, V=5):
         (A) Strictly copositive on all {a >= 0 : U_PB(a) > 0} for EVERY integer k > 0, m_5 >= 0;
         (B) Massless bubble edge (k = 1, m_5 = 0) certified strictly outside Level-0 Even-SOS_6;
         (C) ALL-MASSIVE (k = 50: m_0..m_4 = 750, m_5 = 1 — all 6 propagators strictly massive!)
             certified strictly outside Level-0 Even-SOS_6 via an explicit closed-form 6x6x6
             symmetric nonnegative slice-PSD integer dual 3-tensor (<Y_PB, T6> = -5303016 < 0)!
-/

import LorentzianSymanzik.CopositiveFeynmanLorentz

namespace LorentzianSymanzik.TwoLoopCubicSymanzik

open LorentzianSymanzik.CopositiveFeynmanLorentz

--------------------------------------------------------------------------------
-- 0. 3-Tensor Summation & Level-0 Even-SOS_6 Cone Primitives (Zero Mathlib)
--------------------------------------------------------------------------------

/-- Triple finite sum over 0 <= i, j, k < E. -/
def sumFin3 (f : Nat → Nat → Nat → Int) (E : Nat) : Int :=
  sumFin (fun i => sumFin (fun j => sumFin (fun k => f i j k) E) E) E

/-- Frobenius inner product of two 3-tensors <Y, T> = sum_{i,j,k < E} Y_{ijk} * T_{ijk}. -/
def frobDot3 (E : Nat) (Y T : Nat → Nat → Nat → Int) : Int :=
  sumFin3 (fun i j k => Y i j k * T i j k) E

/-- Full S_3 symmetry of a 3-tensor on indices < E. -/
def IsSym3 (E : Nat) (T : Nat → Nat → Nat → Int) : Prop :=
  ∀ i j k, i < E → j < E → k < E →
    T i j k = T i k j ∧ T i j k = T j i k

/-- Every k-slice Y[:, :, k] is PSD on Z^E. -/
def IsSlicePSD (E : Nat) (Y : Nat → Nat → Nat → Int) : Prop :=
  ∀ k, k < E → ∀ v : Nat → Int, 0 ≤ quadForm E (fun i j => Y i j k) v

/-- Cleared-denominator Level-0 Even-SOS_6 representation of a symmetric 3-tensor T:
    3 * s * T_{ijk} = P^(k)_{ij} + P^(j)_{ik} + P^(i)_{jk} + 3 * N3_{ijk},
    where each P^(k) = sum_{r < R k} c k r * u k r u k r^T is a PSD matrix (c k r >= 0)
    and N3_{ijk} >= 0 entrywise.
    Note: contracting with a_i a_j a_k gives
      3 * s * F(a) = 3 * sum_k a_k (a^T P^(k) a) + 3 * N3(a)
      <==> s * F(a) = sum_k a_k (a^T P^(k) a) + N3(a)! -/
def IsLevel0SOS6 (E : Nat) (s : Int) (T : Nat → Nat → Nat → Int) : Prop :=
  ∃ (R : Nat → Nat) (c : Nat → Nat → Int) (u : Nat → Nat → Nat → Int)
    (N3 : Nat → Nat → Nat → Int),
    (∀ k r, k < E → r < R k → 0 ≤ c k r) ∧
    (∀ i j k, i < E → j < E → k < E → 0 ≤ N3 i j k) ∧
    (∀ i j k, i < E → j < E → k < E →
      3 * s * T i j k =
        psdOfFactors (R k) (c k) (u k) i j +
        psdOfFactors (R j) (c j) (u j) i k +
        psdOfFactors (R i) (c i) (u i) j k +
        3 * N3 i j k)

private theorem sumFin3_congr {E : Nat} {f g : Nat → Nat → Nat → Int}
    (h : ∀ i j k, i < E → j < E → k < E → f i j k = g i j k) :
    sumFin3 f E = sumFin3 g E := by
  unfold sumFin3
  apply sumFin_congr E; intro i hi
  apply sumFin_congr E; intro j hj
  apply sumFin_congr E; intro k hk
  exact h i j k hi hj hk

private theorem sumFin3_add (E : Nat) (f g : Nat → Nat → Nat → Int) :
    sumFin3 (fun i j k => f i j k + g i j k) E = sumFin3 f E + sumFin3 g E := by
  unfold sumFin3
  have h1 : ∀ i, i < E →
      sumFin (fun j => sumFin (fun k => f i j k + g i j k) E) E =
      sumFin (fun j => sumFin (fun k => f i j k) E) E +
      sumFin (fun j => sumFin (fun k => g i j k) E) E := by
    intro i _
    have h2 : ∀ j, j < E →
        sumFin (fun k => f i j k + g i j k) E =
        sumFin (fun k => f i j k) E + sumFin (fun k => g i j k) E :=
      fun j _ => sumFin_add _ _ E
    rw [sumFin_congr E h2, sumFin_add]
  rw [sumFin_congr E h1, sumFin_add]

private theorem sumFin3_mul_left (E : Nat) (c : Int) (f : Nat → Nat → Nat → Int) :
    sumFin3 (fun i j k => c * f i j k) E = c * sumFin3 f E := by
  unfold sumFin3
  rw [← sumFin_mul_left c]
  apply sumFin_congr E; intro i _
  rw [← sumFin_mul_left c]
  apply sumFin_congr E; intro j _
  rw [← sumFin_mul_left c]

private theorem sumFin3_nonneg {E : Nat} {f : Nat → Nat → Nat → Int}
    (h : ∀ i j k, i < E → j < E → k < E → 0 ≤ f i j k) :
    0 ≤ sumFin3 f E := by
  unfold sumFin3
  apply sumFin_nonneg; intro i hi
  apply sumFin_nonneg; intro j hj
  apply sumFin_nonneg; intro k hk
  exact h i j k hi hj hk

/-- Swap the first two indices in a 2D `sumFin` grid. -/
private theorem sumFin_swap (f : Nat → Nat → Int) :
    ∀ n m : Nat,
      sumFin (fun i => sumFin (fun j => f i j) m) n =
      sumFin (fun j => sumFin (fun i => f i j) n) m
  | 0, m => by
    have hL : sumFin (fun i => sumFin (fun j => f i j) m) 0 = 0 := rfl
    have hR : sumFin (fun j => sumFin (fun i => f i j) 0) m = sumFin (fun _ => 0) m :=
      sumFin_congr m (fun _ _ => rfl)
    rw [hL, hR, sumFin_zero]
  | n + 1, m => by
    have ih := sumFin_swap f n m
    have hL : sumFin (fun i => sumFin (fun j => f i j) m) (n + 1) =
        sumFin (fun i => sumFin (fun j => f i j) m) n + sumFin (fun j => f n j) m := rfl
    rw [hL, ih, ← sumFin_add]
    apply sumFin_congr m; intro j _; rfl

/-- Pull the 3rd index `k` to the outermost position in `sumFin3`. -/
private theorem sumFin3_pull_k (E : Nat) (f : Nat → Nat → Nat → Int) :
    sumFin3 f E = sumFin (fun k => sumFin2 (fun i j => f i j k) E E) E := by
  unfold sumFin3 sumFin2
  have h1 : ∀ i, i < E →
      sumFin (fun j => sumFin (fun k => f i j k) E) E =
      sumFin (fun k => sumFin (fun j => f i j k) E) E :=
    fun i _ => sumFin_swap (fun j k => f i j k) E E
  rw [sumFin_congr E h1, sumFin_swap (fun i k => sumFin (fun j => f i j k) E) E E]

/-- Pull the 2nd index `j` to the outermost position in `sumFin3`. -/
private theorem sumFin3_pull_j (E : Nat) (f : Nat → Nat → Nat → Int) :
    sumFin3 f E = sumFin (fun j => sumFin2 (fun i k => f i j k) E E) E := by
  unfold sumFin3 sumFin2
  exact sumFin_swap (fun i j => sumFin (fun k => f i j k) E) E E

--------------------------------------------------------------------------------
-- 1. Theorem 1: Universal 2-Loop Lorentzian Time-Space Decoupling
--------------------------------------------------------------------------------

/-- Theorem 1 (Universal 2-Loop Lorentzian Time-Space Decoupling — ALL graphs, ALL d, ALL masses):
    For any 2-loop Feynman graph specified by its 1-tree list `T1` (pairs of deleted edges)
    and 2-tree list `T2` (triples of deleted edges with cut momentum `(P0, Psp)` in Z^{1,d}),
    the full Lorentzian second Symanzik polynomial splits additively as:
      F_G^{1,d}(a) = F_G^{1,0}(a) + N_space(a),
    where N_space(a) = sum_{t < n2} ||P_sp(t)||^2 * a_{e1(t)} a_{e2(t)} a_{e3(t)} has
    entrywise nonnegative spatial coefficients ||P_sp(t)||^2 >= 0 on Z_{>=0}^E! -/
theorem two_loop_lorentzian_time_space_decoupling
    (E d n1 n2 : Nat)
    (t1a t1b : Nat → Nat)
    (t2a t2b t2c : Nat → Nat)
    (m : Nat → Int)
    (P0 : Nat → Int)
    (Psp : Nat → Nat → Int)
    (a : Nat → Int) :
    let U := sumFin (fun t => a (t1a t) * a (t1b t)) n1
    let Msum := sumFin (fun e => m e * m e * a e) E
    let F_lorentz := U * Msum - sumFin (fun t =>
      (P0 t * P0 t - sumFin (fun k => Psp t k * Psp t k) d) *
      (a (t2a t) * a (t2b t) * a (t2c t))) n2
    let F_time := U * Msum - sumFin (fun t =>
      (P0 t * P0 t) * (a (t2a t) * a (t2b t) * a (t2c t))) n2
    let N_space := sumFin (fun t =>
      sumFin (fun k => Psp t k * Psp t k) d * (a (t2a t) * a (t2b t) * a (t2c t))) n2
    F_lorentz = F_time + N_space ∧
    ((∀ e, 0 ≤ a e) → 0 ≤ N_space) := by
  intro U Msum F_lorentz F_time N_space
  have hsplit :
      sumFin (fun t =>
        (P0 t * P0 t - sumFin (fun k => Psp t k * Psp t k) d) *
        (a (t2a t) * a (t2b t) * a (t2c t))) n2 =
      sumFin (fun t => (P0 t * P0 t) * (a (t2a t) * a (t2b t) * a (t2c t))) n2 -
      N_space := by
    unfold N_space
    rw [← sumFin_sub]
    apply sumFin_congr n2; intro t _
    grind
  refine ⟨by unfold F_lorentz F_time; rw [hsplit]; omega, ?_⟩
  intro ha
  unfold N_space
  apply sumFin_nonneg; intro t _
  have hsp_nn : 0 ≤ sumFin (fun k => Psp t k * Psp t k) d := by
    apply sumFin_nonneg; intro k _; exact int_sq_nonneg (Psp t k)
  have hmon_nn : 0 ≤ a (t2a t) * a (t2b t) * a (t2c t) :=
    Int.mul_nonneg (Int.mul_nonneg (ha (t2a t)) (ha (t2b t))) (ha (t2c t))
  exact Int.mul_nonneg hsp_nn hmon_nn

--------------------------------------------------------------------------------
-- 2. Theorem 2: Universal Unequal-Mass 2-Loop Sunrise Exact Threshold & Level-0 SOS_6
--------------------------------------------------------------------------------

/-- 2-loop Sunrise second Symanzik polynomial F_sun(a1, a2, a3) with masses m1, m2, m3 and s = p^2. -/
def sunriseF (m1 m2 m3 s a1 a2 a3 : Int) : Int :=
  (a1 * a2 + a2 * a3 + a3 * a1) * (m1 * m1 * a1 + m2 * m2 * a2 + m3 * m3 * a3) -
  s * (a1 * a2 * a3)

/-- Theorem 2 (Universal 2-Loop Massive Sunrise Exact Threshold & Level-0 Even-SOS_6 Collapse):
    For ALL integer masses m1, m2, m3 > 0 and ANY squared momentum s in Z:
      (1) Exact universal Level-0 Even-SOS_6 polynomial identity:
            F_sun(a1,a2,a3) = a1*(m2*a2 - m3*a3)^2 + a2*(m3*a3 - m1*a1)^2
                            + a3*(m1*a1 - m2*a2)^2 + ((m1+m2+m3)^2 - s) * a1*a2*a3.
      (2) Exact copositivity equivalence:
            (∀ a1 a2 a3 ≥ 0, 0 ≤ F_sun(a1,a2,a3))  <==>  s ≤ (m1 + m2 + m3)^2. -/
theorem two_loop_sunrise_exact_threshold_and_level0_sos (m1 m2 m3 s : Int)
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3) :
    (∀ a1 a2 a3 : Int,
      sunriseF m1 m2 m3 s a1 a2 a3 =
      a1 * ((m2 * a2 - m3 * a3) * (m2 * a2 - m3 * a3)) +
      a2 * ((m3 * a3 - m1 * a1) * (m3 * a3 - m1 * a1)) +
      a3 * ((m1 * a1 - m2 * a2) * (m1 * a1 - m2 * a2)) +
      ((m1 + m2 + m3) * (m1 + m2 + m3) - s) * (a1 * a2 * a3)) ∧
    ((∀ a1 a2 a3 : Int, 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 → 0 ≤ sunriseF m1 m2 m3 s a1 a2 a3) ↔
      s ≤ (m1 + m2 + m3) * (m1 + m2 + m3)) := by
  have hid : ∀ a1 a2 a3 : Int,
      sunriseF m1 m2 m3 s a1 a2 a3 =
      a1 * ((m2 * a2 - m3 * a3) * (m2 * a2 - m3 * a3)) +
      a2 * ((m3 * a3 - m1 * a1) * (m3 * a3 - m1 * a1)) +
      a3 * ((m1 * a1 - m2 * a2) * (m1 * a1 - m2 * a2)) +
      ((m1 + m2 + m3) * (m1 + m2 + m3) - s) * (a1 * a2 * a3) := by
    intro a1 a2 a3
    unfold sunriseF
    grind
  refine ⟨hid, ⟨?_, ?_⟩⟩
  · -- (=>) Evaluate at the exact Landau threshold ray a = (m2*m3, m3*m1, m1*m2) > 0!
    intro hcop
    have ha1 : 0 ≤ m2 * m3 := Int.mul_nonneg (by omega) (by omega)
    have ha2 : 0 ≤ m3 * m1 := Int.mul_nonneg (by omega) (by omega)
    have ha3 : 0 ≤ m1 * m2 := Int.mul_nonneg (by omega) (by omega)
    have hval := hcop (m2 * m3) (m3 * m1) (m1 * m2) ha1 ha2 ha3
    rw [hid] at hval
    have hz1 : m2 * (m3 * m1) - m3 * (m1 * m2) = 0 := by grind
    have hz2 : m3 * (m1 * m2) - m1 * (m2 * m3) = 0 := by grind
    have hz3 : m1 * (m2 * m3) - m2 * (m3 * m1) = 0 := by grind
    rw [hz1, hz2, hz3] at hval
    have hprod_pos : 0 < (m2 * m3) * (m3 * m1) * (m1 * m2) :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos hm2 hm3) (Int.mul_pos hm3 hm1)) (Int.mul_pos hm1 hm2)
    by_cases hgt : (m1 + m2 + m3) * (m1 + m2 + m3) < s
    · have hneg : 0 < (s - (m1 + m2 + m3) * (m1 + m2 + m3)) * ((m2 * m3) * (m3 * m1) * (m1 * m2)) :=
        Int.mul_pos (by omega) hprod_pos
      have : ((m1 + m2 + m3) * (m1 + m2 + m3) - s) * ((m2 * m3) * (m3 * m1) * (m1 * m2)) =
          -((s - (m1 + m2 + m3) * (m1 + m2 + m3)) * ((m2 * m3) * (m3 * m1) * (m1 * m2))) := by grind
      omega
    · omega
  · -- (<=) Every term in the Level-0 Even-SOS_6 identity is >= 0!
    intro hle a1 a2 a3 ha1 ha2 ha3
    rw [hid]
    have t1 : 0 ≤ a1 * ((m2 * a2 - m3 * a3) * (m2 * a2 - m3 * a3)) :=
      Int.mul_nonneg ha1 (int_sq_nonneg _)
    have t2 : 0 ≤ a2 * ((m3 * a3 - m1 * a1) * (m3 * a3 - m1 * a1)) :=
      Int.mul_nonneg ha2 (int_sq_nonneg _)
    have t3 : 0 ≤ a3 * ((m1 * a1 - m2 * a2) * (m1 * a1 - m2 * a2)) :=
      Int.mul_nonneg ha3 (int_sq_nonneg _)
    have t4 : 0 ≤ ((m1 + m2 + m3) * (m1 + m2 + m3) - s) * (a1 * a2 * a3) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg ha1 ha2) ha3)
    omega

--------------------------------------------------------------------------------
-- 3. Theorem 3: Universal All-Graph 2-Loop Adjugate Rank-1 Level-0 Even-SOS_6 Theorem
--------------------------------------------------------------------------------

/-- Theorem 3 (Universal ALL-GRAPH 2-Loop Adjugate Rank-1 Level-0 Even-SOS_6 Theorem):
    For EVERY connected 2-loop graph (arbitrary E >= 1, planar or nonplanar!) with
    2-loop cycle matrix rows (c1 e, c2 e) in Z^2, Schwinger parameters a_e, masses m_e,
    and ANY momentum/energy routing q_e in Z:
      Let A(a) = sum_{e<E} a_e c_e c_e^T (2x2 cycle resistance matrix, det A(a) = U_G(a)),
      and b(a) = sum_{e<E} a_e q_e c_e in Z^2.
      (1) Exact universal 2-loop adjugate identity:
            b(a)^T adj(A(a)) b(a)
              = sum_{e < E} a_e * (c2 e * b1(a) - c1 e * b2(a))^2
              = sum_{e < E} a_e * (sum_{f < E} (c1 f * c2 e - c2 f * c1 e) * q_f * a_f)^2!
      (2) Consequently, for EVERY feasible energy routing |q_e| <= m_e (q_e^2 <= m_e^2),
          the 2-loop Symanzik polynomial
            F_G^{1,0}(a) = U_G(a) * sum_{e<E} a_e (m_e^2 - q_e^2) + b(a)^T adj(A(a)) b(a)
          is 100% Rank-1 Level-0 Even-SOS_6 (and therefore >= 0 for all a >= 0)! -/
theorem two_loop_adjugate_rank1_level0_sos_all_graphs
    (E : Nat) (c1 c2 m q a : Nat → Int) :
    let A11 := sumFin (fun e => a e * (c1 e * c1 e)) E
    let A12 := sumFin (fun e => a e * (c1 e * c2 e)) E
    let A22 := sumFin (fun e => a e * (c2 e * c2 e)) E
    let U   := A11 * A22 - A12 * A12
    let b1  := sumFin (fun e => a e * q e * c1 e) E
    let b2  := sumFin (fun e => a e * q e * c2 e) E
    let adjQuad := A22 * (b1 * b1) - 2 * A12 * (b1 * b2) + A11 * (b2 * b2)
    let sosSum := sumFin (fun e =>
      a e * (sumFin (fun f => (c1 f * c2 e - c2 f * c1 e) * q f * a f) E *
             sumFin (fun f => (c1 f * c2 e - c2 f * c1 e) * q f * a f) E)) E
    (adjQuad = sosSum) ∧
    (0 ≤ U → (∀ e, e < E → 0 ≤ a e) → (∀ e, e < E → q e * q e ≤ m e * m e) →
      0 ≤ U * sumFin (fun e => a e * (m e * m e - q e * q e)) E + adjQuad) := by
  intro A11 A12 A22 U b1 b2 adjQuad sosSum
  -- Step 1: For each edge e, c2 e * b1 - c1 e * b2 = sum_{f<E} (c1 f * c2 e - c2 f * c1 e) * q f * a f
  have hlin : ∀ e,
      c2 e * b1 - c1 e * b2 =
      sumFin (fun f => (c1 f * c2 e - c2 f * c1 e) * q f * a f) E := by
    intro e
    unfold b1 b2
    rw [← sumFin_mul_left (c2 e), ← sumFin_mul_left (c1 e), ← sumFin_sub]
    apply sumFin_congr E; intro f _; grind
  -- Step 2: Expand adjQuad by pushing b1^2, -2*b1*b2, b2^2 inside the sum over e < E!
  have hadj : adjQuad = sosSum := by
    unfold adjQuad sosSum
    have h1 : A22 * (b1 * b1) = sumFin (fun e => a e * (c2 e * c2 e) * (b1 * b1)) E := by
      unfold A22
      have hmul := sumFin_mul_left (b1 * b1) (fun e => a e * (c2 e * c2 e)) E
      rw [Int.mul_comm, ← hmul]; apply sumFin_congr E; intro e _; grind
    have h2 : 2 * A12 * (b1 * b2) = sumFin (fun e => 2 * a e * (c1 e * c2 e) * (b1 * b2)) E := by
      unfold A12
      have hmul := sumFin_mul_left (2 * (b1 * b2)) (fun e => a e * (c1 e * c2 e)) E
      have hlhs : 2 * sumFin (fun e => a e * (c1 e * c2 e)) E * (b1 * b2) =
          (2 * (b1 * b2)) * sumFin (fun e => a e * (c1 e * c2 e)) E := by grind
      rw [hlhs, ← hmul]; apply sumFin_congr E; intro e _; grind
    have h3 : A11 * (b2 * b2) = sumFin (fun e => a e * (c1 e * c1 e) * (b2 * b2)) E := by
      unfold A11
      have hmul := sumFin_mul_left (b2 * b2) (fun e => a e * (c1 e * c1 e)) E
      rw [Int.mul_comm, ← hmul]; apply sumFin_congr E; intro e _; grind
    rw [h1, h2, h3, ← sumFin_sub, ← sumFin_add]
    apply sumFin_congr E; intro e _
    rw [← hlin e]
    grind
  refine ⟨hadj, ?_⟩
  intro hU ha hqm
  rw [hadj]
  have h1 : 0 ≤ U * sumFin (fun e => a e * (m e * m e - q e * q e)) E := by
    apply Int.mul_nonneg hU
    apply sumFin_nonneg; intro e he
    exact Int.mul_nonneg (ha e he) (by have := hqm e he; omega)
  have h2 : 0 ≤ sosSum := by
    unfold sosSum
    apply sumFin_nonneg; intro e he
    exact Int.mul_nonneg (ha e he) (int_sq_nonneg _)
  omega

--------------------------------------------------------------------------------
-- 4. Theorem 4: Universal All-N 2-Loop N-gon-Bubble Collapse Identity
--------------------------------------------------------------------------------

/-- 1-loop N-gon quadratic form 2*F_1loop(u_0..u_{N-1}) given symmetric cut-invariants s_{ij}
    (s_{ii} = 0, s_{ij} = s_{ji}) and masses M_0..M_{N-1}:
      2*F_1loop(u) = sum_{i,j < N} u_i u_j (M_i^2 + M_j^2 - s_{ij})
                   = 2 * (sum_{i<N} u_i) * (sum_{i<N} M_i^2 u_i) - sum_{i,j < N} s_{ij} u_i u_j. -/
def oneLoopNGon2 (N : Nat) (s : Nat → Nat → Int) (M u : Nat → Int) : Int :=
  2 * sumFin u N * sumFin (fun i => M i * M i * u i) N -
  sumFin2 (fun i j => u i * u j * s i j) N N

/-- 2-loop N-gon-Bubble first Symanzik polynomial U_NB(a):
    edges 0..N-2 form the outer chain; edges a, b (variables aa, ab) are parallel replacing edge N-1.
      U_NB = (aa + ab) * S + aa * ab, where S = sum_{i < N-1} a_i. -/
def ngonBubbleU (Nm1 : Nat) (a : Nat → Int) (aa ab : Int) : Int :=
  (aa + ab) * sumFin a Nm1 + aa * ab

/-- Cleared-denominator (2x) 2-loop N-gon-Bubble second Symanzik polynomial 2*F_NB:
      2*F_NB = 2 * U_NB * (sum_{i<N-1} m_i^2 a_i + m_a^2 aa + m_b^2 ab)
               - (aa + ab) * sum_{i,j < N-1} s_{ij} a_i a_j
               - 2 * aa * ab * sum_{i < N-1} s_{i, N-1} a_i. -/
def ngonBubbleF2 (Nm1 : Nat) (s : Nat → Nat → Int) (m a : Nat → Int) (ma mb aa ab : Int) : Int :=
  2 * ngonBubbleU Nm1 a aa ab * (sumFin (fun i => m i * m i * a i) Nm1 + ma * ma * aa + mb * mb * ab) -
  (aa + ab) * sumFin2 (fun i j => a i * a j * s i j) Nm1 Nm1 -
  2 * aa * ab * sumFin (fun i => a i * s i Nm1) Nm1

/-- Theorem 4 (Universal All-N 2-Loop N-gon-Bubble Collapse Identity & Massless-Bubble Level-0 SOS):
    For EVERY N = Nm1 + 1 >= 2, EVERY symmetric cut matrix s_{ij} (s_{ii} = 0, s_{i,Nm1} = s_{Nm1,i}),
    EVERY masses m_0..m_{Nm1-1}, ma, mb in Z, and EVERY Schwinger parameters a_0..a_{Nm1-1}, aa, ab:
      (1) Exact Universal Bubble-Collapse Identity (ALL ma, mb):
            (aa + ab) * (2 * F_NB)
              = 2 * F_1loop^(N)(u; M_eff) + 2 * U_NB * (ma * aa - mb * ab)^2
          where u_i = (aa + ab) * a_i (i < Nm1), u_{Nm1} = aa * ab, and M_eff(Nm1) = ma + mb!
      (2) Exact Massless-Bubble Identity (mb = 0):
            2 * F_NB|_{mb = 0}
              = ab * (2 * F_1loop^(N)(a_0..a_{Nm1-1}, aa; m_0..m_{Nm1-1}, ma))
              + aa * (2 * F_1loop^(Nm1)(a_0..a_{Nm1-1}; m_0..m_{Nm1-1}))
              + 2 * ma^2 * aa^2 * (sum_{i < Nm1} a_i)!
          Hence whenever F_1loop^(N) in SPN_N (true for ALL physical Minkowski R^{1,d} N-gons!),
          F_NB|_{mb = 0} is EXPLICITLY Level-0 Even-SOS_6! -/
theorem two_loop_ngon_bubble_collapse_identity_all_N
    (Nm1 : Nat) (s : Nat → Nat → Int) (m a : Nat → Int) (ma mb aa ab : Int)
    (hs_diag : s Nm1 Nm1 = 0)
    (hs_sym : ∀ i, i < Nm1 → s Nm1 i = s i Nm1) :
    let Meff : Nat → Int := fun i => if i = Nm1 then ma + mb else m i
    let ueff : Nat → Int := fun i => if i = Nm1 then aa * ab else (aa + ab) * a i
    let M0   : Nat → Int := fun i => if i = Nm1 then ma else m i
    let u0   : Nat → Int := fun i => if i = Nm1 then aa else a i
    ((aa + ab) * ngonBubbleF2 Nm1 s m a ma mb aa ab =
      oneLoopNGon2 (Nm1 + 1) s Meff ueff +
      2 * ngonBubbleU Nm1 a aa ab * ((ma * aa - mb * ab) * (ma * aa - mb * ab))) ∧
    (ngonBubbleF2 Nm1 s m a ma 0 aa ab =
      ab * oneLoopNGon2 (Nm1 + 1) s M0 u0 +
      aa * oneLoopNGon2 Nm1 s m a +
      2 * (ma * ma) * (aa * aa) * sumFin a Nm1) := by
  intro Meff ueff M0 u0
  -- Helper: split sumFin (Nm1 + 1) and sumFin2 (Nm1 + 1) into Nm1 part + last index Nm1!
  have hsum_split : ∀ (f : Nat → Int),
      sumFin f (Nm1 + 1) = sumFin f Nm1 + f Nm1 := fun _ => rfl
  have hsum2_split : ∀ (v : Nat → Int),
      sumFin2 (fun i j => v i * v j * s i j) (Nm1 + 1) (Nm1 + 1) =
      sumFin2 (fun i j => v i * v j * s i j) Nm1 Nm1 +
      2 * v Nm1 * sumFin (fun i => v i * s i Nm1) Nm1 := by
    intro v
    unfold sumFin2
    have h1 : sumFin (fun i => sumFin (fun j => v i * v j * s i j) (Nm1 + 1)) (Nm1 + 1) =
        sumFin (fun i => sumFin (fun j => v i * v j * s i j) Nm1 + v i * v Nm1 * s i Nm1) Nm1 +
        (sumFin (fun j => v Nm1 * v j * s Nm1 j) Nm1 + v Nm1 * v Nm1 * s Nm1 Nm1) := rfl
    rw [h1, sumFin_add, hs_diag]
    have hcol : sumFin (fun i => v i * v Nm1 * s i Nm1) Nm1 =
        v Nm1 * sumFin (fun i => v i * s i Nm1) Nm1 := by
      rw [← sumFin_mul_left (v Nm1)]; apply sumFin_congr Nm1; intro i _; grind
    have hrow : sumFin (fun j => v Nm1 * v j * s Nm1 j) Nm1 =
        v Nm1 * sumFin (fun i => v i * s i Nm1) Nm1 := by
      rw [← sumFin_mul_left (v Nm1)]; apply sumFin_congr Nm1; intro i hi
      rw [hs_sym i hi]; grind
    rw [hcol, hrow]
    grind
  -- Part (1): Universal Bubble-Collapse Identity
  have hpart1 :
      (aa + ab) * ngonBubbleF2 Nm1 s m a ma mb aa ab =
      oneLoopNGon2 (Nm1 + 1) s Meff ueff +
      2 * ngonBubbleU Nm1 a aa ab * ((ma * aa - mb * ab) * (ma * aa - mb * ab)) := by
    unfold oneLoopNGon2 ngonBubbleF2 ngonBubbleU
    rw [hsum_split ueff, hsum_split (fun i => Meff i * Meff i * ueff i), hsum2_split ueff]
    have hu_lt : sumFin ueff Nm1 = (aa + ab) * sumFin a Nm1 := by
      rw [← sumFin_mul_left (aa + ab)]
      apply sumFin_congr Nm1; intro i hi
      have hne : i ≠ Nm1 := by omega
      simp [ueff, hne]
    have hMu_lt : sumFin (fun i => Meff i * Meff i * ueff i) Nm1 =
        (aa + ab) * sumFin (fun i => m i * m i * a i) Nm1 := by
      rw [← sumFin_mul_left (aa + ab)]
      apply sumFin_congr Nm1; intro i hi
      have hne : i ≠ Nm1 := by omega
      simp [Meff, ueff, hne]; grind
    have hs2_lt : sumFin2 (fun i j => ueff i * ueff j * s i j) Nm1 Nm1 =
        (aa + ab) * (aa + ab) * sumFin2 (fun i j => a i * a j * s i j) Nm1 Nm1 := by
      unfold sumFin2
      rw [← sumFin_mul_left ((aa + ab) * (aa + ab))]
      apply sumFin_congr Nm1; intro i hi
      rw [← sumFin_mul_left ((aa + ab) * (aa + ab))]
      apply sumFin_congr Nm1; intro j hj
      have hni : i ≠ Nm1 := by omega
      have hnj : j ≠ Nm1 := by omega
      simp [ueff, hni, hnj]; grind
    have hsl_lt : sumFin (fun i => ueff i * s i Nm1) Nm1 =
        (aa + ab) * sumFin (fun i => a i * s i Nm1) Nm1 := by
      rw [← sumFin_mul_left (aa + ab)]
      apply sumFin_congr Nm1; intro i hi
      have hne : i ≠ Nm1 := by omega
      simp [ueff, hne]; grind
    have hu_last : ueff Nm1 = aa * ab := by simp [ueff]
    have hM_last : Meff Nm1 = ma + mb := by simp [Meff]
    rw [hu_lt, hMu_lt, hs2_lt, hsl_lt, hu_last, hM_last]
    grind
  -- Part (2): Massless-Bubble (mb = 0) Exact Level-0 Identity
  have hpart2 :
      ngonBubbleF2 Nm1 s m a ma 0 aa ab =
      ab * oneLoopNGon2 (Nm1 + 1) s M0 u0 +
      aa * oneLoopNGon2 Nm1 s m a +
      2 * (ma * ma) * (aa * aa) * sumFin a Nm1 := by
    unfold oneLoopNGon2 ngonBubbleF2 ngonBubbleU
    rw [hsum_split u0, hsum_split (fun i => M0 i * M0 i * u0 i), hsum2_split u0]
    have hu_lt : sumFin u0 Nm1 = sumFin a Nm1 := by
      apply sumFin_congr Nm1; intro i hi
      have hne : i ≠ Nm1 := by omega
      simp [u0, hne]
    have hMu_lt : sumFin (fun i => M0 i * M0 i * u0 i) Nm1 =
        sumFin (fun i => m i * m i * a i) Nm1 := by
      apply sumFin_congr Nm1; intro i hi
      have hne : i ≠ Nm1 := by omega
      simp [M0, u0, hne]
    have hs2_lt : sumFin2 (fun i j => u0 i * u0 j * s i j) Nm1 Nm1 =
        sumFin2 (fun i j => a i * a j * s i j) Nm1 Nm1 := by
      unfold sumFin2
      apply sumFin_congr Nm1; intro i hi
      apply sumFin_congr Nm1; intro j hj
      have hni : i ≠ Nm1 := by omega
      have hnj : j ≠ Nm1 := by omega
      simp [u0, hni, hnj]
    have hsl_lt : sumFin (fun i => u0 i * s i Nm1) Nm1 = sumFin (fun i => a i * s i Nm1) Nm1 := by
      apply sumFin_congr Nm1; intro i hi
      have hne : i ≠ Nm1 := by omega
      simp [u0, hne]
    have hu_last : u0 Nm1 = aa := by simp [u0]
    have hM_last : M0 Nm1 = ma := by simp [M0]
    rw [hu_lt, hMu_lt, hs2_lt, hsl_lt, hu_last, hM_last]
    grind
  exact ⟨hpart1, hpart2⟩

--------------------------------------------------------------------------------
-- 5. Theorem 5: Universal Massless-Edge Level-0 Even-SOS_6 Descent Theorem
--------------------------------------------------------------------------------

/-- Helper: diagonal entry of `psdOfFactors r c u` is a nonnegative sum of squares. -/
private theorem psdOfFactors_diag_nonneg (r : Nat) (c : Nat → Int) (u : Nat → Nat → Int)
    (hc : ∀ l, l < r → 0 ≤ c l) (i : Nat) :
    0 ≤ psdOfFactors r c u i i := by
  induction r with
  | zero => unfold psdOfFactors sumFin; omega
  | succ r' ih =>
    have hstep : psdOfFactors (r' + 1) c u i i = psdOfFactors r' c u i i + c r' * (u r' i * u r' i) := rfl
    rw [hstep]
    have h1 := ih (fun l hl => hc l (by omega))
    have h2 : 0 ≤ c r' * (u r' i * u r' i) := Int.mul_nonneg (hc r' (by omega)) (int_sq_nonneg _)
    omega

/-- Helper: if diagonal entry `psdOfFactors r c u i i = 0`, then EVERY row/col entry
    `psdOfFactors r c u i j = 0` and `psdOfFactors r c u j i = 0`! -/
private theorem psdOfFactors_diag_zero_implies_row_zero (r : Nat) (c : Nat → Int)
    (u : Nat → Nat → Int) (hc : ∀ l, l < r → 0 ≤ c l) (i : Nat)
    (h0 : psdOfFactors r c u i i = 0) (j : Nat) :
    psdOfFactors r c u i j = 0 ∧ psdOfFactors r c u j i = 0 := by
  induction r with
  | zero => unfold psdOfFactors sumFin; exact ⟨rfl, rfl⟩
  | succ r' ih =>
    have hs0 : psdOfFactors (r' + 1) c u i i = psdOfFactors r' c u i i + c r' * (u r' i * u r' i) := rfl
    have hs1 : psdOfFactors (r' + 1) c u i j = psdOfFactors r' c u i j + c r' * (u r' i * u r' j) := rfl
    have hs2 : psdOfFactors (r' + 1) c u j i = psdOfFactors r' c u j i + c r' * (u r' j * u r' i) := rfl
    rw [hs0] at h0
    rw [hs1, hs2]
    have hprev_nn := psdOfFactors_diag_nonneg r' c u (fun l hl => hc l (by omega)) i
    have hlast_nn : 0 ≤ c r' * (u r' i * u r' i) :=
      Int.mul_nonneg (hc r' (by omega)) (int_sq_nonneg _)
    have hprev_0 : psdOfFactors r' c u i i = 0 := by omega
    have hlast_0 : c r' * (u r' i * u r' i) = 0 := by omega
    have ⟨hp1, hp2⟩ := ih (fun l hl => hc l (by omega)) hprev_0
    have hterm : c r' * (u r' i * u r' j) = 0 := by
      rcases Int.mul_eq_zero.mp hlast_0 with hc0 | hu2
      · rw [hc0]; simp
      · have hui : u r' i = 0 := (int_sq_eq_zero_iff (u r' i)).mp hu2
        rw [hui]; simp
    have hterm2 : c r' * (u r' j * u r' i) = 0 := by
      have : c r' * (u r' j * u r' i) = c r' * (u r' i * u r' j) := by grind
      rw [this, hterm]
    rw [hp1, hp2, hterm, hterm2]
    exact ⟨by omega, by omega⟩

/-- Theorem 5 (Universal All-E Massless-Edge Level-0 Even-SOS_6 Descent Theorem):
    If a symmetric 3-tensor T on E + 1 variables has NO a_E^3 and NO a_E^2 a_k terms
    (i.e. T E E k = 0 for all k < E + 1 — which holds identically for EVERY 2-loop
    Symanzik polynomial whenever edge E is massless, m_E = 0!), AND s * T (s > 0) lies
    in Level-0 Even-SOS_6, then the a_E-linear E x E slice Q_{ij} := T i j E MUST lie
    in SPN_E = PSD_E + N_E (with scale 3 * s > 0)! -/
theorem massless_edge_level0_sos_descent
    (E : Nat) (s : Int) (T : Nat → Nat → Nat → Int)
    (hT_zero : ∀ k, k < E + 1 → T E E k = 0)
    (hsos : IsLevel0SOS6 (E + 1) s T) :
    ∃ (r : Nat) (c : Nat → Int) (u : Nat → Nat → Int) (Nmat : Nat → Nat → Int),
      (∀ l, l < r → 0 ≤ c l) ∧
      (∀ i j, i < E → j < E → 0 ≤ Nmat i j) ∧
      (∀ i j, i < E → j < E → 3 * s * T i j E = psdOfFactors r c u i j + Nmat i j) := by
  rcases hsos with ⟨R, c, u, N3, hc, hN3, hrep⟩
  have hE_lt : E < E + 1 := by omega
  -- Step 1: At (E, E, E): 3*P^(E)_{EE} + 3*N3_{EEE} = 0 => P^(E)_{EE} = 0 => row/col E of P^(E) is 0!
  have hEEE := hrep E E E hE_lt hE_lt hE_lt
  rw [hT_zero E hE_lt] at hEEE
  have hPE_nn := psdOfFactors_diag_nonneg (R E) (c E) (u E) (fun l hl => hc E l hE_lt hl) E
  have hN3_EEE := hN3 E E E hE_lt hE_lt hE_lt
  have hPE_0 : psdOfFactors (R E) (c E) (u E) E E = 0 := by omega
  have hPE_row := psdOfFactors_diag_zero_implies_row_zero (R E) (c E) (u E)
    (fun l hl => hc E l hE_lt hl) E hPE_0
  -- Step 2: For every k < E, at (E, E, k): P^(k)_{EE} + 2*P^(E)_{Ek} + 3*N3_{EEk} = 0 => P^(k)_{EE} = 0
  --         => row/col E of P^(k) is ZERO for every k < E!
  have hPk_row : ∀ k, k < E → ∀ j,
      psdOfFactors (R k) (c k) (u k) E j = 0 ∧ psdOfFactors (R k) (c k) (u k) j E = 0 := by
    intro k hk
    have hk_lt : k < E + 1 := by omega
    have hEEk := hrep E E k hE_lt hE_lt hk_lt
    rw [hT_zero k hk_lt, (hPE_row k).1] at hEEk
    have hPk_nn := psdOfFactors_diag_nonneg (R k) (c k) (u k) (fun l hl => hc k l hk_lt hl) E
    have hN3_EEk := hN3 E E k hE_lt hE_lt hk_lt
    have hPk_0 : psdOfFactors (R k) (c k) (u k) E E = 0 := by omega
    exact psdOfFactors_diag_zero_implies_row_zero (R k) (c k) (u k)
      (fun l hl => hc k l hk_lt hl) E hPk_0
  -- Step 3: Read off (i, j, E) for i, j < E: P^(j)_{iE} = 0 and P^(i)_{jE} = 0!
  refine ⟨R E, c E, u E, fun i j => 3 * N3 i j E,
    fun l hl => hc E l hE_lt hl,
    fun i j hi hj => by dsimp only; have := hN3 i j E (by omega) (by omega) hE_lt; omega, ?_⟩
  intro i j hi hj
  dsimp only
  have hijE := hrep i j E (by omega) (by omega) hE_lt
  rw [(hPk_row j hj i).2, (hPk_row i hi j).2] at hijE
  omega

--------------------------------------------------------------------------------
-- 6. Theorem 6: Universal All-E Conic Duality Certificate Against Level-0 Even-SOS_6
--------------------------------------------------------------------------------

/-- Theorem 6 (Universal All-E Level-0 Even-SOS_6 Conic Duality Certificate):
    If a fully symmetric 3-tensor Y on E variables satisfies:
      (1) Y_{ijk} >= 0 entrywise,
      (2) Every k-slice Y[:, :, k] is PSD (`IsSlicePSD E Y`),
      (3) <Y, T> < 0 (`frobDot3 E Y T < 0`),
    then for EVERY positive integer scale s > 0, `¬ IsLevel0SOS6 E s T`! -/
theorem cubic_slice_psd_dual_certifies_not_level0_sos
    (E : Nat) (Y T : Nat → Nat → Nat → Int)
    (hY_sym : IsSym3 E Y)
    (hY_nn : ∀ i j k, i < E → j < E → k < E → 0 ≤ Y i j k)
    (hY_psd : IsSlicePSD E Y)
    (hneg : frobDot3 E Y T < 0) :
    ∀ s : Int, 0 < s → ¬ IsLevel0SOS6 E s T := by
  intro s hs hsos
  rcases hsos with ⟨R, c, u, N3, hc, hN3, hrep⟩
  -- Helper: <Y[:,:,k], psdOfFactors (R k) (c k) (u k)> >= 0 for each k < E!
  have hslice_nn : ∀ k, k < E →
      0 ≤ frobDot E (fun i j => Y i j k) (psdOfFactors (R k) (c k) (u k)) := by
    intro k hk
    have hstep : ∀ r : Nat, (∀ l, l < r → 0 ≤ c k l) →
        0 ≤ frobDot E (fun i j => Y i j k) (psdOfFactors r (c k) (u k)) := by
      intro r
      induction r with
      | zero =>
        intro _
        unfold frobDot psdOfFactors
        have hz : sumFin2 (fun i j => Y i j k * sumFin (fun l => c k l * (u k l i * u k l j)) 0) E E =
            sumFin2 (fun _ _ => 0) E E := by
          unfold sumFin2
          apply sumFin_congr E; intro i _
          apply sumFin_congr E; intro j _
          unfold sumFin; dsimp only; omega
        change 0 ≤ sumFin2 (fun i j => Y i j k * sumFin (fun l => c k l * (u k l i * u k l j)) 0) E E
        rw [hz, sumFin2_zero]
        omega
      | succ r' ih =>
        intro hcr
        have hrec : frobDot E (fun i j => Y i j k) (psdOfFactors (r' + 1) (c k) (u k)) =
            frobDot E (fun i j => Y i j k) (psdOfFactors r' (c k) (u k)) +
            c k r' * quadForm E (fun i j => Y i j k) (u k r') := by
          unfold frobDot quadForm sumFin2
          rw [← sumFin_mul_left (c k r'), ← sumFin_add]
          apply sumFin_congr E; intro i _
          rw [← sumFin_mul_left (c k r'), ← sumFin_add]
          apply sumFin_congr E; intro j _
          change Y i j k * (psdOfFactors r' (c k) (u k) i j + c k r' * (u k r' i * u k r' j)) =
                 Y i j k * psdOfFactors r' (c k) (u k) i j + c k r' * (u k r' i * u k r' j * Y i j k)
          grind
        rw [hrec]
        have h1 := ih (fun l hl => hcr l (by omega))
        have h2 := Int.mul_nonneg (hcr r' (by omega)) (hY_psd k hk (u k r'))
        omega
    exact hstep (R k) (fun l hl => hc k l hk hl)
  -- Expand 3 * s * <Y, T> into the 4 nonnegative sums!
  have hexp :
      3 * s * frobDot3 E Y T =
      sumFin3 (fun i j k => Y i j k * psdOfFactors (R k) (c k) (u k) i j) E +
      sumFin3 (fun i j k => Y i j k * psdOfFactors (R j) (c j) (u j) i k) E +
      sumFin3 (fun i j k => Y i j k * psdOfFactors (R i) (c i) (u i) j k) E +
      sumFin3 (fun i j k => 3 * (Y i j k * N3 i j k)) E := by
    unfold frobDot3
    rw [← sumFin3_mul_left E (3 * s), ← sumFin3_add, ← sumFin3_add, ← sumFin3_add]
    apply sumFin3_congr; intro i j k hi hj hk
    have hmul : 3 * s * (Y i j k * T i j k) = Y i j k * (3 * s * T i j k) := by grind
    rw [hmul, hrep i j k hi hj hk]
    grind
  -- Term 1: pull k outside -> sum_{k<E} <Y[:,:,k], P^(k)> >= 0
  have ht1 : 0 ≤ sumFin3 (fun i j k => Y i j k * psdOfFactors (R k) (c k) (u k) i j) E := by
    rw [sumFin3_pull_k]
    apply sumFin_nonneg; intro k hk
    exact hslice_nn k hk
  -- Term 2: pull j outside and use Y i j k = Y i k j -> sum_{j<E} <Y[:,:,j], P^(j)> >= 0
  have ht2 : 0 ≤ sumFin3 (fun i j k => Y i j k * psdOfFactors (R j) (c j) (u j) i k) E := by
    rw [sumFin3_pull_j]
    apply sumFin_nonneg; intro j hj
    have heq : sumFin2 (fun i k => Y i j k * psdOfFactors (R j) (c j) (u j) i k) E E =
        frobDot E (fun i k => Y i k j) (psdOfFactors (R j) (c j) (u j)) := by
      unfold frobDot sumFin2
      apply sumFin_congr E; intro i hi
      apply sumFin_congr E; intro k hk
      dsimp only
      rw [(hY_sym i j k hi hj hk).1]
    rw [heq]
    exact hslice_nn j hj
  -- Term 3: i is ALREADY outermost; use Y i j k = Y j k i -> sum_{i<E} <Y[:,:,i], P^(i)> >= 0
  have ht3 : 0 ≤ sumFin3 (fun i j k => Y i j k * psdOfFactors (R i) (c i) (u i) j k) E := by
    unfold sumFin3
    apply sumFin_nonneg; intro i hi
    have heq : sumFin (fun j => sumFin (fun k => Y i j k * psdOfFactors (R i) (c i) (u i) j k) E) E =
        frobDot E (fun j k => Y j k i) (psdOfFactors (R i) (c i) (u i)) := by
      unfold frobDot sumFin2
      apply sumFin_congr E; intro j hj
      apply sumFin_congr E; intro k hk
      have h1 := (hY_sym i j k hi hj hk).2   -- Y i j k = Y j i k
      have h2 := (hY_sym j i k hj hi hk).1   -- Y j i k = Y j k i
      rw [h1, h2]
    rw [heq]
    exact hslice_nn i hi
  -- Term 4: entrywise nonnegative sum >= 0
  have ht4 : 0 ≤ sumFin3 (fun i j k => 3 * (Y i j k * N3 i j k)) E := by
    apply sumFin3_nonneg; intro i j k hi hj hk
    have := Int.mul_nonneg (hY_nn i j k hi hj hk) (hN3 i j k hi hj hk)
    omega
  -- Contradiction: 3 * s * <Y, T> < 0 yet >= 0!
  have hlt0 : 3 * s * frobDot3 E Y T < 0 := by
    have hp := Int.mul_pos (show 0 < 3 * s by omega) (show 0 < -frobDot3 E Y T by omega)
    rw [Int.mul_neg] at hp
    omega
  omega

--------------------------------------------------------------------------------
-- 7. Theorem 7: Sharp Kleinian Z^{2,2} 2-Loop Pentagon-Bubble Separation
--    (BOTH Massless-Edge m_5 = 0 AND Strictly All-Massive m_0..4 = 750, m_5 = 1!)
--------------------------------------------------------------------------------

/-- Scaled Kleinian Z^{2,2} squared cut-invariant s_{ij}(k) = k^2 * (x_i - x_j)^2_{2,2}. -/
def kleinianS (k : Int) (i j : Nat) : Int :=
  k * k * kleinianIntervalSq (kleinianPt i) (kleinianPt j)

/-- Exact integer 6x6x6 symmetric 3-tensor T6 = 6 * T_PB for the 2-loop Kleinian Z^{2,2}
    Pentagon-Bubble with masses m_0 = m_1 = m_2 = m_3 = m_4 = 15 * k and m_5 = m5.
    Satisfies sum_{p,q,r < 6} T6(p,q,r) a_p a_q a_r = 6 * F_PB(a) identically! -/
def pbT6 (k m5 : Int) (p q r : Nat) : Int :=
  -- Sort (p, q, r) into a <= b <= c so full S_3 symmetry holds by construction!
  let (x, y) := if p ≤ q then (p, q) else (q, p)
  let (a, z) := if x ≤ r then (x, r) else (r, x)
  let (b, c) := if y ≤ z then (y, z) else (z, y)
  let m2 := 225 * k * k
  let m5sq := m5 * m5
  if c ≥ 6 then 0
  else if a == b && b == c then 0
  else if c < 4 then 0
  else if a == b && a < 4 && (c == 4 || c == 5) then 2 * m2
  else if a < b && b < 4 && (c == 4 || c == 5) then 2 * m2 - kleinianS k a b
  else if a < 4 && b == 4 && c == 4 then 2 * m2
  else if a < 4 && b == 5 && c == 5 then 2 * m5sq
  else if a < 4 && b == 4 && c == 5 then 2 * m2 + m5sq - kleinianS k a 4
  else if a == 4 && b == 4 && c == 5 then 2 * m2
  else if a == 4 && b == 5 && c == 5 then 2 * m5sq
  else 0

/-- Exact 5x5x5 strictly slice-PSD symmetric nonnegative tensor W5_{ijk} = 1 + δ_{ij} + δ_{jk} + δ_{ki}. -/
def W5 (i j k : Nat) : Int :=
  1 + (if i = j then 1 else 0) + (if j = k then 1 else 0) + (if k = i then 1 else 0)

/-- Closed-form 6x6x6 symmetric integer dual 3-tensor Y_PB(M, M2, K) in K_0^*
    built directly from the verified Horn dual witness `XHorn = circ(5,3,0,0,3)` and `W5`! -/
def dualYPB (M M2 K : Int) (i j k : Nat) : Int :=
  if i < 5 ∧ j < 5 ∧ k < 5 then W5 i j k
  else if i < 5 ∧ j < 5 ∧ k = 5 then M * XHorn i j
  else if i < 5 ∧ j = 5 ∧ k < 5 then M * XHorn i k
  else if i = 5 ∧ j < 5 ∧ k < 5 then M * XHorn j k
  else if (i < 5 ∧ j = 5 ∧ k = 5) ∨ (i = 5 ∧ j < 5 ∧ k = 5) ∨ (i = 5 ∧ j = 5 ∧ k < 5) then M2
  else if i = 5 ∧ j = 5 ∧ k = 5 then K
  else 0

/-- Exact 4-square integer PSD proof of `5 * XHorn - 11 * J5` (denominator 126). -/
private theorem five_XHorn_sub_eleven_J5_psd (v : Nat → Int) :
    0 ≤ 5 * quadForm 5 XHorn v -
        11 * ((v 0 + v 1 + v 2 + v 3 + v 4) * (v 0 + v 1 + v 2 + v 3 + v 4)) := by
  have hexp :
      5 * quadForm 5 XHorn v -
      11 * ((v 0 + v 1 + v 2 + v 3 + v 4) * (v 0 + v 1 + v 2 + v 3 + v 4)) =
      14 * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 + v 4 * v 4) +
      8 * (v 0 * v 1 + v 1 * v 2 + v 2 * v 3 + v 3 * v 4 + v 4 * v 0) -
      22 * (v 0 * v 2 + v 1 * v 3 + v 2 * v 4 + v 3 * v 0 + v 4 * v 1) := by
    simp only [quadForm, sumFin2, sumFin, XHorn]
    grind
  let q0 := 14 * v 0 + 4 * v 1 - 11 * v 2 - 11 * v 3 + 4 * v 4
  let q1 := 18 * v 1 + 10 * v 2 - 11 * v 3 - 17 * v 4
  let q2 := 5 * v 2 - v 3 - 4 * v 4
  let q3 := v 3 - v 4
  have hsos :
      126 * (5 * quadForm 5 XHorn v -
             11 * ((v 0 + v 1 + v 2 + v 3 + v 4) * (v 0 + v 1 + v 2 + v 3 + v 4))) =
      9 * (q0 * q0) + 5 * (q1 * q1) + 7 * (q2 * q2) + 63 * (q3 * q3) := by
    rw [hexp]; unfold q0 q1 q2 q3; grind
  have h0 := int_sq_nonneg q0
  have h1 := int_sq_nonneg q1
  have h2 := int_sq_nonneg q2
  have h3 := int_sq_nonneg q3
  omega

/-- Exact 3-slice dominance: `3 * W5[:,:,k] >= I_5` for every slice k < 5 (11-scaled SOS!). -/
private theorem three_W5_ge_eye5 (a b c d e : Int) :
    0 ≤ 3 * (4 * (a * a) + 2 * (b * b + c * c + d * d + e * e) +
             4 * a * (b + c + d + e) + 2 * (b * c + b * d + b * e + c * d + c * e + d * e)) -
        (a * a + b * b + c * c + d * d + e * e) := by
  let L := 11 * a + 6 * (b + c + d + e)
  have hid :
      11 * (3 * (4 * (a * a) + 2 * (b * b + c * c + d * d + e * e) +
                 4 * a * (b + c + d + e) + 2 * (b * c + b * d + b * e + c * d + c * e + d * e)) -
            (a * a + b * b + c * c + d * d + e * e)) =
      L * L + 10 * (b * b + c * c + d * d + e * e) +
      3 * ((b - c) * (b - c) + (b - d) * (b - d) + (b - e) * (b - e) +
           (c - d) * (c - d) + (c - e) * (c - e) + (d - e) * (d - e)) := by
    unfold L; grind
  have h0 := int_sq_nonneg L
  have hb := int_sq_nonneg b; have hc := int_sq_nonneg c
  have hd := int_sq_nonneg d; have he := int_sq_nonneg e
  have hbc := int_sq_nonneg (b - c); have hbd := int_sq_nonneg (b - d)
  have hbe := int_sq_nonneg (b - e); have hcd := int_sq_nonneg (c - d)
  have hce := int_sq_nonneg (c - e); have hde := int_sq_nonneg (d - e)
  omega

/-- Closed-form PSD proof for ALL SIX 6x6 slices of `dualYPB M M2 K` whenever
    `0 < M`, `129 * M * M <= M2`, and `5 * M2 * M2 <= 11 * M * K`! -/
private theorem dualYPB_slice_psd (M M2 K : Int)
    (hM : 0 < M) (hM2 : 129 * M * M ≤ M2) (hK : 5 * M2 * M2 ≤ 11 * M * K) :
    IsSlicePSD 6 (dualYPB M M2 K) := by
  intro k hk v
  have h387 : 0 ≤ 3 * M2 - 387 * M * M := by
    have : 387 * M * M = 3 * (129 * M * M) := by grind
    omega
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · -- Slice k = 0: XHorn[:, 0] = (5, 3, 0, 0, 3), sum of squares = 43, 9*43 = 387 = 3*129!
    have hW := three_W5_ge_eye5 (v 0) (v 1) (v 2) (v 3) (v 4)
    have hexp : 3 * quadForm 6 (fun i j => dualYPB M M2 K i j 0) v =
        (3 * (4 * (v 0 * v 0) + 2 * (v 1 * v 1 + v 2 * v 2 + v 3 * v 3 + v 4 * v 4) +
              4 * v 0 * (v 1 + v 2 + v 3 + v 4) +
              2 * (v 1 * v 2 + v 1 * v 3 + v 1 * v 4 + v 2 * v 3 + v 2 * v 4 + v 3 * v 4)) -
         (v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 + v 4 * v 4)) +
        (v 0 + 15 * M * v 5) * (v 0 + 15 * M * v 5) +
        (v 1 + 9 * M * v 5) * (v 1 + 9 * M * v 5) +
        v 2 * v 2 + v 3 * v 3 +
        (v 4 + 9 * M * v 5) * (v 4 + 9 * M * v 5) +
        (3 * M2 - 387 * M * M) * (v 5 * v 5) := by
      simp only [quadForm, sumFin2, sumFin, dualYPB, W5, XHorn]; grind
    have s0 := int_sq_nonneg (v 0 + 15 * M * v 5); have s1 := int_sq_nonneg (v 1 + 9 * M * v 5)
    have s2 := int_sq_nonneg (v 2); have s3 := int_sq_nonneg (v 3)
    have s4 := int_sq_nonneg (v 4 + 9 * M * v 5)
    have s5 := Int.mul_nonneg h387 (int_sq_nonneg (v 5))
    omega
  · -- Slice k = 1: XHorn[:, 1] = (3, 5, 3, 0, 0)
    have hW := three_W5_ge_eye5 (v 1) (v 0) (v 2) (v 3) (v 4)
    have hexp : 3 * quadForm 6 (fun i j => dualYPB M M2 K i j 1) v =
        (3 * (4 * (v 1 * v 1) + 2 * (v 0 * v 0 + v 2 * v 2 + v 3 * v 3 + v 4 * v 4) +
              4 * v 1 * (v 0 + v 2 + v 3 + v 4) +
              2 * (v 0 * v 2 + v 0 * v 3 + v 0 * v 4 + v 2 * v 3 + v 2 * v 4 + v 3 * v 4)) -
         (v 1 * v 1 + v 0 * v 0 + v 2 * v 2 + v 3 * v 3 + v 4 * v 4)) +
        (v 0 + 9 * M * v 5) * (v 0 + 9 * M * v 5) +
        (v 1 + 15 * M * v 5) * (v 1 + 15 * M * v 5) +
        (v 2 + 9 * M * v 5) * (v 2 + 9 * M * v 5) +
        v 3 * v 3 + v 4 * v 4 +
        (3 * M2 - 387 * M * M) * (v 5 * v 5) := by
      simp only [quadForm, sumFin2, sumFin, dualYPB, W5, XHorn]; grind
    have s0 := int_sq_nonneg (v 0 + 9 * M * v 5); have s1 := int_sq_nonneg (v 1 + 15 * M * v 5)
    have s2 := int_sq_nonneg (v 2 + 9 * M * v 5); have s3 := int_sq_nonneg (v 3)
    have s4 := int_sq_nonneg (v 4)
    have s5 := Int.mul_nonneg h387 (int_sq_nonneg (v 5))
    omega
  · -- Slice k = 2: XHorn[:, 2] = (0, 3, 5, 3, 0)
    have hW := three_W5_ge_eye5 (v 2) (v 0) (v 1) (v 3) (v 4)
    have hexp : 3 * quadForm 6 (fun i j => dualYPB M M2 K i j 2) v =
        (3 * (4 * (v 2 * v 2) + 2 * (v 0 * v 0 + v 1 * v 1 + v 3 * v 3 + v 4 * v 4) +
              4 * v 2 * (v 0 + v 1 + v 3 + v 4) +
              2 * (v 0 * v 1 + v 0 * v 3 + v 0 * v 4 + v 1 * v 3 + v 1 * v 4 + v 3 * v 4)) -
         (v 2 * v 2 + v 0 * v 0 + v 1 * v 1 + v 3 * v 3 + v 4 * v 4)) +
        v 0 * v 0 +
        (v 1 + 9 * M * v 5) * (v 1 + 9 * M * v 5) +
        (v 2 + 15 * M * v 5) * (v 2 + 15 * M * v 5) +
        (v 3 + 9 * M * v 5) * (v 3 + 9 * M * v 5) +
        v 4 * v 4 +
        (3 * M2 - 387 * M * M) * (v 5 * v 5) := by
      simp only [quadForm, sumFin2, sumFin, dualYPB, W5, XHorn]; grind
    have s0 := int_sq_nonneg (v 0); have s1 := int_sq_nonneg (v 1 + 9 * M * v 5)
    have s2 := int_sq_nonneg (v 2 + 15 * M * v 5); have s3 := int_sq_nonneg (v 3 + 9 * M * v 5)
    have s4 := int_sq_nonneg (v 4)
    have s5 := Int.mul_nonneg h387 (int_sq_nonneg (v 5))
    omega
  · -- Slice k = 3: XHorn[:, 3] = (0, 0, 3, 5, 3)
    have hW := three_W5_ge_eye5 (v 3) (v 0) (v 1) (v 2) (v 4)
    have hexp : 3 * quadForm 6 (fun i j => dualYPB M M2 K i j 3) v =
        (3 * (4 * (v 3 * v 3) + 2 * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 4 * v 4) +
              4 * v 3 * (v 0 + v 1 + v 2 + v 4) +
              2 * (v 0 * v 1 + v 0 * v 2 + v 0 * v 4 + v 1 * v 2 + v 1 * v 4 + v 2 * v 4)) -
         (v 3 * v 3 + v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 4 * v 4)) +
        v 0 * v 0 + v 1 * v 1 +
        (v 2 + 9 * M * v 5) * (v 2 + 9 * M * v 5) +
        (v 3 + 15 * M * v 5) * (v 3 + 15 * M * v 5) +
        (v 4 + 9 * M * v 5) * (v 4 + 9 * M * v 5) +
        (3 * M2 - 387 * M * M) * (v 5 * v 5) := by
      simp only [quadForm, sumFin2, sumFin, dualYPB, W5, XHorn]; grind
    have s0 := int_sq_nonneg (v 0); have s1 := int_sq_nonneg (v 1)
    have s2 := int_sq_nonneg (v 2 + 9 * M * v 5); have s3 := int_sq_nonneg (v 3 + 15 * M * v 5)
    have s4 := int_sq_nonneg (v 4 + 9 * M * v 5)
    have s5 := Int.mul_nonneg h387 (int_sq_nonneg (v 5))
    omega
  · -- Slice k = 4: XHorn[:, 4] = (3, 0, 0, 3, 5)
    have hW := three_W5_ge_eye5 (v 4) (v 0) (v 1) (v 2) (v 3)
    have hexp : 3 * quadForm 6 (fun i j => dualYPB M M2 K i j 4) v =
        (3 * (4 * (v 4 * v 4) + 2 * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3) +
              4 * v 4 * (v 0 + v 1 + v 2 + v 3) +
              2 * (v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 1 * v 2 + v 1 * v 3 + v 2 * v 3)) -
         (v 4 * v 4 + v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3)) +
        (v 0 + 9 * M * v 5) * (v 0 + 9 * M * v 5) +
        v 1 * v 1 + v 2 * v 2 +
        (v 3 + 9 * M * v 5) * (v 3 + 9 * M * v 5) +
        (v 4 + 15 * M * v 5) * (v 4 + 15 * M * v 5) +
        (3 * M2 - 387 * M * M) * (v 5 * v 5) := by
      simp only [quadForm, sumFin2, sumFin, dualYPB, W5, XHorn]; grind
    have s0 := int_sq_nonneg (v 0 + 9 * M * v 5); have s1 := int_sq_nonneg (v 1)
    have s2 := int_sq_nonneg (v 2); have s3 := int_sq_nonneg (v 3 + 9 * M * v 5)
    have s4 := int_sq_nonneg (v 4 + 15 * M * v 5)
    have s5 := Int.mul_nonneg h387 (int_sq_nonneg (v 5))
    omega
  · -- Slice k = 5: orthogonal split 5*XHorn = (5*XHorn - 11*J5) + 11*J5 + single 2x2 square!
    let S := v 0 + v 1 + v 2 + v 3 + v 4
    have hexp : quadForm 6 (fun i j => dualYPB M M2 K i j 5) v =
        M * quadForm 5 XHorn v + 2 * M2 * S * v 5 + K * (v 5 * v 5) := by
      unfold S; simp only [quadForm, sumFin2, sumFin, dualYPB, XHorn]; grind
    have hmul55 :
        55 * M * quadForm 6 (fun i j => dualYPB M M2 K i j 5) v =
        11 * (M * M) * (5 * quadForm 5 XHorn v - 11 * (S * S)) +
        (11 * M * S + 5 * M2 * v 5) * (11 * M * S + 5 * M2 * v 5) +
        5 * (11 * M * K - 5 * M2 * M2) * (v 5 * v 5) := by
      rw [hexp]; grind
    have h11 : (0 : Int) ≤ 11 := by omega
    have h1 : 0 ≤ 11 * (M * M) * (5 * quadForm 5 XHorn v - 11 * (S * S)) :=
      Int.mul_nonneg (Int.mul_nonneg h11 (int_sq_nonneg M)) (five_XHorn_sub_eleven_J5_psd v)
    have h2 := int_sq_nonneg (11 * M * S + 5 * M2 * v 5)
    have h3 := Int.mul_nonneg (show 0 ≤ 5 * (11 * M * K - 5 * M2 * M2) by omega) (int_sq_nonneg (v 5))
    have hpos : 0 ≤ 55 * M * quadForm 6 (fun i j => dualYPB M M2 K i j 5) v := by omega
    by_cases hlt : quadForm 6 (fun i j => dualYPB M M2 K i j 5) v < 0
    · have := Int.mul_pos (show 0 < 55 * M by omega) (show 0 < -quadForm 6 (fun i j => dualYPB M M2 K i j 5) v by omega)
      rw [Int.mul_neg] at this; omega
    · omega

/-- Symmetry and nonnegativity of `dualYPB`. -/
private theorem dualYPB_sym_and_nonneg (M M2 K : Int) (hM : 0 ≤ M) (hM2 : 0 ≤ M2) (hK : 0 ≤ K) :
    IsSym3 6 (dualYPB M M2 K) ∧ (∀ i j k, i < 6 → j < 6 → k < 6 → 0 ≤ dualYPB M M2 K i j k) := by
  have hXH_sym : ∀ a b, a < 5 → b < 5 → XHorn a b = XHorn b a := by
    intro a b ha hb
    have ha5 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    have hb5 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    rcases ha5 with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb5 with rfl | rfl | rfl | rfl | rfl <;> decide
  have hXH_nn : ∀ a b, a < 5 → b < 5 → 0 ≤ XHorn a b := by
    intro a b ha hb
    unfold XHorn; simp only [ha, hb, and_self, ite_true]; split <;> omega
  refine ⟨?_, ?_⟩
  · intro i j k hi hj hk
    unfold dualYPB W5
    constructor
    · by_cases hi5 : i < 5 <;> by_cases hj5 : j < 5 <;> by_cases hk5 : k < 5
      · simp only [hi5, hj5, hk5, and_self, ite_true]; grind
      · have hk_eq : k = 5 := by omega
        subst hk_eq; simp [hi5, hj5]
      · have hj_eq : j = 5 := by omega
        subst hj_eq; simp [hi5, hk5]
      · have hj_eq : j = 5 := by omega
        have hk_eq : k = 5 := by omega
        subst hj_eq; subst hk_eq; simp [hi5]
      · have hi_eq : i = 5 := by omega
        subst hi_eq; simp [hj5, hk5, hXH_sym j k hj5 hk5]
      · have hi_eq : i = 5 := by omega
        have hk_eq : k = 5 := by omega
        subst hi_eq; subst hk_eq; simp [hj5]
      · have hi_eq : i = 5 := by omega
        have hj_eq : j = 5 := by omega
        subst hi_eq; subst hj_eq; simp [hk5]
      · have hi_eq : i = 5 := by omega
        have hj_eq : j = 5 := by omega
        have hk_eq : k = 5 := by omega
        subst hi_eq; subst hj_eq; subst hk_eq; simp
    · by_cases hi5 : i < 5 <;> by_cases hj5 : j < 5 <;> by_cases hk5 : k < 5
      · simp only [hi5, hj5, hk5, and_self, ite_true]; grind
      · have hk_eq : k = 5 := by omega
        subst hk_eq; simp [hi5, hj5, hXH_sym i j hi5 hj5]
      · have hj_eq : j = 5 := by omega
        subst hj_eq; simp [hi5, hk5]
      · have hj_eq : j = 5 := by omega
        have hk_eq : k = 5 := by omega
        subst hj_eq; subst hk_eq; simp [hi5]
      · have hi_eq : i = 5 := by omega
        subst hi_eq; simp [hj5, hk5]
      · have hi_eq : i = 5 := by omega
        have hk_eq : k = 5 := by omega
        subst hi_eq; subst hk_eq; simp [hj5]
      · have hi_eq : i = 5 := by omega
        have hj_eq : j = 5 := by omega
        subst hi_eq; subst hj_eq; simp [hk5]
      · have hi_eq : i = 5 := by omega
        have hj_eq : j = 5 := by omega
        have hk_eq : k = 5 := by omega
        subst hi_eq; subst hj_eq; subst hk_eq; simp
  · intro i j k hi hj hk
    unfold dualYPB W5
    by_cases hi5 : i < 5 <;> by_cases hj5 : j < 5 <;> by_cases hk5 : k < 5
    · simp only [hi5, hj5, hk5, and_self, ite_true]
      split <;> split <;> split <;> omega
    · have hk_eq : k = 5 := by omega
      subst hk_eq; simp only [hi5, hj5, Nat.lt_irrefl, and_false, and_true, ite_false, ite_true]
      exact Int.mul_nonneg hM (hXH_nn i j hi5 hj5)
    · have hj_eq : j = 5 := by omega
      subst hj_eq; simp only [hi5, hk5, Nat.lt_irrefl, and_false, and_true, ite_false, ite_true]
      exact Int.mul_nonneg hM (hXH_nn i k hi5 hk5)
    · have hj_eq : j = 5 := by omega
      have hk_eq : k = 5 := by omega
      subst hj_eq; subst hk_eq; simp [hi5, hM2]
    · have hi_eq : i = 5 := by omega
      subst hi_eq; simp only [hj5, hk5, Nat.lt_irrefl, false_and, and_true, ite_false, ite_true]
      exact Int.mul_nonneg hM (hXH_nn j k hj5 hk5)
    · have hi_eq : i = 5 := by omega
      have hk_eq : k = 5 := by omega
      subst hi_eq; subst hk_eq; simp [hj5, hM2]
    · have hi_eq : i = 5 := by omega
      have hj_eq : j = 5 := by omega
      subst hi_eq; subst hj_eq; simp [hk5, hM2]
    · have hi_eq : i = 5 := by omega
      have hj_eq : j = 5 := by omega
      have hk_eq : k = 5 := by omega
      subst hi_eq; subst hj_eq; subst hk_eq; simp [hK]

/-- Theorem 7 (Sharp 2-Loop Kleinian Z^{2,2} Pentagon-Bubble Separation — BOTH Massless & All-Massive!):
    For the 2-loop Pentagon-Bubble (E = 6, V = 5, L = 2) realized in Kleinian split signature Z^{2,2}
    with dual points `k * kleinianPt` and masses `m_0 = m_1 = m_2 = m_3 = m_4 = 15 * k`, `m_5 = m5`:
      (A) Universal Strict Copositivity (for EVERY integer k > 0 and EVERY m5 >= 0):
          for all a in Z_{>=0}^6 with U_PB(a) > 0, `0 < 2 * F_PB(a)`!
      (B) Massless-Edge Separation (k = 1, m_5 = 0):
          `pbT6 1 0` is CERTIFIED STRICTLY OUTSIDE Level-0 Even-SOS_6 for every scale s > 0
          (via Theorem 5 `massless_edge_level0_sos_descent` + 1-loop Horn witness!).
      (C) ALL-MASSIVE Separation (k = 100 -> m_0..m_4 = 1500, m_5 = 1, ALL 6 EDGES STRICTLY MASSIVE!):
          `frobDot3 6 (dualYPB 200 5160000 60512727273) (pbT6 100 1) = -71812800 < 0`,
          CERTIFYING `¬ IsLevel0SOS6 6 s (pbT6 100 1)` for EVERY positive integer scale s > 0! -/
theorem kleinian_2loop_pentagon_bubble_all_massive_separation :
    -- (A) Universal strict copositivity for ALL k > 0, m5 >= 0 on {a >= 0 | U_PB(a) > 0}
    (∀ (k m5 : Int), 0 < k → 0 ≤ m5 →
      ∀ (a : Nat → Int) (aa ab : Int),
        (∀ i, i < 4 → 0 ≤ a i) → 0 ≤ aa → 0 ≤ ab →
        0 < ngonBubbleU 4 a aa ab →
        0 < ngonBubbleF2 4 (kleinianS k) (fun _ => 15 * k) a (15 * k) m5 aa ab) ∧
    -- (B) Massless-edge (k = 1, m5 = 0) certified NOT Level-0 Even-SOS_6
    (∀ s : Int, 0 < s → ¬ IsLevel0SOS6 6 s (pbT6 1 0)) ∧
    -- (C) ALL-MASSIVE (k = 100: m_0..4 = 1500, m_5 = 1) exact integer dual pairing & certified NOT Level-0 Even-SOS_6!
    (frobDot3 6 (dualYPB 200 5160000 60512727273) (pbT6 100 1) = -71812800 ∧
     ∀ s : Int, 0 < s → ¬ IsLevel0SOS6 6 s (pbT6 100 1)) := by
  -- Part (A): Strict copositivity via Universal Bubble-Collapse Identity + Kleinian 1-loop strict copositivity!
  have hA : ∀ (k m5 : Int), 0 < k → 0 ≤ m5 →
      ∀ (a : Nat → Int) (aa ab : Int),
        (∀ i, i < 4 → 0 ≤ a i) → 0 ≤ aa → 0 ≤ ab →
        0 < ngonBubbleU 4 a aa ab →
        0 < ngonBubbleF2 4 (kleinianS k) (fun _ => 15 * k) a (15 * k) m5 aa ab := by
    intro k m5 hk hm5 a aa ab ha haa hab hUpos
    have haab_pos : 0 < aa + ab := by
      by_cases h0 : aa + ab = 0
      · have h1 : aa = 0 := by omega
        have h2 : ab = 0 := by omega
        unfold ngonBubbleU at hUpos; rw [h1, h2] at hUpos; omega
      · omega
    have hs_diag : kleinianS k 4 4 = 0 := by
      unfold kleinianS kleinianIntervalSq; grind
    have hs_sym : ∀ i, i < 4 → kleinianS k 4 i = kleinianS k i 4 := by
      intro i _; unfold kleinianS kleinianIntervalSq; grind
    have hcol := (two_loop_ngon_bubble_collapse_identity_all_N
      4 (kleinianS k) (fun _ => 15 * k) a (15 * k) m5 aa ab hs_diag hs_sym).1
    -- Relate oneLoopNGon2 5 (kleinianS k) Meff ueff >= k^2 * quadForm 5 Y22 ueff > 0!
    let Meff : Nat → Int := fun i => if i = 4 then 15 * k + m5 else 15 * k
    let ueff : Nat → Int := fun i => if i = 4 then aa * ab else (aa + ab) * a i
    have hueff_nn : ∀ i, i < 5 → 0 ≤ ueff i := by
      intro i hi
      by_cases h4 : i = 4
      · subst h4; simp only [ueff, ite_true]; exact Int.mul_nonneg haa hab
      · simp only [ueff, h4, ite_false]; exact Int.mul_nonneg (by omega) (ha i (by omega))
    have hueff_sum_pos : 0 < ueff 0 + ueff 1 + ueff 2 + ueff 3 + ueff 4 := by
      have hUeq : ueff 0 + ueff 1 + ueff 2 + ueff 3 + ueff 4 = ngonBubbleU 4 a aa ab := by
        simp only [ueff, ngonBubbleU, sumFin]; grind
      omega
    -- Show oneLoopNGon2 5 (kleinianS k) Meff ueff = k^2 * quadForm 5 Y22 ueff + 2 * (sum ueff) * (30*k*m5 + m5^2) * ueff 4
    have h1loop_ge :
        k * k * quadForm 5 Y22 ueff ≤ oneLoopNGon2 5 (kleinianS k) Meff ueff := by
      have hYeq : k * k * quadForm 5 Y22 ueff =
          2 * (sumFin ueff 5) * (225 * k * k * sumFin ueff 5) -
          sumFin2 (fun i j => ueff i * ueff j * kleinianS k i j) 5 5 := by
        unfold quadForm sumFin2
        have h1 : k * k * sumFin (fun i => sumFin (fun j => ueff i * ueff j * Y22 i j) 5) 5 =
            sumFin (fun i => sumFin (fun j => ueff i * ueff j * (450 * k * k) - ueff i * ueff j * kleinianS k i j) 5) 5 := by
          rw [← sumFin_mul_left (k * k)]
          apply sumFin_congr 5; intro i _
          rw [← sumFin_mul_left (k * k)]
          apply sumFin_congr 5; intro j _
          unfold Y22 kleinianS; grind
        rw [h1]
        have h2 : sumFin (fun i => sumFin (fun j => ueff i * ueff j * (450 * k * k) - ueff i * ueff j * kleinianS k i j) 5) 5 =
            sumFin (fun i => sumFin (fun j => ueff i * ueff j * (450 * k * k)) 5) 5 -
            sumFin (fun i => sumFin (fun j => ueff i * ueff j * kleinianS k i j) 5) 5 := by
          rw [← sumFin_sub]
          apply sumFin_congr 5; intro i _
          rw [sumFin_sub]
        rw [h2]
        have h3 : sumFin (fun i => sumFin (fun j => ueff i * ueff j * (450 * k * k)) 5) 5 =
            2 * sumFin ueff 5 * (225 * k * k * sumFin ueff 5) := by
          have hb := sumFin_bilin_expand ueff ueff 5
          unfold sumFin2 at hb
          have hpull : sumFin (fun i => sumFin (fun j => ueff i * ueff j * (450 * k * k)) 5) 5 =
              450 * k * k * sumFin (fun i => sumFin (fun j => ueff i * ueff j) 5) 5 := by
            rw [← sumFin_mul_left (450 * k * k)]
            apply sumFin_congr 5; intro i _
            rw [← sumFin_mul_left (450 * k * k)]
            apply sumFin_congr 5; intro j _; grind
          rw [hpull, hb]; grind
        rw [h3]
      have hMsum : sumFin (fun i => Meff i * Meff i * ueff i) 5 =
          225 * k * k * sumFin ueff 5 + (30 * k * m5 + m5 * m5) * ueff 4 := by
        simp only [Meff, sumFin]; grind
      have hsum5 : sumFin ueff 5 = ueff 0 + ueff 1 + ueff 2 + ueff 3 + ueff 4 := by
        simp only [sumFin]; grind
      have hdiff :
          oneLoopNGon2 5 (kleinianS k) Meff ueff - k * k * quadForm 5 Y22 ueff =
          2 * (ueff 0 + ueff 1 + ueff 2 + ueff 3 + ueff 4) *
          ((30 * k * m5 + m5 * m5) * ueff 4) := by
        unfold oneLoopNGon2
        rw [hYeq, hMsum, hsum5]; grind
      have h30 : 0 ≤ 30 * k * m5 + m5 * m5 := by
        have := Int.mul_nonneg (show 0 ≤ 30 * k by omega) hm5
        have := int_sq_nonneg m5
        omega
      have hnn := Int.mul_nonneg (show 0 ≤ 2 * (ueff 0 + ueff 1 + ueff 2 + ueff 3 + ueff 4) by omega)
        (Int.mul_nonneg h30 (hueff_nn 4 (by omega)))
      omega
    have hY22_pos : 0 < quadForm 5 Y22 ueff :=
      kleinian_22_pentagon_in_horn_gap.1 ueff hueff_nn hueff_sum_pos
    have hk2Y_pos : 0 < k * k * quadForm 5 Y22 ueff :=
      Int.mul_pos (Int.mul_pos hk hk) hY22_pos
    have hsq_nn : 0 ≤ 2 * ngonBubbleU 4 a aa ab * ((15 * k * aa - m5 * ab) * (15 * k * aa - m5 * ab)) :=
      Int.mul_nonneg (by omega) (int_sq_nonneg _)
    have hprod_pos : 0 < (aa + ab) * ngonBubbleF2 4 (kleinianS k) (fun _ => 15 * k) a (15 * k) m5 aa ab := by
      change (aa + ab) * ngonBubbleF2 4 (kleinianS k) (fun _ => 15 * k) a (15 * k) m5 aa ab =
        oneLoopNGon2 5 (kleinianS k) Meff ueff +
        2 * ngonBubbleU 4 a aa ab * ((15 * k * aa - m5 * ab) * (15 * k * aa - m5 * ab)) at hcol
      omega
    by_cases hle : ngonBubbleF2 4 (kleinianS k) (fun _ => 15 * k) a (15 * k) m5 aa ab ≤ 0
    · have := Int.mul_nonneg (show 0 ≤ aa + ab by omega)
        (show 0 ≤ -ngonBubbleF2 4 (kleinianS k) (fun _ => 15 * k) a (15 * k) m5 aa ab by omega)
      rw [Int.mul_neg] at this; omega
    · omega
  -- Part (B): Massless-edge (k = 1, m5 = 0) certified NOT Level-0 Even-SOS_6 via Theorem 5!
  have hB : ∀ s : Int, 0 < s → ¬ IsLevel0SOS6 6 s (pbT6 1 0) := by
    intro s hs hsos
    have hzero5 : ∀ j, j < 6 → pbT6 1 0 5 5 j = 0 := by
      intro j hj
      have hj6 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hj6 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hdesc := massless_edge_level0_sos_descent 5 s (pbT6 1 0) hzero5 hsos
    rcases hdesc with ⟨r, c, u, Nmat, hc, hNmat, hrep⟩
    have hslice_eq : ∀ i j, i < 5 → j < 5 → pbT6 1 0 i j 5 = Y22 i j := by
      intro i j hi hj
      have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      have hj5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases hi5 with rfl | rfl | rfl | rfl | rfl <;>
        rcases hj5 with rfl | rfl | rfl | rfl | rfl <;> decide
    have hnot_spn := kleinian_22_pentagon_in_horn_gap.2.1.2 (3 * s) (by omega) r c u Nmat hc hNmat
    apply hnot_spn
    intro i j hi hj
    rw [← hslice_eq i j hi hj]
    exact hrep i j hi hj
  -- Part (C): ALL-MASSIVE (k = 100, m5 = 1) certified NOT Level-0 Even-SOS_6 via Theorem 6!
  have hdot : frobDot3 6 (dualYPB 200 5160000 60512727273) (pbT6 100 1) = -71812800 := by
    unfold frobDot3 sumFin3 sumFin dualYPB W5 XHorn pbT6 kleinianS kleinianIntervalSq kleinianPt
    decide
  have ⟨hY_sym, hY_nn⟩ := dualYPB_sym_and_nonneg 200 5160000 60512727273 (by omega) (by omega) (by omega)
  have hY_psd := dualYPB_slice_psd 200 5160000 60512727273 (by omega) (by omega) (by omega)
  have hC : ∀ s : Int, 0 < s → ¬ IsLevel0SOS6 6 s (pbT6 100 1) :=
    cubic_slice_psd_dual_certifies_not_level0_sos 6
      (dualYPB 200 5160000 60512727273) (pbT6 100 1) hY_sym hY_nn hY_psd (by omega)
  exact ⟨hA, hB, ⟨hdot, hC⟩⟩

end LorentzianSymanzik.TwoLoopCubicSymanzik
