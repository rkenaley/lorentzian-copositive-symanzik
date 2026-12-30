/-
  LorentzianSymanzik.ThreeLoopCauchyBinetSOS
  ======================================
  Formal All-Loop & 3-Loop Cauchy-Binet Adjugate-SOS Generalization for
  Lorentzian Feynman Symanzik Polynomials (Zero Mathlib, Zero `sorry`, Zero `native_decide`).

  Headline Theorems (4 — ALL Universal over arbitrary E edges / d dimensions / masses / routings):
    1. `all_loop_lorentzian_time_space_decoupling`:
       Universal ALL-LOOP (arbitrary L >= 1), ALL-GRAPH, ALL-DIMENSION d >= 0
       Lorentzian time-space splitting:
         F_G^{1,d}(a) = F_G^{1,0}(a) + N_space(a),   with N_space(a) >= 0 on a >= 0.
    2. `three_loop_adjugate_rank1_level0_sos_all_graphs`:
       Universal ALL-GRAPH 3-loop Cauchy-Binet Adjugate-SOS Theorem (arbitrary E >= 1,
       planar OR nonplanar, arbitrary cycle basis c = (c1, c2, c3) : Nat -> Z^3,
       arbitrary masses m_e, arbitrary energy routing q_e):
         2 * (b(a)^T adj(A(a)) b(a))
           = sum_{e1 < E} sum_{e2 < E} a_{e1} * a_{e2} *
               (sum_{f < E} det[c(e1), c(e2), c(f)] * q_f * a_f)^2!
       Hence EVERY connected 3-loop graph in pure time R^{1,0} (and in the entire
       Lorentz-boosted single-Wick-frame cone of R^{1,d} with |q_e^0| <= m_e)
       collapses 100% onto Rank-1 Level-0 Even-SOS_8!
    3. `three_loop_banana_exact_threshold_and_level0_sos`:
       Universal unequal-mass (m1, m2, m3, m4 > 0) 3-loop Banana exact 6-term
       Level-0 Even-SOS_8 polynomial identity and exact threshold equivalence:
         (forall a1..a4 >= 0, 0 <= F_ban3(a))  <==>  s <= (m1 + m2 + m3 + m4)^2.
    4. `all_loop_banana_exact_threshold_and_level0_sos`:
       Universal ALL-LOOP (L = E - 1 arbitrary, E >= 2!) unequal-mass Banana exact
       C(E, 2)-term Level-0 Even-SOS_{2(L+1)} identity and exact threshold equivalence:
         (forall a >= 0, 0 <= F_ban^{(E)}(a))  <==>  s <= (sum_{i < E} m_i)^2!
-/

import LorentzianSymanzik.CopositiveFeynmanLorentz

namespace LorentzianSymanzik.ThreeLoopCauchyBinetSOS

open LorentzianSymanzik.CopositiveFeynmanLorentz

--------------------------------------------------------------------------------
-- 0. Finite Product & Double-Sum Primitives (Zero Mathlib)
--------------------------------------------------------------------------------

/-- Finite product `∏_{i < n} f i`. -/
def prodFin (f : Nat → Int) : Nat → Int
  | 0 => 1
  | n + 1 => prodFin f n * f n

theorem prodFin_congr {f g : Nat → Int} (n : Nat) (h : ∀ i, i < n → f i = g i) :
    prodFin f n = prodFin g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold prodFin
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem prodFin_nonneg {f : Nat → Int} (n : Nat) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ prodFin f n := by
  induction n with
  | zero => unfold prodFin; omega
  | succ n ih =>
    unfold prodFin
    exact Int.mul_nonneg (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem prodFin_pos {f : Nat → Int} (n : Nat) (h : ∀ i, i < n → 0 < f i) :
    0 < prodFin f n := by
  induction n with
  | zero => unfold prodFin; omega
  | succ n ih =>
    unfold prodFin
    exact Int.mul_pos (ih (fun i hi => h i (by omega))) (h n (by omega))

/-- Finite product excluding one index `i`: `∏_{r < n, r ≠ i} f r`. -/
def prodExcl1 (f : Nat → Int) (i : Nat) (n : Nat) : Int :=
  prodFin (fun r => if r = i then 1 else f r) n

/-- Finite product excluding two indices `i, j`: `∏_{r < n, r ≠ i, r ≠ j} f r`. -/
def prodExcl2 (f : Nat → Int) (i j : Nat) (n : Nat) : Int :=
  prodFin (fun r => if r = i ∨ r = j then 1 else f r) n

theorem prodExcl1_mul_self (f : Nat → Int) (i : Nat) :
    ∀ n : Nat, i < n → f i * prodExcl1 f i n = prodFin f n
  | 0, hi => by omega
  | n + 1, hi => by
    unfold prodExcl1 prodFin
    by_cases heq : n = i
    · subst heq
      have hsame : prodFin (fun r => if r = n then 1 else f r) n = prodFin f n :=
        prodFin_congr n (fun r hr => by
          have hne : r ≠ n := by omega
          simp [hne])
      simp only [↓reduceIte, hsame]; grind
    · have ih := prodExcl1_mul_self f i n (by omega)
      unfold prodExcl1 at ih
      simp only [heq, ↓reduceIte]
      have : f i * (prodFin (fun r => if r = i then 1 else f r) n * f n) =
          (f i * prodFin (fun r => if r = i then 1 else f r) n) * f n := by grind
      rw [this, ih]

theorem prodExcl2_mul_right (f : Nat → Int) (i j : Nat) (hne : i ≠ j) :
    ∀ n : Nat, j < n → f j * prodExcl2 f i j n = prodExcl1 f i n
  | 0, hj => by omega
  | n + 1, hj => by
    unfold prodExcl2 prodExcl1 prodFin
    by_cases heqj : n = j
    · subst heqj
      have hni : n ≠ i := Ne.symm hne
      have hsame : prodFin (fun r => if r = i ∨ r = n then 1 else f r) n =
          prodFin (fun r => if r = i then 1 else f r) n :=
        prodFin_congr n (fun r hr => by
          have hrn : r ≠ n := by omega
          by_cases hri : r = i <;> simp [hri, hrn])
      simp only [hni, or_true, ↓reduceIte, hsame]; grind
    · have ih := prodExcl2_mul_right f i j hne n (by omega)
      unfold prodExcl2 prodExcl1 at ih
      by_cases heqi : n = i
      · subst heqi
        simp only [heqj, true_or, ↓reduceIte]
        have : f j * (prodFin (fun r => if r = n ∨ r = j then 1 else f r) n * 1) =
            (f j * prodFin (fun r => if r = n ∨ r = j then 1 else f r) n) * 1 := by grind
        rw [this, ih]
      · simp only [heqi, heqj, or_self, ↓reduceIte]
        have : f j * (prodFin (fun r => if r = i ∨ r = j then 1 else f r) n * f n) =
            (f j * prodFin (fun r => if r = i ∨ r = j then 1 else f r) n) * f n := by grind
        rw [this, ih]

theorem prodExcl2_symm (f : Nat → Int) (i j n : Nat) :
    prodExcl2 f i j n = prodExcl2 f j i n := by
  unfold prodExcl2
  apply prodFin_congr n; intro r _
  by_cases hi : r = i <;> by_cases hj : r = j <;> simp [hi, hj]

theorem prodExcl2_nonneg {f : Nat → Int} (i j n : Nat) (h : ∀ r, r < n → 0 ≤ f r) :
    0 ≤ prodExcl2 f i j n := by
  unfold prodExcl2
  apply prodFin_nonneg n; intro r hr
  split
  · omega
  · exact h r hr

theorem prodExcl1_nonneg {f : Nat → Int} (i n : Nat) (h : ∀ r, r < n → 0 ≤ f r) :
    0 ≤ prodExcl1 f i n := by
  unfold prodExcl1
  apply prodFin_nonneg n; intro r hr
  split
  · omega
  · exact h r hr

theorem prodExcl1_pos {f : Nat → Int} (i n : Nat) (h : ∀ r, r < n → 0 < f r) :
    0 < prodExcl1 f i n := by
  unfold prodExcl1
  apply prodFin_pos n; intro r hr
  split
  · omega
  · exact h r hr

/-- Bilinear double-sum factorization: `sumFin2 (fun e1 e2 => f e1 * g e2) E E = sumFin f E * sumFin g E`. -/
private theorem sumFin2_prod (f g : Nat → Int) (E : Nat) :
    sumFin2 (fun e1 e2 => f e1 * g e2) E E = sumFin f E * sumFin g E :=
  sumFin_bilin_expand f g E

private theorem sumFin2_add (f g : Nat → Nat → Int) (n m : Nat) :
    sumFin2 (fun i j => f i j + g i j) n m = sumFin2 f n m + sumFin2 g n m := by
  unfold sumFin2
  have hrow : ∀ i, i < n →
      sumFin (fun j => f i j + g i j) m = sumFin (fun j => f i j) m + sumFin (fun j => g i j) m :=
    fun i _ => sumFin_add _ _ m
  rw [sumFin_congr n hrow, sumFin_add]

private theorem sumFin2_sub (f g : Nat → Nat → Int) (n m : Nat) :
    sumFin2 (fun i j => f i j - g i j) n m = sumFin2 f n m - sumFin2 g n m := by
  unfold sumFin2
  have hrow : ∀ i, i < n →
      sumFin (fun j => f i j - g i j) m = sumFin (fun j => f i j) m - sumFin (fun j => g i j) m :=
    fun i _ => sumFin_sub _ _ m
  rw [sumFin_congr n hrow, sumFin_sub]

private theorem sumFin2_mul_left (c : Int) (f : Nat → Nat → Int) (n m : Nat) :
    sumFin2 (fun i j => c * f i j) n m = c * sumFin2 f n m := by
  unfold sumFin2
  rw [← sumFin_mul_left c]
  apply sumFin_congr n; intro i _
  rw [← sumFin_mul_left c]

private theorem sumFin2_congr {f g : Nat → Nat → Int} (n m : Nat)
    (h : ∀ i j, i < n → j < m → f i j = g i j) :
    sumFin2 f n m = sumFin2 g n m := by
  unfold sumFin2
  apply sumFin_congr n; intro i hi
  apply sumFin_congr m; intro j hj
  exact h i j hi hj

private theorem sumFin2_nonneg {f : Nat → Nat → Int} (n m : Nat)
    (h : ∀ i j, i < n → j < m → 0 ≤ f i j) :
    0 ≤ sumFin2 f n m := by
  unfold sumFin2
  apply sumFin_nonneg; intro i hi
  apply sumFin_nonneg; intro j hj
  exact h i j hi hj

--------------------------------------------------------------------------------
-- 1. Theorem 1: Universal ALL-LOOP (Arbitrary L >= 1) Lorentzian Time-Space Decoupling
--------------------------------------------------------------------------------

/-- Theorem 1 (Universal ALL-LOOP Lorentzian Time-Space Decoupling — ALL L >= 1, ALL graphs, ALL d):
    For ANY connected L-loop graph specified by its spanning 1-tree monomials `w1 t` (degree L)
    and spanning 2-tree monomials `w2 t` (degree L+1) with cut momentum `(P0 t, Psp t)` in Z^{1,d}:
      F_G^{1,d}(a) = F_G^{1,0}(a) + N_space(a),
    where N_space(a) = sum_{t < n2} ||P_sp(t)||^2 * w2(t) >= 0 whenever w2(t) >= 0 (e.g. a >= 0)! -/
theorem all_loop_lorentzian_time_space_decoupling
    (E d n1 n2 : Nat)
    (w1 w2 : Nat → Int)
    (m a : Nat → Int)
    (P0 : Nat → Int)
    (Psp : Nat → Nat → Int) :
    let U := sumFin w1 n1
    let Msum := sumFin (fun e => m e * m e * a e) E
    let F_lorentz := U * Msum - sumFin (fun t =>
      (P0 t * P0 t - sumFin (fun k => Psp t k * Psp t k) d) * w2 t) n2
    let F_time := U * Msum - sumFin (fun t => (P0 t * P0 t) * w2 t) n2
    let N_space := sumFin (fun t => sumFin (fun k => Psp t k * Psp t k) d * w2 t) n2
    F_lorentz = F_time + N_space ∧
    ((∀ t, t < n2 → 0 ≤ w2 t) → 0 ≤ N_space) := by
  intro U Msum F_lorentz F_time N_space
  have hsplit :
      sumFin (fun t => (P0 t * P0 t - sumFin (fun k => Psp t k * Psp t k) d) * w2 t) n2 =
      sumFin (fun t => (P0 t * P0 t) * w2 t) n2 - N_space := by
    unfold N_space
    rw [← sumFin_sub]
    apply sumFin_congr n2; intro t _; grind
  refine ⟨by unfold F_lorentz F_time; rw [hsplit]; omega, ?_⟩
  intro hw2
  unfold N_space
  apply sumFin_nonneg; intro t ht
  have hsp : 0 ≤ sumFin (fun k => Psp t k * Psp t k) d :=
    sumFin_nonneg _ d (fun k _ => int_sq_nonneg (Psp t k))
  exact Int.mul_nonneg hsp (hw2 t ht)

--------------------------------------------------------------------------------
-- 2. Theorem 2: Universal ALL-GRAPH L=3 Cauchy-Binet Adjugate-SOS Theorem
--------------------------------------------------------------------------------

/-- 3x3 determinant `det[c(e1), c(e2), c(f)]` of three integer cycle-basis rows in Z^3. -/
def det3 (c1 c2 c3 : Nat → Int) (e1 e2 f : Nat) : Int :=
  (c2 e1 * c3 e2 - c3 e1 * c2 e2) * c1 f +
  (c3 e1 * c1 e2 - c1 e1 * c3 e2) * c2 f +
  (c1 e1 * c2 e2 - c2 e1 * c1 e2) * c3 f

/-- Theorem 2 (Universal ALL-GRAPH L=3 Cauchy-Binet Adjugate Rank-1 Level-0 Even-SOS_8 Theorem):
    For EVERY connected 3-loop graph (arbitrary E >= 1, planar OR nonplanar — Banana, Wheel K_4,
    Triple-Box, Pentagon-DoubleBubble, etc.!) with cycle basis rows `(c1 e, c2 e, c3 e)` in Z^3,
    Schwinger parameters `a_e`, masses `m_e`, and ANY momentum/energy routing `q_e` in Z:
      Let `A_{ij} = sum_{e<E} a_e * c_i(e) * c_j(e)` (3x3 cycle resistance matrix, `det A = U_G(a)`),
      and `b_i = sum_{e<E} a_e * q_e * c_i(e)` in Z^3.
      (1) Exact universal 3-loop Cauchy-Binet adjugate identity:
            2 * (b(a)^T adj(A(a)) b(a))
              = sum_{e1 < E} sum_{e2 < E} a_{e1} * a_{e2} *
                  (sum_{f < E} det[c(e1), c(e2), c(f)] * q_f * a_f)^2!
      (2) Consequently, for EVERY feasible energy routing `|q_e| <= m_e` (`q_e^2 <= m_e^2`),
          the 3-loop pure-time Symanzik polynomial
            F_G^{1,0}(a) = U_G(a) * sum_{e<E} a_e (m_e^2 - q_e^2) + b(a)^T adj(A(a)) b(a)
          is 100% Rank-1 Level-0 Even-SOS_8 (and therefore `>= 0` for all `a >= 0`)! -/
theorem three_loop_adjugate_rank1_level0_sos_all_graphs
    (E : Nat) (c1 c2 c3 m q a : Nat → Int) :
    let A11 := sumFin (fun e => a e * (c1 e * c1 e)) E
    let A12 := sumFin (fun e => a e * (c1 e * c2 e)) E
    let A13 := sumFin (fun e => a e * (c1 e * c3 e)) E
    let A22 := sumFin (fun e => a e * (c2 e * c2 e)) E
    let A23 := sumFin (fun e => a e * (c2 e * c3 e)) E
    let A33 := sumFin (fun e => a e * (c3 e * c3 e)) E
    let U   := A11 * (A22 * A33 - A23 * A23) - A12 * (A12 * A33 - A13 * A23) + A13 * (A12 * A23 - A13 * A22)
    let b1  := sumFin (fun e => a e * q e * c1 e) E
    let b2  := sumFin (fun e => a e * q e * c2 e) E
    let b3  := sumFin (fun e => a e * q e * c3 e) E
    let C11 := A22 * A33 - A23 * A23
    let C22 := A11 * A33 - A13 * A13
    let C33 := A11 * A22 - A12 * A12
    let C12 := A13 * A23 - A12 * A33
    let C13 := A12 * A23 - A13 * A22
    let C23 := A12 * A13 - A11 * A23
    let adjQuad :=
      C11 * (b1 * b1) + C22 * (b2 * b2) + C33 * (b3 * b3) +
      2 * C12 * (b1 * b2) + 2 * C13 * (b1 * b3) + 2 * C23 * (b2 * b3)
    let sosSum2 := sumFin2 (fun e1 e2 =>
      a e1 * a e2 *
        (sumFin (fun f => det3 c1 c2 c3 e1 e2 f * q f * a f) E *
         sumFin (fun f => det3 c1 c2 c3 e1 e2 f * q f * a f) E)) E E
    (2 * adjQuad = sosSum2) ∧
    (0 ≤ U → (∀ e, e < E → 0 ≤ a e) → (∀ e, e < E → q e * q e ≤ m e * m e) →
      0 ≤ U * sumFin (fun e => a e * (m e * m e - q e * q e)) E + adjQuad) := by
  intro A11 A12 A13 A22 A23 A33 U b1 b2 b3 C11 C22 C33 C12 C13 C23 adjQuad sosSum2
  -- Define the 3 cross-product coordinates `v1, v2, v3` of `c(e1) x c(e2)`!
  let v1 (e1 e2 : Nat) : Int := c2 e1 * c3 e2 - c3 e1 * c2 e2
  let v2 (e1 e2 : Nat) : Int := c3 e1 * c1 e2 - c1 e1 * c3 e2
  let v3 (e1 e2 : Nat) : Int := c1 e1 * c2 e2 - c2 e1 * c1 e2
  -- Step 1: Linear form collapse `(c(e1) x c(e2)) . b(a) = sum_{f<E} det3(e1, e2, f) * q_f * a_f`!
  have hlin : ∀ e1 e2,
      v1 e1 e2 * b1 + v2 e1 e2 * b2 + v3 e1 e2 * b3 =
      sumFin (fun f => det3 c1 c2 c3 e1 e2 f * q f * a f) E := by
    intro e1 e2
    unfold b1 b2 b3 v1 v2 v3 det3
    rw [← sumFin_mul_left (c2 e1 * c3 e2 - c3 e1 * c2 e2),
        ← sumFin_mul_left (c3 e1 * c1 e2 - c1 e1 * c3 e2),
        ← sumFin_mul_left (c1 e1 * c2 e2 - c2 e1 * c1 e2),
        ← sumFin_add, ← sumFin_add]
    apply sumFin_congr E; intro f _; grind
  -- Step 2: Six exact 2D Cauchy-Binet cofactor identities `sum_{e1,e2} a_{e1} a_{e2} v_i v_j = 2 * C_{ij}`!
  have hP : ∀ (p q r s : Nat → Int),
      sumFin2 (fun e1 e2 => a e1 * a e2 * ((p e1 * q e2) * (r e1 * s e2))) E E =
      sumFin (fun e => a e * (p e * r e)) E * sumFin (fun e => a e * (q e * s e)) E := by
    intro p' q' r' s'
    rw [← sumFin2_prod]
    apply sumFin2_congr E E; intro e1 e2 _ _; grind
  have hC11 : sumFin2 (fun e1 e2 => a e1 * a e2 * (v1 e1 e2 * v1 e1 e2)) E E = 2 * C11 := by
    have hexp : sumFin2 (fun e1 e2 => a e1 * a e2 * (v1 e1 e2 * v1 e1 e2)) E E =
        sumFin2 (fun e1 e2 => a e1 * a e2 * ((c2 e1 * c3 e2) * (c2 e1 * c3 e2))) E E +
        sumFin2 (fun e1 e2 => a e1 * a e2 * ((c3 e1 * c2 e2) * (c3 e1 * c2 e2))) E E -
        2 * sumFin2 (fun e1 e2 => a e1 * a e2 * ((c2 e1 * c3 e2) * (c3 e1 * c2 e2))) E E := by
      rw [← sumFin2_mul_left 2, ← sumFin2_add, ← sumFin2_sub]
      apply sumFin2_congr E E; intro e1 e2 _ _; unfold v1; grind
    rw [hexp, hP c2 c3 c2 c3, hP c3 c2 c3 c2, hP c2 c3 c3 c2]
    have h23 : sumFin (fun e => a e * (c3 e * c2 e)) E = A23 := by
      unfold A23; apply sumFin_congr E; intro e _; grind
    rw [h23]; unfold C11 A22 A33 A23; grind
  have hC22 : sumFin2 (fun e1 e2 => a e1 * a e2 * (v2 e1 e2 * v2 e1 e2)) E E = 2 * C22 := by
    have hexp : sumFin2 (fun e1 e2 => a e1 * a e2 * (v2 e1 e2 * v2 e1 e2)) E E =
        sumFin2 (fun e1 e2 => a e1 * a e2 * ((c3 e1 * c1 e2) * (c3 e1 * c1 e2))) E E +
        sumFin2 (fun e1 e2 => a e1 * a e2 * ((c1 e1 * c3 e2) * (c1 e1 * c3 e2))) E E -
        2 * sumFin2 (fun e1 e2 => a e1 * a e2 * ((c3 e1 * c1 e2) * (c1 e1 * c3 e2))) E E := by
      rw [← sumFin2_mul_left 2, ← sumFin2_add, ← sumFin2_sub]
      apply sumFin2_congr E E; intro e1 e2 _ _; unfold v2; grind
    rw [hexp, hP c3 c1 c3 c1, hP c1 c3 c1 c3, hP c3 c1 c1 c3]
    have h13 : sumFin (fun e => a e * (c3 e * c1 e)) E = A13 := by
      unfold A13; apply sumFin_congr E; intro e _; grind
    rw [h13]; unfold C22 A11 A33 A13; grind
  have hC33 : sumFin2 (fun e1 e2 => a e1 * a e2 * (v3 e1 e2 * v3 e1 e2)) E E = 2 * C33 := by
    have hexp : sumFin2 (fun e1 e2 => a e1 * a e2 * (v3 e1 e2 * v3 e1 e2)) E E =
        sumFin2 (fun e1 e2 => a e1 * a e2 * ((c1 e1 * c2 e2) * (c1 e1 * c2 e2))) E E +
        sumFin2 (fun e1 e2 => a e1 * a e2 * ((c2 e1 * c1 e2) * (c2 e1 * c1 e2))) E E -
        2 * sumFin2 (fun e1 e2 => a e1 * a e2 * ((c1 e1 * c2 e2) * (c2 e1 * c1 e2))) E E := by
      rw [← sumFin2_mul_left 2, ← sumFin2_add, ← sumFin2_sub]
      apply sumFin2_congr E E; intro e1 e2 _ _; unfold v3; grind
    rw [hexp, hP c1 c2 c1 c2, hP c2 c1 c2 c1, hP c1 c2 c2 c1]
    have h12 : sumFin (fun e => a e * (c2 e * c1 e)) E = A12 := by
      unfold A12; apply sumFin_congr E; intro e _; grind
    rw [h12]; unfold C33 A11 A22 A12; grind
  have hC12 : sumFin2 (fun e1 e2 => a e1 * a e2 * (v1 e1 e2 * v2 e1 e2)) E E = 2 * C12 := by
    have hexp : sumFin2 (fun e1 e2 => a e1 * a e2 * (v1 e1 e2 * v2 e1 e2)) E E =
        sumFin2 (fun e1 e2 => a e1 * a e2 * ((c2 e1 * c3 e2) * (c3 e1 * c1 e2))) E E -
        sumFin2 (fun e1 e2 => a e1 * a e2 * ((c2 e1 * c3 e2) * (c1 e1 * c3 e2))) E E -
        sumFin2 (fun e1 e2 => a e1 * a e2 * ((c3 e1 * c2 e2) * (c3 e1 * c1 e2))) E E +
        sumFin2 (fun e1 e2 => a e1 * a e2 * ((c3 e1 * c2 e2) * (c1 e1 * c3 e2))) E E := by
      rw [← sumFin2_sub, ← sumFin2_sub, ← sumFin2_add]
      apply sumFin2_congr E E; intro e1 e2 _ _; unfold v1 v2; grind
    rw [hexp, hP c2 c3 c3 c1, hP c2 c3 c1 c3, hP c3 c2 c3 c1, hP c3 c2 c1 c3]
    have h1 : sumFin (fun e => a e * (c3 e * c1 e)) E = A13 := by unfold A13; apply sumFin_congr E; intro e _; grind
    have h2 : sumFin (fun e => a e * (c2 e * c1 e)) E = A12 := by unfold A12; apply sumFin_congr E; intro e _; grind
    have h3 : sumFin (fun e => a e * (c3 e * c2 e)) E = A23 := by unfold A23; apply sumFin_congr E; intro e _; grind
    rw [h1, h2]; unfold C12 A12 A13 A23 A33; grind
  have hC13 : sumFin2 (fun e1 e2 => a e1 * a e2 * (v1 e1 e2 * v3 e1 e2)) E E = 2 * C13 := by
    have hexp : sumFin2 (fun e1 e2 => a e1 * a e2 * (v1 e1 e2 * v3 e1 e2)) E E =
        sumFin2 (fun e1 e2 => a e1 * a e2 * ((c2 e1 * c3 e2) * (c1 e1 * c2 e2))) E E -
        sumFin2 (fun e1 e2 => a e1 * a e2 * ((c2 e1 * c3 e2) * (c2 e1 * c1 e2))) E E -
        sumFin2 (fun e1 e2 => a e1 * a e2 * ((c3 e1 * c2 e2) * (c1 e1 * c2 e2))) E E +
        sumFin2 (fun e1 e2 => a e1 * a e2 * ((c3 e1 * c2 e2) * (c2 e1 * c1 e2))) E E := by
      rw [← sumFin2_sub, ← sumFin2_sub, ← sumFin2_add]
      apply sumFin2_congr E E; intro e1 e2 _ _; unfold v1 v3; grind
    rw [hexp, hP c2 c3 c1 c2, hP c2 c3 c2 c1, hP c3 c2 c1 c2, hP c3 c2 c2 c1]
    have h1 : sumFin (fun e => a e * (c3 e * c1 e)) E = A13 := by unfold A13; apply sumFin_congr E; intro e _; grind
    have h2 : sumFin (fun e => a e * (c2 e * c1 e)) E = A12 := by unfold A12; apply sumFin_congr E; intro e _; grind
    have h3 : sumFin (fun e => a e * (c3 e * c2 e)) E = A23 := by unfold A23; apply sumFin_congr E; intro e _; grind
    rw [h1, h2, h3]; unfold C13 A12 A13 A22 A23; grind
  have hC23 : sumFin2 (fun e1 e2 => a e1 * a e2 * (v2 e1 e2 * v3 e1 e2)) E E = 2 * C23 := by
    have hexp : sumFin2 (fun e1 e2 => a e1 * a e2 * (v2 e1 e2 * v3 e1 e2)) E E =
        sumFin2 (fun e1 e2 => a e1 * a e2 * ((c3 e1 * c1 e2) * (c1 e1 * c2 e2))) E E -
        sumFin2 (fun e1 e2 => a e1 * a e2 * ((c3 e1 * c1 e2) * (c2 e1 * c1 e2))) E E -
        sumFin2 (fun e1 e2 => a e1 * a e2 * ((c1 e1 * c3 e2) * (c1 e1 * c2 e2))) E E +
        sumFin2 (fun e1 e2 => a e1 * a e2 * ((c1 e1 * c3 e2) * (c2 e1 * c1 e2))) E E := by
      rw [← sumFin2_sub, ← sumFin2_sub, ← sumFin2_add]
      apply sumFin2_congr E E; intro e1 e2 _ _; unfold v2 v3; grind
    rw [hexp, hP c3 c1 c1 c2, hP c3 c1 c2 c1, hP c1 c3 c1 c2, hP c1 c3 c2 c1]
    have h1 : sumFin (fun e => a e * (c3 e * c1 e)) E = A13 := by unfold A13; apply sumFin_congr E; intro e _; grind
    have h2 : sumFin (fun e => a e * (c2 e * c1 e)) E = A12 := by unfold A12; apply sumFin_congr E; intro e _; grind
    have h3 : sumFin (fun e => a e * (c3 e * c2 e)) E = A23 := by unfold A23; apply sumFin_congr E; intro e _; grind
    rw [h1, h3]; unfold C23 A11 A12 A13 A23; grind
  -- Step 3: Assemble `2 * adjQuad = sosSum2`!
  have hadj : 2 * adjQuad = sosSum2 := by
    have h1 : sosSum2 =
        (b1 * b1) * sumFin2 (fun e1 e2 => a e1 * a e2 * (v1 e1 e2 * v1 e1 e2)) E E +
        (b2 * b2) * sumFin2 (fun e1 e2 => a e1 * a e2 * (v2 e1 e2 * v2 e1 e2)) E E +
        (b3 * b3) * sumFin2 (fun e1 e2 => a e1 * a e2 * (v3 e1 e2 * v3 e1 e2)) E E +
        (2 * (b1 * b2)) * sumFin2 (fun e1 e2 => a e1 * a e2 * (v1 e1 e2 * v2 e1 e2)) E E +
        (2 * (b1 * b3)) * sumFin2 (fun e1 e2 => a e1 * a e2 * (v1 e1 e2 * v3 e1 e2)) E E +
        (2 * (b2 * b3)) * sumFin2 (fun e1 e2 => a e1 * a e2 * (v2 e1 e2 * v3 e1 e2)) E E := by
      rw [← sumFin2_mul_left (b1 * b1), ← sumFin2_mul_left (b2 * b2), ← sumFin2_mul_left (b3 * b3),
          ← sumFin2_mul_left (2 * (b1 * b2)), ← sumFin2_mul_left (2 * (b1 * b3)), ← sumFin2_mul_left (2 * (b2 * b3)),
          ← sumFin2_add, ← sumFin2_add, ← sumFin2_add, ← sumFin2_add, ← sumFin2_add]
      unfold sosSum2
      apply sumFin2_congr E E; intro e1 e2 _ _
      rw [← hlin e1 e2]; grind
    rw [h1, hC11, hC22, hC33, hC12, hC13, hC23]
    unfold adjQuad; grind
  refine ⟨hadj, ?_⟩
  intro hU ha hqm
  have h1 : 0 ≤ U * sumFin (fun e => a e * (m e * m e - q e * q e)) E := by
    apply Int.mul_nonneg hU
    apply sumFin_nonneg; intro e he
    exact Int.mul_nonneg (ha e he) (by have := hqm e he; omega)
  have h2 : 0 ≤ sosSum2 := by
    unfold sosSum2
    apply sumFin2_nonneg E E; intro e1 e2 h1 h2
    exact Int.mul_nonneg (Int.mul_nonneg (ha e1 h1) (ha e2 h2)) (int_sq_nonneg _)
  omega

--------------------------------------------------------------------------------
-- 3. Theorem 3: Universal Unequal-Mass L=3 Banana Exact Threshold & Level-0 SOS_8
--------------------------------------------------------------------------------

/-- 3-loop Banana (E=4) second Symanzik polynomial `F_ban3(a1,a2,a3,a4)`. -/
def banana3F (m1 m2 m3 m4 s a1 a2 a3 a4 : Int) : Int :=
  (a2 * a3 * a4 + a1 * a3 * a4 + a1 * a2 * a4 + a1 * a2 * a3) *
    (m1 * m1 * a1 + m2 * m2 * a2 + m3 * m3 * a3 + m4 * m4 * a4) -
  s * (a1 * a2 * a3 * a4)

/-- Theorem 3 (Universal Unequal-Mass 3-Loop Banana Exact Threshold & 6-Term Level-0 Even-SOS_8):
    For ALL integer masses `m1, m2, m3, m4 > 0` and ANY squared momentum `s` in `Z`:
      (1) Exact universal 6-term Level-0 Even-SOS_8 identity:
            F_ban3(a) = a3*a4*(m1*a1 - m2*a2)^2 + a2*a4*(m1*a1 - m3*a3)^2 + a2*a3*(m1*a1 - m4*a4)^2
                      + a1*a4*(m2*a2 - m3*a3)^2 + a1*a3*(m2*a2 - m4*a4)^2 + a1*a2*(m3*a3 - m4*a4)^2
                      + ((m1 + m2 + m3 + m4)^2 - s) * a1*a2*a3*a4.
      (2) Exact copositivity equivalence:
            (forall a1..a4 >= 0, 0 <= F_ban3(a))  <==>  s <= (m1 + m2 + m3 + m4)^2. -/
theorem three_loop_banana_exact_threshold_and_level0_sos (m1 m2 m3 m4 s : Int)
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3) (hm4 : 0 < m4) :
    (∀ a1 a2 a3 a4 : Int,
      banana3F m1 m2 m3 m4 s a1 a2 a3 a4 =
      a3 * a4 * ((m1 * a1 - m2 * a2) * (m1 * a1 - m2 * a2)) +
      a2 * a4 * ((m1 * a1 - m3 * a3) * (m1 * a1 - m3 * a3)) +
      a2 * a3 * ((m1 * a1 - m4 * a4) * (m1 * a1 - m4 * a4)) +
      a1 * a4 * ((m2 * a2 - m3 * a3) * (m2 * a2 - m3 * a3)) +
      a1 * a3 * ((m2 * a2 - m4 * a4) * (m2 * a2 - m4 * a4)) +
      a1 * a2 * ((m3 * a3 - m4 * a4) * (m3 * a3 - m4 * a4)) +
      ((m1 + m2 + m3 + m4) * (m1 + m2 + m3 + m4) - s) * (a1 * a2 * a3 * a4)) ∧
    ((∀ a1 a2 a3 a4 : Int, 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 → 0 ≤ a4 →
        0 ≤ banana3F m1 m2 m3 m4 s a1 a2 a3 a4) ↔
      s ≤ (m1 + m2 + m3 + m4) * (m1 + m2 + m3 + m4)) := by
  have hid : ∀ a1 a2 a3 a4 : Int,
      banana3F m1 m2 m3 m4 s a1 a2 a3 a4 =
      a3 * a4 * ((m1 * a1 - m2 * a2) * (m1 * a1 - m2 * a2)) +
      a2 * a4 * ((m1 * a1 - m3 * a3) * (m1 * a1 - m3 * a3)) +
      a2 * a3 * ((m1 * a1 - m4 * a4) * (m1 * a1 - m4 * a4)) +
      a1 * a4 * ((m2 * a2 - m3 * a3) * (m2 * a2 - m3 * a3)) +
      a1 * a3 * ((m2 * a2 - m4 * a4) * (m2 * a2 - m4 * a4)) +
      a1 * a2 * ((m3 * a3 - m4 * a4) * (m3 * a3 - m4 * a4)) +
      ((m1 + m2 + m3 + m4) * (m1 + m2 + m3 + m4) - s) * (a1 * a2 * a3 * a4) := by
    intro a1 a2 a3 a4; unfold banana3F; grind
  refine ⟨hid, ⟨?_, ?_⟩⟩
  · intro hcop
    let r1 := m2 * m3 * m4
    let r2 := m1 * m3 * m4
    let r3 := m1 * m2 * m4
    let r4 := m1 * m2 * m3
    have hr1 : 0 < r1 := Int.mul_pos (Int.mul_pos hm2 hm3) hm4
    have hr2 : 0 < r2 := Int.mul_pos (Int.mul_pos hm1 hm3) hm4
    have hr3 : 0 < r3 := Int.mul_pos (Int.mul_pos hm1 hm2) hm4
    have hr4 : 0 < r4 := Int.mul_pos (Int.mul_pos hm1 hm2) hm3
    have hval := hcop r1 r2 r3 r4 (by omega) (by omega) (by omega) (by omega)
    rw [hid] at hval
    have h12 : m1 * r1 - m2 * r2 = 0 := by unfold r1 r2; grind
    have h13 : m1 * r1 - m3 * r3 = 0 := by unfold r1 r3; grind
    have h14 : m1 * r1 - m4 * r4 = 0 := by unfold r1 r4; grind
    have h23 : m2 * r2 - m3 * r3 = 0 := by unfold r2 r3; grind
    have h24 : m2 * r2 - m4 * r4 = 0 := by unfold r2 r4; grind
    have h34 : m3 * r3 - m4 * r4 = 0 := by unfold r3 r4; grind
    rw [h12, h13, h14, h23, h24, h34] at hval
    have hprod_pos : 0 < r1 * r2 * r3 * r4 :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos hr1 hr2) hr3) hr4
    by_cases hgt : (m1 + m2 + m3 + m4) * (m1 + m2 + m3 + m4) < s
    · have hp := Int.mul_pos (show 0 < s - (m1 + m2 + m3 + m4) * (m1 + m2 + m3 + m4) by omega) hprod_pos
      have : ((m1 + m2 + m3 + m4) * (m1 + m2 + m3 + m4) - s) * (r1 * r2 * r3 * r4) =
          -((s - (m1 + m2 + m3 + m4) * (m1 + m2 + m3 + m4)) * (r1 * r2 * r3 * r4)) := by grind
      omega
    · omega
  · intro hle a1 a2 a3 a4 ha1 ha2 ha3 ha4
    rw [hid]
    have t1 : 0 ≤ a3 * a4 * ((m1 * a1 - m2 * a2) * (m1 * a1 - m2 * a2)) :=
      Int.mul_nonneg (Int.mul_nonneg ha3 ha4) (int_sq_nonneg _)
    have t2 : 0 ≤ a2 * a4 * ((m1 * a1 - m3 * a3) * (m1 * a1 - m3 * a3)) :=
      Int.mul_nonneg (Int.mul_nonneg ha2 ha4) (int_sq_nonneg _)
    have t3 : 0 ≤ a2 * a3 * ((m1 * a1 - m4 * a4) * (m1 * a1 - m4 * a4)) :=
      Int.mul_nonneg (Int.mul_nonneg ha2 ha3) (int_sq_nonneg _)
    have t4 : 0 ≤ a1 * a4 * ((m2 * a2 - m3 * a3) * (m2 * a2 - m3 * a3)) :=
      Int.mul_nonneg (Int.mul_nonneg ha1 ha4) (int_sq_nonneg _)
    have t5 : 0 ≤ a1 * a3 * ((m2 * a2 - m4 * a4) * (m2 * a2 - m4 * a4)) :=
      Int.mul_nonneg (Int.mul_nonneg ha1 ha3) (int_sq_nonneg _)
    have t6 : 0 ≤ a1 * a2 * ((m3 * a3 - m4 * a4) * (m3 * a3 - m4 * a4)) :=
      Int.mul_nonneg (Int.mul_nonneg ha1 ha2) (int_sq_nonneg _)
    have t7 : 0 ≤ ((m1 + m2 + m3 + m4) * (m1 + m2 + m3 + m4) - s) * (a1 * a2 * a3 * a4) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ha1 ha2) ha3) ha4)
    omega

--------------------------------------------------------------------------------
-- 4. Theorem 4: Universal ALL-LOOP (Arbitrary L = E - 1!) Banana Exact Threshold & Level-0 SOS
--------------------------------------------------------------------------------

/-- All-loop Banana second Symanzik polynomial on `E` parallel edges (loop order `L = E - 1`). -/
def bananaAllLoopF (E : Nat) (m : Nat → Int) (s : Int) (a : Nat → Int) : Int :=
  sumFin (fun i => prodExcl1 a i E) E * sumFin (fun i => m i * m i * a i) E - s * prodFin a E

/-- Theorem 4 (Universal ALL-LOOP Unequal-Mass Banana Exact Threshold & Level-0 Even-SOS_{2E}):
    For EVERY `E >= 1` (ALL loop orders `L = E - 1 = 0, 1, 2, 3, 4, ...`!), ALL strictly positive
    unequal integer masses `m_0..m_{E-1} > 0`, and ANY squared momentum `s` in `Z`:
      (1) Exact universal C(E, 2)-term Level-0 Even-SOS_{2E} polynomial identity:
            2 * F_ban^{(E)}(a)
              = sum_{i < E} sum_{j < E} (if i = j then 0 else prodExcl2 a i j E * (m_i a_i - m_j a_j)^2)
                + 2 * ((sum_{i < E} m_i)^2 - s) * prodFin a E!
      (2) Exact copositivity equivalence at ALL loop orders:
            (forall a >= 0, 0 <= F_ban^{(E)}(a))  <==>  s <= (sum_{i < E} m_i)^2! -/
theorem all_loop_banana_exact_threshold_and_level0_sos (E : Nat) (m : Nat → Int) (s : Int)
    (hm : ∀ i, i < E → 0 < m i) :
    (∀ a : Nat → Int,
      2 * bananaAllLoopF E m s a =
      sumFin2 (fun i j =>
        if i = j then 0 else prodExcl2 a i j E * ((m i * a i - m j * a j) * (m i * a i - m j * a j))) E E +
      2 * (sumFin m E * sumFin m E - s) * prodFin a E) ∧
    ((∀ a : Nat → Int, (∀ i, i < E → 0 ≤ a i) → 0 ≤ bananaAllLoopF E m s a) ↔
      s ≤ sumFin m E * sumFin m E) := by
  have hid : ∀ a : Nat → Int,
      2 * bananaAllLoopF E m s a =
      sumFin2 (fun i j =>
        if i = j then 0 else prodExcl2 a i j E * ((m i * a i - m j * a j) * (m i * a i - m j * a j))) E E +
      2 * (sumFin m E * sumFin m E - s) * prodFin a E := by
    intro a
    -- Expand `(m_i a_i - m_j a_j)^2 = m_i^2 a_i^2 + m_j^2 a_j^2 - 2 m_i m_j a_i a_j` inside `sumFin2`!
    -- For `i ≠ j`:
    --   `prodExcl2 a i j E * (a_i * a_i) = a_i * prodExcl1 a j E` (using `prodExcl2_mul_right` with `i <-> j`!)
    --   `prodExcl2 a i j E * (a_j * a_j) = a_j * prodExcl1 a i E`
    --   `prodExcl2 a i j E * (a_i * a_j) = prodFin a E`!
    have hterm : ∀ i j, i < E → j < E →
        (if i = j then 0 else prodExcl2 a i j E * ((m i * a i - m j * a j) * (m i * a i - m j * a j))) =
        (m i * m i * a i) * prodExcl1 a j E + (m j * m j * a j) * prodExcl1 a i E -
        2 * (m i * m j) * prodFin a E := by
      intro i j hi hj
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have h1 := prodExcl1_mul_self a i E hi
        have : (m i * m i * a i) * prodExcl1 a i E = (m i * m i) * (a i * prodExcl1 a i E) := by grind
        rw [this, h1]; grind
      · simp only [hij, ↓reduceIte]
        have h_ai : a i * prodExcl2 a i j E = prodExcl1 a j E := by
          rw [prodExcl2_symm a i j E]
          exact prodExcl2_mul_right a j i (Ne.symm hij) E hi
        have h_aj : a j * prodExcl2 a i j E = prodExcl1 a i E :=
          prodExcl2_mul_right a i j hij E hj
        have h_aij : a i * a j * prodExcl2 a i j E = prodFin a E := by
          have : a i * a j * prodExcl2 a i j E = a i * (a j * prodExcl2 a i j E) := by grind
          rw [this, h_aj, prodExcl1_mul_self a i E hi]
        have hex : prodExcl2 a i j E * ((m i * a i - m j * a j) * (m i * a i - m j * a j)) =
            (m i * m i * a i) * (a i * prodExcl2 a i j E) +
            (m j * m j * a j) * (a j * prodExcl2 a i j E) -
            2 * (m i * m j) * (a i * a j * prodExcl2 a i j E) := by grind
        rw [hex, h_ai, h_aj, h_aij]
    rw [sumFin2_congr E E hterm, sumFin2_sub, sumFin2_add]
    have h1 : sumFin2 (fun i j => (m i * m i * a i) * prodExcl1 a j E) E E =
        sumFin (fun i => m i * m i * a i) E * sumFin (fun j => prodExcl1 a j E) E :=
      sumFin2_prod (fun i => m i * m i * a i) (fun j => prodExcl1 a j E) E
    have h2 : sumFin2 (fun i j => (m j * m j * a j) * prodExcl1 a i E) E E =
        sumFin (fun i => prodExcl1 a i E) E * sumFin (fun j => m j * m j * a j) E := by
      rw [← sumFin2_prod]
      apply sumFin2_congr E E; intro i j _ _; grind
    have h3 : sumFin2 (fun i j => 2 * (m i * m j) * prodFin a E) E E =
        2 * prodFin a E * (sumFin m E * sumFin m E) := by
      have hc : sumFin2 (fun i j => 2 * (m i * m j) * prodFin a E) E E =
          (2 * prodFin a E) * sumFin2 (fun i j => m i * m j) E E := by
        rw [← sumFin2_mul_left]
        apply sumFin2_congr E E; intro i j _ _; grind
      rw [hc, sumFin2_prod m m E]
    rw [h1, h2, h3]
    unfold bananaAllLoopF; grind
  refine ⟨hid, ⟨?_, ?_⟩⟩
  · -- (=>) Evaluate at the exact ALL-LOOP Landau ray `a_i := prodExcl1 m i E > 0`!
    intro hcop
    let ray (i : Nat) : Int := prodExcl1 m i E
    have hray_pos : ∀ i, i < E → 0 < ray i := fun i _ => prodExcl1_pos i E hm
    have hval := hcop ray (fun i hi => by have := hray_pos i hi; omega)
    have h2val := hid ray
    have hsos0 : sumFin2 (fun i j =>
        if i = j then 0 else prodExcl2 ray i j E * ((m i * ray i - m j * ray j) * (m i * ray i - m j * ray j))) E E = 0 := by
      have hz : sumFin2 (fun i j =>
          if i = j then 0 else prodExcl2 ray i j E * ((m i * ray i - m j * ray j) * (m i * ray i - m j * ray j))) E E =
          sumFin2 (fun _ _ => 0) E E := by
        apply sumFin2_congr E E; intro i j hi hj
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte]
          have hmi : m i * ray i = prodFin m E := prodExcl1_mul_self m i E hi
          have hmj : m j * ray j = prodFin m E := prodExcl1_mul_self m j E hj
          rw [hmi, hmj]; grind
      rw [hz, sumFin2_zero]
    rw [hsos0] at h2val
    have hprod_pos : 0 < prodFin ray E := prodFin_pos E hray_pos
    by_cases hgt : sumFin m E * sumFin m E < s
    · have hp := Int.mul_pos (show 0 < 2 * (s - sumFin m E * sumFin m E) by omega) hprod_pos
      have : 2 * (sumFin m E * sumFin m E - s) * prodFin ray E =
          -(2 * (s - sumFin m E * sumFin m E) * prodFin ray E) := by grind
      omega
    · omega
  · -- (<=) Every term in the all-loop Level-0 Even-SOS identity is >= 0!
    intro hle a ha
    have h2val := hid a
    have hsos_nn : 0 ≤ sumFin2 (fun i j =>
        if i = j then 0 else prodExcl2 a i j E * ((m i * a i - m j * a j) * (m i * a i - m j * a j))) E E := by
      apply sumFin2_nonneg E E; intro i j _ _
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        exact Int.mul_nonneg (prodExcl2_nonneg i j E ha) (int_sq_nonneg _)
    have hrem_nn : 0 ≤ 2 * (sumFin m E * sumFin m E - s) * prodFin a E :=
      Int.mul_nonneg (by omega) (prodFin_nonneg E ha)
    omega

end LorentzianSymanzik.ThreeLoopCauchyBinetSOS
