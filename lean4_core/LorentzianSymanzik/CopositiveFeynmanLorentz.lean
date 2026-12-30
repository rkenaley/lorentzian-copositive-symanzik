/-
  LorentzianSymanzik.CopositiveFeynmanLorentz
  =======================================
  Candidate 1 (Genuine New Mathematical-Physics Result Extending Sturmfels & Telek,
  Lett. Math. Phys. 115, Art. 74, 2025, arXiv:2504.01628):
  Lorentzian Spacetime Signature vs. the Copositive Horn-Matrix Obstruction
  C_N \ (PSD_N + N_N) for 1-Loop Massive N-Point Feynman Integrals
  (Zero Mathlib, Zero Determinants, Zero `sorry`, Zero `native_decide`).

  Headline Theorems (6):
    1. `lorentzian_symanzik_positive_inertia_at_most_two`:
       UNIVERSAL FOR ALL N >= 1, ALL spatial dimensions d >= 0, ALL dual momenta
       x_i = (t_i, r_i) in Z^{1,d}, and ALL unequal masses m_i in Z:
       proves the exact determinant-free Axler inertia identity
         4 * (a^T Y_N a) = (sum (u_i + 1) a_i)^2 + 4*(sum t_i a_i)^2
                         - (sum (u_i - 1) a_i)^2 - 4*sum_k (sum r_{i,k} a_i)^2,
       forcing a^T Y_N a <= 0 on a codimension-2 subspace (i.e. n_+(Y_N) <= 2 ALWAYS!).
    2. `lorentzian_causal_negative_graph_bipartite`:
       UNIVERSAL FOR ALL N >= 1, ALL d >= 0, ALL unequal masses m_i >= 0:
       proves general d-dimensional Cauchy-Schwarz and Lorentzian Reverse Triangle
       Inequality (zero square roots!), showing that whenever Y_N lies below all
       2-particle normal thresholds (2*Y_{ij} >= -2*m_i*m_j):
         (a) NO time-ordered length-2 path of negative entries exists;
         (b) the negative-entry graph G_-(Y_N) = {(i,j) : Y_{ij} < 0} admits an
             explicit 2-coloring (BIPARTITE!);
         (c) G_-(Y_N) contains ZERO odd cycles of ANY length 2*k + 1 (forbidding
             all 3-cycles, 5-cycles / Horn obstruction, 7-cycles, ... in R^{1,d}!).
    3. `lorentzian_hyperplane_implies_rank1_psd_plus_nonneg`:
       UNIVERSAL CONSTRUCTIVE SPN THEOREM (all N >= 1, all d >= 0, all m_i >= 0):
       whenever a spacelike hyperplane shift c satisfies (t_i - c)^2 <= m_i^2 for
       all i < N, proves the exact explicit Rank-1 PSD + Entrywise Nonnegative split
       2*Y_N = 2*(t - c)(t - c)^T + N_nonneg (including Euclidean t_i = 0 => Y_N >= 0).
    4. `dnn_dual_certifies_not_spn`:
       UNIVERSAL CONIC DUALITY THEOREM (all N >= 1, zero determinants!):
       if X is entrywise nonnegative, PSD (forall v, 0 <= v^T X v), and <X, Y> < 0,
       then for EVERY scale s > 0, EVERY finite rank-1 sum P = sum_k c_k u_k u_k^T
       (c_k >= 0), and EVERY entrywise nonnegative matrix N >= 0, s*Y != P + N!
    5. `kleinian_22_pentagon_in_horn_gap`:
       EXACT KLEINIAN Z^{2,2} HORN-GAP SEPARATION THEOREM:
       constructs 5 explicit integer points in Kleinian split signature Z^{2,2}
       (m = 15, m^2 = 225) whose equal-mass 1-loop pentagon Symanzik matrix 2*Y_{2,2}:
         (a) is STRICTLY COPOSITIVE (int(C_5), convergent & Landau-free!) via an
             exact integer Parrilo Level-1 SOS identity (K = 427, all 35 cubic
             remainder coefficients >= 23 > 0);
         (b) is CERTIFIED STRICTLY OUTSIDE PSD_5 + N_5 via `dnn_dual_certifies_not_spn`
             and the exact integer DNN witness X_horn = circ(5,3,0,0,3) (exact 5-square
             LDL^T certificate, <X_horn, 2*Y_{2,2}> = -78 < 0);
         (c) has positive inertia n_+(Y_{2,2}) >= 3 (strictly PD on an explicit 3D
             subspace), proving it is unrealizable in ANY Lorentzian spacetime R^{1,d}!
    6. `bipartite_6x6_not_spn_sharp_inertia_separation`:
       EXACT N = 6 SHARP SEPARATION BETWEEN BIPARTITENESS AND LORENTZIAN INERTIA:
       for M_6 = circ(16, -11, 0, 11, 0, -11), proves simultaneously:
         (a) its negative-entry graph G_-(M_6) IS bipartite (even/odd 2-coloring);
         (b) M_6 is STRICTLY COPOSITIVE via cyclic-min reduction + exact 5-square
             LDL^T of P5_16 + single nonnegative term 30*d1*d5;
         (c) M_6 is CERTIFIED STRICTLY OUTSIDE PSD_6 + N_6 via exact integer DNN
             witness X_6 = circ(4,3,1,0,1,3) (exact 3-square PSD proof, <X_6, M_6> = -12 < 0);
         (d) M_6 has positive inertia n_+(M_6) >= 4 > 2 (exact diagonal 4x4 Gram
             diag(30, 162, 456, 152)), proving M_6 is unrealizable in ANY R^{1,d}!
-/

import LorentzianSymanzik.Basic

namespace LorentzianSymanzik.CopositiveFeynmanLorentz

--------------------------------------------------------------------------------
-- 0. Finite Sum Primitives over Nat -> Int (Zero Mathlib)
--------------------------------------------------------------------------------

/-- Finite sum sum_{i=0}^{n-1} f(i). -/
def sumFin (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumFin f n + f n

/-- Double finite sum sum_{i=0}^{n-1} sum_{j=0}^{m-1} f(i, j). -/
def sumFin2 (f : Nat → Nat → Int) (n m : Nat) : Int :=
  sumFin (fun i => sumFin (fun j => f i j) m) n

theorem sumFin_nonneg (f : Nat → Int) :
    ∀ n : Nat, (∀ i, i < n → 0 ≤ f i) → 0 ≤ sumFin f n
  | 0, _ => by unfold sumFin; omega
  | n + 1, h => by
    unfold sumFin
    have h1 := sumFin_nonneg f n (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

theorem sumFin_add (f g : Nat → Int) :
    ∀ n : Nat, sumFin (fun i => f i + g i) n = sumFin f n + sumFin g n
  | 0 => by unfold sumFin; omega
  | n + 1 => by
    unfold sumFin
    have ih := sumFin_add f g n
    omega

theorem sumFin_sub (f g : Nat → Int) :
    ∀ n : Nat, sumFin (fun i => f i - g i) n = sumFin f n - sumFin g n
  | 0 => by unfold sumFin; omega
  | n + 1 => by
    unfold sumFin
    have ih := sumFin_sub f g n
    omega

theorem sumFin_mul_left (c : Int) (f : Nat → Int) :
    ∀ n : Nat, sumFin (fun i => c * f i) n = c * sumFin f n
  | 0 => by unfold sumFin; omega
  | n + 1 => by
    unfold sumFin
    have ih := sumFin_mul_left c f n
    grind

theorem sumFin_mul_right (c : Int) (f : Nat → Int) :
    ∀ n : Nat, sumFin (fun i => f i * c) n = sumFin f n * c
  | 0 => by unfold sumFin; omega
  | n + 1 => by
    unfold sumFin
    have ih := sumFin_mul_right c f n
    grind

theorem sumFin_congr {f g : Nat → Int} :
    ∀ n : Nat, (∀ i, i < n → f i = g i) → sumFin f n = sumFin g n
  | 0, _ => rfl
  | n + 1, h => by
    unfold sumFin
    rw [sumFin_congr n (fun i hi => h i (by omega)), h n (by omega)]

theorem sumFin_zero : ∀ n : Nat, sumFin (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by unfold sumFin; rw [sumFin_zero n]; omega

theorem sumFin2_zero (n m : Nat) : sumFin2 (fun _ _ => 0) n m = 0 := by
  unfold sumFin2
  rw [sumFin_congr n (fun _ _ => sumFin_zero m)]
  exact sumFin_zero n

theorem sumFin_sq_expand (a : Nat → Int) (n : Nat) :
    sumFin2 (fun i j => a i * a j) n n = sumFin a n * sumFin a n := by
  unfold sumFin2
  have hinner : ∀ i, sumFin (fun j => a i * a j) n = a i * sumFin a n :=
    fun i => sumFin_mul_left (a i) a n
  rw [sumFin_congr n (fun i _ => hinner i)]
  exact sumFin_mul_right (sumFin a n) a n

theorem sumFin_bilin_expand (a b : Nat → Int) (n : Nat) :
    sumFin2 (fun i j => a i * b j) n n = sumFin a n * sumFin b n := by
  unfold sumFin2
  have hinner : ∀ i, sumFin (fun j => a i * b j) n = a i * sumFin b n :=
    fun i => sumFin_mul_left (a i) b n
  rw [sumFin_congr n (fun i _ => hinner i)]
  exact sumFin_mul_right (sumFin b n) a n

/-- General d-dimensional Cauchy-Schwarz inequality over Int (zero determinants, all d : Nat):
    (sum_{k=0}^{d-1} v_k * w_k)^2 <= (sum v_k^2) * (sum w_k^2). -/
theorem cauchy_schwarz_d (v w : Nat → Int) :
    ∀ d : Nat,
      sumFin (fun k => v k * w k) d * sumFin (fun k => v k * w k) d ≤
      sumFin (fun k => v k * v k) d * sumFin (fun k => w k * w k) d
  | 0 => by unfold sumFin; omega
  | d + 1 => by
    have ih := cauchy_schwarz_d v w d
    unfold sumFin
    let D := sumFin (fun k => v k * w k) d
    let A := sumFin (fun k => v k * v k) d
    let B := sumFin (fun k => w k * w k) d
    let x := v d
    let y := w d
    have hA : 0 ≤ A := sumFin_nonneg (fun k => v k * v k) d (fun k _ => int_sq_nonneg (v k))
    have hB : 0 ≤ B := sumFin_nonneg (fun k => w k * w k) d (fun k _ => int_sq_nonneg (w k))
    have hdiff : 0 ≤ A * B - D * D := by unfold A B D; omega
    -- Exact Lagrange-style identity with no square roots:
    --   (A + x^2)*(B + y^2) - (D + x*y)^2 = (A*B - D^2) + (A*y^2 - 2*D*x*y + B*x^2)!
    -- Check A*(A*y^2 - 2*D*x*y + B*x^2) = (A*y - D*x)^2 + (A*B - D^2)*x^2 >= 0!
    have hquad : 0 ≤ A * (y * y) - 2 * D * (x * y) + B * (x * x) := by
      by_cases hA0 : A = 0
      · have hD0 : D = 0 := by
          have h1 : D * D ≤ 0 := by rw [hA0] at hdiff; omega
          have h2 := int_sq_nonneg D
          exact (int_sq_eq_zero_iff D).mp (by omega)
        rw [hA0, hD0]
        have hx2 := int_sq_nonneg x
        have hBx2 : 0 ≤ B * (x * x) := Int.mul_nonneg hB hx2
        grind
      · have hApos : 0 < A := by omega
        have hsq := int_sq_nonneg (A * y - D * x)
        have hrem : 0 ≤ (A * B - D * D) * (x * x) := Int.mul_nonneg hdiff (int_sq_nonneg x)
        have hid : A * (A * (y * y) - 2 * D * (x * y) + B * (x * x)) =
            (A * y - D * x) * (A * y - D * x) + (A * B - D * D) * (x * x) := by grind
        have hprod : 0 ≤ A * (A * (y * y) - 2 * D * (x * y) + B * (x * x)) := by omega
        by_cases hneg : A * (y * y) - 2 * D * (x * y) + B * (x * x) < 0
        · have hp := Int.mul_pos hApos (show 0 < -(A * (y * y) - 2 * D * (x * y) + B * (x * x)) by omega)
          rw [Int.mul_neg] at hp
          omega
        · omega
    have hid2 : (A + x * x) * (B + y * y) - (D + x * y) * (D + x * y) =
        (A * B - D * D) + (A * (y * y) - 2 * D * (x * y) + B * (x * x)) := by grind
    show (D + x * y) * (D + x * y) ≤ (A + x * x) * (B + y * y)
    omega

--------------------------------------------------------------------------------
-- 1. Universal Lorentzian Symanzik Matrix & Positive-Inertia Cap n_+(Y_N) <= 2
--------------------------------------------------------------------------------

/-- Spatial Euclidean squared distance ||r_i - r_j||^2 in R^d. -/
def spaceDistSq (d : Nat) (r : Nat → Nat → Int) (i j : Nat) : Int :=
  sumFin (fun k => (r i k - r j k) * (r i k - r j k)) d

/-- Spatial squared norm ||r_i||^2 in R^d. -/
def spaceNormSq (d : Nat) (r : Nat → Nat → Int) (i : Nat) : Int :=
  sumFin (fun k => r i k * r i k) d

/-- Spatial inner product r_i . r_j in R^d. -/
def spaceDot (d : Nat) (r : Nat → Nat → Int) (i j : Nat) : Int :=
  sumFin (fun k => r i k * r j k) d

/-- Lorentzian Minkowski squared interval (x_i - x_j)^2_{1, d} = (t_i - t_j)^2 - ||r_i - r_j||^2. -/
def lorentzIntervalSq (d : Nat) (t : Nat → Int) (r : Nat → Nat → Int) (i j : Nat) : Int :=
  (t i - t j) * (t i - t j) - spaceDistSq d r i j

/-- Cleared-denominator 1-loop N-point Lorentzian Symanzik entry:
    2 * Y_{ij} = m_i^2 + m_j^2 - (x_i - x_j)^2_{1, d}. -/
def lorentzSymanzik2 (d : Nat) (m t : Nat → Int) (r : Nat → Nat → Int) (i j : Nat) : Int :=
  m i * m i + m j * m j - lorentzIntervalSq d t r i j

/-- Aux potential u_i = m_i^2 - t_i^2 + ||r_i||^2. -/
def lorentzU (d : Nat) (m t : Nat → Int) (r : Nat → Nat → Int) (i : Nat) : Int :=
  m i * m i - t i * t i + spaceNormSq d r i

theorem lorentzSymanzik2_decomp (d : Nat) (m t : Nat → Int) (r : Nat → Nat → Int) (i j : Nat) :
    lorentzSymanzik2 d m t r i j =
    lorentzU d m t r i + lorentzU d m t r j + 2 * (t i * t j) - 2 * spaceDot d r i j := by
  unfold lorentzSymanzik2 lorentzIntervalSq lorentzU spaceDistSq spaceNormSq spaceDot
  have hsp : ∀ k : Nat,
      sumFin (fun a => (r i a - r j a) * (r i a - r j a)) k =
      sumFin (fun a => r i a * r i a) k + sumFin (fun a => r j a * r j a) k -
      2 * sumFin (fun a => r i a * r j a) k := by
    intro k
    induction k with
    | zero => unfold sumFin; omega
    | succ k' ih => unfold sumFin; grind
  rw [hsp d]
  grind

/-- Theorem 1 (Universal Lorentzian Positive-Inertia Cap n_+(Y_N) <= 2 — ALL N, ALL d, ALL masses):
    For EVERY N >= 1, EVERY spatial dimension d >= 0, EVERY dual-momentum configuration
    (t_i, r_i) in Z^{1,d}, EVERY mass assignment m_i in Z, and EVERY vector a : Nat -> Int:
      (a) Exact determinant-free Axler inertia identity:
          2 * (a^T (2*Y_N) a) = (sum (u_i+1)*a_i)^2 + 4*(sum t_i*a_i)^2
                              - (sum (u_i-1)*a_i)^2 - 4*sum_{k<d} (sum r_{i,k}*a_i)^2.
      (b) On the codimension-2 subspace {a : sum (u_i+1)*a_i = 0 /\ sum t_i*a_i = 0},
          a^T (2*Y_N) a <= 0 ALWAYS — certifying n_+(Y_N) <= 2 universally! -/
theorem lorentzian_symanzik_positive_inertia_at_most_two
    (N d : Nat) (m t : Nat → Int) (r : Nat → Nat → Int) (a : Nat → Int) :
    let q2 := sumFin2 (fun i j => a i * a j * lorentzSymanzik2 d m t r i j) N N
    let L1 := sumFin (fun i => (lorentzU d m t r i + 1) * a i) N
    let L2 := sumFin (fun i => t i * a i) N
    let M1 := sumFin (fun i => (lorentzU d m t r i - 1) * a i) N
    let Ssp := sumFin (fun k =>
      sumFin (fun i => r i k * a i) N * sumFin (fun i => r i k * a i) N) d
    (2 * q2 = L1 * L1 + 4 * (L2 * L2) - M1 * M1 - 4 * Ssp) ∧
    (L1 = 0 → L2 = 0 → q2 ≤ 0) := by
  intro q2 L1 L2 M1 Ssp
  -- Step 1: Expand q2 using lorentzSymanzik2_decomp
  have h1 : q2 =
      sumFin2 (fun i j => (lorentzU d m t r i * a i) * a j) N N +
      sumFin2 (fun i j => a i * (lorentzU d m t r j * a j)) N N +
      2 * sumFin2 (fun i j => (t i * a i) * (t j * a j)) N N -
      2 * sumFin2 (fun i j => a i * a j * spaceDot d r i j) N N := by
    unfold q2 sumFin2
    -- Prove termwise equality inside double sum
    have hrow : ∀ i,
        sumFin (fun j => a i * a j * lorentzSymanzik2 d m t r i j) N =
        sumFin (fun j => (lorentzU d m t r i * a i) * a j) N +
        sumFin (fun j => a i * (lorentzU d m t r j * a j)) N +
        2 * sumFin (fun j => (t i * a i) * (t j * a j)) N -
        2 * sumFin (fun j => a i * a j * spaceDot d r i j) N := by
      intro i
      have hterm : ∀ j, j < N →
          a i * a j * lorentzSymanzik2 d m t r i j =
          ((lorentzU d m t r i * a i) * a j + a i * (lorentzU d m t r j * a j)) +
          (2 * ((t i * a i) * (t j * a j)) - 2 * (a i * a j * spaceDot d r i j)) := by
        intro j _
        rw [lorentzSymanzik2_decomp d m t r i j]
        grind
      rw [sumFin_congr N hterm, sumFin_add, sumFin_add, sumFin_sub,
          sumFin_mul_left 2, sumFin_mul_left 2]
      omega
    rw [sumFin_congr N (fun i _ => hrow i)]
    rw [sumFin_sub, sumFin_add, sumFin_add, sumFin_mul_left 2, sumFin_mul_left 2]
  -- Step 2: Evaluate each of the four double sums
  have hU1 : sumFin2 (fun i j => (lorentzU d m t r i * a i) * a j) N N =
      sumFin (fun i => lorentzU d m t r i * a i) N * sumFin a N :=
    sumFin_bilin_expand (fun i => lorentzU d m t r i * a i) a N
  have hU2 : sumFin2 (fun i j => a i * (lorentzU d m t r j * a j)) N N =
      sumFin a N * sumFin (fun i => lorentzU d m t r i * a i) N :=
    sumFin_bilin_expand a (fun i => lorentzU d m t r i * a i) N
  have hT : sumFin2 (fun i j => (t i * a i) * (t j * a j)) N N = L2 * L2 :=
    sumFin_sq_expand (fun i => t i * a i) N
  -- Step 3: Swap spatial sum k < d outside the double sum over i, j < N
  have hSp : ∀ d' : Nat,
      sumFin2 (fun i j => a i * a j * spaceDot d' r i j) N N =
      sumFin (fun k => sumFin (fun i => r i k * a i) N * sumFin (fun i => r i k * a i) N) d' := by
    intro d'
    induction d' with
    | zero =>
      have heq : sumFin2 (fun i j => a i * a j * spaceDot 0 r i j) N N = sumFin2 (fun _ _ => 0) N N := by
        unfold sumFin2
        apply sumFin_congr N; intro i _
        apply sumFin_congr N; intro j _
        unfold spaceDot sumFin
        dsimp only
        omega
      rw [heq, sumFin2_zero N N]
      rfl
    | succ d' ihd =>
      have hsplit : sumFin2 (fun i j => a i * a j * spaceDot (d' + 1) r i j) N N =
          sumFin2 (fun i j => a i * a j * spaceDot d' r i j) N N +
          sumFin2 (fun i j => (r i d' * a i) * (r j d' * a j)) N N := by
        unfold sumFin2
        have hrow : ∀ i,
            sumFin (fun j => a i * a j * spaceDot (d' + 1) r i j) N =
            sumFin (fun j => a i * a j * spaceDot d' r i j) N +
            sumFin (fun j => (r i d' * a i) * (r j d' * a j)) N := by
          intro i
          rw [← sumFin_add]
          apply sumFin_congr N
          intro j _
          change a i * a j * (spaceDot d' r i j + r i d' * r j d') =
                 a i * a j * spaceDot d' r i j + r i d' * a i * (r j d' * a j)
          grind
        rw [sumFin_congr N (fun i _ => hrow i), sumFin_add]
      rw [hsplit, ihd, sumFin_sq_expand (fun i => r i d' * a i) N]
      rfl
  -- Step 4: Polarization identity 4*(sum u_i a_i)*(sum a_i) = L1^2 - M1^2
  have hL1 : L1 = sumFin (fun i => lorentzU d m t r i * a i) N + sumFin a N := by
    unfold L1
    rw [← sumFin_add]
    apply sumFin_congr N; intro i _; grind
  have hM1 : M1 = sumFin (fun i => lorentzU d m t r i * a i) N - sumFin a N := by
    unfold M1
    rw [← sumFin_sub]
    apply sumFin_congr N; intro i _; grind
  have hid : 2 * q2 = L1 * L1 + 4 * (L2 * L2) - M1 * M1 - 4 * Ssp := by
    rw [h1, hU1, hU2, hT, hSp d, hL1, hM1]
    grind
  refine ⟨hid, ?_⟩
  intro hL10 hL20
  have hM1_nn : 0 ≤ M1 * M1 := int_sq_nonneg M1
  have hSsp_nn : 0 ≤ Ssp :=
    sumFin_nonneg _ d (fun k _ => int_sq_nonneg (sumFin (fun i => r i k * a i) N))
  rw [hL10, hL20] at hid
  omega

--------------------------------------------------------------------------------
-- 2. Universal Lorentzian Causal Bipartiteness of G_-(Y_N) (ALL N, ALL d)
--------------------------------------------------------------------------------

/-- General d-dimensional Lorentzian Reverse Triangle Inequality (zero square roots!):
    For any two future-directed timelike vectors (v0, vr) and (w0, wr) in Z^{1,d}
    (v0 > 0, w0 > 0, v^2 > 0, w^2 > 0), their Minkowski inner product v.w satisfies
      0 < v.w   and   v^2 * w^2 <= (v.w)^2. -/
theorem lorentzian_reverse_triangle_d (d : Nat) (v0 w0 : Int) (vr wr : Nat → Int)
    (hv0 : 0 < v0) (hw0 : 0 < w0)
    (hv_tl : 0 < v0 * v0 - sumFin (fun k => vr k * vr k) d)
    (hw_tl : 0 < w0 * w0 - sumFin (fun k => wr k * wr k) d) :
    let A := sumFin (fun k => vr k * vr k) d
    let B := sumFin (fun k => wr k * wr k) d
    let D := sumFin (fun k => vr k * wr k) d
    let vw := v0 * w0 - D
    0 < vw ∧ (v0 * v0 - A) * (w0 * w0 - B) ≤ vw * vw := by
  intro A B D vw
  have hA_nn : 0 ≤ A := sumFin_nonneg _ d (fun k _ => int_sq_nonneg (vr k))
  have hB_nn : 0 ≤ B := sumFin_nonneg _ d (fun k _ => int_sq_nonneg (wr k))
  have hcs : D * D ≤ A * B := cauchy_schwarz_d vr wr d
  have hAB_lt : A * B < (v0 * v0) * (w0 * w0) := by
    have h1 : A * B ≤ A * (w0 * w0) := Int.mul_le_mul_of_nonneg_left (by omega) hA_nn
    have h2 : A * (w0 * w0) < (v0 * v0) * (w0 * w0) :=
      Int.mul_lt_mul_of_pos_right (by omega) (Int.mul_pos hw0 hw0)
    omega
  have hvw_pos : 0 < vw := by
    unfold vw
    by_cases hle : v0 * w0 ≤ D
    · have hmul : (v0 * w0) * (v0 * w0) ≤ D * D :=
        Int.mul_le_mul hle hle (by have := Int.mul_pos hv0 hw0; omega) (by have := Int.mul_pos hv0 hw0; omega)
      have heq : (v0 * w0) * (v0 * w0) = (v0 * v0) * (w0 * w0) := by grind
      omega
    · omega
  refine ⟨hvw_pos, ?_⟩
  by_cases hA0 : A = 0
  · have hD0 : D = 0 := by
      have h1 : D * D ≤ 0 := by rw [hA0] at hcs; omega
      have h2 := int_sq_nonneg D
      exact (int_sq_eq_zero_iff D).mp (by omega)
    unfold vw
    rw [hA0, hD0]
    have h1 : 0 ≤ (v0 * v0) * B := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hB_nn
    have hid : (v0 * w0 - 0) * (v0 * w0 - 0) - (v0 * v0 - 0) * (w0 * w0 - B) = (v0 * v0) * B := by grind
    omega
  · have hA_pos : 0 < A := by omega
    have hsq := int_sq_nonneg (A * w0 - D * v0)
    have hrem : 0 ≤ (A * B - D * D) * (v0 * v0 - A) := Int.mul_nonneg (by omega) (by omega)
    have hid : A * (vw * vw - (v0 * v0 - A) * (w0 * w0 - B)) =
        (A * w0 - D * v0) * (A * w0 - D * v0) + (A * B - D * D) * (v0 * v0 - A) := by
      unfold vw; grind
    have hprod : 0 ≤ A * (vw * vw - (v0 * v0 - A) * (w0 * w0 - B)) := by omega
    by_cases hneg : vw * vw - (v0 * v0 - A) * (w0 * w0 - B) < 0
    · have hp := Int.mul_pos hA_pos (show 0 < -(vw * vw - (v0 * v0 - A) * (w0 * w0 - B)) by omega)
      rw [Int.mul_neg] at hp
      omega
    · omega

/-- Theorem 2 (Universal Lorentzian Causal Bipartiteness & Zero Odd Cycles — ALL N, ALL d, ALL m_i >= 0):
    For EVERY N >= 1, EVERY spatial dimension d >= 0, EVERY dual-momentum configuration
    (t_i, r_i) in Z^{1,d}, and EVERY nonnegative mass assignment m_i >= 0:
    If the 1-loop Symanzik matrix lies below all 2-particle normal thresholds
    (2*Y_{ij} >= -2*m_i*m_j for all i, j < N — a necessary condition for copositivity!), then:
      (a) NO time-ordered length-2 negative path (t_a < t_b < t_c with Y_{ab} < 0, Y_{bc} < 0) exists;
      (b) The negative-entry graph G_-(Y_N) = {(i, j) : Y_{ij} < 0} is BIPARTITE (admits an
          explicit 2-coloring col : Nat -> Prop such that every negative edge connects
          opposite colors);
      (c) G_-(Y_N) contains ZERO odd cycles of ANY length 2*L + 1 (forbidding all 3-cycles,
          5-cycles / Horn matrices, 7-cycles, ... in EVERY Lorentzian spacetime R^{1,d}!). -/
theorem lorentzian_causal_negative_graph_bipartite
    (N d : Nat) (m t : Nat → Int) (r : Nat → Nat → Int)
    (hm : ∀ i, i < N → 0 ≤ m i)
    (h2x2 : ∀ i j, i < N → j < N → -2 * (m i * m j) ≤ lorentzSymanzik2 d m t r i j) :
    let negEdge (i j : Nat) : Prop := lorentzSymanzik2 d m t r i j < 0
    let isSink (i : Nat) : Prop := ∃ k, k < N ∧ t k < t i ∧ negEdge k i
    -- (1) No directed length-2 time-ordered path in G_-(Y_N)
    (∀ a b c, a < N → b < N → c < N →
      t a < t b → t b < t c → negEdge a b → ¬ negEdge b c) ∧
    -- (2) Explicit 2-coloring (Bipartiteness!): every negative edge connects opposite colors
    (∀ i j, i < N → j < N → negEdge i j → ¬ (isSink i ↔ isSink j)) ∧
    -- (3) Zero odd cycles of ANY length 2*L + 1 in G_-(Y_N)!
    (∀ (L : Nat) (walk : Nat → Nat),
      (∀ s, s ≤ 2 * L + 1 → walk s < N) →
      (∀ s, s < 2 * L + 1 → negEdge (walk s) (walk (s + 1))) →
      walk (2 * L + 1) ≠ walk 0) := by
  intro negEdge isSink
  -- Part (1): Lorentzian reverse-triangle kill shot on any triple t_a < t_b < t_c
  have hno2 : ∀ a b c, a < N → b < N → c < N →
      t a < t b → t b < t c → negEdge a b → ¬ negEdge b c := by
    intro a b c ha hb hc hab hbc hYab hYbc
    have hma := hm a ha
    have hmb := hm b hb
    have hmc := hm c hc
    have hma2 : 0 ≤ m a * m a := Int.mul_nonneg hma hma
    have hmb2 : 0 ≤ m b * m b := Int.mul_nonneg hmb hmb
    have hmc2 : 0 ≤ m c * m c := Int.mul_nonneg hmc hmc
    -- v = x_b - x_a, w = x_c - x_b
    let v0 : Int := t b - t a
    let w0 : Int := t c - t b
    let vr : Nat → Int := fun k => r b k - r a k
    let wr : Nat → Int := fun k => r c k - r b k
    have hv0 : 0 < v0 := by unfold v0; omega
    have hw0 : 0 < w0 := by unfold w0; omega
    have hv_eq : v0 * v0 - sumFin (fun k => vr k * vr k) d = lorentzIntervalSq d t r a b := by
      unfold lorentzIntervalSq spaceDistSq v0 vr
      have hsq1 : (t b - t a) * (t b - t a) = (t a - t b) * (t a - t b) := by grind
      have hsp : sumFin (fun k => (r b k - r a k) * (r b k - r a k)) d =
                 sumFin (fun k => (r a k - r b k) * (r a k - r b k)) d :=
        sumFin_congr d (fun k _ => by grind)
      omega
    have hw_eq : w0 * w0 - sumFin (fun k => wr k * wr k) d = lorentzIntervalSq d t r b c := by
      unfold lorentzIntervalSq spaceDistSq w0 wr
      have hsq1 : (t c - t b) * (t c - t b) = (t b - t c) * (t b - t c) := by grind
      have hsp : sumFin (fun k => (r c k - r b k) * (r c k - r b k)) d =
                 sumFin (fun k => (r b k - r c k) * (r b k - r c k)) d :=
        sumFin_congr d (fun k _ => by grind)
      omega
    have hv_gt : m a * m a + m b * m b < v0 * v0 - sumFin (fun k => vr k * vr k) d := by
      rw [hv_eq]; unfold negEdge lorentzSymanzik2 at hYab; omega
    have hw_gt : m b * m b + m c * m c < w0 * w0 - sumFin (fun k => wr k * wr k) d := by
      rw [hw_eq]; unfold negEdge lorentzSymanzik2 at hYbc; omega
    have hrt := lorentzian_reverse_triangle_d d v0 w0 vr wr hv0 hw0 (by omega) (by omega)
    have hvw_pos : 0 < v0 * w0 - sumFin (fun k => vr k * wr k) d := hrt.1
    have hvw_sq : (v0 * v0 - sumFin (fun k => vr k * vr k) d) *
                  (w0 * w0 - sumFin (fun k => wr k * wr k) d) ≤
                  (v0 * w0 - sumFin (fun k => vr k * wr k) d) *
                  (v0 * w0 - sumFin (fun k => vr k * wr k) d) := hrt.2
    -- Since v^2 > m_a^2 + m_b^2 >= m_a^2 and w^2 > m_b^2 + m_c^2 >= m_c^2,
    -- we get (v.w)^2 > m_a^2 * m_c^2 = (m_a * m_c)^2, hence v.w > m_a * m_c!
    have hprod_gt : (m a * m c) * (m a * m c) <
        (v0 * v0 - sumFin (fun k => vr k * vr k) d) *
        (w0 * w0 - sumFin (fun k => wr k * wr k) d) := by
      have h1 : (m a * m a) * (m c * m c) ≤ (m a * m a) * (w0 * w0 - sumFin (fun k => wr k * wr k) d) :=
        Int.mul_le_mul_of_nonneg_left (by omega) hma2
      have h2 : (m a * m a) * (w0 * w0 - sumFin (fun k => wr k * wr k) d) <
                (v0 * v0 - sumFin (fun k => vr k * vr k) d) * (w0 * w0 - sumFin (fun k => wr k * wr k) d) :=
        Int.mul_lt_mul_of_pos_right (by omega) (by omega)
      have heq : (m a * m c) * (m a * m c) = (m a * m a) * (m c * m c) := by grind
      omega
    have hvw_gt : m a * m c < v0 * w0 - sumFin (fun k => vr k * wr k) d := by
      by_cases hle : v0 * w0 - sumFin (fun k => vr k * wr k) d ≤ m a * m c
      · have hsq_le := Int.mul_le_mul hle hle (by omega) (Int.mul_nonneg hma hmc)
        omega
      · omega
    -- Expand (x_c - x_a)^2 = v^2 + w^2 + 2*(v.w)
    have hsum_int : lorentzIntervalSq d t r a c =
        (v0 * v0 - sumFin (fun k => vr k * vr k) d) +
        (w0 * w0 - sumFin (fun k => wr k * wr k) d) +
        2 * (v0 * w0 - sumFin (fun k => vr k * wr k) d) := by
      unfold lorentzIntervalSq spaceDistSq v0 w0 vr wr
      have ht_id : (t a - t c) * (t a - t c) =
          (t b - t a) * (t b - t a) + (t c - t b) * (t c - t b) + 2 * ((t b - t a) * (t c - t b)) := by
        grind
      have hsp_id : sumFin (fun k => (r a k - r c k) * (r a k - r c k)) d =
          sumFin (fun k => (r b k - r a k) * (r b k - r a k)) d +
          sumFin (fun k => (r c k - r b k) * (r c k - r b k)) d +
          2 * sumFin (fun k => (r b k - r a k) * (r c k - r b k)) d := by
        rw [← sumFin_mul_left 2, ← sumFin_add, ← sumFin_add]
        apply sumFin_congr d; intro k _; grind
      omega
    -- Therefore lorentzSymanzik2 a c < -2*m_b^2 - 2*m_a*m_c <= -2*m_a*m_c, contradicting h2x2!
    have hYac_ge := h2x2 a c ha hc
    unfold lorentzSymanzik2 at hYac_ge
    omega
  -- Symmetry of negEdge
  have hsym : ∀ i j, negEdge i j → negEdge j i := by
    intro i j hij
    unfold negEdge lorentzSymanzik2 lorentzIntervalSq spaceDistSq at hij ⊢
    have h1 : (t j - t i) * (t j - t i) = (t i - t j) * (t i - t j) := by grind
    have h2 : sumFin (fun k => (r j k - r i k) * (r j k - r i k)) d =
              sumFin (fun k => (r i k - r j k) * (r i k - r j k)) d :=
      sumFin_congr d (fun k _ => by grind)
    omega
  -- Any negative edge has strictly distinct times t_i != t_j
  have hne_time : ∀ i j, i < N → j < N → negEdge i j → t i ≠ t j := by
    intro i j hi hj hij heq
    unfold negEdge lorentzSymanzik2 lorentzIntervalSq spaceDistSq at hij
    have hmi2 := int_sq_nonneg (m i)
    have hmj2 := int_sq_nonneg (m j)
    have hsp := sumFin_nonneg (fun k => (r i k - r j k) * (r i k - r j k)) d (fun k _ => int_sq_nonneg _)
    rw [heq] at hij
    omega
  -- Part (2): Explicit 2-coloring (bipartiteness!)
  have hbipart : ∀ i j, i < N → j < N → negEdge i j → ¬ (isSink i ↔ isSink j) := by
    intro i j hi hj hij hiff
    have hne := hne_time i j hi hj hij
    by_cases hlt : t i < t j
    · -- i -> j, so j is a sink!
      have hj_sink : isSink j := ⟨i, hi, hlt, hij⟩
      have hi_sink : isSink i := hiff.mpr hj_sink
      rcases hi_sink with ⟨k, hk, hki, hYki⟩
      exact hno2 k i j hk hi hj hki hlt hYki hij
    · -- j -> i, so i is a sink!
      have hgt : t j < t i := by omega
      have hji : negEdge j i := hsym i j hij
      have hi_sink : isSink i := ⟨j, hj, hgt, hji⟩
      have hj_sink : isSink j := hiff.mp hi_sink
      rcases hj_sink with ⟨k, hk, hkj, hYkj⟩
      exact hno2 k j i hk hj hi hkj hgt hYkj hji
  -- Part (3): Zero odd cycles of ANY length 2*L + 1!
  have hno_odd : ∀ (L : Nat) (walk : Nat → Nat),
      (∀ s, s ≤ 2 * L + 1 → walk s < N) →
      (∀ s, s < 2 * L + 1 → negEdge (walk s) (walk (s + 1))) →
      walk (2 * L + 1) ≠ walk 0 := by
    intro L walk hbound hedge
    -- By induction on step parity: even steps have same isSink as walk 0, odd steps have opposite!
    have hparity : ∀ s, s ≤ 2 * L + 1 →
        (s % 2 = 0 → (isSink (walk s) ↔ isSink (walk 0))) ∧
        (s % 2 = 1 → ¬ (isSink (walk s) ↔ isSink (walk 0))) := by
      intro s
      induction s with
      | zero =>
        intro _
        exact ⟨fun _ => Iff.rfl, fun h => by omega⟩
      | succ s' ih =>
        intro hs
        have ih' := ih (by omega)
        have hstep := hbipart (walk s') (walk (s' + 1)) (hbound s' (by omega))
          (hbound (s' + 1) hs) (hedge s' (by omega))
        constructor
        · intro hev
          have hodd : s' % 2 = 1 := by omega
          have hprev := ih'.2 hodd
          -- ¬(A ↔ B) and ¬(A ↔ C) implies (B ↔ C) in classical logic!
          constructor
          · intro hB
            by_cases hC : isSink (walk 0)
            · exact hC
            · exfalso
              by_cases hA : isSink (walk s')
              · exact hstep ⟨fun _ => hB, fun _ => hA⟩
              · exact hprev ⟨fun ha => absurd ha hA, fun hc => absurd hc hC⟩
          · intro hC
            by_cases hB : isSink (walk (s' + 1))
            · exact hB
            · exfalso
              by_cases hA : isSink (walk s')
              · exact hprev ⟨fun _ => hC, fun _ => hA⟩
              · exact hstep ⟨fun ha => absurd ha hA, fun hb => absurd hb hB⟩
        · intro hodd
          have hev : s' % 2 = 0 := by omega
          have hprev := ih'.1 hev
          intro hiff
          exact hstep (hprev.trans hiff.symm)
    intro heq
    have hfinal := (hparity (2 * L + 1) (Nat.le_refl _)).2 (by omega)
    rw [heq] at hfinal
    exact hfinal Iff.rfl
  exact ⟨hno2, hbipart, hno_odd⟩

--------------------------------------------------------------------------------
-- 3. Universal Constructive Hyperplane-Separable Rank-1 PSD + Nonneg Theorem
--------------------------------------------------------------------------------

/-- Theorem 3 (Universal Lorentzian Hyperplane Separation ==> Rank-1 PSD + Nonnegative):
    For EVERY N >= 1, EVERY spatial dimension d >= 0, and EVERY mass assignment m_i:
    Whenever there exists a time-slice c in Z with (t_i - c)^2 <= m_i^2 for all i < N,
    the cleared Symanzik matrix 2*Y_N splits EXPLICITLY AND CONSTRUCTIVELY into:
      2*Y_{ij} = 2*(t_i - c)*(t_j - c)  +  N_{ij}
    with N_{ij} >= 0 entrywise, guaranteeing exact copositivity a^T (2*Y_N) a >= 0
    for all a >= 0! (Specializing t_i = 0, c = 0 yields Euclidean Y_{ij} >= 0 trivially.) -/
theorem lorentzian_hyperplane_implies_rank1_psd_plus_nonneg
    (N d : Nat) (m t : Nat → Int) (r : Nat → Nat → Int) (c : Int)
    (hslice : ∀ i, i < N → (t i - c) * (t i - c) ≤ m i * m i) :
    let tau (i : Nat) : Int := t i - c
    let Nmat (i j : Nat) : Int :=
      (m i * m i - tau i * tau i) + (m j * m j - tau j * tau j) + spaceDistSq d r i j
    -- (1) Exact entrywise Rank-1 PSD + Nonnegative split
    (∀ i j, lorentzSymanzik2 d m t r i j = 2 * (tau i * tau j) + Nmat i j) ∧
    -- (2) Entrywise nonnegativity of Nmat
    (∀ i j, i < N → j < N → 0 ≤ Nmat i j) ∧
    -- (3) Exact quadratic form copositivity for all a >= 0
    (∀ a : Nat → Int, (∀ i, i < N → 0 ≤ a i) →
      0 ≤ sumFin2 (fun i j => a i * a j * lorentzSymanzik2 d m t r i j) N N) := by
  intro tau Nmat
  have hsplit : ∀ i j, lorentzSymanzik2 d m t r i j = 2 * (tau i * tau j) + Nmat i j := by
    intro i j
    unfold lorentzSymanzik2 lorentzIntervalSq Nmat tau
    grind
  have hN_nn : ∀ i j, i < N → j < N → 0 ≤ Nmat i j := by
    intro i j hi hj
    unfold Nmat tau spaceDistSq
    have h1 := hslice i hi
    have h2 := hslice j hj
    have hsp := sumFin_nonneg (fun k => (r i k - r j k) * (r i k - r j k)) d (fun k _ => int_sq_nonneg _)
    omega
  refine ⟨hsplit, hN_nn, ?_⟩
  intro a ha
  have hrew : sumFin2 (fun i j => a i * a j * lorentzSymanzik2 d m t r i j) N N =
      2 * (sumFin (fun i => a i * tau i) N * sumFin (fun i => a i * tau i) N) +
      sumFin2 (fun i j => a i * a j * Nmat i j) N N := by
    unfold sumFin2
    have hrow : ∀ i,
        sumFin (fun j => a i * a j * lorentzSymanzik2 d m t r i j) N =
        2 * sumFin (fun j => (a i * tau i) * (a j * tau j)) N +
        sumFin (fun j => a i * a j * Nmat i j) N := by
      intro i
      rw [← sumFin_mul_left 2, ← sumFin_add]
      apply sumFin_congr N
      intro j _
      rw [hsplit i j]
      grind
    rw [sumFin_congr N (fun i _ => hrow i), sumFin_add, sumFin_mul_left 2]
    have hsq := sumFin_sq_expand (fun i => a i * tau i) N
    unfold sumFin2 at hsq
    rw [hsq]
  rw [hrew]
  have h1 : 0 ≤ 2 * (sumFin (fun i => a i * tau i) N * sumFin (fun i => a i * tau i) N) := by
    have := int_sq_nonneg (sumFin (fun i => a i * tau i) N); omega
  have h2 : 0 ≤ sumFin2 (fun i j => a i * a j * Nmat i j) N N := by
    unfold sumFin2
    apply sumFin_nonneg; intro i hi
    apply sumFin_nonneg; intro j hj
    exact Int.mul_nonneg (Int.mul_nonneg (ha i hi) (ha j hj)) (hN_nn i j hi hj)
  omega

--------------------------------------------------------------------------------
-- 4. Universal Conic Duality Certificate: X in DNN, <X, Y> < 0 ==> Y not in PSD + N
--------------------------------------------------------------------------------

/-- Frobenius inner product <X, Y> = sum_{i,j < N} X_{ij} * Y_{ij}. -/
def frobDot (N : Nat) (X Y : Nat → Nat → Int) : Int :=
  sumFin2 (fun i j => X i j * Y i j) N N

/-- Quadratic form v^T X v = sum_{i,j < N} v_i * v_j * X_{ij}. -/
def quadForm (N : Nat) (X : Nat → Nat → Int) (v : Nat → Int) : Int :=
  sumFin2 (fun i j => v i * v j * X i j) N N

/-- Rank-r positive-weighted PSD matrix P_{ij} = sum_{k=0}^{r-1} c_k * u_k(i) * u_k(j). -/
def psdOfFactors (r : Nat) (c : Nat → Int) (u : Nat → Nat → Int) (i j : Nat) : Int :=
  sumFin (fun k => c k * (u k i * u k j)) r

/-- Theorem 4 (Universal Conic Duality Certificate — ALL N >= 1, ZERO DETERMINANTS!):
    If X is entrywise nonnegative (X_{ij} >= 0), PSD (forall v, 0 <= v^T X v), and
    satisfies <X, Y> < 0, then for EVERY positive integer scale s > 0, EVERY finite
    positive-weighted sum of rank-1 PSD matrices P = sum_{k < r} c_k u_k u_k^T (c_k >= 0),
    and EVERY entrywise nonnegative matrix N (N_{ij} >= 0), it is IMPOSSIBLE that
    s * Y_{ij} = P_{ij} + N_{ij} for all i, j < N!
    (Certifies Y not in PSD_N + N_N over all of Q with zero floating-point trust!) -/
theorem dnn_dual_certifies_not_spn (N : Nat) (X Y : Nat → Nat → Int)
    (hX_nn : ∀ i j, i < N → j < N → 0 ≤ X i j)
    (hX_psd : ∀ v : Nat → Int, 0 ≤ quadForm N X v)
    (hneg : frobDot N X Y < 0) :
    ∀ (s : Int), 0 < s →
    ∀ (r : Nat) (c : Nat → Int) (u : Nat → Nat → Int) (Nmat : Nat → Nat → Int),
      (∀ k, k < r → 0 ≤ c k) →
      (∀ i j, i < N → j < N → 0 ≤ Nmat i j) →
      ¬ (∀ i j, i < N → j < N → s * Y i j = psdOfFactors r c u i j + Nmat i j) := by
  intro s hs r c u Nmat hc hN hdecomp
  -- Step 1: <X, s*Y> = s * <X, Y> < 0
  have hlhs : frobDot N X (fun i j => s * Y i j) = s * frobDot N X Y := by
    unfold frobDot sumFin2
    rw [← sumFin_mul_left s]
    apply sumFin_congr N; intro i _
    rw [← sumFin_mul_left s]
    apply sumFin_congr N; intro j _
    grind
  -- Step 2: <X, s*Y> = <X, P> + <X, Nmat>
  have hsplit : frobDot N X (fun i j => s * Y i j) =
      frobDot N X (psdOfFactors r c u) + frobDot N X Nmat := by
    unfold frobDot sumFin2
    rw [← sumFin_add]
    apply sumFin_congr N; intro i hi
    rw [← sumFin_add]
    apply sumFin_congr N; intro j hj
    dsimp only
    rw [hdecomp i j hi hj]
    grind
  -- Step 3: <X, Nmat> >= 0
  have hXN_nn : 0 ≤ frobDot N X Nmat := by
    unfold frobDot sumFin2
    apply sumFin_nonneg; intro i hi
    apply sumFin_nonneg; intro j hj
    exact Int.mul_nonneg (hX_nn i j hi hj) (hN i j hi hj)
  -- Step 4: <X, P> = sum_{k < r} c_k * (u_k^T X u_k) >= 0!
  have hXP_eq : ∀ r' : Nat,
      frobDot N X (psdOfFactors r' c u) = sumFin (fun k => c k * quadForm N X (u k)) r' := by
    intro r'
    induction r' with
    | zero =>
      have heq : frobDot N X (psdOfFactors 0 c u) = sumFin2 (fun _ _ => 0) N N := by
        unfold frobDot sumFin2
        apply sumFin_congr N; intro i _
        apply sumFin_congr N; intro j _
        unfold psdOfFactors sumFin
        dsimp only
        omega
      rw [heq, sumFin2_zero N N]
      rfl
    | succ r' ihr =>
      have hstep : frobDot N X (psdOfFactors (r' + 1) c u) =
          frobDot N X (psdOfFactors r' c u) + c r' * quadForm N X (u r') := by
        unfold frobDot quadForm sumFin2
        rw [← sumFin_mul_left (c r'), ← sumFin_add]
        apply sumFin_congr N; intro i _
        rw [← sumFin_mul_left (c r'), ← sumFin_add]
        apply sumFin_congr N; intro j _
        change X i j * (psdOfFactors r' c u i j + c r' * (u r' i * u r' j)) =
               X i j * psdOfFactors r' c u i j + c r' * (u r' i * u r' j * X i j)
        grind
      rw [hstep, ihr]
      rfl
  have hXP_nn : 0 ≤ frobDot N X (psdOfFactors r c u) := by
    rw [hXP_eq r]
    apply sumFin_nonneg; intro k hk
    exact Int.mul_nonneg (hc k hk) (hX_psd (u k))
  -- Contradiction: s * <X, Y> < 0 yet >= 0!
  have hlt0 : s * frobDot N X Y < 0 := by
    have hp := Int.mul_pos hs (show 0 < -frobDot N X Y by omega)
    rw [Int.mul_neg] at hp
    omega
  omega

--------------------------------------------------------------------------------
-- 5. Exact Kleinian Z^{2,2} Horn-Gap Pentagon Separation Theorem
--------------------------------------------------------------------------------

/-- Five exact integer dual-momentum points in Kleinian split signature Z^{2,2} (m = 15, m^2 = 225). -/
def kleinianPt (i : Nat) : Vec4 :=
  match i with
  | 0 => ⟨0, 0, 0, 0⟩
  | 1 => ⟨-30, 10, -8, 11⟩
  | 2 => ⟨-12, -16, -20, 7⟩
  | 3 => ⟨-12, 16, -20, -7⟩
  | 4 => ⟨-30, -10, -8, -11⟩
  | _ => ⟨0, 0, 0, 0⟩

/-- Kleinian (2, 2) squared interval (x_0 - y_0)^2 + (x_1 - y_1)^2 - (x_2 - y_2)^2 - (x_3 - y_3)^2. -/
def kleinianIntervalSq (a b : Vec4) : Int :=
  (a.x0 - b.x0) * (a.x0 - b.x0) + (a.x1 - b.x1) * (a.x1 - b.x1) -
  (a.x2 - b.x2) * (a.x2 - b.x2) - (a.x3 - b.x3) * (a.x3 - b.x3)

/-- Cleared-denominator equal-mass (m = 15, m^2 = 225) Kleinian Z^{2,2} pentagon Symanzik matrix 2*Y_{2,2}. -/
def Y22 (i j : Nat) : Int :=
  2 * 225 - kleinianIntervalSq (kleinianPt i) (kleinianPt j)

/-- Exact integer Horn-dual doubly-nonnegative witness X_horn = circ(5, 3, 0, 0, 3). -/
def XHorn (i j : Nat) : Int :=
  if i < 5 ∧ j < 5 then
    match (j + 5 - i) % 5 with
    | 0 => 5
    | 1 => 3
    | 4 => 3
    | _ => 0
  else 0

/-- Exact Horn quadratic form evaluation on 5 variables (unrolled for clean algebra). -/
private theorem quadForm_Y22_expand (a : Nat → Int) :
    quadForm 5 Y22 a =
    450 * (a 0 * a 0 + a 1 * a 1 + a 2 * a 2 + a 3 * a 3 + a 4 * a 4)
    - 730 * (a 0 * a 1 + a 0 * a 4)
    + 998 * (a 0 * a 2 + a 0 * a 3)
    - 780 * (a 1 * a 2 + a 3 * a 4)
    + 1116 * (a 1 * a 3 + a 2 * a 4)
    + 1068 * (a 1 * a 4)
    - 756 * (a 2 * a 3) := by
  simp only [quadForm, sumFin2, sumFin, Y22, kleinianIntervalSq, kleinianPt]
  grind

private theorem quadForm_XHorn_psd (v : Nat → Int) : 0 ≤ quadForm 5 XHorn v := by
  have hexp : quadForm 5 XHorn v =
      5 * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 + v 4 * v 4)
      + 6 * (v 0 * v 1 + v 1 * v 2 + v 2 * v 3 + v 3 * v 4 + v 4 * v 0) := by
    simp only [quadForm, sumFin2, sumFin, XHorn]
    grind
  -- Exact rational LDL^T sum-of-5-squares certificate (scale = 17360)!
  have hsos : 17360 * quadForm 5 XHorn v =
      3472 * ((5 * v 0 + 3 * v 1 + 3 * v 4) * (5 * v 0 + 3 * v 1 + 3 * v 4))
      + 217 * ((16 * v 1 + 15 * v 2 - 9 * v 4) * (16 * v 1 + 15 * v 2 - 9 * v 4))
      + 31 * ((35 * v 2 + 48 * v 3 + 27 * v 4) * (35 * v 2 + 48 * v 3 + 27 * v 4))
      + 16 * ((31 * v 3 + 24 * v 4) * (31 * v 3 + 24 * v 4))
      + 6160 * (v 4 * v 4) := by
    rw [hexp]; grind
  have h0 := int_sq_nonneg (5 * v 0 + 3 * v 1 + 3 * v 4)
  have h1 := int_sq_nonneg (16 * v 1 + 15 * v 2 - 9 * v 4)
  have h2 := int_sq_nonneg (35 * v 2 + 48 * v 3 + 27 * v 4)
  have h3 := int_sq_nonneg (31 * v 3 + 24 * v 4)
  have h4 := int_sq_nonneg (v 4)
  omega

/-- Theorem 5 (Exact Kleinian Z^{2,2} Horn-Gap Pentagon Separation Theorem):
    For the 5 exact integer dual-momentum points `kleinianPt 0..4` in Kleinian split
    signature Z^{2,2} (equal mass m = 15, m^2 = 225), the 1-loop pentagon Symanzik
    matrix 2*Y_{2,2} satisfies ALL THREE properties simultaneously:
      (1) STRICT COPOSITIVITY (in int(C_5), convergent & Landau-free!):
          for all a_0..a_4 >= 0 with a_0+a_1+a_2+a_3+a_4 > 0, a^T (2*Y_{2,2}) a > 0
          (certified by exact integer Parrilo Level-1 SOS identity with K = 427!).
      (2) CERTIFIED STRICTLY OUTSIDE PSD_5 + N_5 (IN THE HORN GAP!):
          <X_horn, 2*Y_{2,2}> = -78 < 0, proving s*(2*Y_{2,2}) != P + N for ALL
          s > 0, ALL finite PSD matrices P, and ALL nonnegative matrices N!
      (3) BREAKS THE LORENTZIAN INERTIA CAP (n_+(Y_{2,2}) >= 3 > 2):
          strictly positive definite on the explicit 3D integer subspace spanned by
          (1,1,1,1,1), (2,-2,1,1,-2), (0,1,-2,2,-1), proving 2*Y_{2,2} cannot be
          realized by ANY 1-loop pentagon in ANY Lorentzian spacetime R^{1,d}! -/
theorem kleinian_22_pentagon_in_horn_gap :
    -- (1) Strictly copositive (convergent & Landau-singularity-free on positive simplex!)
    (∀ a : Nat → Int, (∀ i, i < 5 → 0 ≤ a i) → 0 < a 0 + a 1 + a 2 + a 3 + a 4 →
      0 < quadForm 5 Y22 a) ∧
    -- (2) Exact negative DNN dual pairing & certified non-SPN (in C_5 \ (PSD_5 + N_5)!)
    (frobDot 5 XHorn Y22 = -78 ∧
     ∀ (s : Int), 0 < s →
     ∀ (r : Nat) (c : Nat → Int) (u : Nat → Nat → Int) (Nmat : Nat → Nat → Int),
       (∀ k, k < r → 0 ≤ c k) →
       (∀ i j, i < 5 → j < 5 → 0 ≤ Nmat i j) →
       ¬ (∀ i j, i < 5 → j < 5 → s * Y22 i j = psdOfFactors r c u i j + Nmat i j)) ∧
    -- (3) Strictly positive definite on a 3D subspace (n_+(Y_{2,2}) >= 3 > 2!)
    (∀ c0 c1 c2 : Int, (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) →
      let v : Nat → Int := fun i =>
        match i with
        | 0 => c0 + 2 * c1
        | 1 => c0 - 2 * c1 + c2
        | 2 => c0 + c1 - 2 * c2
        | 3 => c0 + c1 + 2 * c2
        | 4 => c0 - 2 * c1 - c2
        | _ => 0
      0 < quadForm 5 Y22 v) := by
  -- Part (1): Exact Parrilo Level-1 SOS identity with K = 427 (all 35 cubic remainders >= 23 > 0!)
  have hcop : ∀ a : Nat → Int, (∀ i, i < 5 → 0 ≤ a i) → 0 < a 0 + a 1 + a 2 + a 3 + a 4 →
      0 < quadForm 5 Y22 a := by
    intro a ha hsum
    have ha0 := ha 0 (by omega); have ha1 := ha 1 (by omega); have ha2 := ha 2 (by omega)
    have ha3 := ha 3 (by omega); have ha4 := ha 4 (by omega)
    let x0 := a 0; let x1 := a 1; let x2 := a 2; let x3 := a 3; let x4 := a 4
    let s0 := x0 - x1 + x2 + x3 - x4
    let s1 := x1 - x2 + x3 + x4 - x0
    let s2 := x2 - x3 + x4 + x0 - x1
    let s3 := x3 - x4 + x0 + x1 - x2
    let s4 := x4 - x0 + x1 + x2 - x3
    have hparrilo : (x0 + x1 + x2 + x3 + x4) * quadForm 5 Y22 a =
        427 * (x0 * (s0 * s0) + x1 * (s1 * s1) + x2 * (s2 * s2) + x3 * (s3 * s3) + x4 * (s4 * s4))
        + 23 * (x0 * x0 * x0 + x1 * x1 * x1 + x2 * x2 * x2 + x3 * x3 * x3 + x4 * x4 * x4)
        + (147 * x0 * x0 * x1 + 167 * x0 * x0 * x2 + 167 * x0 * x0 * x3 + 147 * x0 * x0 * x4
         + 147 * x0 * x1 * x1 + 342 * x0 * x1 * x2 + 2238 * x0 * x1 * x3 + 462 * x0 * x1 * x4
         + 167 * x0 * x2 * x2 + 2094 * x0 * x2 * x3 + 2238 * x0 * x2 * x4
         + 167 * x0 * x3 * x3 + 342 * x0 * x3 * x4 + 147 * x0 * x4 * x4
         + 97 * x1 * x1 * x2 + 285 * x1 * x1 * x3 + 237 * x1 * x1 * x4
         + 97 * x1 * x2 * x2 + 434 * x1 * x2 * x3 + 2258 * x1 * x2 * x4
         + 285 * x1 * x3 * x3 + 2258 * x1 * x3 * x4 + 237 * x1 * x4 * x4
         + 121 * x2 * x2 * x3 + 285 * x2 * x2 * x4
         + 121 * x2 * x3 * x3 + 434 * x2 * x3 * x4 + 285 * x2 * x4 * x4
         + 97 * x3 * x3 * x4 + 97 * x3 * x4 * x4) := by
      rw [quadForm_Y22_expand a]
      unfold x0 x1 x2 x3 x4 s0 s1 s2 s3 s4
      grind
    -- Every SOS term is >= 0, every monomial is >= 0, and at least one x_i > 0 => 23*x_i^3 > 0!
    have hsos_nn : 0 ≤ x0 * (s0 * s0) + x1 * (s1 * s1) + x2 * (s2 * s2) + x3 * (s3 * s3) + x4 * (s4 * s4) := by
      have p0 : 0 ≤ x0 * (s0 * s0) := Int.mul_nonneg ha0 (int_sq_nonneg s0)
      have p1 : 0 ≤ x1 * (s1 * s1) := Int.mul_nonneg ha1 (int_sq_nonneg s1)
      have p2 : 0 ≤ x2 * (s2 * s2) := Int.mul_nonneg ha2 (int_sq_nonneg s2)
      have p3 : 0 ≤ x3 * (s3 * s3) := Int.mul_nonneg ha3 (int_sq_nonneg s3)
      have p4 : 0 ≤ x4 * (s4 * s4) := Int.mul_nonneg ha4 (int_sq_nonneg s4)
      omega
    have hmon : ∀ u v w : Int, 0 ≤ u → 0 ≤ v → 0 ≤ w → 0 ≤ u * v * w :=
      fun u v w hu hv hw => Int.mul_nonneg (Int.mul_nonneg hu hv) hw
    have hrem_nn : 0 ≤
        147 * x0 * x0 * x1 + 167 * x0 * x0 * x2 + 167 * x0 * x0 * x3 + 147 * x0 * x0 * x4
        + 147 * x0 * x1 * x1 + 342 * x0 * x1 * x2 + 2238 * x0 * x1 * x3 + 462 * x0 * x1 * x4
        + 167 * x0 * x2 * x2 + 2094 * x0 * x2 * x3 + 2238 * x0 * x2 * x4
        + 167 * x0 * x3 * x3 + 342 * x0 * x3 * x4 + 147 * x0 * x4 * x4
        + 97 * x1 * x1 * x2 + 285 * x1 * x1 * x3 + 237 * x1 * x1 * x4
        + 97 * x1 * x2 * x2 + 434 * x1 * x2 * x3 + 2258 * x1 * x2 * x4
        + 285 * x1 * x3 * x3 + 2258 * x1 * x3 * x4 + 237 * x1 * x4 * x4
        + 121 * x2 * x2 * x3 + 285 * x2 * x2 * x4
        + 121 * x2 * x3 * x3 + 434 * x2 * x3 * x4 + 285 * x2 * x4 * x4
        + 97 * x3 * x3 * x4 + 97 * x3 * x4 * x4 := by
      have c001 := hmon x0 x0 x1 ha0 ha0 ha1; have c002 := hmon x0 x0 x2 ha0 ha0 ha2
      have c003 := hmon x0 x0 x3 ha0 ha0 ha3; have c004 := hmon x0 x0 x4 ha0 ha0 ha4
      have c011 := hmon x0 x1 x1 ha0 ha1 ha1; have c012 := hmon x0 x1 x2 ha0 ha1 ha2
      have c013 := hmon x0 x1 x3 ha0 ha1 ha3; have c014 := hmon x0 x1 x4 ha0 ha1 ha4
      have c022 := hmon x0 x2 x2 ha0 ha2 ha2; have c023 := hmon x0 x2 x3 ha0 ha2 ha3
      have c024 := hmon x0 x2 x4 ha0 ha2 ha4; have c033 := hmon x0 x3 x3 ha0 ha3 ha3
      have c034 := hmon x0 x3 x4 ha0 ha3 ha4; have c044 := hmon x0 x4 x4 ha0 ha4 ha4
      have c112 := hmon x1 x1 x2 ha1 ha1 ha2; have c113 := hmon x1 x1 x3 ha1 ha1 ha3
      have c114 := hmon x1 x1 x4 ha1 ha1 ha4; have c122 := hmon x1 x2 x2 ha1 ha2 ha2
      have c123 := hmon x1 x2 x3 ha1 ha2 ha3; have c124 := hmon x1 x2 x4 ha1 ha2 ha4
      have c133 := hmon x1 x3 x3 ha1 ha3 ha3; have c134 := hmon x1 x3 x4 ha1 ha3 ha4
      have c144 := hmon x1 x4 x4 ha1 ha4 ha4; have c223 := hmon x2 x2 x3 ha2 ha2 ha3
      have c224 := hmon x2 x2 x4 ha2 ha2 ha4; have c233 := hmon x2 x3 x3 ha2 ha3 ha3
      have c234 := hmon x2 x3 x4 ha2 ha3 ha4; have c244 := hmon x2 x4 x4 ha2 ha4 ha4
      have c334 := hmon x3 x3 x4 ha3 ha3 ha4; have c344 := hmon x3 x4 x4 ha3 ha4 ha4
      grind
    have hcub_pos : 0 < x0 * x0 * x0 + x1 * x1 * x1 + x2 * x2 * x2 + x3 * x3 * x3 + x4 * x4 * x4 := by
      have p0 := hmon x0 x0 x0 ha0 ha0 ha0; have p1 := hmon x1 x1 x1 ha1 ha1 ha1
      have p2 := hmon x2 x2 x2 ha2 ha2 ha2; have p3 := hmon x3 x3 x3 ha3 ha3 ha3
      have p4 := hmon x4 x4 x4 ha4 ha4 ha4
      have hpos3 : ∀ z : Int, 0 < z → 0 < z * z * z := fun z hz => Int.mul_pos (Int.mul_pos hz hz) hz
      by_cases h0 : 0 < x0
      · have := hpos3 x0 h0; omega
      · by_cases h1 : 0 < x1
        · have := hpos3 x1 h1; omega
        · by_cases h2 : 0 < x2
          · have := hpos3 x2 h2; omega
          · by_cases h3 : 0 < x3
            · have := hpos3 x3 h3; omega
            · have h4 : 0 < x4 := by unfold x0 x1 x2 x3 x4 at *; omega
              have := hpos3 x4 h4; omega
    have hprod_pos : 0 < (x0 + x1 + x2 + x3 + x4) * quadForm 5 Y22 a := by omega
    by_cases hq_le : quadForm 5 Y22 a ≤ 0
    · have hle : (x0 + x1 + x2 + x3 + x4) * quadForm 5 Y22 a ≤ 0 := by
        have hp := Int.mul_nonneg (show 0 ≤ x0 + x1 + x2 + x3 + x4 by unfold x0 x1 x2 x3 x4; omega)
          (show 0 ≤ -quadForm 5 Y22 a by omega)
        rw [Int.mul_neg] at hp; omega
      omega
    · omega
  -- Part (2): Exact DNN pairing = -78 < 0 and conic duality refusal
  have hfrob : frobDot 5 XHorn Y22 = -78 := by
    unfold frobDot sumFin2 sumFin XHorn Y22 kleinianIntervalSq kleinianPt
    decide
  have hXH_nn : ∀ i j, i < 5 → j < 5 → 0 ≤ XHorn i j := by
    intro i j hi hj
    unfold XHorn
    have hlt : i < 5 ∧ j < 5 := ⟨hi, hj⟩
    simp only [hlt, and_self, ite_true]
    split <;> omega
  have hnot_spn := dnn_dual_certifies_not_spn 5 XHorn Y22 hXH_nn quadForm_XHorn_psd (by omega)
  -- Part (3): Strictly positive definite on explicit 3D integer subspace (n_+(Y_{2,2}) >= 3)
  have h3d : ∀ c0 c1 c2 : Int, (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) →
      let v : Nat → Int := fun i =>
        match i with
        | 0 => c0 + 2 * c1
        | 1 => c0 - 2 * c1 + c2
        | 2 => c0 + c1 - 2 * c2
        | 3 => c0 + c1 + 2 * c2
        | 4 => c0 - 2 * c1 - c2
        | _ => 0
      0 < quadForm 5 Y22 v := by
    intro c0 c1 c2 hne v
    have hgram : quadForm 5 Y22 v = 3770 * (c0 * c0) - 468 * (c0 * c1) + 18304 * (c1 * c1) + 14040 * (c2 * c2) := by
      rw [quadForm_Y22_expand v]
      unfold v; grind
    -- Complete the square: 3770 * (3770*c0^2 - 468*c0*c1 + 18304*c1^2) = (3770*c0 - 234*c1)^2 + 68951324*c1^2!
    have hid : 3770 * quadForm 5 Y22 v =
        (3770 * c0 - 234 * c1) * (3770 * c0 - 234 * c1) +
        68951324 * (c1 * c1) + 52930800 * (c2 * c2) := by
      rw [hgram]; grind
    have hs0 := int_sq_nonneg (3770 * c0 - 234 * c1)
    have hs1 := int_sq_nonneg c1
    have hs2 := int_sq_nonneg c2
    have hpos : 0 < 3770 * quadForm 5 Y22 v := by
      rcases hne with h0 | h1 | h2
      · by_cases hc1 : c1 = 0
        · rw [hc1] at hid
          have := int_sq_pos_of_ne_zero (show 3770 * c0 - 234 * 0 ≠ 0 by omega)
          omega
        · have := int_sq_pos_of_ne_zero hc1; omega
      · have := int_sq_pos_of_ne_zero h1; omega
      · have := int_sq_pos_of_ne_zero h2; omega
    omega
  exact ⟨hcop, ⟨hfrob, hnot_spn⟩, h3d⟩

--------------------------------------------------------------------------------
-- 6. Sharp N = 6 Separation: Bipartite Negative Graph Alone Fails (n_+ = 4 > 2!)
--------------------------------------------------------------------------------

/-- Exact integer 6x6 bipartite-negative-graph matrix M_6 = circ(16, -11, 0, 11, 0, -11). -/
def M6 (i j : Nat) : Int :=
  if i < 6 ∧ j < 6 then
    match (j + 6 - i) % 6 with
    | 0 => 16
    | 1 => -11
    | 3 => 11
    | 5 => -11
    | _ => 0
  else 0

/-- Exact integer 6x6 doubly-nonnegative dual witness X_6 = circ(4, 3, 1, 0, 1, 3). -/
def X6 (i j : Nat) : Int :=
  if i < 6 ∧ j < 6 then
    match (j + 6 - i) % 6 with
    | 0 => 4
    | 1 => 3
    | 2 => 1
    | 4 => 1
    | 5 => 3
    | _ => 0
  else 0

private theorem quadForm_M6_expand (a : Nat → Int) :
    quadForm 6 M6 a =
    16 * (a 0 * a 0 + a 1 * a 1 + a 2 * a 2 + a 3 * a 3 + a 4 * a 4 + a 5 * a 5)
    - 22 * (a 0 * a 1 + a 1 * a 2 + a 2 * a 3 + a 3 * a 4 + a 4 * a 5 + a 5 * a 0)
    + 22 * (a 0 * a 3 + a 1 * a 4 + a 2 * a 5) := by
  simp only [quadForm, sumFin2, sumFin, M6]
  grind

private theorem quadForm_X6_psd (v : Nat → Int) : 0 ≤ quadForm 6 X6 v := by
  have hexp : quadForm 6 X6 v =
      4 * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 + v 4 * v 4 + v 5 * v 5)
      + 6 * (v 0 * v 1 + v 1 * v 2 + v 2 * v 3 + v 3 * v 4 + v 4 * v 5 + v 5 * v 0)
      + 2 * (v 0 * v 2 + v 1 * v 3 + v 2 * v 4 + v 3 * v 5 + v 4 * v 0 + v 5 * v 1) := by
    simp only [quadForm, sumFin2, sumFin, X6]
    grind
  -- Exact 3-square integer PSD proof!
  have hsos : 2 * quadForm 6 X6 v =
      4 * ((v 0 + v 1 + v 2 + v 3 + v 4 + v 5) * (v 0 + v 1 + v 2 + v 3 + v 4 + v 5))
      + (2 * v 0 + v 1 - v 2 - 2 * v 3 - v 4 + v 5) * (2 * v 0 + v 1 - v 2 - 2 * v 3 - v 4 + v 5)
      + 3 * ((v 1 + v 2 - v 4 - v 5) * (v 1 + v 2 - v 4 - v 5)) := by
    rw [hexp]; grind
  have h0 := int_sq_nonneg (v 0 + v 1 + v 2 + v 3 + v 4 + v 5)
  have h1 := int_sq_nonneg (2 * v 0 + v 1 - v 2 - 2 * v 3 - v 4 + v 5)
  have h2 := int_sq_nonneg (v 1 + v 2 - v 4 - v 5)
  omega

/-- Auxiliary lemma: strict positivity of M6 when its minimum entry is attained at index 0. -/
private theorem M6_pos_when_a0_min (x0 x1 x2 x3 x4 x5 : Int)
    (hx0 : 0 ≤ x0) (h01 : x0 ≤ x1) (h02 : x0 ≤ x2) (h03 : x0 ≤ x3) (h04 : x0 ≤ x4) (h05 : x0 ≤ x5)
    (hpos : 0 < x0 + x1 + x2 + x3 + x4 + x5) :
    0 < 16 * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5)
        - 22 * (x0 * x1 + x1 * x2 + x2 * x3 + x3 * x4 + x4 * x5 + x5 * x0)
        + 22 * (x0 * x3 + x1 * x4 + x2 * x5) := by
  let d1 := x1 - x0; let d2 := x2 - x0; let d3 := x3 - x0; let d4 := x4 - x0; let d5 := x5 - x0
  have hd1 : 0 ≤ d1 := by unfold d1; omega
  have hd2 : 0 ≤ d2 := by unfold d2; omega
  have hd3 : 0 ≤ d3 := by unfold d3; omega
  have hd4 : 0 ≤ d4 := by unfold d4; omega
  have hd5 : 0 ≤ d5 := by unfold d5; omega
  -- Exact decomposition into x0^2 term + x0*d term + P5_16(d) + 30*d1*d5!
  let Q := 16 * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5)
         - 22 * (x0 * x1 + x1 * x2 + x2 * x3 + x3 * x4 + x4 * x5 + x5 * x0)
         + 22 * (x0 * x3 + x1 * x4 + x2 * x5)
  let P5val := 16 * (d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4 + d5 * d5)
             - 22 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5)
             + 22 * (d1 * d4 + d2 * d5) - 30 * (d1 * d5)
  have hQ_eq : Q = 30 * (x0 * x0) + 10 * (x0 * (d1 + d2 + d3 + d4 + d5)) + P5val + 30 * (d1 * d5) := by
    unfold Q P5val d1 d2 d3 d4 d5; grind
  -- Exact 5-square LDL^T certificate for P5val (scale = 30240, all 5 pivots > 0!)
  let l0 := 16 * d1 - 11 * d2 + 11 * d4 - 15 * d5
  let l1 := 135 * d2 - 176 * d3 + 121 * d4 + 11 * d5
  let l2 := 224 * d3 - 154 * d4 + 121 * d5
  let l3 := 14 * d4 - 11 * d5
  have hP5_sos : 30240 * P5val =
      1890 * (l0 * l0) + 14 * (l1 * l1) + (l2 * l2) + 135 * (l3 * l3) + 25920 * (d5 * d5) := by
    unfold P5val l0 l1 l2 l3; grind
  have hl0 := int_sq_nonneg l0; have hl1 := int_sq_nonneg l1
  have hl2 := int_sq_nonneg l2; have hl3 := int_sq_nonneg l3; have hd5sq := int_sq_nonneg d5
  have hP5_nn : 0 ≤ P5val := by omega
  have hx0d_nn : 0 ≤ x0 * (d1 + d2 + d3 + d4 + d5) := Int.mul_nonneg hx0 (by omega)
  have hd15_nn : 0 ≤ d1 * d5 := Int.mul_nonneg hd1 hd5
  have hx0sq := int_sq_nonneg x0
  show 0 < Q
  rw [hQ_eq]
  by_cases hx0_pos : 0 < x0
  · have := Int.mul_pos hx0_pos hx0_pos; omega
  · -- x0 = 0, so at least one d_i > 0, hence P5val > 0!
    have hP5_pos : 0 < P5val := by
      by_cases hP0 : P5val = 0
      · exfalso
        rw [hP0] at hP5_sos
        have ed5 : d5 * d5 = 0 := by omega
        have hd5z : d5 = 0 := (int_sq_eq_zero_iff d5).mp ed5
        have el3 : l3 * l3 = 0 := by omega
        have hl3z : l3 = 0 := (int_sq_eq_zero_iff l3).mp el3
        have hd4z : d4 = 0 := by unfold l3 at hl3z; omega
        have el2 : l2 * l2 = 0 := by omega
        have hl2z : l2 = 0 := (int_sq_eq_zero_iff l2).mp el2
        have hd3z : d3 = 0 := by unfold l2 at hl2z; omega
        have el1 : l1 * l1 = 0 := by omega
        have hl1z : l1 = 0 := (int_sq_eq_zero_iff l1).mp el1
        have hd2z : d2 = 0 := by unfold l1 at hl1z; omega
        have el0 : l0 * l0 = 0 := by omega
        have hl0z : l0 = 0 := (int_sq_eq_zero_iff l0).mp el0
        have hd1z : d1 = 0 := by unfold l0 at hl0z; omega
        dsimp only [d1, d2, d3, d4, d5] at hd1z hd2z hd3z hd4z hd5z
        omega
      · omega
    omega

/-- Theorem 6 (Sharp N = 6 Separation: Bipartiteness Alone Fails, Lorentzian Inertia n_+ <= 2 Still Blocks It!):
    For the exact integer 6x6 matrix M_6 = circ(16, -11, 0, 11, 0, -11):
      (1) Its negative-entry graph G_-(M_6) IS BIPARTITE (2-colored by index parity i % 2).
      (2) M_6 is STRICTLY COPOSITIVE (int(C_6), convergent & Landau-free!).
      (3) M_6 is CERTIFIED STRICTLY OUTSIDE PSD_6 + N_6 via exact integer DNN witness
          X_6 = circ(4,3,1,0,1,3) (<X_6, M_6> = -12 < 0).
      (4) M_6 has positive inertia n_+(M_6) >= 4 > 2 (exact diagonal 4x4 Gram
          diag(30, 162, 456, 152)), proving M_6 CANNOT be realized as ANY 1-loop 6-point
          Lorentzian Symanzik matrix in ANY dimension R^{1,d}! -/
theorem bipartite_6x6_not_spn_sharp_inertia_separation :
    -- (1) Negative-entry graph G_-(M_6) is bipartite (parity 2-coloring)
    (∀ i j, i < 6 → j < 6 → M6 i j < 0 → i % 2 ≠ j % 2) ∧
    -- (2) Strictly copositive on Z_{>=0}^6 \ {0}
    (∀ a : Nat → Int, (∀ i, i < 6 → 0 ≤ a i) → 0 < a 0 + a 1 + a 2 + a 3 + a 4 + a 5 →
      0 < quadForm 6 M6 a) ∧
    -- (3) Exact negative DNN dual pairing & certified non-SPN (in C_6 \ (PSD_6 + N_6)!)
    (frobDot 6 X6 M6 = -12 ∧
     ∀ (s : Int), 0 < s →
     ∀ (r : Nat) (c : Nat → Int) (u : Nat → Nat → Int) (Nmat : Nat → Nat → Int),
       (∀ k, k < r → 0 ≤ c k) →
       (∀ i j, i < 6 → j < 6 → 0 ≤ Nmat i j) →
       ¬ (∀ i j, i < 6 → j < 6 → s * M6 i j = psdOfFactors r c u i j + Nmat i j)) ∧
    -- (4) Strictly positive definite on an explicit 4D orthogonal subspace (n_+(M_6) >= 4 > 2!)
    (∀ c0 c1 c2 c3 : Int, (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0) →
      let v : Nat → Int := fun i =>
        match i with
        | 0 => c0 + c1 + 2 * c2
        | 1 => c0 - c1 - c2 + c3
        | 2 => c0 + c1 - c2 - c3
        | 3 => c0 - c1 + 2 * c2
        | 4 => c0 + c1 - c2 + c3
        | 5 => c0 - c1 - c2 - c3
        | _ => 0
      quadForm 6 M6 v = 30 * (c0 * c0) + 162 * (c1 * c1) + 456 * (c2 * c2) + 152 * (c3 * c3) ∧
      0 < quadForm 6 M6 v) := by
  -- Part (1): Bipartite negative-entry graph
  have hbip : ∀ i j, i < 6 → j < 6 → M6 i j < 0 → i % 2 ≠ j % 2 := by
    intro i j hi hj hneg
    unfold M6 at hneg
    have hlt : i < 6 ∧ j < 6 := ⟨hi, hj⟩
    simp only [hlt, and_self, ite_true] at hneg
    have hmod : (j + 6 - i) % 6 = 1 ∨ (j + 6 - i) % 6 = 5 := by
      split at hneg <;> omega
    omega
  -- Part (2): Strict copositivity via 6-way cyclic minimum symmetry!
  have hcop : ∀ a : Nat → Int, (∀ i, i < 6 → 0 ≤ a i) → 0 < a 0 + a 1 + a 2 + a 3 + a 4 + a 5 →
      0 < quadForm 6 M6 a := by
    intro a ha hsum
    rw [quadForm_M6_expand a]
    have h0 := ha 0 (by omega); have h1 := ha 1 (by omega); have h2 := ha 2 (by omega)
    have h3 := ha 3 (by omega); have h4 := ha 4 (by omega); have h5 := ha 5 (by omega)
    -- Case split on which of a 0 .. a 5 attains the minimum!
    by_cases m0 : a 0 ≤ a 1 ∧ a 0 ≤ a 2 ∧ a 0 ≤ a 3 ∧ a 0 ≤ a 4 ∧ a 0 ≤ a 5
    · exact M6_pos_when_a0_min (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) h0 m0.1 m0.2.1 m0.2.2.1 m0.2.2.2.1 m0.2.2.2.2 hsum
    · by_cases m1 : a 1 ≤ a 0 ∧ a 1 ≤ a 2 ∧ a 1 ≤ a 3 ∧ a 1 ≤ a 4 ∧ a 1 ≤ a 5
      · have := M6_pos_when_a0_min (a 1) (a 2) (a 3) (a 4) (a 5) (a 0) h1 m1.2.1 m1.2.2.1 m1.2.2.2.1 m1.2.2.2.2 m1.1 (by omega)
        grind
      · by_cases m2 : a 2 ≤ a 0 ∧ a 2 ≤ a 1 ∧ a 2 ≤ a 3 ∧ a 2 ≤ a 4 ∧ a 2 ≤ a 5
        · have := M6_pos_when_a0_min (a 2) (a 3) (a 4) (a 5) (a 0) (a 1) h2 m2.2.2.1 m2.2.2.2.1 m2.2.2.2.2 m2.1 m2.2.1 (by omega)
          grind
        · by_cases m3 : a 3 ≤ a 0 ∧ a 3 ≤ a 1 ∧ a 3 ≤ a 2 ∧ a 3 ≤ a 4 ∧ a 3 ≤ a 5
          · have := M6_pos_when_a0_min (a 3) (a 4) (a 5) (a 0) (a 1) (a 2) h3 m3.2.2.2.1 m3.2.2.2.2 m3.1 m3.2.1 m3.2.2.1 (by omega)
            grind
          · by_cases m4 : a 4 ≤ a 0 ∧ a 4 ≤ a 1 ∧ a 4 ≤ a 2 ∧ a 4 ≤ a 3 ∧ a 4 ≤ a 5
            · have := M6_pos_when_a0_min (a 4) (a 5) (a 0) (a 1) (a 2) (a 3) h4 m4.2.2.2.2 m4.1 m4.2.1 m4.2.2.1 m4.2.2.2.1 (by omega)
              grind
            · have m5 : a 5 ≤ a 0 ∧ a 5 ≤ a 1 ∧ a 5 ≤ a 2 ∧ a 5 ≤ a 3 ∧ a 5 ≤ a 4 := by omega
              have := M6_pos_when_a0_min (a 5) (a 0) (a 1) (a 2) (a 3) (a 4) h5 m5.1 m5.2.1 m5.2.2.1 m5.2.2.2.1 m5.2.2.2.2 (by omega)
              grind
  -- Part (3): Exact DNN dual witness X_6 = circ(4,3,1,0,1,3), <X_6, M_6> = -12 < 0
  have hfrob : frobDot 6 X6 M6 = -12 := by
    unfold frobDot sumFin2 sumFin X6 M6
    decide
  have hX6_nn : ∀ i j, i < 6 → j < 6 → 0 ≤ X6 i j := by
    intro i j hi hj
    unfold X6
    have hlt : i < 6 ∧ j < 6 := ⟨hi, hj⟩
    simp only [hlt, and_self, ite_true]
    split <;> omega
  have hnot_spn := dnn_dual_certifies_not_spn 6 X6 M6 hX6_nn quadForm_X6_psd (by omega)
  -- Part (4): Diagonal 4D positive-definite subspace (n_+(M_6) >= 4 > 2!)
  have h4d : ∀ c0 c1 c2 c3 : Int, (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0) →
      let v : Nat → Int := fun i =>
        match i with
        | 0 => c0 + c1 + 2 * c2
        | 1 => c0 - c1 - c2 + c3
        | 2 => c0 + c1 - c2 - c3
        | 3 => c0 - c1 + 2 * c2
        | 4 => c0 + c1 - c2 + c3
        | 5 => c0 - c1 - c2 - c3
        | _ => 0
      quadForm 6 M6 v = 30 * (c0 * c0) + 162 * (c1 * c1) + 456 * (c2 * c2) + 152 * (c3 * c3) ∧
      0 < quadForm 6 M6 v := by
    intro c0 c1 c2 c3 hne v
    have hgram : quadForm 6 M6 v = 30 * (c0 * c0) + 162 * (c1 * c1) + 456 * (c2 * c2) + 152 * (c3 * c3) := by
      rw [quadForm_M6_expand v]; unfold v; grind
    refine ⟨hgram, ?_⟩
    have s0 := int_sq_nonneg c0; have s1 := int_sq_nonneg c1
    have s2 := int_sq_nonneg c2; have s3 := int_sq_nonneg c3
    rcases hne with h0 | h1 | h2 | h3
    · have := int_sq_pos_of_ne_zero h0; omega
    · have := int_sq_pos_of_ne_zero h1; omega
    · have := int_sq_pos_of_ne_zero h2; omega
    · have := int_sq_pos_of_ne_zero h3; omega
  exact ⟨hbip, hcop, ⟨hfrob, hnot_spn⟩, h4d⟩

end LorentzianSymanzik.CopositiveFeynmanLorentz
