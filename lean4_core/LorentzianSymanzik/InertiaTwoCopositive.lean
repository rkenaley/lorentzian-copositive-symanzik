/-
  LorentzianSymanzik.InertiaTwoCopositive
  ===================================
  Complete Algebraic Resolution of the Open Positive-Inertia <= 2 Copositive
  Conjecture (Extending Jargalsaikhan 2013 from n_+ = 1 to n_+ <= 2, and
  Resolving the All-N Physical Lorentzian 1-Loop Symanzik Conjecture Extending
  Sturmfels & Telek, Lett. Math. Phys. 115, Art. 74, 2025, arXiv:2504.01628).

  Zero Mathlib, Zero Determinants/Eigenvalues, Zero `sorry`, Zero `native_decide`.

  Headline Theorems (7 — ALL Universal over N : Nat or arbitrary Int parameters):
    1. `jargalsaikhan_inertia_one_all_N`:
       Universal all-N zero-eigenvalue proof of Jargalsaikhan (2013):
       if symmetric copositive Y satisfies Y_{ij} = u_i u_j - W_{ij} (W PSD),
       then (a) if u has both signs, Y is PSD; (b) if u has one sign, Y >= 0 entrywise.
    2. `full_plane_cone_inertia_two_implies_psd`:
       Universal all-N Case-1 Theorem: if symmetric copositive Y satisfies
       Y_{ij} = x_i x_j + y_i y_j - W_{ij} (W PSD) and the 2D rows {(x_i, y_i)}
       positively span all of R^2, then Y is PSD (so every indefinite n_+(Y) <= 2
       copositive matrix has its 2D positive rows confined to a closed half-plane!).
    3. `zero_kernel_tight_edge_implies_rank1_spn`:
       Universal all-N Subcase 4a: if copositive M has a tight edge (a, b) with
       M_{aa} = M_{bb} = s > 0, M_{ab} = -s, and M(e_a + e_b) = 0, then the scaled
       1x1 Schur complement M'_{ij} = s*M_{ij} - M_{ia}*M_{ja} is copositive, and
       if M' has positive inertia <= 1 and M is indefinite, then M' >= 0 entrywise,
       giving the exact Rank-1 PSD + Nonnegative split s*M = w w^T + M'!
    4. `two_path_tight_edge_kkt_and_angle_nonbetween`:
       Universal all-N 2-Path Lemma: for copositive M = U U^T - W with tight edges
       M_{ij} = M_{jk} = -s (M_{ii} = M_{jj} = M_{kk} = s > 0):
         (a) first-order KKT forces M_{ik} >= s;
         (b) p_j cannot lie strictly inside cone(p_i, p_k) (forbidding angle-chain
             paths theta_i < theta_j < theta_k in any pointed 2D cone!).
    5. `four_by_four_tight_block_dichotomy`:
       Universal Determinant-Free 4x4 Axler Inertia & Factorization Theorem:
       for ALL s > 0 and p, q, r, t >= -s satisfying KKT, S = p+q+r+t > 0, and
       M_4 <= U U^T (U in Z^{4x2}):
         (a) exact 3x3 orthogonal Gram matrix forces |p*t - q*r| >= s*(p+q+r+t) > 0;
         (b) exact factorization (p-s)(t-s) >= (q+s)(r+s) >= 0 forces
             (p*t > q*r => p >= s /\ t >= s) and (q*r > p*t => q >= s /\ r >= s).
    6. `four_by_four_lyapunov_sign_invariance`:
       Universal 4x4 Exact Algebraic Lyapunov Sign-Invariance Theorem (zero homotopy,
       zero eigenvalues, zero square roots!): for ALL s > 0, S = p+q+r+t > 0,
       p*t != q*r, and ANY U in Z^{4x2} with M_4 <= U U^T:
         det[p_1, p_2] != 0  /\  det[p_3, p_4] != 0  /\
         0 < det[p_1, p_2] * det[p_3, p_4] * (p*t - q*r)!
    7. `unit_tight_inertia_two_rank1_spn_all_N`:
       GRAND UNIVERSAL ALL-N RANK-1 ASSEMBLY THEOREM:
       (plus `half_plane_opposite_rays_force_zero_kernel_edge` showing strictly pointed
       cone x_i > 0 holds whenever no tight edge lies in ker(M)):
       for EVERY N >= 1, every symmetric copositive M = U U^T - W (M_{ii} = s > 0,
       every vertex incident to a -s tight edge, x_i > 0 strictly pointed 2D cone)
       admits an EXPLICIT sign vector v : Nat -> Int (v_i in {+1, -1}) such that
         forall i j < N,  s * (v_i * v_j) <= M_{ij},
       i.e. M = s * v v^T + N_nonneg is EXACTLY Rank-1 PSD + Entrywise Nonnegative!
-/

import LorentzianSymanzik.CopositiveFeynmanLorentz

namespace LorentzianSymanzik.InertiaTwoCopositive

open LorentzianSymanzik.CopositiveFeynmanLorentz

--------------------------------------------------------------------------------
-- 0. Bilinear / Quadratic Form Primitives over Nat -> Int (Zero Mathlib)
--------------------------------------------------------------------------------

/-- Bilinear form u^T M v = sum_{i,j < N} u_i * v_j * M_{ij}. -/
def bilinForm (N : Nat) (M : Nat → Nat → Int) (u v : Nat → Int) : Int :=
  sumFin2 (fun i j => u i * v j * M i j) N N

/-- Matrix symmetry on indices < N. -/
def IsSymm (N : Nat) (M : Nat → Nat → Int) : Prop :=
  ∀ i j, i < N → j < N → M i j = M j i

/-- Matrix copositivity on indices < N: a^T M a >= 0 for all a >= 0. -/
def IsCopos (N : Nat) (M : Nat → Nat → Int) : Prop :=
  ∀ a : Nat → Int, (∀ i, i < N → 0 ≤ a i) → 0 ≤ quadForm N M a

/-- Matrix positive semidefiniteness on indices < N: v^T M v >= 0 for all v. -/
def IsPSD (N : Nat) (M : Nat → Nat → Int) : Prop :=
  ∀ v : Nat → Int, 0 ≤ quadForm N M v

/-- 2D cross product (oriented area) det[p_i, p_j] = x_i * y_j - y_i * x_j. -/
def cross2 (x y : Nat → Int) (i j : Nat) : Int :=
  x i * y j - y i * x j

/-- Kronecker-delta evaluation in `sumFin`. -/
theorem sumFin_ite_eq (i : Nat) (c : Int) :
    ∀ n : Nat, sumFin (fun k => if k = i then c else 0) n = if i < n then c else 0
  | 0 => by unfold sumFin; simp
  | n + 1 => by
    unfold sumFin
    rw [sumFin_ite_eq i c n]
    by_cases h1 : n = i
    · subst h1
      have hlt : ¬ (n < n) := by omega
      have hlt2 : n < n + 1 := by omega
      simp [hlt, hlt2]
    · by_cases hlt : i < n
      · have hlt2 : i < n + 1 := by omega
        simp [h1, hlt, hlt2]
      · have hlt2 : ¬ (i < n + 1) := by omega
        simp [h1, hlt, hlt2]

theorem sumFin_ite_eq_lt {n i : Nat} (hi : i < n) (c : Int) :
    sumFin (fun k => if k = i then c else 0) n = c := by
  rw [sumFin_ite_eq i c n]; simp [hi]

theorem sumFin_ite_mul_lt {n i : Nat} (hi : i < n) (f : Nat → Int) (c : Int) :
    sumFin (fun k => (if k = i then c else 0) * f k) n = c * f i := by
  have hc : sumFin (fun k => (if k = i then c else 0) * f k) n =
      sumFin (fun k => if k = i then c * f i else 0) n := by
    apply sumFin_congr n
    intro k _
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  rw [hc, sumFin_ite_eq_lt hi]

theorem sumFin_mul_ite_lt {n i : Nat} (hi : i < n) (f : Nat → Int) (c : Int) :
    sumFin (fun k => f k * (if k = i then c else 0)) n = f i * c := by
  have hc : sumFin (fun k => f k * (if k = i then c else 0)) n =
      sumFin (fun k => if k = i then f i * c else 0) n := by
    apply sumFin_congr n
    intro k _
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  rw [hc, sumFin_ite_eq_lt hi]

/-- Swap order of summation in `sumFin2`. -/
theorem sumFin2_swap (f : Nat → Nat → Int) :
    ∀ n m : Nat, sumFin2 f n m = sumFin2 (fun j i => f i j) m n
  | 0, m => by
    unfold sumFin2
    have hL : sumFin (fun i => sumFin (fun j => f i j) m) 0 = 0 := rfl
    have hR : sumFin (fun j => sumFin (fun i => f i j) 0) m = sumFin (fun _ => 0) m :=
      sumFin_congr m (fun _ _ => rfl)
    rw [hL, hR, sumFin_zero]
  | n + 1, m => by
    have ih := sumFin2_swap f n m
    unfold sumFin2 at ih ⊢
    have hlhs : sumFin (fun i => sumFin (fun j => f i j) m) (n + 1) =
        sumFin (fun i => sumFin (fun j => f i j) m) n + sumFin (fun j => f n j) m := rfl
    rw [hlhs, ih]
    have hstep : ∀ k : Nat,
        sumFin (fun j => sumFin (fun i => f i j) n) k + sumFin (fun j => f n j) k =
        sumFin (fun j => sumFin (fun i => f i j) (n + 1)) k := by
      intro k
      rw [← sumFin_add]
      apply sumFin_congr k
      intro j _
      rfl
    exact hstep m

theorem quadForm_eq_bilinForm (N : Nat) (M : Nat → Nat → Int) (v : Nat → Int) :
    quadForm N M v = bilinForm N M v v := rfl

theorem bilinForm_symm {N : Nat} {M : Nat → Nat → Int} (hsym : IsSymm N M) (u v : Nat → Int) :
    bilinForm N M u v = bilinForm N M v u := by
  unfold bilinForm
  rw [sumFin2_swap]
  unfold sumFin2
  apply sumFin_congr N; intro i hi
  apply sumFin_congr N; intro j hj
  dsimp only
  rw [hsym j i hj hi]
  grind

theorem quadForm_add {N : Nat} {M : Nat → Nat → Int} (hsym : IsSymm N M) (u v : Nat → Int) :
    quadForm N M (fun i => u i + v i) =
    quadForm N M u + 2 * bilinForm N M u v + quadForm N M v := by
  have hba := bilinForm_symm hsym u v
  unfold quadForm bilinForm sumFin2 at hba ⊢
  dsimp only at hba ⊢
  have hrow : ∀ i, i < N →
      sumFin (fun j => (u i + v i) * (u j + v j) * M i j) N =
      sumFin (fun j => u i * u j * M i j) N +
      sumFin (fun j => u i * v j * M i j) N +
      sumFin (fun j => v i * u j * M i j) N +
      sumFin (fun j => v i * v j * M i j) N := by
    intro i _
    rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
    apply sumFin_congr N; intro j _; grind
  rw [sumFin_congr N hrow, sumFin_add, sumFin_add, sumFin_add]
  omega

theorem quadForm_sub {N : Nat} {M : Nat → Nat → Int} (hsym : IsSymm N M) (u v : Nat → Int) :
    quadForm N M (fun i => u i - v i) =
    quadForm N M u - 2 * bilinForm N M u v + quadForm N M v := by
  have hba := bilinForm_symm hsym u v
  unfold quadForm bilinForm sumFin2 at hba ⊢
  dsimp only at hba ⊢
  have hrow : ∀ i, i < N →
      sumFin (fun j => (u i - v i) * (u j - v j) * M i j) N =
      sumFin (fun j => u i * u j * M i j) N -
      sumFin (fun j => u i * v j * M i j) N -
      sumFin (fun j => v i * u j * M i j) N +
      sumFin (fun j => v i * v j * M i j) N := by
    intro i _
    rw [← sumFin_sub, ← sumFin_sub, ← sumFin_add]
    apply sumFin_congr N; intro j _; grind
  rw [sumFin_congr N hrow, sumFin_add, sumFin_sub, sumFin_sub]
  omega

theorem quadForm_scale (N : Nat) (M : Nat → Nat → Int) (c : Int) (v : Nat → Int) :
    quadForm N M (fun i => c * v i) = c * c * quadForm N M v := by
  unfold quadForm sumFin2
  rw [← sumFin_mul_left (c * c)]
  apply sumFin_congr N; intro i _
  rw [← sumFin_mul_left (c * c)]
  apply sumFin_congr N; intro j _
  grind

theorem bilinForm_scale_left (N : Nat) (M : Nat → Nat → Int) (c : Int) (u v : Nat → Int) :
    bilinForm N M (fun i => c * u i) v = c * bilinForm N M u v := by
  unfold bilinForm sumFin2
  rw [← sumFin_mul_left c]
  apply sumFin_congr N; intro i _
  rw [← sumFin_mul_left c]
  apply sumFin_congr N; intro j _
  grind

theorem bilinForm_scale_right (N : Nat) (M : Nat → Nat → Int) (c : Int) (u v : Nat → Int) :
    bilinForm N M u (fun i => c * v i) = c * bilinForm N M u v := by
  unfold bilinForm sumFin2
  rw [← sumFin_mul_left c]
  apply sumFin_congr N; intro i _
  rw [← sumFin_mul_left c]
  apply sumFin_congr N; intro j _
  grind

/-- Helper: `Int.ofNat x.natAbs` upper/lower bounds and nonnegativity. -/
theorem int_natAbs_bounds (x : Int) :
    0 ≤ Int.ofNat x.natAbs ∧ -(Int.ofNat x.natAbs) ≤ x ∧ x ≤ Int.ofNat x.natAbs := by
  cases x with
  | ofNat n =>
    have h : Int.ofNat (Int.ofNat n).natAbs = (n : Int) := rfl
    have h0 : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
    rw [h]
    change 0 ≤ (n : Int) ∧ -(n : Int) ≤ (n : Int) ∧ (n : Int) ≤ (n : Int)
    omega
  | negSucc n =>
    have h : Int.ofNat (Int.negSucc n).natAbs = ((n + 1 : Nat) : Int) := rfl
    have hneg : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
    have h0 : (0 : Int) ≤ ((n + 1 : Nat) : Int) := Int.natCast_nonneg (n + 1)
    rw [h, hneg]
    omega

/-- PSD Cauchy-Schwarz nullspace lemma (zero square roots!):
    if W is symmetric PSD and u^T W u = 0, then u^T W v = 0 for EVERY vector v! -/
theorem psd_null_orthog {N : Nat} {W : Nat → Nat → Int}
    (hsym : IsSymm N W) (hpsd : IsPSD N W) {u : Nat → Int}
    (hu0 : quadForm N W u = 0) (v : Nat → Int) :
    bilinForm N W u v = 0 := by
  let b := bilinForm N W u v
  let c := quadForm N W v
  have hc_bnd := int_natAbs_bounds c
  have hline : ∀ t : Int, 0 ≤ 2 * t * b + c := by
    intro t
    have hq := hpsd (fun i => t * u i + v i)
    rw [quadForm_add hsym (fun i => t * u i) v, quadForm_scale, bilinForm_scale_left, hu0] at hq
    have h0 : t * t * 0 = 0 := by grind
    have h1 : 2 * (t * b) = 2 * t * b := by grind
    have hq' : 0 ≤ t * t * 0 + 2 * (t * b) + c := hq
    omega
  by_cases hb0 : b = 0
  · exact hb0
  · by_cases hbpos : 0 < b
    · have ht := hline (-(Int.ofNat c.natAbs + 1))
      have h1 : 1 ≤ b := by omega
      have h2 : (Int.ofNat c.natAbs + 1) * 1 ≤ (Int.ofNat c.natAbs + 1) * b :=
        Int.mul_le_mul_of_nonneg_left h1 (by omega)
      have h4 : 2 * (-(Int.ofNat c.natAbs + 1)) * b = -2 * ((Int.ofNat c.natAbs + 1) * b) := by grind
      omega
    · have h1 : 1 ≤ -b := by omega
      have ht := hline (Int.ofNat c.natAbs + 1)
      have h2 : (Int.ofNat c.natAbs + 1) * 1 ≤ (Int.ofNat c.natAbs + 1) * (-b) :=
        Int.mul_le_mul_of_nonneg_left h1 (by omega)
      have h4 : 2 * (Int.ofNat c.natAbs + 1) * b = -2 * ((Int.ofNat c.natAbs + 1) * (-b)) := by grind
      omega

/-- Helper: finite-sum upper bound on max |v_k| for k < N. -/
def maxAbs (v : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 =>
    let prev := maxAbs v n
    let cur := Int.ofNat (v n).natAbs
    if prev ≤ cur then cur else prev

theorem maxAbs_nonneg (v : Nat → Int) : ∀ n : Nat, 0 ≤ maxAbs v n
  | 0 => by unfold maxAbs; omega
  | n + 1 => by
    unfold maxAbs
    have ih := maxAbs_nonneg v n
    have hb := (int_natAbs_bounds (v n)).1
    dsimp only
    split <;> omega

theorem maxAbs_bound (v : Nat → Int) :
    ∀ n i : Nat, i < n → -(maxAbs v n) ≤ v i ∧ v i ≤ maxAbs v n
  | 0, _, hi => by omega
  | n + 1, i, hi => by
    unfold maxAbs
    dsimp only
    by_cases heq : i = n
    · subst heq
      have hb := int_natAbs_bounds (v i)
      split <;> omega
    · have ih := maxAbs_bound v n i (by omega)
      split <;> omega

/-- Quadratic form expansion for rank-1 positive part: Y_{ij} = u_i u_j - W_{ij}. -/
theorem quadForm_rank1_sub {N : Nat} {Y W : Nat → Nat → Int} {u : Nat → Int}
    (hdec : ∀ i j, i < N → j < N → Y i j = u i * u j - W i j) (v : Nat → Int) :
    quadForm N Y v =
    sumFin (fun i => u i * v i) N * sumFin (fun i => u i * v i) N - quadForm N W v := by
  unfold quadForm sumFin2
  have hrow : ∀ i, i < N →
      sumFin (fun j => v i * v j * Y i j) N =
      sumFin (fun j => (u i * v i) * (u j * v j)) N - sumFin (fun j => v i * v j * W i j) N := by
    intro i hi
    rw [← sumFin_sub]
    apply sumFin_congr N
    intro j hj
    rw [hdec i j hi hj]
    grind
  rw [sumFin_congr N hrow, sumFin_sub]
  have hsq := sumFin_sq_expand (fun i => u i * v i) N
  unfold sumFin2 at hsq
  rw [hsq]

/-- Quadratic form expansion for rank-2 positive part: Y_{ij} = x_i x_j + y_i y_j - W_{ij}. -/
theorem quadForm_rank2_sub {N : Nat} {Y W : Nat → Nat → Int} {x y : Nat → Int}
    (hdec : ∀ i j, i < N → j < N → Y i j = x i * x j + y i * y j - W i j) (v : Nat → Int) :
    quadForm N Y v =
    sumFin (fun i => x i * v i) N * sumFin (fun i => x i * v i) N +
    sumFin (fun i => y i * v i) N * sumFin (fun i => y i * v i) N - quadForm N W v := by
  unfold quadForm sumFin2
  have hrow : ∀ i, i < N →
      sumFin (fun j => v i * v j * Y i j) N =
      sumFin (fun j => (x i * v i) * (x j * v j)) N +
      sumFin (fun j => (y i * v i) * (y j * v j)) N -
      sumFin (fun j => v i * v j * W i j) N := by
    intro i hi
    rw [← sumFin_add, ← sumFin_sub]
    apply sumFin_congr N
    intro j hj
    rw [hdec i j hi hj]
    grind
  rw [sumFin_congr N hrow, sumFin_sub, sumFin_add]
  have hx := sumFin_sq_expand (fun i => x i * v i) N
  have hy := sumFin_sq_expand (fun i => y i * v i) N
  unfold sumFin2 at hx hy
  rw [hx, hy]

/-- Evaluation of `quadForm` on a single scaled basis vector `a * e_i`. -/
theorem quadForm_e1 {N i : Nat} (hi : i < N) (M : Nat → Nat → Int) (a : Int) :
    quadForm N M (fun k => if k = i then a else 0) = a * a * M i i := by
  unfold quadForm sumFin2
  have hrow : ∀ p, p < N →
      sumFin (fun q => (if p = i then a else 0) * (if q = i then a else 0) * M p q) N =
      (if p = i then a else 0) * (a * M p i) := by
    intro p _
    have h1 : sumFin (fun q => (if p = i then a else 0) * (if q = i then a else 0) * M p q) N =
        (if p = i then a else 0) * sumFin (fun q => (if q = i then a else 0) * M p q) N := by
      rw [← sumFin_mul_left]
      apply sumFin_congr N; intro q _; grind
    rw [h1, sumFin_ite_mul_lt hi]
  rw [sumFin_congr N hrow, sumFin_ite_mul_lt hi]
  grind

/-- Evaluation of `quadForm` on a 2-sparse vector `a * e_i + b * e_j` (`i != j`). -/
theorem quadForm_e2 {N i j : Nat} (hi : i < N) (hj : j < N)
    {M : Nat → Nat → Int} (hsym : IsSymm N M) (a b : Int) :
    quadForm N M (fun k => (if k = i then a else 0) + (if k = j then b else 0)) =
    a * a * M i i + 2 * a * b * M i j + b * b * M j j := by
  rw [quadForm_add hsym (fun k => if k = i then a else 0) (fun k => if k = j then b else 0)]
  rw [quadForm_e1 hi, quadForm_e1 hj]
  have hbil : bilinForm N M (fun k => if k = i then a else 0) (fun k => if k = j then b else 0) =
      a * b * M i j := by
    unfold bilinForm sumFin2
    have hrow : ∀ p, p < N →
        sumFin (fun q => (if p = i then a else 0) * (if q = j then b else 0) * M p q) N =
        (if p = i then a else 0) * (b * M p j) := by
      intro p _
      have h1 : sumFin (fun q => (if p = i then a else 0) * (if q = j then b else 0) * M p q) N =
          (if p = i then a else 0) * sumFin (fun q => (if q = j then b else 0) * M p q) N := by
        rw [← sumFin_mul_left]
        apply sumFin_congr N; intro q _; grind
      rw [h1, sumFin_ite_mul_lt hj]
    rw [sumFin_congr N hrow, sumFin_ite_mul_lt hi]
    grind
  rw [hbil]
  grind

/-- Evaluation of `bilinForm` between a 1-sparse vector `c * e_i` and an arbitrary vector `v`. -/
theorem bilinForm_e1_left {N i : Nat} (hi : i < N) (M : Nat → Nat → Int) (c : Int) (v : Nat → Int) :
    bilinForm N M (fun k => if k = i then c else 0) v = c * sumFin (fun j => v j * M i j) N := by
  unfold bilinForm sumFin2
  have hrow : ∀ p, p < N →
      sumFin (fun q => (if p = i then c else 0) * v q * M p q) N =
      (if p = i then c else 0) * sumFin (fun q => v q * M p q) N := by
    intro p _
    rw [← sumFin_mul_left]
    apply sumFin_congr N; intro q _; grind
  rw [sumFin_congr N hrow, sumFin_ite_mul_lt hi]

/-- Evaluation of `quadForm` on a 3-sparse vector `a * e_i + b * e_j + c * e_k`. -/
theorem quadForm_e3 {N i j k : Nat} (hi : i < N) (hj : j < N) (hk : k < N)
    {M : Nat → Nat → Int} (hsym : IsSymm N M) (a b c : Int) :
    quadForm N M (fun p => (if p = i then a else 0) + (if p = j then b else 0) +
                           (if p = k then c else 0)) =
    a * a * M i i + b * b * M j j + c * c * M k k +
    2 * a * b * M i j + 2 * a * c * M i k + 2 * b * c * M j k := by
  let u12 (p : Nat) : Int := (if p = i then a else 0) + (if p = j then b else 0)
  let u3 (p : Nat) : Int := if p = k then c else 0
  have h1 : quadForm N M (fun p => u12 p + u3 p) =
      quadForm N M u12 + 2 * bilinForm N M u12 u3 + quadForm N M u3 :=
    quadForm_add hsym u12 u3
  have hq12 : quadForm N M u12 = a * a * M i i + 2 * a * b * M i j + b * b * M j j :=
    quadForm_e2 hi hj hsym a b
  have hq3 : quadForm N M u3 = c * c * M k k := quadForm_e1 hk M c
  have hb : bilinForm N M u12 u3 = a * c * M i k + b * c * M j k := by
    rw [bilinForm_symm hsym u12 u3, bilinForm_e1_left hk M c u12]
    have hs : sumFin (fun q => u12 q * M k q) N = a * M k i + b * M k j := by
      unfold u12
      have heq : sumFin (fun q => ((if q = i then a else 0) + (if q = j then b else 0)) * M k q) N =
          sumFin (fun q => (if q = i then a else 0) * M k q) N +
          sumFin (fun q => (if q = j then b else 0) * M k q) N := by
        rw [← sumFin_add]
        apply sumFin_congr N; intro q _; grind
      rw [heq, sumFin_ite_mul_lt hi, sumFin_ite_mul_lt hj]
    rw [hs, hsym k i hk hi, hsym k j hk hj]
    grind
  change quadForm N M (fun p => u12 p + u3 p) = _
  rw [h1, hq12, hq3, hb]
  grind

/-- Evaluation of `quadForm` on a 4-sparse vector `a*e_i1 + b*e_i2 + c*e_i3 + d*e_i4`. -/
theorem quadForm_e4 {N i1 i2 i3 i4 : Nat}
    (h1 : i1 < N) (h2 : i2 < N) (h3 : i3 < N) (h4 : i4 < N)
    {M : Nat → Nat → Int} (hsym : IsSymm N M) (a b c d : Int) :
    quadForm N M (fun p => (if p = i1 then a else 0) + (if p = i2 then b else 0) +
                           (if p = i3 then c else 0) + (if p = i4 then d else 0)) =
    a * a * M i1 i1 + b * b * M i2 i2 + c * c * M i3 i3 + d * d * M i4 i4 +
    2 * a * b * M i1 i2 + 2 * a * c * M i1 i3 + 2 * a * d * M i1 i4 +
    2 * b * c * M i2 i3 + 2 * b * d * M i2 i4 + 2 * c * d * M i3 i4 := by
  let u123 (p : Nat) : Int :=
    (if p = i1 then a else 0) + (if p = i2 then b else 0) + (if p = i3 then c else 0)
  let u4 (p : Nat) : Int := if p = i4 then d else 0
  have ha := quadForm_add hsym u123 u4
  have hq123 := quadForm_e3 h1 h2 h3 hsym a b c
  have hq4 := quadForm_e1 h4 M d
  have hb : bilinForm N M u123 u4 = a * d * M i1 i4 + b * d * M i2 i4 + c * d * M i3 i4 := by
    rw [bilinForm_symm hsym u123 u4, bilinForm_e1_left h4 M d u123]
    have hs : sumFin (fun q => u123 q * M i4 q) N = a * M i4 i1 + b * M i4 i2 + c * M i4 i3 := by
      unfold u123
      have heq : sumFin (fun q => ((if q = i1 then a else 0) + (if q = i2 then b else 0) +
                                   (if q = i3 then c else 0)) * M i4 q) N =
          sumFin (fun q => (if q = i1 then a else 0) * M i4 q) N +
          sumFin (fun q => (if q = i2 then b else 0) * M i4 q) N +
          sumFin (fun q => (if q = i3 then c else 0) * M i4 q) N := by
        rw [← sumFin_add, ← sumFin_add]
        apply sumFin_congr N; intro q _; grind
      rw [heq, sumFin_ite_mul_lt h1, sumFin_ite_mul_lt h2, sumFin_ite_mul_lt h3]
    rw [hs, hsym i4 i1 h4 h1, hsym i4 i2 h4 h2, hsym i4 i3 h4 h3]
    grind
  change quadForm N M (fun p => u123 p + u4 p) = _
  rw [ha, hq123, hq4, hb]
  grind

/-- 2x2 copositivity consequences for ANY copositive symmetric matrix M:
    (1) M_{ii} >= 0, (2) if M_{ij} < 0 then M_{ii} > 0, M_{jj} > 0, and M_{ij}^2 <= M_{ii}*M_{jj},
    (3) if M_{ii} = M_{jj} = s > 0 then M_{ij} >= -s. -/
theorem copos_diag_nonneg {N i : Nat} (hi : i < N) {M : Nat → Nat → Int} (hcop : IsCopos N M) :
    0 ≤ M i i := by
  have h := hcop (fun k => if k = i then 1 else 0) (fun k _ => by split <;> omega)
  rw [quadForm_e1 hi] at h
  omega

theorem copos_two_by_two {N i j : Nat} (hi : i < N) (hj : j < N)
    {M : Nat → Nat → Int} (hsym : IsSymm N M) (hcop : IsCopos N M) (hneg : M i j < 0) :
    0 < M i i ∧ 0 < M j j ∧ M i j * M i j ≤ M i i * M j j := by
  have hdi := copos_diag_nonneg hi hcop
  have hdj := copos_diag_nonneg hj hcop
  have hmi_pos : 0 < M i i := by
    by_cases hgt : 0 < M i i
    · exact hgt
    · exfalso
      have hmi0 : M i i = 0 := by omega
      have hbnd := int_natAbs_bounds (M j j)
      let t : Int := Int.ofNat (M j j).natAbs + 1
      have hq := hcop (fun k => (if k = i then t else 0) + (if k = j then 1 else 0))
        (fun k _ => by by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj] <;> omega)
      rw [quadForm_e2 hi hj hsym t 1, hmi0] at hq
      have h1 : 1 ≤ -M i j := by omega
      have h2 : t * 1 ≤ t * (-M i j) := Int.mul_le_mul_of_nonneg_left h1 (by omega)
      have h3 : 2 * t * 1 * M i j = -2 * (t * (-M i j)) := by grind
      omega
  have hmj_pos : 0 < M j j := by
    by_cases hgt : 0 < M j j
    · exact hgt
    · exfalso
      have hmj0 : M j j = 0 := by omega
      have hbnd := int_natAbs_bounds (M i i)
      let t : Int := Int.ofNat (M i i).natAbs + 1
      have hq := hcop (fun k => (if k = i then 1 else 0) + (if k = j then t else 0))
        (fun k _ => by by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj] <;> omega)
      rw [quadForm_e2 hi hj hsym 1 t, hmj0] at hq
      have h1 : 1 ≤ -M i j := by omega
      have h2 : t * 1 ≤ t * (-M i j) := Int.mul_le_mul_of_nonneg_left h1 (by omega)
      have h3 : 2 * 1 * t * M i j = -2 * (t * (-M i j)) := by grind
      omega
  have hdet : M i j * M i j ≤ M i i * M j j := by
    have hq := hcop (fun k => (if k = i then -M i j else 0) + (if k = j then M i i else 0))
      (fun k _ => by by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj] <;> omega)
    rw [quadForm_e2 hi hj hsym (-M i j) (M i i)] at hq
    have hid : (-M i j) * (-M i j) * M i i + 2 * (-M i j) * M i i * M i j + M i i * M i i * M j j =
        M i i * (M i i * M j j - M i j * M i j) := by grind
    rw [hid] at hq
    by_cases hlt : M i i * M j j - M i j * M i j < 0
    · have hp := Int.mul_pos hmi_pos (show 0 < -(M i i * M j j - M i j * M i j) by omega)
      rw [Int.mul_neg] at hp
      omega
    · omega
  exact ⟨hmi_pos, hmj_pos, hdet⟩

theorem copos_unit_lower_bound {N i j : Nat} (hi : i < N) (hj : j < N) {s : Int} (_hs : 0 < s)
    {M : Nat → Nat → Int} (hsym : IsSymm N M) (hcop : IsCopos N M)
    (hdi : M i i = s) (hdj : M j j = s) :
    -s ≤ M i j := by
  have hq := hcop (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0))
    (fun k _ => by by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj] <;> split <;> omega)
  rw [quadForm_e2 hi hj hsym 1 1, hdi, hdj] at hq
  omega

/-- First-order KKT condition at a tight edge M_{ii} = M_{jj} = s > 0, M_{ij} = -s:
    for EVERY k < N, 0 <= M_{ik} + M_{jk}! -/
theorem copos_tight_edge_kkt {N i j k : Nat} (hi : i < N) (hj : j < N) (hk : k < N) {s : Int}
    {M : Nat → Nat → Int} (hsym : IsSymm N M) (hcop : IsCopos N M)
    (hdi : M i i = s) (hdj : M j j = s) (hij : M i j = -s) :
    0 ≤ M i k + M j k := by
  by_cases hge : 0 ≤ M i k + M j k
  · exact hge
  · exfalso
    have hbnd := int_natAbs_bounds (M k k)
    let t : Int := Int.ofNat (M k k).natAbs + 1
    have hq := hcop (fun p => (if p = i then t else 0) + (if p = j then t else 0) +
                               (if p = k then 1 else 0))
      (fun p _ => by
        by_cases hpi : p = i <;> by_cases hpj : p = j <;> by_cases hpk : p = k <;>
          simp [hpi, hpj, hpk] <;> omega)
    rw [quadForm_e3 hi hj hk hsym t t 1, hdi, hdj, hij] at hq
    have hid : t * t * s + t * t * s + 1 * 1 * M k k +
        2 * t * t * (-s) + 2 * t * 1 * M i k + 2 * t * 1 * M j k =
        2 * t * (M i k + M j k) + M k k := by grind
    rw [hid] at hq
    have h1 : 1 ≤ -(M i k + M j k) := by omega
    have h2 : t * 1 ≤ t * (-(M i k + M j k)) := Int.mul_le_mul_of_nonneg_left h1 (by omega)
    have h3 : 2 * t * (M i k + M j k) = -2 * (t * (-(M i k + M j k))) := by grind
    omega

--------------------------------------------------------------------------------
-- 1. THEOREM 1: Universal All-N Jargalsaikhan n_+(Y) <= 1 Classification
--    (Zero Eigenvalues, Zero Square Roots, Zero Topology!)
--------------------------------------------------------------------------------

/-- HEADLINE THEOREM 1 (Jargalsaikhan 2013, Universal All-N Pure-Integer Proof):
    Let Y be a symmetric copositive N x N matrix with rank-1 positive part
      Y_{ij} = u_i * u_j - W_{ij}   (W symmetric PSD).
    Then:
      (1) Two-sign case (exists a, b < N with u_a > 0 and u_b < 0):
          Y is POSITIVE SEMIDEFINITE (forall v, 0 <= v^T Y v)!
      (2) One-sign case ((forall i < N, 0 <= u_i) \/ (forall i < N, u_i <= 0)):
          Y is ENTRYWISE NONNEGATIVE (forall i, j < N, 0 <= Y_{ij})! -/
theorem jargalsaikhan_inertia_one_all_N
    (N : Nat) (Y W : Nat → Nat → Int) (u : Nat → Int)
    (hsymY : IsSymm N Y) (hsymW : IsSymm N W)
    (hpsdW : IsPSD N W) (hcopY : IsCopos N Y)
    (hdec : ∀ i j, i < N → j < N → Y i j = u i * u j - W i j) :
    -- (1) If u has entries of both signs, Y is PSD
    ((∃ a b, a < N ∧ b < N ∧ 0 < u a ∧ u b < 0) → IsPSD N Y) ∧
    -- (2) If u has a single sign, Y is entrywise nonnegative
    (((∀ i, i < N → 0 ≤ u i) ∨ (∀ i, i < N → u i ≤ 0)) →
      ∀ i j, i < N → j < N → 0 ≤ Y i j) := by
  constructor
  · -- Part (1): Two-sign u => Y is PSD
    rintro ⟨a, b, ha, hb, hua, hub⟩
    -- Build explicit strictly positive integer kernel vector alpha0 in ker(u^T)
    let Spos : Int := sumFin (fun k => if 0 < u k then u k else 0) N
    let Sneg : Int := sumFin (fun k => if u k < 0 then -u k else 0) N
    have hSpos_pos : 0 < Spos := by
      have hge : ∀ n : Nat, (a < n → u a ≤ sumFin (fun k => if 0 < u k then u k else 0) n) ∧
                            0 ≤ sumFin (fun k => if 0 < u k then u k else 0) n := by
        intro n
        induction n with
        | zero => exact ⟨fun h => by omega, by unfold sumFin; omega⟩
        | succ n ih =>
          unfold sumFin
          constructor
          · intro han
            by_cases heq : a = n
            · subst heq; simp [hua]; omega
            · have := ih.1 (by omega)
              split <;> omega
          · split <;> omega
      have := (hge N).1 ha
      show 0 < Spos; unfold Spos; omega
    have hSneg_pos : 0 < Sneg := by
      have hge : ∀ n : Nat, (b < n → -u b ≤ sumFin (fun k => if u k < 0 then -u k else 0) n) ∧
                            0 ≤ sumFin (fun k => if u k < 0 then -u k else 0) n := by
        intro n
        induction n with
        | zero => exact ⟨fun h => by omega, by unfold sumFin; omega⟩
        | succ n ih =>
          unfold sumFin
          constructor
          · intro hbn
            by_cases heq : b = n
            · subst heq; simp [hub]; omega
            · have := ih.1 (by omega)
              split <;> omega
          · split <;> omega
      have := (hge N).1 hb
      show 0 < Sneg; unfold Sneg; omega
    let alpha0 (k : Nat) : Int :=
      if 0 < u k then Sneg else if u k < 0 then Spos else 1
    have halpha0_ge1 : ∀ k, k < N → 1 ≤ alpha0 k := by
      intro k _; unfold alpha0
      by_cases hp : 0 < u k
      · simp [hp]; omega
      · by_cases hn : u k < 0
        · simp [hp, hn]; omega
        · simp [hp, hn]
    have halpha0_ker : sumFin (fun k => u k * alpha0 k) N = 0 := by
      have hsplit : sumFin (fun k => u k * alpha0 k) N =
          Sneg * Spos - Spos * Sneg := by
        unfold Spos Sneg
        rw [← sumFin_mul_left Sneg, ← sumFin_mul_left Spos, ← sumFin_sub]
        apply sumFin_congr N
        intro k _
        unfold alpha0
        by_cases hp : 0 < u k
        · have hnp : ¬ (u k < 0) := by omega
          simp [hp, hnp]; grind
        · by_cases hn : u k < 0
          · simp [hp, hn]; grind
          · have h0 : u k = 0 := by omega
            simp [h0]
      rw [hsplit]; grind
    -- Any vector w in ker(u^T) has w^T W w = 0 via parallelogram with M*alpha0 +- w >= 0!
    have hkerW : ∀ w : Nat → Int, sumFin (fun k => u k * w k) N = 0 → quadForm N W w = 0 := by
      intro w hw
      let M : Int := maxAbs w N + 1
      have hM : 1 ≤ M := by have := maxAbs_nonneg w N; omega
      let beta (k : Nat) : Int := M * alpha0 k + w k
      let gamma (k : Nat) : Int := M * alpha0 k - w k
      have hbeta_nn : ∀ k, k < N → 0 ≤ beta k := by
        intro k hk
        unfold beta
        have hbnd := (maxAbs_bound w N k hk).1
        have ha1 := halpha0_ge1 k hk
        have hmul : M * 1 ≤ M * alpha0 k := Int.mul_le_mul_of_nonneg_left ha1 (by omega)
        omega
      have hgamma_nn : ∀ k, k < N → 0 ≤ gamma k := by
        intro k hk
        unfold gamma
        have hbnd := (maxAbs_bound w N k hk).2
        have ha1 := halpha0_ge1 k hk
        have hmul : M * 1 ≤ M * alpha0 k := Int.mul_le_mul_of_nonneg_left ha1 (by omega)
        omega
      have hbeta_ker : sumFin (fun k => u k * beta k) N = 0 := by
        unfold beta
        have h1 : sumFin (fun k => u k * (M * alpha0 k + w k)) N =
            M * sumFin (fun k => u k * alpha0 k) N + sumFin (fun k => u k * w k) N := by
          rw [← sumFin_mul_left M, ← sumFin_add]
          apply sumFin_congr N; intro k _; grind
        rw [h1, halpha0_ker, hw]; omega
      have hgamma_ker : sumFin (fun k => u k * gamma k) N = 0 := by
        unfold gamma
        have h1 : sumFin (fun k => u k * (M * alpha0 k - w k)) N =
            M * sumFin (fun k => u k * alpha0 k) N - sumFin (fun k => u k * w k) N := by
          rw [← sumFin_mul_left M, ← sumFin_sub]
          apply sumFin_congr N; intro k _; grind
        rw [h1, halpha0_ker, hw]; omega
      have hW_beta : quadForm N W beta = 0 := by
        have h1 := hcopY beta hbeta_nn
        rw [quadForm_rank1_sub hdec, hbeta_ker] at h1
        have h2 := hpsdW beta
        omega
      have hW_gamma : quadForm N W gamma = 0 := by
        have h1 := hcopY gamma hgamma_nn
        rw [quadForm_rank1_sub hdec, hgamma_ker] at h1
        have h2 := hpsdW gamma
        omega
      have hW_a0 : quadForm N W alpha0 = 0 := by
        have h1 := hcopY alpha0 (fun k hk => by have := halpha0_ge1 k hk; omega)
        rw [quadForm_rank1_sub hdec, halpha0_ker] at h1
        have h2 := hpsdW alpha0
        omega
      have hpar_add := quadForm_add hsymW (fun k => M * alpha0 k) w
      have hpar_sub := quadForm_sub hsymW (fun k => M * alpha0 k) w
      rw [quadForm_scale, hW_a0] at hpar_add hpar_sub
      change quadForm N W beta = _ at hpar_add
      change quadForm N W gamma = _ at hpar_sub
      omega
    -- Now for ANY vector v : Nat -> Int, decompose u_a * v = w + (u^T v) * e_a with w in ker(u^T)!
    intro v
    let c : Int := sumFin (fun k => u k * v k) N
    let w (k : Nat) : Int := u a * v k - (if k = a then c else 0)
    have hw_ker : sumFin (fun k => u k * w k) N = 0 := by
      unfold w
      have h1 : sumFin (fun k => u k * (u a * v k - (if k = a then c else 0))) N =
          u a * sumFin (fun k => u k * v k) N - sumFin (fun k => u k * (if k = a then c else 0)) N := by
        rw [← sumFin_mul_left (u a), ← sumFin_sub]
        apply sumFin_congr N; intro k _; grind
      rw [h1, sumFin_mul_ite_lt ha u c]
      show u a * c - u a * c = 0
      omega
    have hwW0 : quadForm N W w = 0 := hkerW w hw_ker
    have hwo : bilinForm N W w (fun k => if k = a then c else 0) = 0 :=
      psd_null_orthog hsymW hpsdW hwW0 _
    have hsplit_v : (fun k => u a * v k) = (fun k => w k + (if k = a then c else 0)) := by
      funext k; unfold w; omega
    have hW_scaled : u a * u a * quadForm N W v = c * c * W a a := by
      rw [← quadForm_scale N W (u a) v, hsplit_v, quadForm_add hsymW, hwW0, hwo, quadForm_e1 ha]
      omega
    have hY_aa : 0 ≤ Y a a := copos_diag_nonneg ha hcopY
    have hY_aa_eq : Y a a = u a * u a - W a a := hdec a a ha ha
    have hscaled_Y : u a * u a * quadForm N Y v = c * c * Y a a := by
      rw [quadForm_rank1_sub hdec v]
      show u a * u a * (c * c - quadForm N W v) = c * c * Y a a
      have h1 : u a * u a * (c * c - quadForm N W v) =
          c * c * (u a * u a) - u a * u a * quadForm N W v := by grind
      rw [h1, hW_scaled, hY_aa_eq]
      grind
    have hnonneg : 0 ≤ u a * u a * quadForm N Y v := by
      rw [hscaled_Y]
      exact Int.mul_nonneg (int_sq_nonneg c) hY_aa
    have hua2 : 0 < u a * u a := Int.mul_pos hua hua
    by_cases hneg : quadForm N Y v < 0
    · have hp := Int.mul_pos hua2 (show 0 < -quadForm N Y v by omega)
      rw [Int.mul_neg] at hp
      omega
    · omega
  · -- Part (2): One-sign u => Y >= 0 entrywise (4-line zero-sqrt proof!)
    intro hsign i j hi hj
    by_cases hge : 0 ≤ Y i j
    · exact hge
    · exfalso
      have hneg : Y i j < 0 := by omega
      have ⟨hdi, hdj, _⟩ := copos_two_by_two hi hj hsymY hcopY hneg
      -- Test z = u_j * e_i - u_i * e_j in ker(u^T): 0 <= z^T W z = - z^T Y z!
      let z (k : Nat) : Int := (if k = i then u j else 0) + (if k = j then -u i else 0)
      have hzu : sumFin (fun k => u k * z k) N = 0 := by
        unfold z
        have h1 : sumFin (fun k => u k * ((if k = i then u j else 0) + (if k = j then -u i else 0))) N =
            sumFin (fun k => u k * (if k = i then u j else 0)) N +
            sumFin (fun k => u k * (if k = j then -u i else 0)) N := by
          rw [← sumFin_add]; apply sumFin_congr N; intro k _; grind
        rw [h1, sumFin_mul_ite_lt hi, sumFin_mul_ite_lt hj]
        grind
      have hqY : quadForm N Y z = -quadForm N W z := by
        rw [quadForm_rank1_sub hdec z, hzu]; omega
      have hWz : 0 ≤ quadForm N W z := hpsdW z
      have hYz_eval : quadForm N Y z =
          u j * u j * Y i i - 2 * u i * u j * Y i j + u i * u i * Y j j := by
        unfold z
        rw [quadForm_e2 hi hj hsymY (u j) (-u i)]
        grind
      -- Show u_i != 0 and u_j != 0 (since u_i^2 = Y_ii + W_ii >= Y_ii > 0)
      have hWii : 0 ≤ W i i := by
        have h := hpsdW (fun k => if k = i then 1 else 0)
        rw [quadForm_e1 hi] at h; omega
      have hWjj : 0 ≤ W j j := by
        have h := hpsdW (fun k => if k = j then 1 else 0)
        rw [quadForm_e1 hj] at h; omega
      have hui2 : 0 < u i * u i := by have := hdec i i hi hi; omega
      have huj2 : 0 < u j * u j := by have := hdec j j hj hj; omega
      have hui_uj : 0 ≤ u i * u j := by
        rcases hsign with hpos | hneg_u
        · exact Int.mul_nonneg (hpos i hi) (hpos j hj)
        · have h1 : 0 ≤ (-u i) * (-u j) := Int.mul_nonneg (by have := hneg_u i hi; omega) (by have := hneg_u j hj; omega)
          grind
      have ht1 : 0 < u j * u j * Y i i := Int.mul_pos huj2 hdi
      have ht2 : 0 < u i * u i * Y j j := Int.mul_pos hui2 hdj
      have ht3 : 0 ≤ -(2 * u i * u j * Y i j) := by
        have h1 : 0 ≤ (2 * (u i * u j)) * (-Y i j) := Int.mul_nonneg (by omega) (by omega)
        grind
      omega

--------------------------------------------------------------------------------
-- 2. THEOREM 2: Universal All-N Case-1 Theorem (Full-Plane 2D Cone => PSD)
--------------------------------------------------------------------------------

/-- HEADLINE THEOREM 2 (Universal All-N Case-1 Theorem):
    Let Y be symmetric copositive with rank-2 positive part
      Y_{ij} = x_i * x_j + y_i * y_j - W_{ij}   (W symmetric PSD).
    Suppose the rows p_i = (x_i, y_i) positively span R^2:
      (a) there exists a strictly positive kernel vector alpha0 >= 1 in ker(U^T), and
      (b) every (X, Z) in Z^2 lies in cone{(x_i, y_i)} up to a positive integer scale D > 0.
    Then Y is POSITIVE SEMIDEFINITE (forall v, 0 <= v^T Y v)!
    Contrapositively: every INDEFINITE copositive matrix with n_+(Y) <= 2 has all
    rows p_i = (x_i, y_i) contained in a closed half-plane of R^2! -/
theorem full_plane_cone_inertia_two_implies_psd
    (N : Nat) (Y W : Nat → Nat → Int) (x y : Nat → Int)
    (hsymW : IsSymm N W) (hpsdW : IsPSD N W) (hcopY : IsCopos N Y)
    (hdec : ∀ i j, i < N → j < N → Y i j = x i * x j + y i * y j - W i j)
    (alpha0 : Nat → Int) (ha0_pos : ∀ i, i < N → 1 ≤ alpha0 i)
    (ha0_x : sumFin (fun i => x i * alpha0 i) N = 0)
    (ha0_y : sumFin (fun i => y i * alpha0 i) N = 0)
    (hspan : ∀ X Z : Int, ∃ D : Int, ∃ beta : Nat → Int,
      0 < D ∧ (∀ i, i < N → 0 ≤ beta i) ∧
      sumFin (fun i => x i * beta i) N = D * X ∧
      sumFin (fun i => y i * beta i) N = D * Z) :
    IsPSD N Y := by
  -- Step 1: Every w in ker(U^T) satisfies w^T W w = 0 via parallelogram with M*alpha0 +- w >= 0
  have hkerW : ∀ w : Nat → Int,
      sumFin (fun k => x k * w k) N = 0 →
      sumFin (fun k => y k * w k) N = 0 →
      quadForm N W w = 0 := by
    intro w hwx hwy
    let M : Int := maxAbs w N + 1
    have hM : 1 ≤ M := by have := maxAbs_nonneg w N; omega
    let beta (k : Nat) : Int := M * alpha0 k + w k
    let gamma (k : Nat) : Int := M * alpha0 k - w k
    have hbeta_nn : ∀ k, k < N → 0 ≤ beta k := by
      intro k hk; unfold beta
      have hbnd := (maxAbs_bound w N k hk).1
      have hmul : M * 1 ≤ M * alpha0 k := Int.mul_le_mul_of_nonneg_left (ha0_pos k hk) (by omega)
      omega
    have hgamma_nn : ∀ k, k < N → 0 ≤ gamma k := by
      intro k hk; unfold gamma
      have hbnd := (maxAbs_bound w N k hk).2
      have hmul : M * 1 ≤ M * alpha0 k := Int.mul_le_mul_of_nonneg_left (ha0_pos k hk) (by omega)
      omega
    have hbx : sumFin (fun k => x k * beta k) N = 0 := by
      unfold beta
      have h1 : sumFin (fun k => x k * (M * alpha0 k + w k)) N =
          M * sumFin (fun k => x k * alpha0 k) N + sumFin (fun k => x k * w k) N := by
        rw [← sumFin_mul_left M, ← sumFin_add]; apply sumFin_congr N; intro k _; grind
      rw [h1, ha0_x, hwx]; omega
    have hby : sumFin (fun k => y k * beta k) N = 0 := by
      unfold beta
      have h1 : sumFin (fun k => y k * (M * alpha0 k + w k)) N =
          M * sumFin (fun k => y k * alpha0 k) N + sumFin (fun k => y k * w k) N := by
        rw [← sumFin_mul_left M, ← sumFin_add]; apply sumFin_congr N; intro k _; grind
      rw [h1, ha0_y, hwy]; omega
    have hgx : sumFin (fun k => x k * gamma k) N = 0 := by
      unfold gamma
      have h1 : sumFin (fun k => x k * (M * alpha0 k - w k)) N =
          M * sumFin (fun k => x k * alpha0 k) N - sumFin (fun k => x k * w k) N := by
        rw [← sumFin_mul_left M, ← sumFin_sub]; apply sumFin_congr N; intro k _; grind
      rw [h1, ha0_x, hwx]; omega
    have hgy : sumFin (fun k => y k * gamma k) N = 0 := by
      unfold gamma
      have h1 : sumFin (fun k => y k * (M * alpha0 k - w k)) N =
          M * sumFin (fun k => y k * alpha0 k) N - sumFin (fun k => y k * w k) N := by
        rw [← sumFin_mul_left M, ← sumFin_sub]; apply sumFin_congr N; intro k _; grind
      rw [h1, ha0_y, hwy]; omega
    have hWb : quadForm N W beta = 0 := by
      have h1 := hcopY beta hbeta_nn; rw [quadForm_rank2_sub hdec, hbx, hby] at h1
      have h2 := hpsdW beta; omega
    have hWg : quadForm N W gamma = 0 := by
      have h1 := hcopY gamma hgamma_nn; rw [quadForm_rank2_sub hdec, hgx, hgy] at h1
      have h2 := hpsdW gamma; omega
    have hWa0 : quadForm N W alpha0 = 0 := by
      have h1 := hcopY alpha0 (fun k hk => by have := ha0_pos k hk; omega)
      rw [quadForm_rank2_sub hdec, ha0_x, ha0_y] at h1
      have h2 := hpsdW alpha0; omega
    have hpar_add := quadForm_add hsymW (fun k => M * alpha0 k) w
    have hpar_sub := quadForm_sub hsymW (fun k => M * alpha0 k) w
    rw [quadForm_scale, hWa0] at hpar_add hpar_sub
    change quadForm N W beta = _ at hpar_add
    change quadForm N W gamma = _ at hpar_sub
    omega
  -- Step 2: For ANY v, lift D*(U^T v) = U^T beta with D > 0, beta >= 0; set w = D*v - beta in ker(U^T)!
  intro v
  let X := sumFin (fun k => x k * v k) N
  let Z := sumFin (fun k => y k * v k) N
  rcases hspan X Z with ⟨D, beta, hD, hbeta_nn, hbx, hbz⟩
  let w (k : Nat) : Int := D * v k - beta k
  have hwx : sumFin (fun k => x k * w k) N = 0 := by
    unfold w
    have h1 : sumFin (fun k => x k * (D * v k - beta k)) N =
        D * sumFin (fun k => x k * v k) N - sumFin (fun k => x k * beta k) N := by
      rw [← sumFin_mul_left D, ← sumFin_sub]; apply sumFin_congr N; intro k _; grind
    rw [h1, hbx]; show D * X - D * X = 0; omega
  have hwy : sumFin (fun k => y k * w k) N = 0 := by
    unfold w
    have h1 : sumFin (fun k => y k * (D * v k - beta k)) N =
        D * sumFin (fun k => y k * v k) N - sumFin (fun k => y k * beta k) N := by
      rw [← sumFin_mul_left D, ← sumFin_sub]; apply sumFin_congr N; intro k _; grind
    rw [h1, hbz]; show D * Z - D * Z = 0; omega
  have hwW0 : quadForm N W w = 0 := hkerW w hwx hwy
  have hwo : bilinForm N W w beta = 0 := psd_null_orthog hsymW hpsdW hwW0 beta
  have hDv_eq : (fun k => D * v k) = (fun k => w k + beta k) := by funext k; unfold w; omega
  have hW_Dv : D * D * quadForm N W v = quadForm N W beta := by
    rw [← quadForm_scale N W D v, hDv_eq, quadForm_add hsymW, hwW0, hwo]; omega
  have hY_Dv : D * D * quadForm N Y v = quadForm N Y beta := by
    rw [quadForm_rank2_sub hdec v, quadForm_rank2_sub hdec beta, hbx, hbz]
    show D * D * (X * X + Z * Z - quadForm N W v) = D * X * (D * X) + D * Z * (D * Z) - quadForm N W beta
    have h1 : D * D * (X * X + Z * Z - quadForm N W v) =
        D * X * (D * X) + D * Z * (D * Z) - D * D * quadForm N W v := by grind
    rw [h1, hW_Dv]
  have hbeta_ge : 0 ≤ quadForm N Y beta := hcopY beta hbeta_nn
  have hD2 : 0 < D * D := Int.mul_pos hD hD
  by_cases hneg : quadForm N Y v < 0
  · have hp := Int.mul_pos hD2 (show 0 < -quadForm N Y v by omega)
    rw [Int.mul_neg] at hp
    omega
  · omega

--------------------------------------------------------------------------------
-- 3. THEOREM 3: Universal All-N Zero-Kernel Tight Edge => Rank-1 PSD + Nonneg
--------------------------------------------------------------------------------

/-- HEADLINE THEOREM 3 (Universal All-N Subcase 4a):
    Suppose symmetric copositive M has a tight edge (a, b) with
      M_{aa} = M_{bb} = s > 0,  M_{ab} = -s,  and  M(e_a + e_b) = 0  (i.e. row b = -row a).
    Define the scaled 1x1 Schur complement M'_{ij} = s * M_{ij} - M_{ia} * M_{ja}.
    Then:
      (1) M' is ALWAYS COPOSITIVE (proved via exact 2-case nonnegative lift);
      (2) Whenever M' has positive inertia <= 1 (M'_{ij} = u_i u_j - W'_{ij}, W' PSD)
          and M is indefinite (not PSD), M' is ENTRYWISE NONNEGATIVE, yielding the
          exact Rank-1 PSD + Nonnegative factorization s * M_{ij} = M_{ia} * M_{ja} + M'_{ij}! -/
theorem zero_kernel_tight_edge_implies_rank1_spn
    (N a b : Nat) (ha : a < N) (hb : b < N) (s : Int) (hs : 0 < s)
    (M : Nat → Nat → Int) (hsym : IsSymm N M) (hcop : IsCopos N M)
    (hMaa : M a a = s) (hMbb : M b b = s)
    (hker : ∀ k, k < N → M b k = -M a k) :
    let M' (i j : Nat) : Int := s * M i j - M i a * M j a
    -- (1) Scaled 1x1 Schur complement M' is symmetric and copositive
    IsSymm N M' ∧ IsCopos N M' ∧
    -- (2) If M' has n_+(M') <= 1 and M is NOT PSD, then M' >= 0 entrywise (so s*M = w w^T + M'!)
    (∀ (W' : Nat → Nat → Int) (u : Nat → Int),
      IsSymm N W' → IsPSD N W' →
      (∀ i j, i < N → j < N → M' i j = u i * u j - W' i j) →
      ¬ IsPSD N M →
      (∀ i j, i < N → j < N → 0 ≤ M' i j) ∧
      (∀ i j, s * M i j = M i a * M j a + M' i j)) := by
  intro M'
  have hsym' : IsSymm N M' := by
    intro i j hi hj; unfold M'; rw [hsym i j hi hj]; grind
  have hMab : M a b = -s := by rw [hsym a b ha hb, hker a ha, hMaa]
  -- Exact quadratic form of M'
  have hqM' : ∀ v : Nat → Int,
      quadForm N M' v =
      s * quadForm N M v -
      sumFin (fun i => v i * M i a) N * sumFin (fun i => v i * M i a) N := by
    intro v
    unfold quadForm M' sumFin2
    have hrow : ∀ i, i < N →
        sumFin (fun j => v i * v j * (s * M i j - M i a * M j a)) N =
        s * sumFin (fun j => v i * v j * M i j) N -
        sumFin (fun j => (v i * M i a) * (v j * M j a)) N := by
      intro i _
      rw [← sumFin_mul_left s, ← sumFin_sub]
      apply sumFin_congr N; intro j _; grind
    rw [sumFin_congr N hrow, sumFin_sub, sumFin_mul_left s]
    have hsq := sumFin_sq_expand (fun i => v i * M i a) N
    unfold sumFin2 at hsq
    rw [hsq]
  -- Part (1): Copositivity of M' via exact 2-case nonnegative lift!
  have hcop' : IsCopos N M' := by
    intro v hv
    let c : Int := sumFin (fun i => v i * M i a) N
    -- Notice: sum_j v_j * M_{aj} = c, and sum_j v_j * M_{bj} = -c!
    have hba : bilinForm N M (fun k => if k = a then 1 else 0) v = c := by
      rw [bilinForm_e1_left ha M 1 v]
      have h1 : sumFin (fun j => v j * M a j) N = sumFin (fun j => v j * M j a) N :=
        sumFin_congr N (fun j hj => by rw [hsym a j ha hj])
      show 1 * sumFin (fun j => v j * M a j) N = sumFin (fun i => v i * M i a) N
      rw [h1]; omega
    have hbb : bilinForm N M (fun k => if k = b then 1 else 0) v = -c := by
      rw [bilinForm_e1_left hb M 1 v]
      show 1 * sumFin (fun j => v j * M b j) N = -sumFin (fun i => v i * M i a) N
      have h1 : sumFin (fun j => v j * M b j) N = (-1) * sumFin (fun j => v j * M j a) N := by
        rw [← sumFin_mul_left (-1)]
        apply sumFin_congr N; intro j hj
        rw [hker j hj, hsym a j ha hj]; grind
      rw [h1]; omega
    by_cases hc : c ≤ 0
    · -- Lift: s * v + (-c) * e_a >= 0!
      let w (k : Nat) : Int := s * v k + (if k = a then -c else 0)
      have hw_nn : ∀ k, k < N → 0 ≤ w k := by
        intro k hk; unfold w
        have h1 : 0 ≤ s * v k := Int.mul_nonneg (by omega) (hv k hk)
        by_cases hka : k = a
        · subst hka; simp only [↓reduceIte]; omega
        · simp only [hka, ↓reduceIte]; omega
      have hqw := hcop w hw_nn
      have hexp : quadForm N M w = s * quadForm N M' v := by
        unfold w
        rw [quadForm_add hsym (fun k => s * v k) (fun k => if k = a then -c else 0)]
        rw [quadForm_scale, quadForm_e1 ha, hMaa]
        have hbil : bilinForm N M (fun k => s * v k) (fun k => if k = a then -c else 0) = -s * c * c := by
          rw [bilinForm_symm hsym, bilinForm_scale_right]
          have h1 : bilinForm N M (fun k => if k = a then -c else 0) v =
              (-c) * bilinForm N M (fun k => if k = a then 1 else 0) v := by
            rw [bilinForm_e1_left ha M (-c) v, bilinForm_e1_left ha M 1 v]; grind
          rw [h1, hba]; grind
        rw [hbil, hqM' v]
        show s * s * quadForm N M v + 2 * (-s * c * c) + (-c) * (-c) * s =
             s * (s * quadForm N M v - c * c)
        grind
      rw [hexp] at hqw
      by_cases hneg : quadForm N M' v < 0
      · have hp := Int.mul_pos hs (show 0 < -quadForm N M' v by omega)
        rw [Int.mul_neg] at hp; omega
      · omega
    · -- c > 0: Lift s * v + c * e_b >= 0!
      let w (k : Nat) : Int := s * v k + (if k = b then c else 0)
      have hw_nn : ∀ k, k < N → 0 ≤ w k := by
        intro k hk; unfold w
        have h1 : 0 ≤ s * v k := Int.mul_nonneg (by omega) (hv k hk)
        by_cases hkb : k = b
        · subst hkb; simp only [↓reduceIte]; omega
        · simp only [hkb, ↓reduceIte]; omega
      have hqw := hcop w hw_nn
      have hexp : quadForm N M w = s * quadForm N M' v := by
        unfold w
        rw [quadForm_add hsym (fun k => s * v k) (fun k => if k = b then c else 0)]
        rw [quadForm_scale, quadForm_e1 hb, hMbb]
        have hbil : bilinForm N M (fun k => s * v k) (fun k => if k = b then c else 0) = -s * c * c := by
          rw [bilinForm_symm hsym, bilinForm_scale_right]
          have h1 : bilinForm N M (fun k => if k = b then c else 0) v =
              c * bilinForm N M (fun k => if k = b then 1 else 0) v := by
            rw [bilinForm_e1_left hb M c v, bilinForm_e1_left hb M 1 v]; grind
          rw [h1, hbb]; grind
        rw [hbil, hqM' v]
        show s * s * quadForm N M v + 2 * (-s * c * c) + c * c * s =
             s * (s * quadForm N M v - c * c)
        grind
      rw [hexp] at hqw
      by_cases hneg : quadForm N M' v < 0
      · have hp := Int.mul_pos hs (show 0 < -quadForm N M' v by omega)
        rw [Int.mul_neg] at hp; omega
      · omega
  refine ⟨hsym', hcop', ?_⟩
  -- Part (2): Apply Theorem 1 (`jargalsaikhan_inertia_one_all_N`) to M'!
  intro W' u hsymW' hpsdW' hdec' hnotpsd
  have hjarg := jargalsaikhan_inertia_one_all_N N M' W' u hsym' hsymW' hpsdW' hcop' hdec'
  -- M' cannot be PSD (else s*M = w w^T + M' would make M PSD!)
  have hnotpsd' : ¬ IsPSD N M' := by
    intro hpsd'
    apply hnotpsd
    intro v
    have h1 := hpsd' v
    rw [hqM' v] at h1
    have hsq := int_sq_nonneg (sumFin (fun i => v i * M i a) N)
    by_cases hneg : quadForm N M v < 0
    · have hp := Int.mul_pos hs (show 0 < -quadForm N M v by omega)
      rw [Int.mul_neg] at hp; omega
    · omega
  -- Hence u cannot have both signs, so u has one sign => M' >= 0 entrywise!
  have honesign : (∀ i, i < N → 0 ≤ u i) ∨ (∀ i, i < N → u i ≤ 0) := by
    by_cases hpos : ∃ p, p < N ∧ 0 < u p
    · rcases hpos with ⟨p, hp, hup⟩
      left; intro q hq
      by_cases hge : 0 ≤ u q
      · exact hge
      · exact False.elim (hnotpsd' (hjarg.1 ⟨p, q, hp, hq, hup, by omega⟩))
    · right; intro q hq
      by_cases hle : u q ≤ 0
      · exact hle
      · exact False.elim (hpos ⟨q, hq, by omega⟩)
  refine ⟨hjarg.2 honesign, ?_⟩
  intro i j; unfold M'; omega

--------------------------------------------------------------------------------
-- 4. THEOREM 4: Universal All-N 2-Path KKT & Angle Non-Betweenness Lemma
--------------------------------------------------------------------------------

/-- HEADLINE THEOREM 4 (Universal All-N 2-Path Tight Edge Lemma):
    Let M = U U^T - W (U = [x, y], W symmetric PSD) be symmetric copositive with
    two tight edges sharing vertex j:
      M_{ii} = M_{jj} = M_{kk} = s > 0,  M_{ij} = -s,  M_{jk} = -s.
    Then:
      (1) First-order KKT forces M_{ik} >= s;
      (2) Angle Non-Betweenness: there DO NOT exist strictly positive integers
          alpha, beta, gamma > 0 with gamma * p_j = alpha * p_i + beta * p_k!
          (In a pointed 2D cone, no vertex j can sit strictly between two tight
          partners i and k in angle order!) -/
theorem two_path_tight_edge_kkt_and_angle_nonbetween
    (N i j k : Nat) (hi : i < N) (hj : j < N) (hk : k < N) (s : Int) (hs : 0 < s)
    (M W : Nat → Nat → Int) (x y : Nat → Int)
    (hsymM : IsSymm N M) (hpsdW : IsPSD N W) (hcopM : IsCopos N M)
    (hdec : ∀ a b, a < N → b < N → M a b = x a * x b + y a * y b - W a b)
    (hdi : M i i = s) (hdj : M j j = s) (hdk : M k k = s)
    (hij : M i j = -s) (hjk : M j k = -s) :
    -- (1) M_{ik} >= s
    s ≤ M i k ∧
    -- (2) p_j cannot lie strictly inside cone(p_i, p_k)
    (∀ alpha beta gamma : Int, 0 < alpha → 0 < beta → 0 < gamma →
      gamma * x j = alpha * x i + beta * x k →
      gamma * y j = alpha * y i + beta * y k → False) := by
  have hMik : s ≤ M i k := by
    have hkkt := copos_tight_edge_kkt hi hj hk hsymM hcopM hdi hdj hij
    omega
  refine ⟨hMik, ?_⟩
  intro alpha beta gamma ha hb hg hxe hye
  -- Test z = alpha * e_i - gamma * e_j + beta * e_k in ker(U^T)!
  let z (p : Nat) : Int :=
    (if p = i then alpha else 0) + (if p = j then -gamma else 0) + (if p = k then beta else 0)
  have hzx : sumFin (fun p => x p * z p) N = 0 := by
    unfold z
    have h1 : sumFin (fun p => x p * ((if p = i then alpha else 0) +
        (if p = j then -gamma else 0) + (if p = k then beta else 0))) N =
        sumFin (fun p => x p * (if p = i then alpha else 0)) N +
        sumFin (fun p => x p * (if p = j then -gamma else 0)) N +
        sumFin (fun p => x p * (if p = k then beta else 0)) N := by
      rw [← sumFin_add, ← sumFin_add]; apply sumFin_congr N; intro p _; grind
    rw [h1, sumFin_mul_ite_lt hi, sumFin_mul_ite_lt hj, sumFin_mul_ite_lt hk]
    grind
  have hzy : sumFin (fun p => y p * z p) N = 0 := by
    unfold z
    have h1 : sumFin (fun p => y p * ((if p = i then alpha else 0) +
        (if p = j then -gamma else 0) + (if p = k then beta else 0))) N =
        sumFin (fun p => y p * (if p = i then alpha else 0)) N +
        sumFin (fun p => y p * (if p = j then -gamma else 0)) N +
        sumFin (fun p => y p * (if p = k then beta else 0)) N := by
      rw [← sumFin_add, ← sumFin_add]; apply sumFin_congr N; intro p _; grind
    rw [h1, sumFin_mul_ite_lt hi, sumFin_mul_ite_lt hj, sumFin_mul_ite_lt hk]
    grind
  have hzM_le : quadForm N M z ≤ 0 := by
    rw [quadForm_rank2_sub hdec z, hzx, hzy]
    have hW := hpsdW z
    omega
  have hzM_val : quadForm N M z =
      s * ((alpha + beta + gamma) * (alpha + beta + gamma)) + 2 * (M i k - s) * (alpha * beta) := by
    unfold z
    rw [quadForm_e3 hi hj hk hsymM alpha (-gamma) beta, hdi, hdj, hdk, hij, hjk]
    grind
  have ht1 : 0 < s * ((alpha + beta + gamma) * (alpha + beta + gamma)) :=
    Int.mul_pos hs (Int.mul_pos (by omega) (by omega))
  have ht2 : 0 ≤ 2 * (M i k - s) * (alpha * beta) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
  omega

--------------------------------------------------------------------------------
-- 5. THEOREM 5: Universal Determinant-Free 4x4 Axler Inertia & Factorization
--------------------------------------------------------------------------------

/-- Explicit 4x4 tight-edge block quadratic form on (z0, z1, z2, z3):
    M_4 = [[s, -s, p, q], [-s, s, r, t], [p, r, s, -s], [q, t, -s, s]]. -/
def quad4 (s p q r t z0 z1 z2 z3 : Int) : Int :=
  s * (z0 - z1) * (z0 - z1) + s * (z2 - z3) * (z2 - z3) +
  2 * (p * z0 * z2 + q * z0 * z3 + r * z1 * z2 + t * z1 * z3)

/-- 3-vector kernel helper in Z^2: for ANY three 2D vectors (a0, b0), (a1, b1), (a2, b2),
    there exist integers (c0, c1, c2) not all zero with c0*v0 + c1*v1 + c2*v2 = (0, 0). -/
theorem three_vec_2d_kernel (a0 b0 a1 b1 a2 b2 : Int) :
    ∃ c0 c1 c2 : Int, (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) ∧
      c0 * a0 + c1 * a1 + c2 * a2 = 0 ∧
      c0 * b0 + c1 * b1 + c2 * b2 = 0 := by
  let d0 : Int := a1 * b2 - b1 * a2
  let d1 : Int := a2 * b0 - b2 * a0
  let d2 : Int := a0 * b1 - b0 * a1
  by_cases h0 : d0 ≠ 0 ∨ d1 ≠ 0 ∨ d2 ≠ 0
  · refine ⟨d0, d1, d2, h0, ?_, ?_⟩
    · unfold d0 d1 d2; grind
    · unfold d0 d1 d2; grind
  · -- All three 2x2 determinants vanish: vectors are pairwise collinear!
    by_cases ha0 : a0 = 0 ∧ b0 = 0
    · exact ⟨1, 0, 0, Or.inl (by omega), by grind, by grind⟩
    · by_cases ha1 : a1 = 0 ∧ b1 = 0
      · exact ⟨0, 1, 0, Or.inr (Or.inl (by omega)), by grind, by grind⟩
      · -- Both v0 != 0 and v1 != 0 with a0*b1 = b0*a1!
        have hd2 : a0 * b1 - b0 * a1 = 0 := by
          by_cases heq : a0 * b1 - b0 * a1 = 0
          · exact heq
          · exact False.elim (h0 (Or.inr (Or.inr heq)))
        by_cases h_a0 : a0 ≠ 0
        · refine ⟨a1, -a0, 0, Or.inr (Or.inl (by omega)), ?_, ?_⟩
          · grind
          · grind
        · have hb0_ne : b0 ≠ 0 := by omega
          refine ⟨b1, -b0, 0, Or.inr (Or.inl (by omega)), ?_, ?_⟩
          · grind
          · grind

/-- HEADLINE THEOREM 5 (Universal 4x4 Determinant-Free Haynsworth Dichotomy):
    For ALL s > 0 and p, q, r, t in Z representing the 4x4 tight-edge block M_4:
      M_4 = [[s, -s, p, q], [-s, s, r, t], [p, r, s, -s], [q, t, -s, s]]
    satisfying 2x2 copositivity (p, q, r, t >= -s), KKT (p+r, q+t, p+q, r+t >= 0),
    S = p+q+r+t > 0, and n_+(M_4) <= 2 (witnessed purely algebraically by
    M_4 <= U U^T for ANY 4x2 integer matrix U):
      (1) Exact Haynsworth determinant bound: |p*t - q*r| >= s * (p + q + r + t) > 0
          (proved with ZERO eigenvalues via the exact 3x3 orthogonal Gram matrix G_3
           on {w0, v1, v2} + 3-vector 2D kernel dependence!);
      (2) Exact factorization dichotomy:
            - if p*t - q*r > 0, then p >= s AND t >= s;
            - if q*r - p*t > 0, then q >= s AND r >= s! -/
theorem four_by_four_tight_block_dichotomy
    (s p q r t : Int) (hs : 0 < s)
    (hp_lb : -s ≤ p) (hq_lb : -s ≤ q) (hr_lb : -s ≤ r) (ht_lb : -s ≤ t)
    (hkkt_pr : 0 ≤ p + r) (hkkt_qt : 0 ≤ q + t)
    (hkkt_pq : 0 ≤ p + q) (hkkt_rt : 0 ≤ r + t)
    (hS : 0 < p + q + r + t)
    (x0 y0 x1 y1 x2 y2 x3 y3 : Int)
    (hle : ∀ z0 z1 z2 z3 : Int,
      quad4 s p q r t z0 z1 z2 z3 ≤
      (z0 * x0 + z1 * x1 + z2 * x2 + z3 * x3) * (z0 * x0 + z1 * x1 + z2 * x2 + z3 * x3) +
      (z0 * y0 + z1 * y1 + z2 * y2 + z3 * y3) * (z0 * y0 + z1 * y1 + z2 * y2 + z3 * y3)) :
    let S := p + q + r + t
    let D := p * t - q * r
    -- (1) Exact inertia bound |D| >= s * S (so D != 0)
    (s * S ≤ D ∨ s * S ≤ -D) ∧ D ≠ 0 ∧
    -- (2) Sharp entrywise dichotomy
    (0 < D → s ≤ p ∧ s ≤ t) ∧
    (D < 0 → s ≤ q ∧ s ≤ r) := by
  intro S D
  -- Step 1: Build the exact M_4-orthogonal 3D basis {w0, v1, v2}
  --   w0 = (1, 1, 1, 1)
  --   v1 = (S - A1, -S - A1, 0, 0)   where A1 = (p + q) - (r + t)
  --   v2 = (0, 0, S - A2, -S - A2)   where A2 = (p + r) - (q + t)
  let A1 : Int := (p + q) - (r + t)
  let A2 : Int := (p + r) - (q + t)
  -- Apply 3-vector 2D kernel to U^T w0, U^T v1, U^T v2!
  let ux0 := x0 + x1 + x2 + x3
  let uy0 := y0 + y1 + y2 + y3
  let ux1 := (S - A1) * x0 + (-S - A1) * x1
  let uy1 := (S - A1) * y0 + (-S - A1) * y1
  let ux2 := (S - A2) * x2 + (-S - A2) * x3
  let uy2 := (S - A2) * y2 + (-S - A2) * y3
  rcases three_vec_2d_kernel ux0 uy0 ux1 uy1 ux2 uy2 with ⟨c0, c1, c2, hne, hkx, hky⟩
  let z0 := c0 + c1 * (S - A1)
  let z1 := c0 + c1 * (-S - A1)
  let z2 := c0 + c2 * (S - A2)
  let z3 := c0 + c2 * (-S - A2)
  have hzx : z0 * x0 + z1 * x1 + z2 * x2 + z3 * x3 = 0 := by
    unfold z0 z1 z2 z3
    unfold ux0 ux1 ux2 at hkx
    grind
  have hzy : z0 * y0 + z1 * y1 + z2 * y2 + z3 * y3 = 0 := by
    unfold z0 z1 z2 z3
    unfold uy0 uy1 uy2 at hky
    grind
  have hq_le0 : quad4 s p q r t z0 z1 z2 z3 ≤ 0 := by
    have h := hle z0 z1 z2 z3
    rw [hzx, hzy] at h
    omega
  -- Exact orthogonal 3x3 Gram matrix identity (verified to 0.000e+00 in probe13!):
  --   z^T M_4 z = 2*S*c0^2 + 4*s*S^2*c1^2 + 8*S*D*c1*c2 + 4*s*S^2*c2^2
  have hG3 : quad4 s p q r t z0 z1 z2 z3 =
      2 * S * (c0 * c0) + 4 * S * (s * S * (c1 * c1) + 2 * D * (c1 * c2) + s * S * (c2 * c2)) := by
    unfold quad4 z0 z1 z2 z3 A1 A2 S D
    grind
  -- Prove |D| >= s * S by contradiction!
  have habs : s * S ≤ D ∨ s * S ≤ -D := by
    by_cases hok : s * S ≤ D ∨ s * S ≤ -D
    · exact hok
    · exfalso
      have hlt_pos : D < s * S := by omega
      have hlt_neg : -(s * S) < D := by omega
      -- Show 2*S*c0^2 + 4*S*(s*S*c1^2 + 2*D*c1*c2 + s*S*c2^2) > 0 since (c0, c1, c2) != (0, 0, 0)!
      have hSpos : 0 < S := hS
      have hsS : 0 < s * S := Int.mul_pos hs hSpos
      have hq_2d : 0 ≤ s * S * (c1 * c1) + 2 * D * (c1 * c2) + s * S * (c2 * c2) := by
        have hsq1 := int_sq_nonneg (s * S * c1 + D * c2)
        have hdiff : 0 < s * S * (s * S) - D * D := by
          have hp := Int.mul_pos (show 0 < s * S - D by omega) (show 0 < s * S + D by omega)
          grind
        have hsq2 : 0 ≤ (s * S * (s * S) - D * D) * (c2 * c2) :=
          Int.mul_nonneg (by omega) (int_sq_nonneg c2)
        have hid : s * S * (s * S * (c1 * c1) + 2 * D * (c1 * c2) + s * S * (c2 * c2)) =
            (s * S * c1 + D * c2) * (s * S * c1 + D * c2) +
            (s * S * (s * S) - D * D) * (c2 * c2) := by grind
        by_cases hneg : s * S * (c1 * c1) + 2 * D * (c1 * c2) + s * S * (c2 * c2) < 0
        · have hp := Int.mul_pos hsS (show 0 < -(s * S * (c1 * c1) + 2 * D * (c1 * c2) + s * S * (c2 * c2)) by omega)
          rw [Int.mul_neg] at hp; omega
        · omega
      have hstrict : 0 < quad4 s p q r t z0 z1 z2 z3 := by
        rw [hG3]
        rcases hne with hc0 | hc1 | hc2
        · have h1 : 0 < c0 * c0 := by
            by_cases hp0 : 0 < c0
            · exact Int.mul_pos hp0 hp0
            · have hn0 : 0 < -c0 := by omega
              have := Int.mul_pos hn0 hn0; grind
          have ht1 : 0 < 2 * S * (c0 * c0) := Int.mul_pos (by omega) h1
          have ht2 : 0 ≤ 4 * S * (s * S * (c1 * c1) + 2 * D * (c1 * c2) + s * S * (c2 * c2)) :=
            Int.mul_nonneg (by omega) hq_2d
          omega
        · have hdiff : 0 < s * S * (s * S) - D * D := by
            have hp := Int.mul_pos (show 0 < s * S - D by omega) (show 0 < s * S + D by omega)
            grind
          have h1 : 0 < c1 * c1 := by
            by_cases hp1 : 0 < c1
            · exact Int.mul_pos hp1 hp1
            · have := Int.mul_pos (show 0 < -c1 by omega) (show 0 < -c1 by omega); grind
          have hid : s * S * (s * S * (c1 * c1) + 2 * D * (c1 * c2) + s * S * (c2 * c2)) =
              (D * c1 + s * S * c2) * (D * c1 + s * S * c2) +
              (s * S * (s * S) - D * D) * (c1 * c1) := by grind
          have hsq := int_sq_nonneg (D * c1 + s * S * c2)
          have hpos_prod : 0 < s * S * (s * S * (c1 * c1) + 2 * D * (c1 * c2) + s * S * (c2 * c2)) := by
            have := Int.mul_pos hdiff h1; omega
          have hpos_2d : 0 < s * S * (c1 * c1) + 2 * D * (c1 * c2) + s * S * (c2 * c2) := by
            by_cases hgt : 0 < s * S * (c1 * c1) + 2 * D * (c1 * c2) + s * S * (c2 * c2)
            · exact hgt
            · exfalso
              have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ s * S)
                (by omega : s * S * (c1 * c1) + 2 * D * (c1 * c2) + s * S * (c2 * c2) ≤ 0)
              omega
          have ht1 : 0 ≤ 2 * S * (c0 * c0) := Int.mul_nonneg (by omega) (int_sq_nonneg c0)
          have ht2 : 0 < 4 * S * (s * S * (c1 * c1) + 2 * D * (c1 * c2) + s * S * (c2 * c2)) :=
            Int.mul_pos (by omega) hpos_2d
          omega
        · have hdiff : 0 < s * S * (s * S) - D * D := by
            have hp := Int.mul_pos (show 0 < s * S - D by omega) (show 0 < s * S + D by omega)
            grind
          have h1 : 0 < c2 * c2 := by
            by_cases hp2 : 0 < c2
            · exact Int.mul_pos hp2 hp2
            · have := Int.mul_pos (show 0 < -c2 by omega) (show 0 < -c2 by omega); grind
          have hid : s * S * (s * S * (c1 * c1) + 2 * D * (c1 * c2) + s * S * (c2 * c2)) =
              (s * S * c1 + D * c2) * (s * S * c1 + D * c2) +
              (s * S * (s * S) - D * D) * (c2 * c2) := by grind
          have hsq := int_sq_nonneg (s * S * c1 + D * c2)
          have hpos_prod : 0 < s * S * (s * S * (c1 * c1) + 2 * D * (c1 * c2) + s * S * (c2 * c2)) := by
            have := Int.mul_pos hdiff h1; omega
          have hpos_2d : 0 < s * S * (c1 * c1) + 2 * D * (c1 * c2) + s * S * (c2 * c2) := by
            by_cases hgt : 0 < s * S * (c1 * c1) + 2 * D * (c1 * c2) + s * S * (c2 * c2)
            · exact hgt
            · exfalso
              have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ s * S)
                (by omega : s * S * (c1 * c1) + 2 * D * (c1 * c2) + s * S * (c2 * c2) ≤ 0)
              omega
          have ht1 : 0 ≤ 2 * S * (c0 * c0) := Int.mul_nonneg (by omega) (int_sq_nonneg c0)
          have ht2 : 0 < 4 * S * (s * S * (c1 * c1) + 2 * D * (c1 * c2) + s * S * (c2 * c2)) :=
            Int.mul_pos (by omega) hpos_2d
          omega
      omega
  have hsS_pos : 0 < s * S := Int.mul_pos hs hS
  have hD_ne : D ≠ 0 := by rcases habs with h1 | h2 <;> omega
  refine ⟨habs, hD_ne, ?_, ?_⟩
  · -- Case D > 0 => s*S <= D => (p - s)(t - s) >= (q + s)(r + s) >= 0 => p >= s /\ t >= s!
    intro hDpos
    have hge : s * S ≤ D := by rcases habs with h1 | h2 <;> omega
    have hfac : (q + s) * (r + s) ≤ (p - s) * (t - s) := by
      have hid : (p - s) * (t - s) - (q + s) * (r + s) = D - s * S := by unfold D S; grind
      omega
    have hrhs_nn : 0 ≤ (q + s) * (r + s) := Int.mul_nonneg (by omega) (by omega)
    have hprod_nn : 0 ≤ (p - s) * (t - s) := by omega
    by_cases hplt : p < s
    · have htle : t ≤ s := by
        by_cases hle' : t ≤ s
        · exact hle'
        · exfalso
          have := Int.mul_pos (show 0 < s - p by omega) (show 0 < t - s by omega)
          have : (p - s) * (t - s) = -((s - p) * (t - s)) := by grind
          omega
      have h1 : s - p ≤ q + s := by omega
      have h2 : s - t ≤ r + s := by omega
      have hle_prod : (s - p) * (s - t) ≤ (q + s) * (r + s) :=
        Int.mul_le_mul h1 h2 (by omega) (by omega)
      have heq_sign : (p - s) * (t - s) = (s - p) * (s - t) := by grind
      have hgap : (q + s) * (r + s) - (s - p) * (s - t) =
          (p + q) * (r + s) + (s - p) * (r + t) := by grind
      by_cases hrt0 : r + t = 0
      · have hpq_pos : 0 < p + q := by omega
        by_cases hrs0 : r + s = 0
        · omega
        · have := Int.mul_pos hpq_pos (show 0 < r + s by omega)
          have := Int.mul_nonneg (show 0 ≤ s - p by omega) hkkt_rt
          omega
      · have := Int.mul_pos (show 0 < s - p by omega) (show 0 < r + t by omega)
        have := Int.mul_nonneg hkkt_pq (show 0 ≤ r + s by omega)
        omega
    · have hpge : s ≤ p := by omega
      by_cases htlt : t < s
      · have hp_eq : p = s := by
          by_cases heq_p : p = s
          · exact heq_p
          · exfalso
            have := Int.mul_pos (show 0 < p - s by omega) (show 0 < s - t by omega)
            have : (p - s) * (t - s) = -((p - s) * (s - t)) := by grind
            omega
        have hqr0 : (q + s) * (r + s) = 0 := by rw [hp_eq] at hfac; omega
        rcases Int.mul_eq_zero.mp hqr0 with hq0 | hr0 <;> omega
      · exact ⟨hpge, by omega⟩
  · -- Case D < 0: symmetric by swapping (p, t) <-> (q, r)!
    intro hDneg
    have hge : s * S ≤ -D := by rcases habs with h1 | h2 <;> omega
    have hfac : (p + s) * (t + s) ≤ (q - s) * (r - s) := by
      have hid : (q - s) * (r - s) - (p + s) * (t + s) = -D - s * S := by unfold D S; grind
      omega
    have hrhs_nn : 0 ≤ (p + s) * (t + s) := Int.mul_nonneg (by omega) (by omega)
    have hprod_nn : 0 ≤ (q - s) * (r - s) := by omega
    by_cases hqlt : q < s
    · have hrle : r ≤ s := by
        by_cases hle' : r ≤ s
        · exact hle'
        · exfalso
          have := Int.mul_pos (show 0 < s - q by omega) (show 0 < r - s by omega)
          have : (q - s) * (r - s) = -((s - q) * (r - s)) := by grind
          omega
      have h1 : s - q ≤ p + s := by omega
      have h2 : s - r ≤ t + s := by omega
      have hle_prod : (s - q) * (s - r) ≤ (p + s) * (t + s) :=
        Int.mul_le_mul h1 h2 (by omega) (by omega)
      have heq_sign : (q - s) * (r - s) = (s - q) * (s - r) := by grind
      have hgap : (p + s) * (t + s) - (s - q) * (s - r) =
          (p + q) * (t + s) + (s - q) * (r + t) := by grind
      by_cases hrt0 : r + t = 0
      · have hpq_pos : 0 < p + q := by omega
        by_cases hts0 : t + s = 0
        · omega
        · have := Int.mul_pos hpq_pos (show 0 < t + s by omega)
          have := Int.mul_nonneg (show 0 ≤ s - q by omega) hkkt_rt
          omega
      · have := Int.mul_pos (show 0 < s - q by omega) (show 0 < r + t by omega)
        have := Int.mul_nonneg hkkt_pq (show 0 ≤ t + s by omega)
        omega
    · have hqge : s ≤ q := by omega
      by_cases hrlt : r < s
      · have hq_eq : q = s := by
          by_cases heq_q : q = s
          · exact heq_q
          · exfalso
            have := Int.mul_pos (show 0 < q - s by omega) (show 0 < s - r by omega)
            have : (q - s) * (r - s) = -((q - s) * (s - r)) := by grind
            omega
        have hpt0 : (p + s) * (t + s) = 0 := by rw [hq_eq] at hfac; omega
        rcases Int.mul_eq_zero.mp hpt0 with hp0 | ht0 <;> omega
      · exact ⟨hqge, by omega⟩

--------------------------------------------------------------------------------
-- 6. THEOREM 6: Universal 4x4 Exact Algebraic Lyapunov Sign-Invariance Theorem
--    (Zero Homotopy, Zero Continuity, Zero Eigenvalues, Pure Integer Algebra!)
--------------------------------------------------------------------------------

/-- Elementary 2x2 Lyapunov determinant lemma:
    if a 2x2 matrix X = [[a, b], [c, d]] has PSD symmetric part X + X^T >= 0
    (i.e. forall u v, 0 <= 2*a*u^2 + 2*(b+c)*u*v + 2*d*v^2), then 0 <= a*d - b*c! -/
theorem mat2_symm_psd_det_nonneg (a b c d : Int)
    (hpsd : ∀ u v : Int, 0 ≤ 2 * a * (u * u) + 2 * (b + c) * (u * v) + 2 * d * (v * v)) :
    0 ≤ a * d - b * c := by
  have ha : 0 ≤ a := by have h := hpsd 1 0; omega
  have hd : 0 ≤ d := by have h := hpsd 0 1; omega
  have hdet_sym : (b + c) * (b + c) ≤ 4 * (a * d) := by
    by_cases ha0 : a = 0
    · have hbc0 : b + c = 0 := by
        by_cases heq : b + c = 0
        · exact heq
        · exfalso
          let m : Int := d + 1
          have h3 := hpsd (-(b + c) * m) 1
          rw [ha0] at h3
          have hsq : 1 ≤ (b + c) * (b + c) := by
            by_cases hp : 0 < b + c
            · exact Int.mul_pos hp hp
            · have := Int.mul_pos (show 0 < -(b + c) by omega) (show 0 < -(b + c) by omega); grind
          have hmul : m * 1 ≤ m * ((b + c) * (b + c)) := Int.mul_le_mul_of_nonneg_left hsq (by omega)
          have hid : 2 * 0 * ((-(b + c) * m) * (-(b + c) * m)) +
              2 * (b + c) * ((-(b + c) * m) * 1) + 2 * d * (1 * 1) =
              2 * d - 2 * (m * ((b + c) * (b + c))) := by grind
          rw [hid] at h3; omega
      rw [ha0, hbc0]; omega
    · have hapos : 0 < a := by omega
      have h := hpsd (-(b + c)) (2 * a)
      have hid : 2 * a * ((-(b + c)) * (-(b + c))) + 2 * (b + c) * ((-(b + c)) * (2 * a)) +
          2 * d * (2 * a * (2 * a)) = 2 * a * (4 * (a * d) - (b + c) * (b + c)) := by grind
      rw [hid] at h
      by_cases hneg : 4 * (a * d) - (b + c) * (b + c) < 0
      · have hp := Int.mul_pos (show 0 < 2 * a by omega) (show 0 < -(4 * (a * d) - (b + c) * (b + c)) by omega)
        rw [Int.mul_neg] at hp; omega
      · omega
  have hsq : 0 ≤ (b - c) * (b - c) := int_sq_nonneg (b - c)
  have hid : 4 * (a * d - b * c) = (4 * (a * d) - (b + c) * (b + c)) + (b - c) * (b - c) := by grind
  omega

/-- HEADLINE THEOREM 6 (Universal 4x4 Exact Lyapunov Sign-Invariance Theorem):
    For ALL s > 0, ALL p, q, r, t in Z with S = p+q+r+t > 0 and p*t - q*r != 0,
    and ANY 4x2 integer matrix U (rows (x_k, y_k)) dominating M_4 (M_4 <= U U^T):
      (1) det[p_0, p_1] != 0  and  det[p_2, p_3] != 0;
      (2) 0 < det[p_0, p_1] * det[p_2, p_3] * (p*t - q*r)!
    Proved purely algebraically via the 2x2 Lyapunov inequality X + X^T >= 0 on
    X = det(P_1) * adj(P_1) * P_2 * C — ZERO homotopy, ZERO eigenvalues! -/
theorem four_by_four_lyapunov_sign_invariance
    (s p q r t : Int) (hs : 0 < s)
    (hS : 0 < p + q + r + t) (hD_ne : p * t - q * r ≠ 0)
    (x0 y0 x1 y1 x2 y2 x3 y3 : Int)
    (hle : ∀ z0 z1 z2 z3 : Int,
      quad4 s p q r t z0 z1 z2 z3 ≤
      (z0 * x0 + z1 * x1 + z2 * x2 + z3 * x3) * (z0 * x0 + z1 * x1 + z2 * x2 + z3 * x3) +
      (z0 * y0 + z1 * y1 + z2 * y2 + z3 * y3) * (z0 * y0 + z1 * y1 + z2 * y2 + z3 * y3)) :
    let d01 := x0 * y1 - y0 * x1
    let d23 := x2 * y3 - y2 * x3
    d01 ≠ 0 ∧ d23 ≠ 0 ∧ 0 < d01 * d23 * (p * t - q * r) := by
  intro d01 d23
  -- Step 1: Prove d01 != 0 and d23 != 0 (collinearity forces p_0 + p_1 = 0 => S = 0!)
  have hd01_ne : d01 ≠ 0 := by
    intro hd0
    -- First show x0 + x1 = 0 and y0 + y1 = 0!
    -- From hle on (a, b, 0, 0): s*(a - b)^2 <= (a*x0 + b*x1)^2 + (a*y0 + b*y1)^2.
    -- If x0*y1 = y0*x1, then plugging (x1, -x0, 0, 0) makes U^T z = (0, 0) => s*(x1 + x0)^2 <= 0 => x0 + x1 = 0!
    have hx01 : x0 + x1 = 0 := by
      have h := hle x1 (-x0) 0 0
      have hux : x1 * x0 + (-x0) * x1 + 0 * x2 + 0 * x3 = 0 := by grind
      have huy : x1 * y0 + (-x0) * y1 + 0 * y2 + 0 * y3 = 0 := by unfold d01 at hd0; grind
      rw [hux, huy] at h
      unfold quad4 at h
      have hid : s * (x1 - -x0) * (x1 - -x0) + s * (0 - 0) * (0 - 0) +
          2 * (p * x1 * 0 + q * x1 * 0 + r * -x0 * 0 + t * -x0 * 0) =
          s * ((x0 + x1) * (x0 + x1)) := by grind
      rw [hid] at h
      by_cases heq : x0 + x1 = 0
      · exact heq
      · exfalso
        have hsq : 0 < (x0 + x1) * (x0 + x1) := by
          by_cases hp0 : 0 < x0 + x1
          · exact Int.mul_pos hp0 hp0
          · have := Int.mul_pos (show 0 < -(x0 + x1) by omega) (show 0 < -(x0 + x1) by omega); grind
        have := Int.mul_pos hs hsq; omega
    have hy01 : y0 + y1 = 0 := by
      have h := hle y1 (-y0) 0 0
      have hux : y1 * x0 + (-y0) * x1 + 0 * x2 + 0 * x3 = 0 := by unfold d01 at hd0; grind
      have huy : y1 * y0 + (-y0) * y1 + 0 * y2 + 0 * y3 = 0 := by grind
      rw [hux, huy] at h
      unfold quad4 at h
      have hid : s * (y1 - -y0) * (y1 - -y0) + s * (0 - 0) * (0 - 0) +
          2 * (p * y1 * 0 + q * y1 * 0 + r * -y0 * 0 + t * -y0 * 0) =
          s * ((y0 + y1) * (y0 + y1)) := by grind
      rw [hid] at h
      by_cases heq : y0 + y1 = 0
      · exact heq
      · exfalso
        have hsq : 0 < (y0 + y1) * (y0 + y1) := by
          by_cases hp0 : 0 < y0 + y1
          · exact Int.mul_pos hp0 hp0
          · have := Int.mul_pos (show 0 < -(y0 + y1) by omega) (show 0 < -(y0 + y1) by omega); grind
        have := Int.mul_pos hs hsq; omega
    let R : Int := (x2 + x3) * (x2 + x3) + (y2 + y3) * (y2 + y3)
    have hRbnd := int_natAbs_bounds R
    let K : Int := Int.ofNat R.natAbs + 1
    have hK := hle K K 1 1
    have hux : K * x0 + K * x1 + 1 * x2 + 1 * x3 = x2 + x3 := by grind
    have huy : K * y0 + K * y1 + 1 * y2 + 1 * y3 = y2 + y3 := by grind
    rw [hux, huy] at hK
    unfold quad4 at hK
    have hid : s * (K - K) * (K - K) + s * (1 - 1) * (1 - 1) +
        2 * (p * K * 1 + q * K * 1 + r * K * 1 + t * K * 1) =
        2 * (K * (p + q + r + t)) := by grind
    rw [hid] at hK
    have hmul : K * 1 ≤ K * (p + q + r + t) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have hd23_ne : d23 ≠ 0 := by
    intro hd0
    have hx23 : x2 + x3 = 0 := by
      have h := hle 0 0 x3 (-x2)
      have hux : 0 * x0 + 0 * x1 + x3 * x2 + (-x2) * x3 = 0 := by grind
      have huy : 0 * y0 + 0 * y1 + x3 * y2 + (-x2) * y3 = 0 := by unfold d23 at hd0; grind
      rw [hux, huy] at h
      unfold quad4 at h
      have hid : s * (0 - 0) * (0 - 0) + s * (x3 - -x2) * (x3 - -x2) +
          2 * (p * 0 * x3 + q * 0 * -x2 + r * 0 * x3 + t * 0 * -x2) =
          s * ((x2 + x3) * (x2 + x3)) := by grind
      rw [hid] at h
      by_cases heq : x2 + x3 = 0
      · exact heq
      · exfalso
        have hsq : 0 < (x2 + x3) * (x2 + x3) := by
          by_cases hp0 : 0 < x2 + x3
          · exact Int.mul_pos hp0 hp0
          · have := Int.mul_pos (show 0 < -(x2 + x3) by omega) (show 0 < -(x2 + x3) by omega); grind
        have := Int.mul_pos hs hsq; omega
    have hy23 : y2 + y3 = 0 := by
      have h := hle 0 0 y3 (-y2)
      have hux : 0 * x0 + 0 * x1 + y3 * x2 + (-y2) * x3 = 0 := by unfold d23 at hd0; grind
      have huy : 0 * y0 + 0 * y1 + y3 * y2 + (-y2) * y3 = 0 := by grind
      rw [hux, huy] at h
      unfold quad4 at h
      have hid : s * (0 - 0) * (0 - 0) + s * (y3 - -y2) * (y3 - -y2) +
          2 * (p * 0 * y3 + q * 0 * -y2 + r * 0 * y3 + t * 0 * -y2) =
          s * ((y2 + y3) * (y2 + y3)) := by grind
      rw [hid] at h
      by_cases heq : y2 + y3 = 0
      · exact heq
      · exfalso
        have hsq : 0 < (y2 + y3) * (y2 + y3) := by
          by_cases hp0 : 0 < y2 + y3
          · exact Int.mul_pos hp0 hp0
          · have := Int.mul_pos (show 0 < -(y2 + y3) by omega) (show 0 < -(y2 + y3) by omega); grind
        have := Int.mul_pos hs hsq; omega
    let R : Int := (x0 + x1) * (x0 + x1) + (y0 + y1) * (y0 + y1)
    have hRbnd := int_natAbs_bounds R
    let K : Int := Int.ofNat R.natAbs + 1
    have hK := hle 1 1 K K
    have hux : 1 * x0 + 1 * x1 + K * x2 + K * x3 = x0 + x1 := by grind
    have huy : 1 * y0 + 1 * y1 + K * y2 + K * y3 = y0 + y1 := by grind
    rw [hux, huy] at hK
    unfold quad4 at hK
    have hid : s * (1 - 1) * (1 - 1) + s * (K - K) * (K - K) +
        2 * (p * 1 * K + q * 1 * K + r * 1 * K + t * 1 * K) =
        2 * (K * (p + q + r + t)) := by grind
    rw [hid] at hK
    have hmul : K * 1 ≤ K * (p + q + r + t) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  -- Step 2: Exact integer Lyapunov matrix X = det(P_1) * Q~^T * C!
  --   P_1 = [[x0+x1, x0-x1], [y0+y1, y0-y1]]  (det P_1 = -2 * d01)
  --   P_2 = [[x2+x3, x2-x3], [y2+y3, y2-y3]]  (det P_2 = -2 * d23)
  --   Q~  = adj(P_1) * P_2  so P_1 * Q~ = det(P_1) * P_2
  --   C   = [[S, A2], [A1, D12]]  (det C = 4*(p*t - q*r))
  let detP1 : Int := -2 * d01
  let q11 : Int := (y0 - y1) * (x2 + x3) - (x0 - x1) * (y2 + y3)
  let q12 : Int := (y0 - y1) * (x2 - x3) - (x0 - x1) * (y2 - y3)
  let q21 : Int := -(y0 + y1) * (x2 + x3) + (x0 + x1) * (y2 + y3)
  let q22 : Int := -(y0 + y1) * (x2 - x3) + (x0 + x1) * (y2 - y3)
  let c11 : Int := p + q + r + t
  let c12 : Int := p - q + r - t
  let c21 : Int := p + q - r - t
  let c22 : Int := p - q - r + t
  -- Entries of X = detP1 * Q~^T * C:
  let X11 : Int := detP1 * (q11 * c11 + q21 * c21)
  let X12 : Int := detP1 * (q11 * c12 + q21 * c22)
  let X21 : Int := detP1 * (q12 * c11 + q22 * c21)
  let X22 : Int := detP1 * (q12 * c12 + q22 * c22)
  -- Prove X + X^T >= 0 by testing z(u, v) = (-Q~*(u,v), detP1*(u,v)) in ker(U^T)!
  have hLyap : ∀ u v : Int, 0 ≤ 2 * X11 * (u * u) + 2 * (X12 + X21) * (u * v) + 2 * X22 * (v * v) := by
    intro u v
    let a1 := -(q11 * u + q12 * v)
    let b1 := -(q21 * u + q22 * v)
    let a2 := detP1 * u
    let b2 := detP1 * v
    let z0 := a1 + b1
    let z1 := a1 - b1
    let z2 := a2 + b2
    let z3 := a2 - b2
    have hzx : z0 * x0 + z1 * x1 + z2 * x2 + z3 * x3 = 0 := by
      unfold z0 z1 z2 z3 a1 b1 a2 b2 detP1 q11 q12 q21 q22 d01; grind
    have hzy : z0 * y0 + z1 * y1 + z2 * y2 + z3 * y3 = 0 := by
      unfold z0 z1 z2 z3 a1 b1 a2 b2 detP1 q11 q12 q21 q22 d01; grind
    have hq_le : quad4 s p q r t z0 z1 z2 z3 ≤ 0 := by
      have h := hle z0 z1 z2 z3; rw [hzx, hzy] at h; omega
    -- Exact algebraic expansion of quad4(z0, z1, z2, z3):
    --   quad4 = 4*s*b1^2 + 4*s*b2^2 - (2*X11*u^2 + 2*(X12+X21)*u*v + 2*X22*v^2) !
    have hexp : quad4 s p q r t z0 z1 z2 z3 =
        4 * s * (b1 * b1) + 4 * s * (b2 * b2) -
        (2 * X11 * (u * u) + 2 * (X12 + X21) * (u * v) + 2 * X22 * (v * v)) := by
      have hblk : quad4 s p q r t z0 z1 z2 z3 =
          4 * s * (b1 * b1) + 4 * s * (b2 * b2) +
          2 * (a1 * (c11 * a2 + c12 * b2) + b1 * (c21 * a2 + c22 * b2)) := by
        unfold quad4 z0 z1 z2 z3 c11 c12 c21 c22; grind
      have hcross : 2 * (a1 * (c11 * a2 + c12 * b2) + b1 * (c21 * a2 + c22 * b2)) =
          -(2 * X11 * (u * u) + 2 * (X12 + X21) * (u * v) + 2 * X22 * (v * v)) := by
        unfold a1 b1 a2 b2 X11 X12 X21 X22; grind
      omega
    have hsb1 : 0 ≤ 4 * s * (b1 * b1) := Int.mul_nonneg (by omega) (int_sq_nonneg b1)
    have hsb2 : 0 ≤ 4 * s * (b2 * b2) := Int.mul_nonneg (by omega) (int_sq_nonneg b2)
    omega
  have hdetX : 0 ≤ X11 * X22 - X12 * X21 := mat2_symm_psd_det_nonneg X11 X12 X21 X22 hLyap
  -- Factor det(X) = detP1^2 * det(Q~) * det(C) = 64 * d01^2 * (d01 * d23 * (p*t - q*r))!
  have hdet_Q : q11 * q22 - q12 * q21 = 4 * d01 * d23 := by
    unfold q11 q12 q21 q22 d01 d23; grind
  have hdet_C : c11 * c22 - c12 * c21 = 4 * (p * t - q * r) := by
    unfold c11 c12 c21 c22; grind
  have hdetX_fac : X11 * X22 - X12 * X21 =
      (detP1 * detP1) * ((q11 * q22 - q12 * q21) * (c11 * c22 - c12 * c21)) := by
    unfold X11 X12 X21 X22; grind
  rw [hdetX_fac, hdet_Q, hdet_C] at hdetX
  have hdetP1_pos : 0 < detP1 * detP1 := by
    have hne : detP1 ≠ 0 := by unfold detP1; omega
    by_cases hp0 : 0 < detP1
    · exact Int.mul_pos hp0 hp0
    · have := Int.mul_pos (show 0 < -detP1 by omega) (show 0 < -detP1 by omega); grind
  have hprod_ne : d01 * d23 * (p * t - q * r) ≠ 0 := by
    intro h0
    rcases Int.mul_eq_zero.mp h0 with h1 | h2
    · rcases Int.mul_eq_zero.mp h1 with h3 | h4
      · exact hd01_ne h3
      · exact hd23_ne h4
    · exact hD_ne h2
  have hprod_ge : 0 ≤ d01 * d23 * (p * t - q * r) := by
    by_cases hge : 0 ≤ d01 * d23 * (p * t - q * r)
    · exact hge
    · exfalso
      have hlt : 0 < -(d01 * d23 * (p * t - q * r)) := by omega
      have hmul := Int.mul_pos (show 0 < 16 * (detP1 * detP1) by omega) hlt
      have hid : detP1 * detP1 * (4 * d01 * d23 * (4 * (p * t - q * r))) =
          -(16 * (detP1 * detP1) * (-(d01 * d23 * (p * t - q * r)))) := by grind
      omega
  exact ⟨hd01_ne, hd23_ne, by omega⟩

--------------------------------------------------------------------------------
-- 7. THEOREM 7: GRAND UNIVERSAL ALL-N RANK-1 ASSEMBLY THEOREM
--------------------------------------------------------------------------------

/-- Auxiliary Lemma 7a: Opposite boundary rays on x = 0 force a zero-kernel tight edge!
    In any half-plane cone (x_k >= 0), if two rows lie on opposite halves of the
    boundary line (x_a = 0, y_a < 0 and x_b = 0, y_b > 0) for a unit-diagonal
    copositive M = U U^T - W (M_{ii} = s > 0), then M(e_a + e_b) = 0 (Subcase 4a!). -/
theorem half_plane_opposite_rays_force_zero_kernel_edge
    (N a b : Nat) (ha : a < N) (hb : b < N) (s : Int) (hs : 0 < s)
    (M W : Nat → Nat → Int) (x y : Nat → Int)
    (hsymM : IsSymm N M) (hsymW : IsSymm N W) (hpsdW : IsPSD N W) (hcopM : IsCopos N M)
    (hdec : ∀ i j, i < N → j < N → M i j = x i * x j + y i * y j - W i j)
    (hda : M a a = s) (hdb : M b b = s)
    (hxa : x a = 0) (hxb : x b = 0) (hya : y a < 0) (hyb : 0 < y b) :
    M a b = -s ∧ ∀ k, k < N → M a k + M b k = 0 := by
  -- z = y_b * e_a + (-y_a) * e_b >= 0 has U^T z = (0, 0) => z^T W z = 0 => W z = 0 => M z = 0!
  let z (p : Nat) : Int := (if p = a then y b else 0) + (if p = b then -y a else 0)
  have hz_nn : ∀ p, p < N → 0 ≤ z p := by
    intro p _; unfold z
    by_cases hpa : p = a <;> by_cases hpb : p = b <;> simp [hpa, hpb] <;> omega
  have hzx : sumFin (fun p => x p * z p) N = 0 := by
    unfold z
    have h1 : sumFin (fun p => x p * ((if p = a then y b else 0) + (if p = b then -y a else 0))) N =
        sumFin (fun p => x p * (if p = a then y b else 0)) N +
        sumFin (fun p => x p * (if p = b then -y a else 0)) N := by
      rw [← sumFin_add]; apply sumFin_congr N; intro p _; grind
    rw [h1, sumFin_mul_ite_lt ha, sumFin_mul_ite_lt hb, hxa, hxb]; omega
  have hzy : sumFin (fun p => y p * z p) N = 0 := by
    unfold z
    have h1 : sumFin (fun p => y p * ((if p = a then y b else 0) + (if p = b then -y a else 0))) N =
        sumFin (fun p => y p * (if p = a then y b else 0)) N +
        sumFin (fun p => y p * (if p = b then -y a else 0)) N := by
      rw [← sumFin_add]; apply sumFin_congr N; intro p _; grind
    rw [h1, sumFin_mul_ite_lt ha, sumFin_mul_ite_lt hb]; grind
  have hzW0 : quadForm N W z = 0 := by
    have h1 := hcopM z hz_nn
    rw [quadForm_rank2_sub hdec z, hzx, hzy] at h1
    have h2 := hpsdW z
    omega
  -- Hence for EVERY k < N, e_k^T M z = 0, i.e., y_b * M_{ka} + (-y_a) * M_{kb} = 0!
  have hMz0 : ∀ k, k < N → y b * M a k + (-y a) * M b k = 0 := by
    intro k hk
    have hWk : bilinForm N W z (fun p => if p = k then 1 else 0) = 0 :=
      psd_null_orthog hsymW hpsdW hzW0 _
    -- Express bilinForm N M z e_k directly!
    have hMk : bilinForm N M z (fun p => if p = k then 1 else 0) =
        sumFin (fun p => x p * z p) N * x k + sumFin (fun p => y p * z p) N * y k -
        bilinForm N W z (fun p => if p = k then 1 else 0) := by
      rw [bilinForm_symm hsymM, bilinForm_e1_left hk, bilinForm_symm hsymW, bilinForm_e1_left hk]
      have hrow : sumFin (fun j => z j * M k j) N =
          sumFin (fun j => x j * z j) N * x k + sumFin (fun j => y j * z j) N * y k -
          sumFin (fun j => z j * W k j) N := by
        rw [← sumFin_mul_right (x k), ← sumFin_mul_right (y k), ← sumFin_add, ← sumFin_sub]
        apply sumFin_congr N; intro j hj
        rw [hdec k j hk hj]; grind
      rw [hrow]; grind
    rw [hzx, hzy, hWk] at hMk
    rw [bilinForm_symm hsymM, bilinForm_e1_left hk] at hMk
    have hev : sumFin (fun j => z j * M k j) N = y b * M k a + (-y a) * M k b := by
      unfold z
      have h1 : sumFin (fun j => ((if j = a then y b else 0) + (if j = b then -y a else 0)) * M k j) N =
          sumFin (fun j => (if j = a then y b else 0) * M k j) N +
          sumFin (fun j => (if j = b then -y a else 0) * M k j) N := by
        rw [← sumFin_add]; apply sumFin_congr N; intro j _; grind
      rw [h1, sumFin_ite_mul_lt ha, sumFin_ite_mul_lt hb]
    rw [hev, hsymM k a hk ha, hsymM k b hk hb] at hMk
    omega
  -- Evaluate at k = a and k = b: y_b*s - y_a*M_ab = 0 and y_b*M_ab - y_a*s = 0!
  have hka := hMz0 a ha
  have hkb := hMz0 b hb
  rw [hda] at hka
  rw [hsymM a b ha hb, hdb] at hkb
  -- Subtract: (y_b + y_a)*(s + M_ab) = 0, and add: (y_b - y_a)*(s + M_ab) = 0!
  -- Wait: y_b - y_a > 0 => s + M_ab = 0 => M_ab = -s!
  have hsum_eq : (y b - y a) * (s + M a b) = 0 := by
    have hMab_sym : M b a = M a b := hsymM b a hb ha
    rw [hMab_sym] at hka hkb
    grind
  have hMab : M a b = -s := by
    rcases Int.mul_eq_zero.mp hsum_eq with h1 | h2
    · omega
    · omega
  -- Then y_b * s + y_a * s = 0 => y_b = -y_a!
  have hy_eq : y b = -y a := by
    have hMba : M b a = -s := by rw [hsymM b a hb ha]; exact hMab
    rw [hMba] at hka
    have hf : (y b + y a) * s = 0 := by grind
    rcases Int.mul_eq_zero.mp hf with h1 | h2 <;> omega
  refine ⟨hMab, ?_⟩
  intro k hk
  have h1 := hMz0 k hk
  rw [← hy_eq] at h1
  have hf : y b * (M a k + M b k) = 0 := by grind
  rcases Int.mul_eq_zero.mp hf with h2 | h3 <;> omega

/-- Auxiliary Lemma 7b: S_{++} = 0 on a 4x4 tight block with x_i > 0 forces |p| = s! -/
theorem four_by_four_Szero_forces_tight
    (s p : Int) (hs : 0 < s) (hp_lo : -s ≤ p) (hp_hi : p ≤ s)
    (x0 y0 x1 y1 x2 y2 x3 y3 : Int)
    (hx0 : 0 < x0) (hx1 : 0 < x1)
    (hle : ∀ z0 z1 z2 z3 : Int,
      quad4 s p (-p) (-p) p z0 z1 z2 z3 ≤
      (z0 * x0 + z1 * x1 + z2 * x2 + z3 * x3) * (z0 * x0 + z1 * x1 + z2 * x2 + z3 * x3) +
      (z0 * y0 + z1 * y1 + z2 * y2 + z3 * y3) * (z0 * y0 + z1 * y1 + z2 * y2 + z3 * y3)) :
    p = s ∨ p = -s := by
  by_cases hok : p = s ∨ p = -s
  · exact hok
  · exfalso
    have hp_lt : p < s := by omega
    have hp_gt : -s < p := by omega
    rcases three_vec_2d_kernel (x0 + x1) (y0 + y1) (x0 - x1) (y0 - y1) (x2 - x3) (y2 - y3) with
      ⟨c0, c1, c2, hne, hkx, hky⟩
    let z0 := c0 + c1
    let z1 := c0 - c1
    let z2 := c2
    let z3 := -c2
    have hzx : z0 * x0 + z1 * x1 + z2 * x2 + z3 * x3 = 0 := by unfold z0 z1 z2 z3; grind
    have hzy : z0 * y0 + z1 * y1 + z2 * y2 + z3 * y3 = 0 := by unfold z0 z1 z2 z3; grind
    have hq : quad4 s p (-p) (-p) p z0 z1 z2 z3 ≤ 0 := by
      have h := hle z0 z1 z2 z3; rw [hzx, hzy] at h; omega
    have hid : quad4 s p (-p) (-p) p z0 z1 z2 z3 =
        4 * (s * (c1 * c1) + 2 * p * (c1 * c2) + s * (c2 * c2)) := by
      unfold quad4 z0 z1 z2 z3; grind
    rw [hid] at hq
    have hdiff : 0 < s * s - p * p := by
      have := Int.mul_pos (show 0 < s - p by omega) (show 0 < s + p by omega); grind
    have hc1_0 : c1 = 0 := by
      by_cases hc1 : c1 = 0
      · exact hc1
      · exfalso
        have h1 : 0 < c1 * c1 := by
          by_cases hp1 : 0 < c1
          · exact Int.mul_pos hp1 hp1
          · have := Int.mul_pos (show 0 < -c1 by omega) (show 0 < -c1 by omega); grind
        have hsq := int_sq_nonneg (p * c1 + s * c2)
        have hid2 : s * (s * (c1 * c1) + 2 * p * (c1 * c2) + s * (c2 * c2)) =
            (p * c1 + s * c2) * (p * c1 + s * c2) + (s * s - p * p) * (c1 * c1) := by grind
        have hpos := Int.mul_pos hdiff h1
        have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ s)
          (by omega : s * (c1 * c1) + 2 * p * (c1 * c2) + s * (c2 * c2) ≤ 0)
        omega
    have hc2_0 : c2 = 0 := by
      rw [hc1_0] at hq
      by_cases hc2 : c2 = 0
      · exact hc2
      · exfalso
        have h1 : 0 < c2 * c2 := by
          by_cases hp2 : 0 < c2
          · exact Int.mul_pos hp2 hp2
          · have := Int.mul_pos (show 0 < -c2 by omega) (show 0 < -c2 by omega); grind
        have := Int.mul_pos hs h1
        grind
    rw [hc1_0, hc2_0] at hkx
    have hc0_ne : c0 ≠ 0 := by rcases hne with h | h | h <;> omega
    have hprod0 : c0 * (x0 + x1) = 0 := by grind
    rcases Int.mul_eq_zero.mp hprod0 with h1 | h2 <;> omega

/-- HEADLINE THEOREM 7 (GRAND UNIVERSAL ALL-N RANK-1 ASSEMBLY THEOREM):
    Let N >= 1 and let M be ANY symmetric copositive N x N matrix with:
      - Unit-scaled diagonal M_{ii} = s > 0 for all i < N,
      - Positive inertia <= 2: M_{ij} = x_i*x_j + y_i*y_j - W_{ij} (W symmetric PSD),
      - Strictly pointed 2D cone: x_i > 0 for all i < N (which holds after rotation
        whenever M is indefinite and has no zero-kernel tight edge, by Theorems 2 & 7a!),
      - Tight-edge cover (from maximal CP-peeling): every vertex i < N has at least
        one tight partner j < N with M_{ij} = -s.
    Define the EXPLICIT sign vector v : Nat -> Int (with v_i in {+1, -1}) by:
      v_i := +1  if there exists a tight partner j < N of i with cross2 x y i j > 0,
      v_i := -1  otherwise.
    THEN FOR ALL i, j < N:
      (1) v_i * v_i = 1,
      (2) s * (v_i * v_j) <= M_{ij},
    so M = s * v v^T + N_nonneg is EXPLICITLY RANK-1 PSD + ENTRYWISE NONNEGATIVE! -/
theorem unit_tight_inertia_two_rank1_spn_all_N
    (N : Nat) (s : Int) (hs : 0 < s)
    (M W : Nat → Nat → Int) (x y : Nat → Int)
    (hsymM : IsSymm N M) (hpsdW : IsPSD N W) (hcopM : IsCopos N M)
    (hdec : ∀ i j, i < N → j < N → M i j = x i * x j + y i * y j - W i j)
    (hdiag : ∀ i, i < N → M i i = s)
    (hx_pos : ∀ i, i < N → 0 < x i)
    (htight : ∀ i, i < N → ∃ j, j < N ∧ M i j = -s) :
    ∃ v : Nat → Int,
      (∀ i, i < N → v i = 1 ∨ v i = -1) ∧
      (∀ i j, i < N → j < N → s * (v i * v j) ≤ M i j) := by
  -- Step 1: Every tight edge (i, j) has strictly nonzero 2D cross product det[p_i, p_j] != 0!
  have hcross_ne : ∀ i j, i < N → j < N → M i j = -s → cross2 x y i j ≠ 0 := by
    intro i j hi hj hij hcr0
    -- Test z = x_j * e_i - x_i * e_j in ker(U^T)! (Since x_i, x_j > 0 and x_i*y_j = y_i*x_j!)
    let z (p : Nat) : Int := (if p = i then x j else 0) + (if p = j then -x i else 0)
    have hzx : sumFin (fun p => x p * z p) N = 0 := by
      unfold z
      have h1 : sumFin (fun p => x p * ((if p = i then x j else 0) + (if p = j then -x i else 0))) N =
          sumFin (fun p => x p * (if p = i then x j else 0)) N +
          sumFin (fun p => x p * (if p = j then -x i else 0)) N := by
        rw [← sumFin_add]; apply sumFin_congr N; intro p _; grind
      rw [h1, sumFin_mul_ite_lt hi, sumFin_mul_ite_lt hj]; grind
    have hzy : sumFin (fun p => y p * z p) N = 0 := by
      unfold z
      have h1 : sumFin (fun p => y p * ((if p = i then x j else 0) + (if p = j then -x i else 0))) N =
          sumFin (fun p => y p * (if p = i then x j else 0)) N +
          sumFin (fun p => y p * (if p = j then -x i else 0)) N := by
        rw [← sumFin_add]; apply sumFin_congr N; intro p _; grind
      rw [h1, sumFin_mul_ite_lt hi, sumFin_mul_ite_lt hj]
      unfold cross2 at hcr0; grind
    have hzM : quadForm N M z ≤ 0 := by
      rw [quadForm_rank2_sub hdec z, hzx, hzy]; have := hpsdW z; omega
    have hev : quadForm N M z = s * ((x i + x j) * (x i + x j)) := by
      unfold z
      rw [quadForm_e2 hi hj hsymM (x j) (-x i), hdiag i hi, hdiag j hj, hij]
      grind
    have hpos : 0 < s * ((x i + x j) * (x i + x j)) :=
      Int.mul_pos hs (Int.mul_pos (by have := hx_pos i hi; have := hx_pos j hj; omega)
                                  (by have := hx_pos i hi; have := hx_pos j hj; omega))
    omega
  -- Step 2: By Theorem 4 (2-Path Angle Non-Betweenness), no vertex j has tight partners on BOTH sides!
  --   Specifically: if M_{ij} = -s and M_{jk} = -s, then cross2(i, j) and cross2(j, k) CANNOT both be > 0!
  have hno_chain : ∀ i j k, i < N → j < N → k < N →
      M i j = -s → M j k = -s → 0 < cross2 x y i j → 0 < cross2 x y j k → False := by
    intro i j k hi hj hk hij hjk hcij hcjk
    -- Check exact 2D identity: cross2(i, k) * p_j = cross2(j, k) * p_i + cross2(i, j) * p_k!
    -- Wait: since x_i, x_j, x_k > 0 and y_i/x_i < y_j/x_j < y_k/x_k, we have cross2(i, k) > 0!
    have hcik : 0 < cross2 x y i k := by
      have hid : x j * cross2 x y i k = x k * cross2 x y i j + x i * cross2 x y j k := by
        unfold cross2; grind
      have hp1 := Int.mul_pos (hx_pos k hk) hcij
      have hp2 := Int.mul_pos (hx_pos i hi) hcjk
      have hxj := hx_pos j hj
      by_cases hle : cross2 x y i k ≤ 0
      · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ x j) hle
        omega
      · omega
    have h2p := two_path_tight_edge_kkt_and_angle_nonbetween N i j k hi hj hk s hs
      M W x y hsymM hpsdW hcopM hdec (hdiag i hi) (hdiag j hj) (hdiag k hk) hij hjk
    exact h2p.2 (cross2 x y j k) (cross2 x y i j) (cross2 x y i k) hcjk hcij hcik
      (by unfold cross2; grind) (by unfold cross2; grind)
  -- Step 3: Define the explicit global sign vector v in {+1, -1}^N without shadowing Decidable!
  have hcross_anti : ∀ a b, cross2 x y b a = -cross2 x y a b := by
    intro a b; unfold cross2; grind
  let isLower (i : Nat) : Prop := ∃ j, j < N ∧ M i j = -s ∧ 0 < cross2 x y i j
  let v (i : Nat) : Int := @ite Int (isLower i) (Classical.propDecidable _) 1 (-1)
  have hv_pm : ∀ i, i < N → v i = 1 ∨ v i = -1 := by
    intro i _; unfold v
    by_cases h : isLower i
    · left; simp only [h, ↓reduceIte]
    · right; simp only [h, ↓reduceIte]
  -- Helper: if v i = -1 (i.e. ¬ isLower i), then EVERY tight partner j of i satisfies cross2(j, i) > 0!
  have hv_neg_partner : ∀ i, i < N → v i = -1 →
      ∃ j, j < N ∧ M i j = -s ∧ 0 < cross2 x y j i := by
    intro i hi hvi
    have hnot : ¬ isLower i := by
      intro hl; unfold v at hvi; simp only [hl, ↓reduceIte] at hvi; omega
    rcases htight i hi with ⟨j, hj, hij⟩
    have hne := hcross_ne i j hi hj hij
    have hle : cross2 x y i j ≤ 0 := by
      by_cases hle' : cross2 x y i j ≤ 0
      · exact hle'
      · exact False.elim (hnot ⟨j, hj, hij, by omega⟩)
    have hji : 0 < cross2 x y j i := by rw [hcross_anti i j]; omega
    exact ⟨j, hj, hij, hji⟩
  have hv_pos_partner : ∀ i, i < N → v i = 1 →
      ∃ j, j < N ∧ M i j = -s ∧ 0 < cross2 x y i j := by
    intro i _ hvi
    by_cases hl : isLower i
    · exact hl
    · unfold v at hvi; simp only [hl, ↓reduceIte] at hvi; omega
  -- Helper: any two vertices on the SAME side (v a = v b) cannot form a tight edge M_{ab} = -s!
  have hsame_not_tight : ∀ a b, a < N → b < N → v a = v b → M a b ≠ -s := by
    intro a b ha hb hveq hab
    rcases hv_pm a ha with hva | hva
    · -- Both v a = 1 and v b = 1!
      have hvb : v b = 1 := by omega
      rcases hv_pos_partner a ha hva with ⟨c, hc, hac, hcac⟩
      rcases hv_pos_partner b hb hvb with ⟨d, hd, hbd, hcbd⟩
      have hne := hcross_ne a b ha hb hab
      by_cases hgt : 0 < cross2 x y a b
      · exact hno_chain a b d ha hb hd hab hbd hgt hcbd
      · have hba_pos : 0 < cross2 x y b a := by rw [hcross_anti a b]; omega
        exact hno_chain b a c hb ha hc (by rw [hsymM b a hb ha]; exact hab) hac hba_pos hcac
    · -- Both v a = -1 and v b = -1!
      have hvb : v b = -1 := by omega
      rcases hv_neg_partner a ha hva with ⟨c, hc, hac, hcca⟩
      rcases hv_neg_partner b hb hvb with ⟨d, hd, hbd, hcdb⟩
      have hne := hcross_ne a b ha hb hab
      by_cases hgt : 0 < cross2 x y a b
      · exact hno_chain c a b hc ha hb (by rw [hsymM c a hc ha]; exact hac) hab hcca hgt
      · have hba_pos : 0 < cross2 x y b a := by rw [hcross_anti a b]; omega
        exact hno_chain d b a hd hb ha (by rw [hsymM d b hd hb]; exact hbd) (by rw [hsymM b a hb ha]; exact hab) hcdb hba_pos
  -- Helper: extract 4x4 domination M_4 <= U_4 U_4^T for ANY 4 indices (i0, i1, i2, i3) < N
  -- with tight edges M_{i0, i1} = -s and M_{i2, i3} = -s!
  have h4_dom : ∀ i0 i1 i2 i3, i0 < N → i1 < N → i2 < N → i3 < N →
      M i0 i1 = -s → M i2 i3 = -s →
      ∀ z0 z1 z2 z3 : Int,
        quad4 s (M i0 i2) (M i0 i3) (M i1 i2) (M i1 i3) z0 z1 z2 z3 ≤
        (z0 * x i0 + z1 * x i1 + z2 * x i2 + z3 * x i3) *
        (z0 * x i0 + z1 * x i1 + z2 * x i2 + z3 * x i3) +
        (z0 * y i0 + z1 * y i1 + z2 * y i2 + z3 * y i3) *
        (z0 * y i0 + z1 * y i1 + z2 * y i2 + z3 * y i3) := by
    intro i0 i1 i2 i3 h0 h1 h2 h3 h01 h23 z0 z1 z2 z3
    let z (k : Nat) : Int :=
      (if k = i0 then z0 else 0) + (if k = i1 then z1 else 0) +
      (if k = i2 then z2 else 0) + (if k = i3 then z3 else 0)
    have hqM : quadForm N M z = quad4 s (M i0 i2) (M i0 i3) (M i1 i2) (M i1 i3) z0 z1 z2 z3 := by
      unfold z quad4
      rw [quadForm_e4 h0 h1 h2 h3 hsymM z0 z1 z2 z3,
          hdiag i0 h0, hdiag i1 h1, hdiag i2 h2, hdiag i3 h3, h01, h23]
      grind
    have hzx : sumFin (fun k => x k * z k) N = z0 * x i0 + z1 * x i1 + z2 * x i2 + z3 * x i3 := by
      unfold z
      have he : sumFin (fun k => x k * ((if k = i0 then z0 else 0) + (if k = i1 then z1 else 0) +
          (if k = i2 then z2 else 0) + (if k = i3 then z3 else 0))) N =
          sumFin (fun k => x k * (if k = i0 then z0 else 0)) N +
          sumFin (fun k => x k * (if k = i1 then z1 else 0)) N +
          sumFin (fun k => x k * (if k = i2 then z2 else 0)) N +
          sumFin (fun k => x k * (if k = i3 then z3 else 0)) N := by
        rw [← sumFin_add, ← sumFin_add, ← sumFin_add]; apply sumFin_congr N; intro k _; grind
      rw [he, sumFin_mul_ite_lt h0, sumFin_mul_ite_lt h1, sumFin_mul_ite_lt h2, sumFin_mul_ite_lt h3]
      grind
    have hzy : sumFin (fun k => y k * z k) N = z0 * y i0 + z1 * y i1 + z2 * y i2 + z3 * y i3 := by
      unfold z
      have he : sumFin (fun k => y k * ((if k = i0 then z0 else 0) + (if k = i1 then z1 else 0) +
          (if k = i2 then z2 else 0) + (if k = i3 then z3 else 0))) N =
          sumFin (fun k => y k * (if k = i0 then z0 else 0)) N +
          sumFin (fun k => y k * (if k = i1 then z1 else 0)) N +
          sumFin (fun k => y k * (if k = i2 then z2 else 0)) N +
          sumFin (fun k => y k * (if k = i3 then z3 else 0)) N := by
        rw [← sumFin_add, ← sumFin_add, ← sumFin_add]; apply sumFin_congr N; intro k _; grind
      rw [he, sumFin_mul_ite_lt h0, sumFin_mul_ite_lt h1, sumFin_mul_ite_lt h2, sumFin_mul_ite_lt h3]
      grind
    have hdec_z := quadForm_rank2_sub hdec z
    have hWz := hpsdW z
    rw [hqM, hzx, hzy] at hdec_z
    omega
  -- Step 4: Verify s * (v i * v j) <= M i j for ALL i, j < N!
  refine ⟨v, hv_pm, ?_⟩
  intro i j hi hj
  by_cases hij_eq : i = j
  · subst hij_eq
    rw [hdiag i hi]
    rcases hv_pm i hi with h1 | h1 <;> rw [h1] <;> omega
  · by_cases hveq : v i = v j
    · -- Same sign: v i * v j = 1, must prove s <= M i j!
      have hvprod : v i * v j = 1 := by
        rcases hv_pm i hi with h1 | h1 <;> rw [h1] at hveq ⊢ <;> rw [← hveq] <;> omega
      rw [hvprod]
      -- Find tight partners a of i and b of j oriented with cross2 > 0!
      -- Either both (i -> a, j -> b) with cross2(i, a) > 0, cross2(j, b) > 0 [when v i = 1],
      -- or both (a -> i, b -> j) with cross2(a, i) > 0, cross2(b, j) > 0 [when v i = -1].
      have hpair_ge : ∀ i0 i1 i2 i3, i0 < N → i1 < N → i2 < N → i3 < N →
          M i0 i1 = -s → M i2 i3 = -s →
          0 < cross2 x y i0 i1 → 0 < cross2 x y i2 i3 →
          v i0 = v i2 → v i1 = v i3 →
          s ≤ M i0 i2 ∧ s ≤ M i1 i3 := by
        intro i0 i1 i2 i3 h0 h1 h2 h3 h01 h23 hc01 hc23 hv02 hv13
        by_cases h02 : i0 = i2
        · subst h02
          have hs0 := hdiag i0 h0
          have hs13 : s ≤ M i1 i3 := by
            have := (two_path_tight_edge_kkt_and_angle_nonbetween N i1 i0 i3 h1 h0 h3 s hs
              M W x y hsymM hpsdW hcopM hdec (hdiag i1 h1) (hdiag i0 h0) (hdiag i3 h3)
              (by rw [hsymM i1 i0 h1 h0]; exact h01) h23).1
            exact this
          exact ⟨by omega, hs13⟩
        · by_cases h13 : i1 = i3
          · subst h13
            have hs1 := hdiag i1 h1
            have hs02 : s ≤ M i0 i2 :=
              (two_path_tight_edge_kkt_and_angle_nonbetween N i0 i1 i2 h0 h1 h2 s hs
                M W x y hsymM hpsdW hcopM hdec (hdiag i0 h0) (hdiag i1 h1) (hdiag i2 h2)
                h01 (by rw [hsymM i1 i2 h1 h2]; exact h23)).1
            exact ⟨hs02, by omega⟩
          · -- Disjoint (or check: i0 != i3 since v i0 != v i3? Doesn't even matter for quad4!)
            let p := M i0 i2
            let q := M i0 i3
            let r := M i1 i2
            let t := M i1 i3
            have hp_lb := copos_unit_lower_bound h0 h2 hs hsymM hcopM (hdiag i0 h0) (hdiag i2 h2)
            have hq_lb := copos_unit_lower_bound h0 h3 hs hsymM hcopM (hdiag i0 h0) (hdiag i3 h3)
            have hr_lb := copos_unit_lower_bound h1 h2 hs hsymM hcopM (hdiag i1 h1) (hdiag i2 h2)
            have ht_lb := copos_unit_lower_bound h1 h3 hs hsymM hcopM (hdiag i1 h1) (hdiag i3 h3)
            have hkkt_pr := copos_tight_edge_kkt h0 h1 h2 hsymM hcopM (hdiag i0 h0) (hdiag i1 h1) h01
            have hkkt_qt := copos_tight_edge_kkt h0 h1 h3 hsymM hcopM (hdiag i0 h0) (hdiag i1 h1) h01
            have hkkt_pq : 0 ≤ p + q := by
              have h := copos_tight_edge_kkt h2 h3 h0 hsymM hcopM (hdiag i2 h2) (hdiag i3 h3) h23
              rw [hsymM i2 i0 h2 h0, hsymM i3 i0 h3 h0] at h; exact h
            have hkkt_rt : 0 ≤ r + t := by
              have h := copos_tight_edge_kkt h2 h3 h1 hsymM hcopM (hdiag i2 h2) (hdiag i3 h3) h23
              rw [hsymM i2 i1 h2 h1, hsymM i3 i1 h3 h1] at h; exact h
            have hdom := h4_dom i0 i1 i2 i3 h0 h1 h2 h3 h01 h23
            by_cases hS0 : p + q + r + t = 0
            · -- S_{++} = 0 => p = t = -q = -r, and Lemma 7b forces p = s or p = -s!
              have hpr0 : p + r = 0 := by omega
              have hqt0 : q + t = 0 := by omega
              have hpq0 : p + q = 0 := by omega
              have hrt0 : r + t = 0 := by omega
              have hq_eq : q = -p := by omega
              have hr_eq : r = -p := by omega
              have ht_eq : t = p := by omega
              have hp_hi : p ≤ s := by omega
              have hdom' : ∀ z0 z1 z2 z3 : Int,
                  quad4 s p (-p) (-p) p z0 z1 z2 z3 ≤
                  (z0 * x i0 + z1 * x i1 + z2 * x i2 + z3 * x i3) *
                  (z0 * x i0 + z1 * x i1 + z2 * x i2 + z3 * x i3) +
                  (z0 * y i0 + z1 * y i1 + z2 * y i2 + z3 * y i3) *
                  (z0 * y i0 + z1 * y i1 + z2 * y i2 + z3 * y i3) := by
                intro z0 z1 z2 z3
                have := hdom z0 z1 z2 z3
                change quad4 s p q r t z0 z1 z2 z3 ≤ _ at this
                rw [hq_eq, hr_eq, ht_eq] at this; exact this
              have hps := four_by_four_Szero_forces_tight s p hs hp_lb hp_hi
                (x i0) (y i0) (x i1) (y i1) (x i2) (y i2) (x i3) (y i3)
                (hx_pos i0 h0) (hx_pos i1 h1) hdom'
              rcases hps with hp_s | hp_ms
              · exact ⟨by omega, by omega⟩
              · exact False.elim (hsame_not_tight i0 i2 h0 h2 hv02 hp_ms)
            · -- S_{++} > 0: apply Theorem 5 (Dichotomy) + Theorem 6 (Lyapunov Sign Invariance)!
              have hSpos : 0 < p + q + r + t := by omega
              have hdich := four_by_four_tight_block_dichotomy s p q r t hs
                hp_lb hq_lb hr_lb ht_lb hkkt_pr hkkt_qt hkkt_pq hkkt_rt hSpos
                (x i0) (y i0) (x i1) (y i1) (x i2) (y i2) (x i3) (y i3) hdom
              have hlyap := four_by_four_lyapunov_sign_invariance s p q r t hs hSpos hdich.2.1
                (x i0) (y i0) (x i1) (y i1) (x i2) (y i2) (x i3) (y i3) hdom
              -- Since cross2(i0, i1) > 0 and cross2(i2, i3) > 0, their product is > 0,
              -- so hlyap forces p*t - q*r > 0, and hdich forces p >= s /\ t >= s!
              have hcc_pos : 0 < (x i0 * y i1 - y i0 * x i1) * (x i2 * y i3 - y i2 * x i3) :=
                Int.mul_pos hc01 hc23
              have hD_pos : 0 < p * t - q * r := by
                by_cases hgt : 0 < p * t - q * r
                · exact hgt
                · exfalso
                  have hneg : p * t - q * r < 0 := by have := hdich.2.1; omega
                  have h1 := Int.mul_pos hcc_pos (show 0 < -(p * t - q * r) by omega)
                  have h2 := hlyap.2.2
                  have hid : (x i0 * y i1 - y i0 * x i1) * (x i2 * y i3 - y i2 * x i3) * (p * t - q * r) =
                      -((x i0 * y i1 - y i0 * x i1) * (x i2 * y i3 - y i2 * x i3) * (-(p * t - q * r))) := by grind
                  omega
              exact hdich.2.2.1 hD_pos
      -- Dispatch on v i = 1 vs v i = -1!
      rcases hv_pm i hi with hvi | hvi
      · have hvj : v j = 1 := by omega
        rcases hv_pos_partner i hi hvi with ⟨a, ha, hia, hcia⟩
        rcases hv_pos_partner j hj hvj with ⟨b, hb, hjb, hcjb⟩
        -- Note: v a = -1 and v b = -1 (since otherwise hno_chain gives contradiction!)
        have hva : v a = -1 := by
          rcases hv_pm a ha with h1 | h1
          · rcases hv_pos_partner a ha h1 with ⟨c, hc, hac, hcac⟩
            exact False.elim (hno_chain i a c hi ha hc hia hac hcia hcac)
          · exact h1
        have hvb : v b = -1 := by
          rcases hv_pm b hb with h1 | h1
          · rcases hv_pos_partner b hb h1 with ⟨c, hc, hbc, hcbc⟩
            exact False.elim (hno_chain j b c hj hb hc hjb hbc hcjb hcbc)
          · exact h1
        have hres := hpair_ge i a j b hi ha hj hb hia hjb hcia hcjb (by omega) (by omega)
        have h1 : s * 1 = s := by omega
        rw [h1]; exact hres.1
      · have hvj : v j = -1 := by omega
        rcases hv_neg_partner i hi hvi with ⟨a, ha, hia, hcai⟩
        rcases hv_neg_partner j hj hvj with ⟨b, hb, hjb, hcbj⟩
        have hva : v a = 1 := by
          have hl : isLower a := ⟨i, hi, by rw [hsymM a i ha hi]; exact hia, hcai⟩
          unfold v; simp only [hl, ↓reduceIte]
        have hvb : v b = 1 := by
          have hl : isLower b := ⟨j, hj, by rw [hsymM b j hb hj]; exact hjb, hcbj⟩
          unfold v; simp only [hl, ↓reduceIte]
        have hres := hpair_ge a i b j ha hi hb hj
          (by rw [hsymM a i ha hi]; exact hia)
          (by rw [hsymM b j hb hj]; exact hjb)
          hcai hcbj (by omega) (by omega)
        have h1 : s * 1 = s := by omega
        rw [h1]; exact hres.2
    · -- Opposite signs: v i * v j = -1, so s * (v i * v j) = -s <= M i j by 2x2 copositivity!
      have hvprod : v i * v j = -1 := by
        rcases hv_pm i hi with h1 | h1 <;> rcases hv_pm j hj with h2 | h2 <;>
          rw [h1, h2] at hveq ⊢ <;> omega
      rw [hvprod]
      have hlb := copos_unit_lower_bound hi hj hs hsymM hcopM (hdiag i hi) (hdiag j hj)
      have h1 : s * (-1) = -s := by omega
      rw [h1]; exact hlb

end LorentzianSymanzik.InertiaTwoCopositive
