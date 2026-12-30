/-
  LorentzianSymanzik.Basic
  ====================
  Zero-dependency exact algebraic foundations for the Axler determinant-free
  4D mass-shell / Positive Grassmannian / Bloch 5-term / Yang-Mills RG gap
  investigation in Lean 4 (v4.37.1).

  Design principles:
  - ZERO determinants anywhere in the foundation.
  - Exact universal algebra over Int, Frac (unreduced exact rationals with den > 0),
    and ZGauss (Gaussian integers Z[i], scaled by arbitrary positive denominators).
  - Standard Lean 4 core axioms only (zero `sorry`, zero `native_decide`).
-/

namespace LorentzianSymanzik

--------------------------------------------------------------------------------
-- 1. Core Int Positivity & Cauchy-Schwarz Lemmas
--------------------------------------------------------------------------------

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have h := Int.mul_nonneg hnx hnx
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h
    exact h

theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact Int.mul_pos h h
  · have hnx : 0 < -x := by omega
    have hp := Int.mul_pos hnx hnx
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hp
    exact hp

theorem int_sq_eq_zero_iff (x : Int) : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact hx
    · have hp := int_sq_pos_of_ne_zero hx
      omega
  · intro h; subst h; rfl

theorem int_sum_two_sq_nonneg (a b : Int) : 0 ≤ a * a + b * b := by
  have h1 := int_sq_nonneg a
  have h2 := int_sq_nonneg b
  omega

theorem int_sum_two_sq_eq_zero_iff (a b : Int) : a * a + b * b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h1 := int_sq_nonneg a
    have h2 := int_sq_nonneg b
    have ea : a * a = 0 := by omega
    have eb : b * b = 0 := by omega
    exact ⟨(int_sq_eq_zero_iff a).mp ea, (int_sq_eq_zero_iff b).mp eb⟩
  · rintro ⟨ha, hb⟩; subst ha; subst hb; rfl

theorem int_cauchy_schwarz_3 (a1 a2 a3 b1 b2 b3 : Int) :
    (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * b1 + a2 * b2 + a3 * b3) ≤
    (a1 * a1 + a2 * a2 + a3 * a3) * (b1 * b1 + b2 * b2 + b3 * b3) := by
  have h12 := int_sq_nonneg (a1 * b2 - a2 * b1)
  have h13 := int_sq_nonneg (a1 * b3 - a3 * b1)
  have h23 := int_sq_nonneg (a2 * b3 - a3 * b2)
  have hid :
      (a1 * a1 + a2 * a2 + a3 * a3) * (b1 * b1 + b2 * b2 + b3 * b3) -
      (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * b1 + a2 * b2 + a3 * b3) =
      (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) +
      (a1 * b3 - a3 * b1) * (a1 * b3 - a3 * b1) +
      (a2 * b3 - a3 * b2) * (a2 * b3 - a3 * b2) := by
    grind
  omega

/-- Key Axler quadratic-form non-negativity without determinants:
    if a > 0, m > 0, and a * m >= c * c, then a*x^2 - 2*c*x*y + m*y^2 >= 0 for all x, y. -/
theorem int_quad2_nonneg (a m c x y : Int) (ha : 0 < a) (hdisc : c * c ≤ a * m) :
    0 ≤ a * x * x - 2 * c * x * y + m * y * y := by
  have hsq := int_sq_nonneg (a * x - c * y)
  have hy2 := int_sq_nonneg y
  have hrem : 0 ≤ (a * m - c * c) * (y * y) := Int.mul_nonneg (by omega) hy2
  have hid :
      a * (a * x * x - 2 * c * x * y + m * y * y) =
      (a * x - c * y) * (a * x - c * y) + (a * m - c * c) * (y * y) := by
    grind
  have hprod : 0 ≤ a * (a * x * x - 2 * c * x * y + m * y * y) := by omega
  by_cases hneg : a * x * x - 2 * c * x * y + m * y * y < 0
  · have hlt : a * (a * x * x - 2 * c * x * y + m * y * y) < 0 := by
      have hp := Int.mul_pos ha (show 0 < -(a * x * x - 2 * c * x * y + m * y * y) by omega)
      rw [Int.mul_neg] at hp
      omega
    omega
  · omega

--------------------------------------------------------------------------------
-- 2. Exact Unreduced Rationals (Frac) — Fast, GCD-Free Ordered Field
--------------------------------------------------------------------------------

structure Frac where
  num : Int
  den : Int
  den_pos : 0 < den

namespace Frac

def ofInt (n : Int) : Frac := ⟨n, 1, by omega⟩
def zero : Frac := ofInt 0
def one : Frac := ofInt 1

def eqv (x y : Frac) : Prop := x.num * y.den = y.num * x.den
def le (x y : Frac) : Prop := x.num * y.den ≤ y.num * x.den
def lt (x y : Frac) : Prop := x.num * y.den < y.num * x.den

def add (x y : Frac) : Frac :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩

def neg (x : Frac) : Frac := ⟨-x.num, x.den, x.den_pos⟩

def sub (x y : Frac) : Frac := add x (neg y)

def mul (x y : Frac) : Frac :=
  ⟨x.num * y.num, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩

def inv (x : Frac) (hx : x.num ≠ 0) : Frac :=
  if h : 0 < x.num then
    ⟨x.den, x.num, h⟩
  else
    ⟨-x.den, -x.num, by omega⟩

def div (x y : Frac) (hy : y.num ≠ 0) : Frac := mul x (inv y hy)

instance : Add Frac := ⟨add⟩
instance : Sub Frac := ⟨sub⟩
instance : Neg Frac := ⟨neg⟩
instance : Mul Frac := ⟨mul⟩
instance : Zero Frac := ⟨zero⟩
instance : One Frac := ⟨one⟩

@[simp] theorem zero_num : (0 : Frac).num = 0 := rfl
@[simp] theorem zero_den : (0 : Frac).den = 1 := rfl
@[simp] theorem one_num : (1 : Frac).num = 1 := rfl
@[simp] theorem one_den : (1 : Frac).den = 1 := rfl
@[simp] theorem frac_zero_num : Frac.zero.num = 0 := rfl
@[simp] theorem frac_zero_den : Frac.zero.den = 1 := rfl
@[simp] theorem frac_one_num : Frac.one.num = 1 := rfl
@[simp] theorem frac_one_den : Frac.one.den = 1 := rfl
@[simp] theorem ofInt_num (n : Int) : (ofInt n).num = n := rfl
@[simp] theorem ofInt_den (n : Int) : (ofInt n).den = 1 := rfl
@[simp] theorem add_num (x y : Frac) : (x + y).num = x.num * y.den + y.num * x.den := rfl
@[simp] theorem add_den (x y : Frac) : (x + y).den = x.den * y.den := rfl
@[simp] theorem neg_num (x : Frac) : (-x).num = -x.num := rfl
@[simp] theorem neg_den (x : Frac) : (-x).den = x.den := rfl
@[simp] theorem sub_num (x y : Frac) : (x - y).num = x.num * y.den - y.num * x.den := by
  show x.num * y.den + (-y.num) * x.den = _; grind
@[simp] theorem sub_den (x y : Frac) : (x - y).den = x.den * y.den := rfl
@[simp] theorem mul_num (x y : Frac) : (x * y).num = x.num * y.num := rfl
@[simp] theorem mul_den (x y : Frac) : (x * y).den = x.den * y.den := rfl
@[simp] theorem inv_pos_num (x : Frac) (hx : x.num ≠ 0) (hp : 0 < x.num) :
    (inv x hx).num = x.den := by unfold inv; simp [hp]
@[simp] theorem inv_pos_den (x : Frac) (hx : x.num ≠ 0) (hp : 0 < x.num) :
    (inv x hx).den = x.num := by unfold inv; simp [hp]
@[simp] theorem div_pos_num (x y : Frac) (hy : y.num ≠ 0) (hp : 0 < y.num) :
    (div x y hy).num = x.num * y.den := by unfold div mul; simp [inv_pos_num y hy hp]
@[simp] theorem div_pos_den (x y : Frac) (hy : y.num ≠ 0) (hp : 0 < y.num) :
    (div x y hy).den = x.den * y.num := by unfold div mul; simp [inv_pos_den y hy hp]

theorem eqv_refl (x : Frac) : eqv x x := rfl
theorem eqv_symm {x y : Frac} (h : eqv x y) : eqv y x := h.symm

theorem eqv_trans {x y z : Frac} (h1 : eqv x y) (h2 : eqv y z) : eqv x z := by
  unfold eqv at h1 h2 ⊢
  have h : (x.num * z.den - z.num * x.den) * y.den = 0 := by
    have : (x.num * z.den - z.num * x.den) * y.den =
        (x.num * y.den) * z.den - (y.num * z.den) * x.den +
        (y.num * x.den - x.num * y.den) * z.den +
        (y.num * z.den - z.num * y.den) * x.den := by grind
    grind
  have hne : y.den ≠ 0 := by have := y.den_pos; omega
  have h0 : x.num * z.den - z.num * x.den = 0 := by
    cases Int.mul_eq_zero.mp h with
    | inl hl => exact hl
    | inr hr => exact absurd hr hne
  omega

theorem le_refl (x : Frac) : le x x := Int.le_refl _

theorem le_trans {x y z : Frac} (h1 : le x y) (h2 : le y z) : le x z := by
  unfold le at h1 h2 ⊢
  have hp1 : (x.num * y.den) * z.den ≤ (y.num * x.den) * z.den :=
    Int.mul_le_mul_of_nonneg_right h1 (by have := z.den_pos; omega)
  have hp2 : (y.num * z.den) * x.den ≤ (z.num * y.den) * x.den :=
    Int.mul_le_mul_of_nonneg_right h2 (by have := x.den_pos; omega)
  have hmul : (x.num * z.den) * y.den ≤ (z.num * x.den) * y.den := by
    have e1 : (x.num * z.den) * y.den = (x.num * y.den) * z.den := by grind
    have e2 : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by grind
    have e3 : (z.num * y.den) * x.den = (z.num * x.den) * y.den := by grind
    omega
  by_cases hgt : z.num * x.den < x.num * z.den
  · have := Int.mul_lt_mul_of_pos_right hgt y.den_pos
    omega
  · omega

theorem lt_of_lt_of_le {x y z : Frac} (h1 : lt x y) (h2 : le y z) : lt x z := by
  unfold lt at h1 ⊢
  unfold le at h2
  have hp1 : (x.num * y.den) * z.den < (y.num * x.den) * z.den :=
    Int.mul_lt_mul_of_pos_right h1 z.den_pos
  have hp2 : (y.num * z.den) * x.den ≤ (z.num * y.den) * x.den :=
    Int.mul_le_mul_of_nonneg_right h2 (by have := x.den_pos; omega)
  have hmul : (x.num * z.den) * y.den < (z.num * x.den) * y.den := by
    have e1 : (x.num * z.den) * y.den = (x.num * y.den) * z.den := by grind
    have e2 : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by grind
    have e3 : (z.num * y.den) * x.den = (z.num * x.den) * y.den := by grind
    omega
  by_cases hge : z.num * x.den ≤ x.num * z.den
  · have := Int.mul_le_mul_of_nonneg_right hge (show 0 ≤ y.den by have := y.den_pos; omega)
    omega
  · omega

theorem lt_iff_pos_sub {x y : Frac} : lt x y ↔ 0 < (y - x).num := by
  unfold lt; simp only [sub_num]; omega

theorem zero_lt_iff {x : Frac} : lt zero x ↔ 0 < x.num := by
  unfold lt; simp only [frac_zero_num, frac_zero_den]; omega

theorem zero_le_iff {x : Frac} : le zero x ↔ 0 ≤ x.num := by
  unfold le; simp only [frac_zero_num, frac_zero_den]; omega

theorem mul_le_mul_of_nonneg_left {a x y : Frac} (ha : le zero a) (hxy : le x y) :
    le (a * x) (a * y) := by
  have ha0 : 0 ≤ a.num := zero_le_iff.mp ha
  unfold le at hxy ⊢
  simp only [mul_num, mul_den]
  have h1 : (a.num * a.den) * (x.num * y.den) ≤ (a.num * a.den) * (y.num * x.den) :=
    Int.mul_le_mul_of_nonneg_left hxy (Int.mul_nonneg ha0 (by have := a.den_pos; omega))
  have e1 : (a.num * x.num) * (a.den * y.den) = (a.num * a.den) * (x.num * y.den) := by grind
  have e2 : (a.num * y.num) * (a.den * x.den) = (a.num * a.den) * (y.num * x.den) := by grind
  omega

theorem mul_le_mul_of_nonneg_right {a x y : Frac} (ha : le zero a) (hxy : le x y) :
    le (x * a) (y * a) := by
  have h := mul_le_mul_of_nonneg_left ha hxy
  unfold le at h ⊢
  simp only [mul_num, mul_den] at h ⊢
  have e1 : (x.num * a.num) * (y.den * a.den) = (a.num * x.num) * (a.den * y.den) := by grind
  have e2 : (y.num * a.num) * (x.den * a.den) = (a.num * y.num) * (a.den * x.den) := by grind
  omega

theorem add_le_add {a b c d : Frac} (h1 : le a b) (h2 : le c d) : le (a + c) (b + d) := by
  unfold le at h1 h2 ⊢
  simp only [add_num, add_den]
  have p1 : (a.num * b.den) * (c.den * d.den) ≤ (b.num * a.den) * (c.den * d.den) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (by have := c.den_pos; omega) (by have := d.den_pos; omega))
  have p2 : (c.num * d.den) * (a.den * b.den) ≤ (d.num * c.den) * (a.den * b.den) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (by have := a.den_pos; omega) (by have := b.den_pos; omega))
  have e1 : (a.num * c.den + c.num * a.den) * (b.den * d.den) =
      (a.num * b.den) * (c.den * d.den) + (c.num * d.den) * (a.den * b.den) := by grind
  have e2 : (b.num * d.den + d.num * b.den) * (a.den * c.den) =
      (b.num * a.den) * (c.den * d.den) + (d.num * c.den) * (a.den * b.den) := by grind
  omega

/-- Bernoulli product inequality over Frac:
    for a list of leakages eta_k in [0, 1], Prod(1 - eta_k) >= 1 - Sum(eta_k). -/
def prodOneMinus : List Frac → Frac
  | [] => one
  | e :: es => (one - e) * prodOneMinus es

def sumList : List Frac → Frac
  | [] => zero
  | e :: es => e + sumList es

theorem prodOneMinus_nonneg : ∀ (es : List Frac),
    (∀ e ∈ es, le zero e ∧ le e one) → le zero (prodOneMinus es)
  | [], _ => by unfold prodOneMinus le; simp only [frac_zero_num, frac_zero_den, frac_one_num, frac_one_den]; omega
  | e :: es, h => by
    have he : le zero e ∧ le e one := h e (List.mem_cons_self ..)
    have hes : le zero (prodOneMinus es) :=
      prodOneMinus_nonneg es (fun x hx => h x (List.mem_cons_of_mem e hx))
    unfold prodOneMinus
    have h1e : le zero (one - e) := by
      have hle := he.2
      unfold le at hle ⊢
      simp only [sub_num, sub_den, frac_zero_num, frac_zero_den, frac_one_num, frac_one_den] at hle ⊢
      omega
    unfold le
    simp only [mul_num, mul_den, frac_zero_num, frac_zero_den]
    have hmul' : 0 ≤ (one - e).num * (prodOneMinus es).num :=
      Int.mul_nonneg (zero_le_iff.mp h1e) (zero_le_iff.mp hes)
    omega

theorem bernoulli_prod_ge_one_minus_sum : ∀ (es : List Frac),
    (∀ e ∈ es, le zero e ∧ le e one) →
    le (one - sumList es) (prodOneMinus es)
  | [], _ => by
    unfold prodOneMinus sumList le
    simp only [sub_num, sub_den, frac_zero_num, frac_zero_den, frac_one_num, frac_one_den]
    omega
  | e :: es, h => by
    have he := h e (List.mem_cons_self ..)
    have hih := bernoulli_prod_ge_one_minus_sum es (fun x hx => h x (List.mem_cons_of_mem e hx))
    have h1e : le zero (one - e) := by
      have hle := he.2
      unfold le at hle ⊢
      simp only [sub_num, sub_den, frac_zero_num, frac_zero_den, frac_one_num, frac_one_den] at hle ⊢
      omega
    have hstep : le ((one - e) * (one - sumList es)) ((one - e) * prodOneMinus es) :=
      mul_le_mul_of_nonneg_left h1e hih
    have hsum_nonneg : le zero (sumList es) := by
      clear hih hstep h1e he
      induction es with
      | nil => unfold sumList le; simp only [frac_zero_num, frac_zero_den]; omega
      | cons x xs ih =>
        have hx := (h x (List.mem_cons_of_mem e (List.mem_cons_self ..))).1
        have hxs := ih (fun y hy => by
          cases hy with
          | head => exact h e (List.mem_cons_self ..)
          | tail _ ht => exact h y (List.mem_cons_of_mem e (List.mem_cons_of_mem x ht)))
        unfold sumList
        have hadd := add_le_add hx hxs
        unfold le at hadd ⊢
        simp only [add_num, add_den, frac_zero_num, frac_zero_den] at hadd ⊢
        omega
    -- (1 - e)(1 - S) = (1 - (e + S)) + e*S >= 1 - (e + S) since e >= 0 and S >= 0!
    have hge : le (one - (e + sumList es)) ((one - e) * (one - sumList es)) := by
      have he0 : 0 ≤ e.num := zero_le_iff.mp he.1
      have hs0 : 0 ≤ (sumList es).num := zero_le_iff.mp hsum_nonneg
      have hes0 : 0 ≤ e.num * (sumList es).num := Int.mul_nonneg he0 hs0
      unfold le
      simp only [sub_num, sub_den, add_num, add_den, mul_num, mul_den, frac_one_num, frac_one_den]
      have hid :
          ((1 * e.den - e.num * 1) * (1 * (sumList es).den - (sumList es).num * 1)) * (1 * (e.den * (sumList es).den)) -
          (1 * (e.den * (sumList es).den) - (e.num * (sumList es).den + (sumList es).num * e.den) * 1) * ((1 * e.den) * (1 * (sumList es).den)) =
          (e.num * (sumList es).num) * (e.den * (sumList es).den) := by
        grind
      have hpos : 0 ≤ (e.num * (sumList es).num) * (e.den * (sumList es).den) :=
        Int.mul_nonneg hes0 (Int.mul_nonneg (by have := e.den_pos; omega) (by have := (sumList es).den_pos; omega))
      omega
    exact le_trans hge hstep

end Frac

--------------------------------------------------------------------------------
-- 3. Exact 2D Real & Gaussian-Integer Vectors and Operators (NO DETERMINANTS!)
--------------------------------------------------------------------------------

structure Vec2 where
  x : Int
  y : Int
  deriving DecidableEq, Repr

namespace Vec2
def zero : Vec2 := ⟨0, 0⟩
def add (u v : Vec2) : Vec2 := ⟨u.x + v.x, u.y + v.y⟩
def neg (u : Vec2) : Vec2 := ⟨-u.x, -u.y⟩
def smul (c : Int) (u : Vec2) : Vec2 := ⟨c * u.x, c * u.y⟩
def dot (u v : Vec2) : Int := u.x * v.x + u.y * v.y
def normSq (u : Vec2) : Int := u.x * u.x + u.y * u.y

theorem normSq_nonneg (u : Vec2) : 0 ≤ u.normSq :=
  int_sum_two_sq_nonneg u.x u.y

theorem normSq_pos_of_ne_zero {u : Vec2} (hu : u ≠ zero) : 0 < u.normSq := by
  have hge := normSq_nonneg u
  by_cases hz : u.normSq = 0
  · exfalso
    have ⟨hx, hy⟩ := (int_sum_two_sq_eq_zero_iff u.x u.y).mp hz
    cases u; simp only at hx hy; subst hx; subst hy; exact hu rfl
  · omega
end Vec2

/-- 2x2 real linear operator T = [[a, b], [c, d]] — strictly operator algebra, no det! -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

namespace Mat2
def zero : Mat2 := ⟨0, 0, 0, 0⟩
def one : Mat2 := ⟨1, 0, 0, 1⟩
def add (A B : Mat2) : Mat2 := ⟨A.a + B.a, A.b + B.b, A.c + B.c, A.d + B.d⟩
def neg (A : Mat2) : Mat2 := ⟨-A.a, -A.b, -A.c, -A.d⟩
def sub (A B : Mat2) : Mat2 := add A (neg B)
def smul (s : Int) (A : Mat2) : Mat2 := ⟨s * A.a, s * A.b, s * A.c, s * A.d⟩
def transpose (A : Mat2) : Mat2 := ⟨A.a, A.c, A.b, A.d⟩
def trace (A : Mat2) : Int := A.a + A.d
def mul (A B : Mat2) : Mat2 :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d,
   A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩
def mulVec (A : Mat2) (v : Vec2) : Vec2 := ⟨A.a * v.x + A.b * v.y, A.c * v.x + A.d * v.y⟩
def comm (A B : Mat2) : Mat2 := sub (mul A B) (mul B A)
def anticomm (A B : Mat2) : Mat2 := add (mul A B) (mul B A)

instance : Add Mat2 := ⟨add⟩
instance : Sub Mat2 := ⟨sub⟩
instance : Neg Mat2 := ⟨neg⟩
instance : Mul Mat2 := ⟨mul⟩
instance : Zero Mat2 := ⟨zero⟩
instance : One Mat2 := ⟨one⟩

@[simp] theorem zero_a : (0 : Mat2).a = 0 := rfl
@[simp] theorem zero_b : (0 : Mat2).b = 0 := rfl
@[simp] theorem zero_c : (0 : Mat2).c = 0 := rfl
@[simp] theorem zero_d : (0 : Mat2).d = 0 := rfl
@[simp] theorem add_a (A B : Mat2) : (A + B).a = A.a + B.a := rfl
@[simp] theorem add_b (A B : Mat2) : (A + B).b = A.b + B.b := rfl
@[simp] theorem add_c (A B : Mat2) : (A + B).c = A.c + B.c := rfl
@[simp] theorem add_d (A B : Mat2) : (A + B).d = A.d + B.d := rfl
@[simp] theorem neg_a (A : Mat2) : (-A).a = -A.a := rfl
@[simp] theorem neg_b (A : Mat2) : (-A).b = -A.b := rfl
@[simp] theorem neg_c (A : Mat2) : (-A).c = -A.c := rfl
@[simp] theorem neg_d (A : Mat2) : (-A).d = -A.d := rfl
@[simp] theorem sub_a (A B : Mat2) : (A - B).a = A.a - B.a := by show A.a + -B.a = _; omega
@[simp] theorem sub_b (A B : Mat2) : (A - B).b = A.b - B.b := by show A.b + -B.b = _; omega
@[simp] theorem sub_c (A B : Mat2) : (A - B).c = A.c - B.c := by show A.c + -B.c = _; omega
@[simp] theorem sub_d (A B : Mat2) : (A - B).d = A.d - B.d := by show A.d + -B.d = _; omega
@[simp] theorem mul_a (A B : Mat2) : (A * B).a = A.a * B.a + A.b * B.c := rfl
@[simp] theorem mul_b (A B : Mat2) : (A * B).b = A.a * B.b + A.b * B.d := rfl
@[simp] theorem mul_c (A B : Mat2) : (A * B).c = A.c * B.a + A.d * B.c := rfl
@[simp] theorem mul_d (A B : Mat2) : (A * B).d = A.c * B.b + A.d * B.d := rfl

theorem ext {A B : Mat2} (ha : A.a = B.a) (hb : A.b = B.b) (hc : A.c = B.c) (hd : A.d = B.d) :
    A = B := by cases A; cases B; simp only at ha hb hc hd; subst ha; subst hb; subst hc; subst hd; rfl
end Mat2

/-- Exact Gaussian integers Z[i]. -/
structure ZGauss where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace ZGauss
def zero : ZGauss := ⟨0, 0⟩
def one : ZGauss := ⟨1, 0⟩
def iUnit : ZGauss := ⟨0, 1⟩
def ofInt (n : Int) : ZGauss := ⟨n, 0⟩
def add (a b : ZGauss) : ZGauss := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : ZGauss) : ZGauss := ⟨-a.re, -a.im⟩
def sub (a b : ZGauss) : ZGauss := ⟨a.re - b.re, a.im - b.im⟩
def conj (a : ZGauss) : ZGauss := ⟨a.re, -a.im⟩
def mul (a b : ZGauss) : ZGauss := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def smul (c : Int) (a : ZGauss) : ZGauss := ⟨c * a.re, c * a.im⟩
def normSq (a : ZGauss) : Int := a.re * a.re + a.im * a.im

instance : Add ZGauss := ⟨add⟩
instance : Sub ZGauss := ⟨sub⟩
instance : Neg ZGauss := ⟨neg⟩
instance : Mul ZGauss := ⟨mul⟩
instance : Zero ZGauss := ⟨zero⟩
instance : One ZGauss := ⟨one⟩

@[simp] theorem zero_re : (0 : ZGauss).re = 0 := rfl
@[simp] theorem zero_im : (0 : ZGauss).im = 0 := rfl
@[simp] theorem one_re : (1 : ZGauss).re = 1 := rfl
@[simp] theorem one_im : (1 : ZGauss).im = 0 := rfl
@[simp] theorem add_re (a b : ZGauss) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : ZGauss) : (a + b).im = a.im + b.im := rfl
@[simp] theorem sub_re (a b : ZGauss) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : ZGauss) : (a - b).im = a.im - b.im := rfl
@[simp] theorem neg_re (a : ZGauss) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : ZGauss) : (-a).im = -a.im := rfl
@[simp] theorem conj_re (a : ZGauss) : a.conj.re = a.re := rfl
@[simp] theorem conj_im (a : ZGauss) : a.conj.im = -a.im := rfl
@[simp] theorem mul_re (a b : ZGauss) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : ZGauss) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem smul_re (c : Int) (a : ZGauss) : (smul c a).re = c * a.re := rfl
@[simp] theorem smul_im (c : Int) (a : ZGauss) : (smul c a).im = c * a.im := rfl

theorem ext {a b : ZGauss} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; simp only at hre him; subst hre; subst him; rfl

theorem normSq_nonneg (a : ZGauss) : 0 ≤ a.normSq := int_sum_two_sq_nonneg a.re a.im
end ZGauss

structure Vec2G where
  z0 : ZGauss
  z1 : ZGauss
  deriving DecidableEq, Repr

namespace Vec2G
def zero : Vec2G := ⟨ZGauss.zero, ZGauss.zero⟩
def normSq (v : Vec2G) : Int := v.z0.normSq + v.z1.normSq
theorem normSq_nonneg (v : Vec2G) : 0 ≤ v.normSq := by
  unfold normSq; have h0 := v.z0.normSq_nonneg; have h1 := v.z1.normSq_nonneg; omega
end Vec2G

/-- 2x2 matrix over Z[i] (no determinants). -/
structure Mat2G where
  a : ZGauss
  b : ZGauss
  c : ZGauss
  d : ZGauss
  deriving DecidableEq, Repr

namespace Mat2G
def zero : Mat2G := ⟨0, 0, 0, 0⟩
def one : Mat2G := ⟨1, 0, 0, 1⟩
def add (A B : Mat2G) : Mat2G := ⟨A.a + B.a, A.b + B.b, A.c + B.c, A.d + B.d⟩
def sub (A B : Mat2G) : Mat2G := ⟨A.a - B.a, A.b - B.b, A.c - B.c, A.d - B.d⟩
def smulInt (s : Int) (A : Mat2G) : Mat2G :=
  ⟨ZGauss.smul s A.a, ZGauss.smul s A.b, ZGauss.smul s A.c, ZGauss.smul s A.d⟩
def dagger (A : Mat2G) : Mat2G := ⟨A.a.conj, A.c.conj, A.b.conj, A.d.conj⟩
def transpose (A : Mat2G) : Mat2G := ⟨A.a, A.c, A.b, A.d⟩
def trace (A : Mat2G) : ZGauss := A.a + A.d
def mul (A B : Mat2G) : Mat2G :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d,
   A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩
def mulVec (A : Mat2G) (v : Vec2G) : Vec2G :=
  ⟨A.a * v.z0 + A.b * v.z1, A.c * v.z0 + A.d * v.z1⟩

/-- Hermitian inner product <u, v> = u0^* v0 + u1^* v1. -/
def ip (u v : Vec2G) : ZGauss := u.z0.conj * v.z0 + u.z1.conj * v.z1

/-- Quadratic form Re <v, A v> for Hermitian A. -/
def quadRe (A : Mat2G) (v : Vec2G) : Int := (ip v (mulVec A v)).re

instance : Add Mat2G := ⟨add⟩
instance : Sub Mat2G := ⟨sub⟩
instance : Mul Mat2G := ⟨mul⟩
instance : Zero Mat2G := ⟨zero⟩
instance : One Mat2G := ⟨one⟩

@[simp] theorem add_a (A B : Mat2G) : (A + B).a = A.a + B.a := rfl
@[simp] theorem add_b (A B : Mat2G) : (A + B).b = A.b + B.b := rfl
@[simp] theorem add_c (A B : Mat2G) : (A + B).c = A.c + B.c := rfl
@[simp] theorem add_d (A B : Mat2G) : (A + B).d = A.d + B.d := rfl
@[simp] theorem sub_a (A B : Mat2G) : (A - B).a = A.a - B.a := rfl
@[simp] theorem sub_b (A B : Mat2G) : (A - B).b = A.b - B.b := rfl
@[simp] theorem sub_c (A B : Mat2G) : (A - B).c = A.c - B.c := rfl
@[simp] theorem sub_d (A B : Mat2G) : (A - B).d = A.d - B.d := rfl
@[simp] theorem mul_a (A B : Mat2G) : (A * B).a = A.a * B.a + A.b * B.c := rfl
@[simp] theorem mul_b (A B : Mat2G) : (A * B).b = A.a * B.b + A.b * B.d := rfl
@[simp] theorem mul_c (A B : Mat2G) : (A * B).c = A.c * B.a + A.d * B.c := rfl
@[simp] theorem mul_d (A B : Mat2G) : (A * B).d = A.c * B.b + A.d * B.d := rfl
@[simp] theorem dagger_a (A : Mat2G) : A.dagger.a = A.a.conj := rfl
@[simp] theorem dagger_b (A : Mat2G) : A.dagger.b = A.c.conj := rfl
@[simp] theorem dagger_c (A : Mat2G) : A.dagger.c = A.b.conj := rfl
@[simp] theorem dagger_d (A : Mat2G) : A.dagger.d = A.d.conj := rfl
@[simp] theorem transpose_a (A : Mat2G) : A.transpose.a = A.a := rfl
@[simp] theorem transpose_b (A : Mat2G) : A.transpose.b = A.c := rfl
@[simp] theorem transpose_c (A : Mat2G) : A.transpose.c = A.b := rfl
@[simp] theorem transpose_d (A : Mat2G) : A.transpose.d = A.d := rfl
@[simp] theorem trace_eq (A : Mat2G) : A.trace = A.a + A.d := rfl
@[simp] theorem smulInt_a (s : Int) (A : Mat2G) : (smulInt s A).a = ZGauss.smul s A.a := rfl
@[simp] theorem smulInt_b (s : Int) (A : Mat2G) : (smulInt s A).b = ZGauss.smul s A.b := rfl
@[simp] theorem smulInt_c (s : Int) (A : Mat2G) : (smulInt s A).c = ZGauss.smul s A.c := rfl
@[simp] theorem smulInt_d (s : Int) (A : Mat2G) : (smulInt s A).d = ZGauss.smul s A.d := rfl

theorem ext {A B : Mat2G} (ha : A.a = B.a) (hb : A.b = B.b) (hc : A.c = B.c) (hd : A.d = B.d) :
    A = B := by cases A; cases B; simp only at ha hb hc hd; subst ha; subst hb; subst hc; subst hd; rfl
end Mat2G

--------------------------------------------------------------------------------
-- 4. Exact 4D Vectors & Matrices (for Gr_{>0}(2,4) & IMS Localization)
--------------------------------------------------------------------------------

structure Vec4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq, Repr

namespace Vec4
def zero : Vec4 := ⟨0, 0, 0, 0⟩
def get (v : Vec4) (i : Fin 4) : Int :=
  match i with
  | ⟨0, _⟩ => v.x0
  | ⟨1, _⟩ => v.x1
  | ⟨2, _⟩ => v.x2
  | ⟨3, _⟩ => v.x3
def linComb (a : Int) (u : Vec4) (b : Int) (v : Vec4) : Vec4 :=
  ⟨a * u.x0 + b * v.x0, a * u.x1 + b * v.x1, a * u.x2 + b * v.x2, a * u.x3 + b * v.x3⟩
def dot (u v : Vec4) : Int :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3
end Vec4

structure Mat4 where
  r0 : Vec4
  r1 : Vec4
  r2 : Vec4
  r3 : Vec4
  deriving DecidableEq, Repr

namespace Mat4
def zero : Mat4 := ⟨Vec4.zero, Vec4.zero, Vec4.zero, Vec4.zero⟩
def one : Mat4 := ⟨⟨1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩⟩
def add (A B : Mat4) : Mat4 :=
  ⟨⟨A.r0.x0+B.r0.x0, A.r0.x1+B.r0.x1, A.r0.x2+B.r0.x2, A.r0.x3+B.r0.x3⟩,
   ⟨A.r1.x0+B.r1.x0, A.r1.x1+B.r1.x1, A.r1.x2+B.r1.x2, A.r1.x3+B.r1.x3⟩,
   ⟨A.r2.x0+B.r2.x0, A.r2.x1+B.r2.x1, A.r2.x2+B.r2.x2, A.r2.x3+B.r2.x3⟩,
   ⟨A.r3.x0+B.r3.x0, A.r3.x1+B.r3.x1, A.r3.x2+B.r3.x2, A.r3.x3+B.r3.x3⟩⟩
def neg (A : Mat4) : Mat4 :=
  ⟨⟨-A.r0.x0, -A.r0.x1, -A.r0.x2, -A.r0.x3⟩,
   ⟨-A.r1.x0, -A.r1.x1, -A.r1.x2, -A.r1.x3⟩,
   ⟨-A.r2.x0, -A.r2.x1, -A.r2.x2, -A.r2.x3⟩,
   ⟨-A.r3.x0, -A.r3.x1, -A.r3.x2, -A.r3.x3⟩⟩
def sub (A B : Mat4) : Mat4 := add A (neg B)
def smul (s : Int) (A : Mat4) : Mat4 :=
  ⟨⟨s*A.r0.x0, s*A.r0.x1, s*A.r0.x2, s*A.r0.x3⟩,
   ⟨s*A.r1.x0, s*A.r1.x1, s*A.r1.x2, s*A.r1.x3⟩,
   ⟨s*A.r2.x0, s*A.r2.x1, s*A.r2.x2, s*A.r2.x3⟩,
   ⟨s*A.r3.x0, s*A.r3.x1, s*A.r3.x2, s*A.r3.x3⟩⟩
def transpose (A : Mat4) : Mat4 :=
  ⟨⟨A.r0.x0, A.r1.x0, A.r2.x0, A.r3.x0⟩,
   ⟨A.r0.x1, A.r1.x1, A.r2.x1, A.r3.x1⟩,
   ⟨A.r0.x2, A.r1.x2, A.r2.x2, A.r3.x2⟩,
   ⟨A.r0.x3, A.r1.x3, A.r2.x3, A.r3.x3⟩⟩
def mul (A B : Mat4) : Mat4 :=
  let Bt := B.transpose
  ⟨⟨A.r0.dot Bt.r0, A.r0.dot Bt.r1, A.r0.dot Bt.r2, A.r0.dot Bt.r3⟩,
   ⟨A.r1.dot Bt.r0, A.r1.dot Bt.r1, A.r1.dot Bt.r2, A.r1.dot Bt.r3⟩,
   ⟨A.r2.dot Bt.r0, A.r2.dot Bt.r1, A.r2.dot Bt.r2, A.r2.dot Bt.r3⟩,
   ⟨A.r3.dot Bt.r0, A.r3.dot Bt.r1, A.r3.dot Bt.r2, A.r3.dot Bt.r3⟩⟩
def comm (A B : Mat4) : Mat4 := sub (mul A B) (mul B A)

instance : Add Mat4 := ⟨add⟩
instance : Sub Mat4 := ⟨sub⟩
instance : Neg Mat4 := ⟨neg⟩
instance : Mul Mat4 := ⟨mul⟩
instance : Zero Mat4 := ⟨zero⟩
instance : One Mat4 := ⟨one⟩
end Mat4

end LorentzianSymanzik
