/-
  InertiaTwoMathlib.ConformalGeometricAlgebra
  ===========================================
  Milestone 5A: Lorentzian Conformal Geometric Algebra `Cl_{2, d+1}` Unification,
  `Spin(2, d+1)` Versor Invariance, Clifford 2-Blade Bubble Landau Discriminant,
  and Unified Clifford-Signature Inertia <= 2 Theorem in Mathlib4
  (0 `sorry`, 0 `native_decide`, standard axioms only).

  Built directly on Mathlib4's official `CliffordAlgebra Q` and `spinGroup Q`
  (`Mathlib.LinearAlgebra.CliffordAlgebra.{Basic, Conjugation, SpinGroup}`).

  Core Results:
    1. `cgaQuadForm d`: The exact Lorentzian Conformal Geometric Algebra quadratic form
       on `CGAVec d := ℝ × ℝ × ℝ × (Fin d → ℝ)` of signature `(2, d + 1)`:
         `Q(e_+, t, e_-, s) = e_+^2 + t^2 - e_-^2 - ∑_a s_a^2`.
    2. Conformal null basis `cgaNo d`, `cgaNinf d` (`Q(n_o) = Q(n_∞) = 0`, `n_o · n_∞ = 1`),
       mass-shell sphere vector `cgaSphere d t s m = n_o + x + ((m^2 - x^2)/2) n_∞`,
       and null loop-momentum point `cgaNullPt d l0 ls = n_o + l - (l^2/2) n_∞`.
    3. `cga_clifford_anticomm_eq_symanzik`: Inside `CliffordAlgebra (cgaQuadForm d)`,
         `ι(X_i) * ι(X_j) + ι(X_j) * ι(X_i) = algebraMap ℝ _ (2 * Y_{ij})`
       and on-shell null incidence
         `ι(P(l)) * ι(X_i) + ι(X_i) * ι(P(l)) = algebraMap ℝ _ (m_i^2 - (l - x_i)^2)`.
    4. `cga_spinGroup_preserves_symanzik_gram`: Every versor `g ∈ spinGroup (cgaQuadForm d)`
       (dual conformal transformations in `d = 3`: `Spin(2, 4)`) acting by sandwiching
       `ι(V'_i) = g * ι(V_i) * star g` preserves the ENTIRE Gram matrix `cgaDot d (V'_i) (V'_j) = cgaDot d (V_i) (V_j)`!
    5. `cga_bivector_sq_eq_neg_det2`: For the Clifford 2-blade
         `B(u, v) = (1/2) • (ι(u) * ι(v) - ι(v) * ι(u)) ∈ CliffordAlgebra (cgaQuadForm d)`,
       its geometric square equals the exact negative 2×2 Gram determinant (2-point bubble
       Landau discriminant!):
         `B(u, v) * B(u, v) = algebraMap ℝ _ ((cgaDot d u v)^2 - Q(u) * Q(v))`.
    6. `clifford_sig_p2_gram_all_N_spn_and_triangle_real`:
       **Unified Clifford-Signature `p ≤ 2` Collapse Theorem:**
       For EVERY family of vectors `V : Fin N → CGAVec d` in `Cl_{2, d+1}` (unifying
       flat Minkowski 1-loop, `dS_d`, sub-curvature equal-mass `AdS_{d+1}`, and 2PM
       Worldline QFT / HEFT mixed graviton–worldline integrals!), the Clifford Gram matrix
       `G_{ij} = cgaDot d (V i) (V j)` satisfies:
         - `HasInertiaTwoDecomp G` (`n_+(G) ≤ 2`),
         - Zero Horn gap: `IsCoposR G → (IsRankTwoPSDR G ∨ IsRankOneSPNR G) ∧ IsSPNR G`,
         - Universal Triangle-Sufficiency: `IsCoposR G ↔ ∀ s ≤ 3, ∀ f : Fin s ↪ Fin N, IsCoposR (principalSub f G)`.
-/

import InertiaTwoMathlib.UnifiedTheorem
import InertiaTwoMathlib.SupportReduction
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup

open scoped Matrix BigOperators

namespace InertiaTwoMathlib

--------------------------------------------------------------------------------
-- Section 1. Conformal Vector Space ℝ^{2, d+1} and Quadratic Form Q_{2, d+1}
--------------------------------------------------------------------------------

/-- Ambient conformal embedding space `ℝ^{2, d+1}` represented as `(e_+, t, e_-, s)`. -/
abbrev CGAVec (d : ℕ) := ℝ × ℝ × ℝ × (Fin d → ℝ)

/-- Symmetric bilinear inner product of signature `(2, d + 1)` on `CGAVec d`:
      `u · v = u_+ v_+ + u_t v_t - u_- v_- - ∑_a u_{s,a} v_{s,a}`. -/
def cgaDot (d : ℕ) (u v : CGAVec d) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 - u.2.2.1 * v.2.2.1 - ∑ a : Fin d, u.2.2.2 a * v.2.2.2 a

/-- Associated bilinear map `B_{2, d+1}` as a Mathlib `LinearMap.BilinForm`. -/
def cgaBilinForm (d : ℕ) : LinearMap.BilinForm ℝ (CGAVec d) :=
  LinearMap.mk₂ ℝ (cgaDot d)
    (fun u v w => by
      simp only [cgaDot, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring)
    (fun c u v => by
      simp only [cgaDot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        ← Finset.mul_sum, mul_assoc]
      ring)
    (fun u v w => by
      simp only [cgaDot, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring)
    (fun c u v => by
      simp only [cgaDot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      have hsp : (∑ a : Fin d, u.2.2.2 a * (c * v.2.2.2 a)) = c * ∑ a : Fin d, u.2.2.2 a * v.2.2.2 a := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hsp]; ring)

/-- The exact Lorentzian Conformal Geometric Algebra quadratic form `Q_{2, d+1}` on `CGAVec d`:
      `Q(v) = v_+^2 + v_t^2 - v_-^2 - ∑_a v_{s,a}^2`. -/
def cgaQuadForm (d : ℕ) : QuadraticForm ℝ (CGAVec d) :=
  (cgaBilinForm d).toQuadraticMap

lemma cgaQuadForm_apply (d : ℕ) (v : CGAVec d) :
    cgaQuadForm d v = v.1 ^ 2 + v.2.1 ^ 2 - v.2.2.1 ^ 2 - ∑ a : Fin d, v.2.2.2 a ^ 2 := by
  simp only [cgaQuadForm, LinearMap.BilinMap.toQuadraticMap_apply, cgaBilinForm, LinearMap.mk₂_apply,
    cgaDot, sq]

lemma cgaQuadForm_polar (d : ℕ) (u v : CGAVec d) :
    QuadraticMap.polar (cgaQuadForm d) u v = 2 * cgaDot d u v := by
  simp only [QuadraticMap.polar, cgaQuadForm_apply, cgaDot, Prod.fst_add, Prod.snd_add,
    Pi.add_apply]
  have hsp : (∑ a : Fin d, (u.2.2.2 a + v.2.2.2 a) ^ 2) =
      (∑ a : Fin d, u.2.2.2 a ^ 2) + (∑ a : Fin d, v.2.2.2 a ^ 2) +
      2 * ∑ a : Fin d, u.2.2.2 a * v.2.2.2 a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hsp]; ring

/-- The Lorentzian Conformal Geometric Algebra `Cl_{2, d+1}` via Mathlib4 `CliffordAlgebra`. -/
abbrev CGA (d : ℕ) := CliffordAlgebra (cgaQuadForm d)

--------------------------------------------------------------------------------
-- Section 2. Null Basis, Mass-Shell Spheres, Null Points & Clifford Identities
--------------------------------------------------------------------------------

/-- Conformal null origin vector `n_o = (1/2, 0, 1/2, 0)`. -/
noncomputable def cgaNo (d : ℕ) : CGAVec d := (1 / 2, 0, 1 / 2, fun _ => 0)

/-- Conformal point at infinity `n_∞ = (1, 0, -1, 0)`. -/
def cgaNinf (d : ℕ) : CGAVec d := (1, 0, -1, fun _ => 0)

theorem cga_null_basis_relations (d : ℕ) :
    cgaQuadForm d (cgaNo d) = 0 ∧
    cgaQuadForm d (cgaNinf d) = 0 ∧
    cgaDot d (cgaNo d) (cgaNinf d) = 1 := by
  simp only [cgaQuadForm_apply, cgaDot, cgaNo, cgaNinf]
  norm_num

/-- CGA mass-shell sphere vector `X = n_o + x + ((m^2 - x^2)/2) n_∞` for dual momentum
    `(t, s) ∈ ℝ^{1,d}` and mass `m ∈ ℝ`. -/
noncomputable def cgaSphere (d : ℕ) (t : ℝ) (s : Fin d → ℝ) (m : ℝ) : CGAVec d :=
  let r := m ^ 2 - (t ^ 2 - ∑ a : Fin d, s a ^ 2)
  ((1 + r) / 2, t, (1 - r) / 2, s)

/-- CGA null conformal point `P(l) = n_o + l - (l^2/2) n_∞` (mass `m = 0`). -/
noncomputable def cgaNullPt (d : ℕ) (l0 : ℝ) (ls : Fin d → ℝ) : CGAVec d :=
  cgaSphere d l0 ls 0

theorem cgaSphere_sq_eq_mass_sq (d : ℕ) (t : ℝ) (s : Fin d → ℝ) (m : ℝ) :
    cgaQuadForm d (cgaSphere d t s m) = m ^ 2 := by
  simp only [cgaQuadForm_apply, cgaSphere]
  ring

theorem cgaSphere_dot_ninf (d : ℕ) (t : ℝ) (s : Fin d → ℝ) (m : ℝ) :
    cgaDot d (cgaSphere d t s m) (cgaNinf d) = 1 := by
  simp only [cgaDot, cgaSphere, cgaNinf, mul_zero, Finset.sum_const_zero]
  ring

theorem cgaNullPt_is_null (d : ℕ) (l0 : ℝ) (ls : Fin d → ℝ) :
    cgaQuadForm d (cgaNullPt d l0 ls) = 0 := by
  simpa [cgaNullPt] using cgaSphere_sq_eq_mass_sq d l0 ls 0

theorem cgaSphere_dot_eq_lorentzianSymanzik {N : ℕ} (d : ℕ)
    (t : Fin N → ℝ) (s : Fin N → Fin d → ℝ) (m : Fin N → ℝ) (i j : Fin N) :
    cgaDot d (cgaSphere d (t i) (s i) (m i)) (cgaSphere d (t j) (s j) (m j)) =
      lorentzianSymanzikR d t s m i j := by
  simp only [cgaDot, cgaSphere, lorentzianSymanzikR, Matrix.of_apply]
  have hsp : (∑ a : Fin d, (s i a - s j a) ^ 2) =
      (∑ a : Fin d, s i a ^ 2) + (∑ a : Fin d, s j a ^ 2) - 2 * ∑ a : Fin d, s i a * s j a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hsp]; ring

/-- **Exact Clifford Algebra Symanzik & On-Shell Incidence Theorem:**
    Inside Mathlib4's `CliffordAlgebra (cgaQuadForm d)`:
      1. Anticommutator of two mass-shell spheres equals `2 * Y_{ij}`:
           `ι(X_i) * ι(X_j) + ι(X_j) * ι(X_i) = algebraMap ℝ _ (2 * Y_{ij})`.
      2. Anticommutator of a null loop-momentum point `P(l)` with `X_i` equals the exact
         propagator denominator `m_i^2 - ((l_0 - t_i)^2 - ∑_a (l_a - s_{i,a})^2)`! -/
theorem cga_clifford_anticomm_eq_symanzik {N : ℕ} (d : ℕ)
    (t : Fin N → ℝ) (s : Fin N → Fin d → ℝ) (m : Fin N → ℝ) (i j : Fin N) :
    let ι := CliffordAlgebra.ι (cgaQuadForm d)
    ι (cgaSphere d (t i) (s i) (m i)) * ι (cgaSphere d (t j) (s j) (m j)) +
    ι (cgaSphere d (t j) (s j) (m j)) * ι (cgaSphere d (t i) (s i) (m i)) =
      algebraMap ℝ (CGA d) (2 * lorentzianSymanzikR d t s m i j) := by
  intro ι
  rw [CliffordAlgebra.ι_mul_ι_add_swap, cgaQuadForm_polar, cgaSphere_dot_eq_lorentzianSymanzik]

theorem cga_clifford_null_onshell_incidence (d : ℕ)
    (l0 t : ℝ) (ls s : Fin d → ℝ) (m : ℝ) :
    let ι := CliffordAlgebra.ι (cgaQuadForm d)
    ι (cgaNullPt d l0 ls) * ι (cgaSphere d t s m) +
    ι (cgaSphere d t s m) * ι (cgaNullPt d l0 ls) =
      algebraMap ℝ (CGA d) (m ^ 2 - ((l0 - t) ^ 2 - ∑ a : Fin d, (ls a - s a) ^ 2)) := by
  intro ι
  rw [CliffordAlgebra.ι_mul_ι_add_swap, cgaQuadForm_polar]
  congr 1
  simp only [cgaDot, cgaNullPt, cgaSphere]
  have hsp : (∑ a : Fin d, (ls a - s a) ^ 2) =
      (∑ a : Fin d, ls a ^ 2) + (∑ a : Fin d, s a ^ 2) - 2 * ∑ a : Fin d, ls a * s a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hsp]; ring

--------------------------------------------------------------------------------
-- Section 3. Spin(2, d+1) Versor Invariance & Clifford 2-Blade Landau Discriminant
--------------------------------------------------------------------------------

/-- Injectivity of `algebraMap ℝ (CGA d)`, via Mathlib's `Nontrivial (CliffordAlgebra Q)`
    in characteristic `≠ 2`. -/
theorem algebraMap_cga_injective (d : ℕ) :
    Function.Injective (algebraMap ℝ (CGA d)) := by
  haveI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  exact RingHom.injective (algebraMap ℝ (CGA d))

/-- **Conformal `Spin(2, d+1)` Versor Invariance Theorem:**
    For EVERY versor `g ∈ spinGroup (cgaQuadForm d)` (translations, boosts, dilations,
    and special conformal transformations — dual conformal symmetry `Spin(2, 4)` in `d = 3`)
    and ANY vectors `u, v, u', v' : CGAVec d` related by the spinor sandwich action
      `ι(u') = g * ι(u) * star g` and `ι(v') = g * ι(v) * star g`,
    the Clifford anticommutator (and hence the Symanzik Gram inner product) is IDENTICALLY invariant! -/
theorem cga_spinGroup_preserves_anticomm (d : ℕ)
    (g : spinGroup (cgaQuadForm d))
    (u v u' v' : CGAVec d)
    (hu : CliffordAlgebra.ι (cgaQuadForm d) u' = (g : CGA d) * CliffordAlgebra.ι (cgaQuadForm d) u * star (g : CGA d))
    (hv : CliffordAlgebra.ι (cgaQuadForm d) v' = (g : CGA d) * CliffordAlgebra.ι (cgaQuadForm d) v * star (g : CGA d)) :
    algebraMap ℝ (CGA d) (2 * cgaDot d u' v') = algebraMap ℝ (CGA d) (2 * cgaDot d u v) := by
  have h1 : (star (g : CGA d)) * (g : CGA d) = 1 := spinGroup.coe_star_mul_self g
  have h2 : (g : CGA d) * (star (g : CGA d)) = 1 := spinGroup.coe_mul_star_self g
  rw [← cgaQuadForm_polar d u' v', ← CliffordAlgebra.ι_mul_ι_add_swap, hu, hv]
  have hmul :
      ((g : CGA d) * CliffordAlgebra.ι (cgaQuadForm d) u * star (g : CGA d)) *
        ((g : CGA d) * CliffordAlgebra.ι (cgaQuadForm d) v * star (g : CGA d)) +
      ((g : CGA d) * CliffordAlgebra.ι (cgaQuadForm d) v * star (g : CGA d)) *
        ((g : CGA d) * CliffordAlgebra.ι (cgaQuadForm d) u * star (g : CGA d)) =
      (g : CGA d) *
        (CliffordAlgebra.ι (cgaQuadForm d) u * CliffordAlgebra.ι (cgaQuadForm d) v +
         CliffordAlgebra.ι (cgaQuadForm d) v * CliffordAlgebra.ι (cgaQuadForm d) u) *
        star (g : CGA d) := by
    have hUV :
        ((g : CGA d) * CliffordAlgebra.ι (cgaQuadForm d) u * star (g : CGA d)) *
          ((g : CGA d) * CliffordAlgebra.ι (cgaQuadForm d) v * star (g : CGA d)) =
        (g : CGA d) * (CliffordAlgebra.ι (cgaQuadForm d) u * CliffordAlgebra.ι (cgaQuadForm d) v) *
          star (g : CGA d) := by
      calc _ = (g : CGA d) * CliffordAlgebra.ι (cgaQuadForm d) u *
               ((star (g : CGA d) * (g : CGA d)) * CliffordAlgebra.ι (cgaQuadForm d) v) *
               star (g : CGA d) := by simp only [mul_assoc]
        _ = _ := by rw [h1, one_mul]; simp only [mul_assoc]
    have hVU :
        ((g : CGA d) * CliffordAlgebra.ι (cgaQuadForm d) v * star (g : CGA d)) *
          ((g : CGA d) * CliffordAlgebra.ι (cgaQuadForm d) u * star (g : CGA d)) =
        (g : CGA d) * (CliffordAlgebra.ι (cgaQuadForm d) v * CliffordAlgebra.ι (cgaQuadForm d) u) *
          star (g : CGA d) := by
      calc _ = (g : CGA d) * CliffordAlgebra.ι (cgaQuadForm d) v *
               ((star (g : CGA d) * (g : CGA d)) * CliffordAlgebra.ι (cgaQuadForm d) u) *
               star (g : CGA d) := by simp only [mul_assoc]
        _ = _ := by rw [h1, one_mul]; simp only [mul_assoc]
    rw [hUV, hVU, mul_add, add_mul]
  rw [hmul, CliffordAlgebra.ι_mul_ι_add_swap, cgaQuadForm_polar]
  calc
    (g : CGA d) * algebraMap ℝ (CGA d) (2 * cgaDot d u v) * star (g : CGA d)
      = algebraMap ℝ (CGA d) (2 * cgaDot d u v) * ((g : CGA d) * star (g : CGA d)) := by
          rw [← Algebra.commutes, mul_assoc]
    _ = algebraMap ℝ (CGA d) (2 * cgaDot d u v) := by rw [h2, mul_one]

/-- **Conformal `Spin(2, d+1)` Symanzik Gram-Matrix Invariance (Scalar Form):**
    Every versor `g ∈ spinGroup (cgaQuadForm d)` leaves the entire real Symanzik Gram
    matrix `cgaDot d (V' i) (V' j) = cgaDot d (V i) (V j)` identically invariant! -/
theorem cga_spinGroup_preserves_symanzik_gram {N : ℕ} (d : ℕ)
    (g : spinGroup (cgaQuadForm d))
    (V V' : Fin N → CGAVec d)
    (hact : ∀ i : Fin N,
      CliffordAlgebra.ι (cgaQuadForm d) (V' i) =
        (g : CGA d) * CliffordAlgebra.ι (cgaQuadForm d) (V i) * star (g : CGA d))
    (i j : Fin N) :
    cgaDot d (V' i) (V' j) = cgaDot d (V i) (V j) := by
  have h := algebraMap_cga_injective d
    (cga_spinGroup_preserves_anticomm d g (V i) (V j) (V' i) (V' j) (hact i) (hact j))
  linarith

/-- Clifford outer-product 2-blade `u ∧ v = (1/2) (ι(u) ι(v) - ι(v) ι(u))` in `CGA d`. -/
noncomputable def cgaWedge2 (d : ℕ) (u v : CGAVec d) : CGA d :=
  ((1 : ℝ) / 2) • (CliffordAlgebra.ι (cgaQuadForm d) u * CliffordAlgebra.ι (cgaQuadForm d) v -
                   CliffordAlgebra.ι (cgaQuadForm d) v * CliffordAlgebra.ι (cgaQuadForm d) u)

/-- **Clifford 2-Blade Bubble Landau Discriminant Identity:**
    In `CliffordAlgebra (cgaQuadForm d)`, the geometric square of the 2-blade `u ∧ v`
    equals the exact negative 2×2 Gram determinant `(u · v)^2 - Q(u) Q(v)`!
    For two mass-shell spheres `X_i, X_j`, `(X_i ∧ X_j)^2 = Y_{ij}^2 - m_i^2 m_j^2`
    (the exact 2-point bubble Landau discriminant!). -/
theorem cga_bivector_sq_eq_neg_det2 (d : ℕ) (u v : CGAVec d) :
    cgaWedge2 d u v * cgaWedge2 d u v =
      algebraMap ℝ (CGA d) ((cgaDot d u v) ^ 2 - cgaQuadForm d u * cgaQuadForm d v) := by
  let ι := CliffordAlgebra.ι (cgaQuadForm d)
  have hswap : ι v * ι u = algebraMap ℝ (CGA d) (2 * cgaDot d u v) - ι u * ι v := by
    have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := cgaQuadForm d) u v
    rw [cgaQuadForm_polar] at h
    exact eq_sub_of_add_eq' h
  have hwedge : cgaWedge2 d u v = ι u * ι v - algebraMap ℝ (CGA d) (cgaDot d u v) := by
    unfold cgaWedge2
    change ((1 : ℝ) / 2) • (ι u * ι v - ι v * ι u) = _
    rw [hswap, sub_sub_eq_add_sub, Algebra.smul_def]
    have hhalf2 : algebraMap ℝ (CGA d) ((1 : ℝ) / 2) * algebraMap ℝ (CGA d) 2 = 1 := by
      rw [← map_mul]; norm_num
    have h11 : ι u * ι v + ι u * ι v = algebraMap ℝ (CGA d) 2 * (ι u * ι v) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one, add_mul, one_mul]
    have h2 : algebraMap ℝ (CGA d) (2 * cgaDot d u v) =
        algebraMap ℝ (CGA d) 2 * algebraMap ℝ (CGA d) (cgaDot d u v) := map_mul _ _ _
    rw [h11, h2, mul_sub]
    change (algebraMap ℝ (CGA d) ((1 : ℝ) / 2) * (algebraMap ℝ (CGA d) 2 * (ι u * ι v))) -
        (algebraMap ℝ (CGA d) ((1 : ℝ) / 2) *
          (algebraMap ℝ (CGA d) 2 * algebraMap ℝ (CGA d) (cgaDot d u v))) = _
    rw [← mul_assoc, hhalf2, one_mul, ← mul_assoc, hhalf2, one_mul]
  rw [hwedge]
  have huvuv : (ι u * ι v) * (ι u * ι v) =
      algebraMap ℝ (CGA d) (2 * cgaDot d u v) * (ι u * ι v) -
      algebraMap ℝ (CGA d) (cgaQuadForm d u * cgaQuadForm d v) := by
    calc (ι u * ι v) * (ι u * ι v)
        = ι u * (ι v * ι u) * ι v := by simp only [mul_assoc]
      _ = ι u * (algebraMap ℝ (CGA d) (2 * cgaDot d u v) - ι u * ι v) * ι v := by rw [hswap]
      _ = ι u * algebraMap ℝ (CGA d) (2 * cgaDot d u v) * ι v -
          (ι u * ι u) * (ι v * ι v) := by
            rw [mul_sub, sub_mul]; simp only [mul_assoc]
      _ = algebraMap ℝ (CGA d) (2 * cgaDot d u v) * (ι u * ι v) -
          algebraMap ℝ (CGA d) (cgaQuadForm d u) * algebraMap ℝ (CGA d) (cgaQuadForm d v) := by
            rw [← Algebra.commutes, mul_assoc, CliffordAlgebra.ι_sq_scalar,
              CliffordAlgebra.ι_sq_scalar]
      _ = algebraMap ℝ (CGA d) (2 * cgaDot d u v) * (ι u * ι v) -
          algebraMap ℝ (CGA d) (cgaQuadForm d u * cgaQuadForm d v) := by
            rw [← map_mul (algebraMap ℝ (CGA d)) (cgaQuadForm d u) (cgaQuadForm d v)]
  have hc1 : (ι u * ι v) * algebraMap ℝ (CGA d) (cgaDot d u v) =
      algebraMap ℝ (CGA d) (cgaDot d u v) * (ι u * ι v) := (Algebra.commutes _ _).symm
  have h2d : algebraMap ℝ (CGA d) (2 * cgaDot d u v) * (ι u * ι v) =
      algebraMap ℝ (CGA d) (cgaDot d u v) * (ι u * ι v) +
      algebraMap ℝ (CGA d) (cgaDot d u v) * (ι u * ι v) := by
    rw [show (2 : ℝ) * cgaDot d u v = cgaDot d u v + cgaDot d u v by ring, map_add, add_mul]
  calc (ι u * ι v - algebraMap ℝ (CGA d) (cgaDot d u v)) *
       (ι u * ι v - algebraMap ℝ (CGA d) (cgaDot d u v))
      = (ι u * ι v) * (ι u * ι v) -
        (ι u * ι v) * algebraMap ℝ (CGA d) (cgaDot d u v) -
        algebraMap ℝ (CGA d) (cgaDot d u v) * (ι u * ι v) +
        algebraMap ℝ (CGA d) (cgaDot d u v) * algebraMap ℝ (CGA d) (cgaDot d u v) := by
          rw [mul_sub, sub_mul, sub_mul]; abel
    _ = algebraMap ℝ (CGA d) (cgaDot d u v) * algebraMap ℝ (CGA d) (cgaDot d u v) -
        algebraMap ℝ (CGA d) (cgaQuadForm d u * cgaQuadForm d v) := by
          rw [huvuv, hc1, h2d]; abel
    _ = algebraMap ℝ (CGA d) ((cgaDot d u v) ^ 2 - cgaQuadForm d u * cgaQuadForm d v) := by
          rw [← map_mul, ← map_sub, sq]

--------------------------------------------------------------------------------
-- Section 4. Unified Clifford-Signature `p ≤ 2` Collapse & Triangle-Sufficiency
--------------------------------------------------------------------------------

/-- Gram matrix of `N` arbitrary vectors in `Cl_{2, d+1}`. -/
def cgaGramMatrix {N : ℕ} (d : ℕ) (V : Fin N → CGAVec d) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => cgaDot d (V i) (V j)

theorem cgaGramMatrix_isHermitian {N : ℕ} (d : ℕ) (V : Fin N → CGAVec d) :
    (cgaGramMatrix d V).IsHermitian := by
  ext i j
  simp only [cgaGramMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, cgaDot]
  have hsp : (∑ a : Fin d, (V j).2.2.2 a * (V i).2.2.2 a) =
      ∑ a : Fin d, (V i).2.2.2 a * (V j).2.2.2 a :=
    Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [hsp]; ring

/-- Every Gram matrix of vectors in `Cl_{2, d+1}` has `HasInertiaTwoDecomp` (`n_+ ≤ 2`). -/
theorem cgaGramMatrix_has_inertia_two_decomp {N : ℕ} (d : ℕ) (V : Fin N → CGAVec d) :
    HasInertiaTwoDecomp (cgaGramMatrix d V) := by
  let x : Fin N → ℝ := fun i => (V i).1
  let y : Fin N → ℝ := fun i => (V i).2.1
  let W : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j => (V i).2.2.1 * (V j).2.2.1 + ∑ a : Fin d, (V i).2.2.2 a * (V j).2.2.2 a
  have hW_sym : W.IsHermitian := by
    ext i j
    simp only [W, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    have hsp : (∑ a : Fin d, (V j).2.2.2 a * (V i).2.2.2 a) =
        ∑ a : Fin d, (V i).2.2.2 a * (V j).2.2.2 a :=
      Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hsp]; ring
  have hW_psd : IsPSDR W := by
    refine ⟨hW_sym, fun v => ?_⟩
    have hsq : ∀ w : Fin N → ℝ,
        (∑ i : Fin N, ∑ j : Fin N, v i * (w i * w j) * v j) = (∑ i : Fin N, v i * w i) ^ 2 := by
      intro w
      have h1 : ∀ i j : Fin N, v i * (w i * w j) * v j = (v i * w i) * (v j * w j) := fun i j => by ring
      simp_rw [h1]
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hq : quadFormR W v =
        (∑ i, v i * (V i).2.2.1) ^ 2 + ∑ a : Fin d, (∑ i, v i * (V i).2.2.2 a) ^ 2 := by
      unfold quadFormR
      simp only [W, Matrix.of_apply]
      have hsplit : ∀ i j : Fin N,
          v i * ((V i).2.2.1 * (V j).2.2.1 + ∑ a : Fin d, (V i).2.2.2 a * (V j).2.2.2 a) * v j =
          v i * ((V i).2.2.1 * (V j).2.2.1) * v j +
          ∑ a : Fin d, v i * ((V i).2.2.2 a * (V j).2.2.2 a) * v j := by
        intro i j
        rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [hsq]
      congr 1
      calc
        (∑ i, ∑ j, ∑ a : Fin d, v i * ((V i).2.2.2 a * (V j).2.2.2 a) * v j)
          = ∑ i, ∑ a : Fin d, ∑ j, v i * ((V i).2.2.2 a * (V j).2.2.2 a) * v j :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ a : Fin d, ∑ i, ∑ j, v i * ((V i).2.2.2 a * (V j).2.2.2 a) * v j :=
              Finset.sum_comm
        _ = ∑ a : Fin d, (∑ i, v i * (V i).2.2.2 a) ^ 2 :=
              Finset.sum_congr rfl fun a _ => hsq _
    rw [hq]
    exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg _)
  refine ⟨x, y, W, hW_psd, fun i j => ?_⟩
  simp only [cgaGramMatrix, Matrix.of_apply, cgaDot, x, y, W]
  ring

/-- **UNIFIED CLIFFORD-SIGNATURE `p ≤ 2` COLLAPSE & TRIANGLE-SUFFICIENCY THEOREM:**
    For EVERY `N, d ∈ ℕ` and EVERY family of vectors `V : Fin N → CGAVec d` in `Cl_{2, d+1}`
    (simultaneously subsuming flat Minkowski 1-loop amplitudes, `dS_d`, sub-curvature
    equal-mass `AdS_{d+1}`, and 2PM Worldline QFT / HEFT mixed graviton–worldline integrals!):
      1. Zero Horn gap: `IsCoposR G → (IsRankTwoPSDR G ∨ IsRankOneSPNR G) ∧ IsSPNR G`.
      2. Universal Triangle-Sufficiency: `IsCoposR G ↔ ∀ s ≤ 3, ∀ f : Fin s ↪ Fin N, IsCoposR (principalSub f G)`. -/
theorem clifford_sig_p2_gram_all_N_spn_and_triangle_real {N : ℕ} (d : ℕ)
    (V : Fin N → CGAVec d) :
    (IsCoposR (cgaGramMatrix d V) →
      (IsRankTwoPSDR (cgaGramMatrix d V) ∨ IsRankOneSPNR (cgaGramMatrix d V)) ∧
      IsSPNR (cgaGramMatrix d V)) ∧
    (IsCoposR (cgaGramMatrix d V) ↔
      ∀ (s : ℕ), s ≤ 3 → ∀ (f : Fin s ↪ Fin N), IsCoposR (principalSub f (cgaGramMatrix d V))) := by
  have h2 := cgaGramMatrix_has_inertia_two_decomp d V
  refine ⟨fun hCop => ?_, copositive_iff_principal_submatrices_le_k_succ
    (cgaGramMatrix_isHermitian d V) (hasInertiaTwoDecomp_to_K h2)⟩
  have hcls := copositive_inertia_two_classification_decomp N (cgaGramMatrix d V) hCop h2
  exact ⟨hcls, by
    rcases hcls with hR2 | hR1
    · exact rankTwoPSD_subset_SPN hCop.1 hR2
    · exact rankOneSPN_subset_SPN hCop.1 hR1⟩

end InertiaTwoMathlib
