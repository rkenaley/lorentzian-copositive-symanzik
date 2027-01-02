/-
  InertiaTwoMathlib.AllLoopParityZero
  ===================================
  Milestone 4D: Universal All-Loop (`L ≥ 2`) Parity-Vanishing Hierarchy in Mathlib4
  (0 `sorry`, 0 `native_decide`, standard axioms only).

  Generalizes `ThreeLoopParityZero.lean` from `L = 3` (degree 4) to EVERY loop order
  `L ≥ 2` (degree `L + 1`):

  Because every `L`-loop Symanzik polynomial `F_G(α)` (in ANY spacetime signature)
  vanishes identically on all vectors `α` supported on at most `L - 1` coordinates:
    1. **Universal Parity-Block Vanishing Theorem (`all_loop_parity_block_vanishing_real`):**
       For ANY parity subset `π : Finset (Fin E)` and half-degree `h : ℕ` with
       `|π| + 2 * h = L + 1` and PSD Gram matrix `G` indexed by distinct degree-`h`
       monomials `MonoBasis E h = { μ : Fin h → Fin E // Monotone μ }`:
       - **Case `h ≥ 2` (every lower parity layer `|π| ≤ L - 3`):**
         Since `|π ∪ image(μ)| ≤ |π| + h = L + 1 - h ≤ L - 1` for EVERY `μ`, the
         ENTIRE PSD Gram matrix vanishes identically (`∀ μ ν, G μ ν = 0`)!
       - **Case `h = 1` (unique surviving quadratic layer `|π| = L - 1`):**
         For EVERY `e ∈ π` and EVERY `ν`, rows and columns indexed by `e` vanish
         identically (`G μ_e ν = 0 ∧ G ν μ_e = 0`), giving a zero-loss reduction
         to `(E - L + 1) × (E - L + 1)` quadratic blocks!

    2. **All-Loop Symanzik `(L - 1)`-Coordinate Vanishing (`all_loop_symanzik_vanishes_on_L_minus_1_coords`):**
       Every `L`-loop Symanzik polynomial (sum of `L`-edge 1-trees `× ∑ m_e^2 α_e` minus
       `(L + 1)`-edge 2-trees) vanishes on every vector `α` supported on `S` with `|S| ≤ L - 1`.
-/

import InertiaTwoMathlib.ThreeLoopParityZero
import Mathlib.Algebra.Polynomial.Roots

open scoped Matrix BigOperators

namespace InertiaTwoMathlib

/-- Distinct degree-`h` monomials in `E` variables, canonically represented by
    monotone functions `Fin h → Fin E`. -/
abbrev MonoBasis (E h : ℕ) := { μ : Fin h → Fin E // Monotone μ }

/-- Evaluation of a monomial `μ : MonoBasis E h` at `α : Fin E → ℝ`. -/
def evalMono {E h : ℕ} (μ : MonoBasis E h) (α : Fin E → ℝ) : ℝ :=
  ∏ r : Fin h, α (μ.1 r)

/-- Evaluation of a single `ℤ_2^E` parity block `(π, G)` of degree `|π| + 2 * h`. -/
def evalParityBlock {E h : ℕ} (π : Finset (Fin E))
    (G : Matrix (MonoBasis E h) (MonoBasis E h) ℝ) (α : Fin E → ℝ) : ℝ :=
  (∏ e ∈ π, α e) *
    (∑ μ : MonoBasis E h, ∑ ν : MonoBasis E h,
      evalMono μ α * G μ ν * evalMono ν α)

/-- Exponent of variable `e` in monomial `μ`. -/
def monoExp {E h : ℕ} (μ : MonoBasis E h) (e : Fin E) : ℕ :=
  (Finset.univ.filter (fun r : Fin h => μ.1 r = e)).card

/-- Kronecker base-`(h + 1)` integer encoding of a degree-`h` monomial. -/
def monoCode {E h : ℕ} (μ : MonoBasis E h) : ℕ :=
  ∑ r : Fin h, (h + 1) ^ (μ.1 r).1

private lemma monoExp_lt {E h : ℕ} (μ : MonoBasis E h) (e : Fin E) :
    monoExp μ e < h + 1 := by
  have hle : monoExp μ e ≤ (Finset.univ : Finset (Fin h)).card := Finset.card_filter_le _ _
  simp only [Finset.card_fin] at hle
  omega

private lemma monoCode_eq_sum_exp {E h : ℕ} (μ : MonoBasis E h) :
    monoCode μ = ∑ e : Fin E, monoExp μ e * (h + 1) ^ e.1 := by
  unfold monoCode monoExp
  rw [← Finset.sum_fiberwise_of_maps_to (g := μ.1) (t := (Finset.univ : Finset (Fin E)))
    (fun r _ => Finset.mem_univ (μ.1 r))]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hconst : ∀ r ∈ Finset.univ.filter (fun r : Fin h => μ.1 r = e),
      (h + 1) ^ (μ.1 r).1 = (h + 1) ^ e.1 := fun r hr => by
    rw [(Finset.mem_filter.mp hr).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

private lemma base_repr_injective {b : ℕ} (hb : 0 < b) :
    ∀ {E : ℕ} {a c : Fin E → ℕ},
      (∀ e, a e < b) → (∀ e, c e < b) →
      (∑ e : Fin E, a e * b ^ e.1) = (∑ e : Fin E, c e * b ^ e.1) → a = c := by
  intro E
  induction E with
  | zero =>
    intro a c _ _ _
    funext e; exact Fin.elim0 e
  | succ E ih =>
    intro a c ha hc hsum
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
    have hpull : ∀ f : Fin (E + 1) → ℕ,
        (∑ i : Fin E, f i.succ * (b * b ^ i.1)) = b * ∑ i : Fin E, f i.succ * b ^ i.1 := fun f => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hpull a, hpull c] at hsum
    have h0 : a 0 = c 0 := by
      have hmod : (a 0 + b * ∑ i : Fin E, a i.succ * b ^ i.1) % b =
          (c 0 + b * ∑ i : Fin E, c i.succ * b ^ i.1) % b := congrArg (· % b) hsum
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hc 0)] at hmod
      exact hmod
    have htail_sum : (∑ i : Fin E, a i.succ * b ^ i.1) = ∑ i : Fin E, c i.succ * b ^ i.1 := by
      rw [h0] at hsum
      have hmul : b * ∑ i : Fin E, a i.succ * b ^ i.1 = b * ∑ i : Fin E, c i.succ * b ^ i.1 := by
        omega
      exact Nat.eq_of_mul_eq_mul_left hb hmul
    have htail : (fun i : Fin E => a i.succ) = (fun i : Fin E => c i.succ) :=
      ih (fun i => ha i.succ) (fun i => hc i.succ) htail_sum
    funext i
    refine Fin.cases h0 (fun j => congrFun htail j) i

private lemma monoExp_injective {E h : ℕ} {μ₁ μ₂ : MonoBasis E h}
    (hexp : ∀ e : Fin E, monoExp μ₁ e = monoExp μ₂ e) : μ₁ = μ₂ := by
  apply Subtype.ext
  by_contra hne
  have hex : ∃ i : ℕ, ∃ hi : i < h, μ₁.1 ⟨i, hi⟩ ≠ μ₂.1 ⟨i, hi⟩ := by
    by_contra hall
    push_neg at hall
    apply hne
    funext r
    exact hall r.1 r.2
  let i0 := Nat.find hex
  obtain ⟨hi0, hne0⟩ := Nat.find_spec hex
  have hprev : ∀ r : Fin h, r.1 < i0 → μ₁.1 r = μ₂.1 r := by
    intro r hr
    by_contra hner
    exact Nat.find_min hex hr ⟨r.2, hner⟩
  -- WLOG `μ₁.1 ⟨i0, hi0⟩ < μ₂.1 ⟨i0, hi0⟩` (by symmetry).
  have hcase : ∀ (a b : MonoBasis E h),
      (∀ e, monoExp a e = monoExp b e) →
      (∀ r : Fin h, r.1 < i0 → a.1 r = b.1 r) →
      a.1 ⟨i0, hi0⟩ < b.1 ⟨i0, hi0⟩ → False := by
    intro a b hab hpr hlt
    let e := a.1 ⟨i0, hi0⟩
    have hssub : Finset.univ.filter (fun r : Fin h => b.1 r = e) ⊂
        Finset.univ.filter (fun r : Fin h => a.1 r = e) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun r hr => ?_, fun heq => ?_⟩
      · have hbr : b.1 r = e := (Finset.mem_filter.mp hr).2
        have hr_lt : r.1 < i0 := by
          by_contra hge
          push_neg at hge
          have hle : (⟨i0, hi0⟩ : Fin h) ≤ r := hge
          have hmono := b.2 hle
          have : e < b.1 r := lt_of_lt_of_le hlt hmono
          rw [hbr] at this
          exact lt_irrefl e this
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, (hpr r hr_lt).trans hbr⟩
      · have hmem : (⟨i0, hi0⟩ : Fin h) ∈ Finset.univ.filter (fun r : Fin h => a.1 r = e) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        rw [← heq] at hmem
        have hbi : b.1 ⟨i0, hi0⟩ = e := (Finset.mem_filter.mp hmem).2
        rw [hbi] at hlt
        exact lt_irrefl e hlt
    have hcard_lt : monoExp b e < monoExp a e := Finset.card_lt_card hssub
    linarith [hab e]
  rcases lt_or_gt_of_ne hne0 with h1 | h2
  · exact hcase μ₁ μ₂ hexp hprev h1
  · exact hcase μ₂ μ₁ (fun e => (hexp e).symm) (fun r hr => (hprev r hr).symm) h2

private lemma monoCode_injective {E h : ℕ} : Function.Injective (monoCode (E := E) (h := h)) := by
  intro μ₁ μ₂ hcode
  rw [monoCode_eq_sum_exp, monoCode_eq_sum_exp] at hcode
  have hexp := base_repr_injective (Nat.succ_pos h) (monoExp_lt μ₁) (monoExp_lt μ₂) hcode
  exact monoExp_injective (fun e => congrFun hexp e)

/-- **Kronecker Monomial-Extraction Lemma:**
    If a real linear combination of degree-`h` monomials `∑ μ, c μ * evalMono μ α`
    vanishes on every strictly positive vector `α` supported on `S`, then `c μ = 0`
    for EVERY `μ : MonoBasis E h` whose variables lie in `S` (`∀ r, μ.1 r ∈ S`)! -/
theorem mono_coeff_zero_of_pos_support_vanish {E h : ℕ}
    (S : Finset (Fin E)) (c : MonoBasis E h → ℝ)
    (hvan : ∀ α : Fin E → ℝ, (∀ e ∈ S, 0 < α e) → (∀ e, e ∉ S → α e = 0) →
      (∑ μ : MonoBasis E h, c μ * evalMono μ α) = 0)
    (μ₀ : MonoBasis E h) (hμ₀ : ∀ r : Fin h, μ₀.1 r ∈ S) :
    c μ₀ = 0 := by
  classical
  -- Restrict sum to monomials supported inside `S`.
  let SuppM : Finset (MonoBasis E h) :=
    Finset.univ.filter (fun μ : MonoBasis E h => ∀ r : Fin h, μ.1 r ∈ S)
  let P : Polynomial ℝ := ∑ μ ∈ SuppM, Polynomial.C (c μ) * Polynomial.X ^ (monoCode μ)
  -- For every `t > 0`, `P.eval t = 0` by evaluating `hvan` at `α_t e = if e ∈ S then t ^ (h+1)^e else 0`!
  have hPeval : ∀ t : ℝ, 0 < t → P.eval t = 0 := by
    intro t ht
    let α : Fin E → ℝ := fun e => if e ∈ S then t ^ ((h + 1) ^ e.1) else 0
    have hpos : ∀ e ∈ S, 0 < α e := fun e he => by simp only [α, he, ↓reduceIte]; positivity
    have hzero : ∀ e, e ∉ S → α e = 0 := fun e he => by simp [α, he]
    have h0 := hvan α hpos hzero
    have hterm : ∀ μ : MonoBasis E h,
        evalMono μ α = if μ ∈ SuppM then t ^ (monoCode μ) else 0 := by
      intro μ
      by_cases hμ : μ ∈ SuppM
      · have hall : ∀ r : Fin h, μ.1 r ∈ S := (Finset.mem_filter.mp hμ).2
        simp only [hμ, ↓reduceIte, evalMono, monoCode]
        have hprod : (∏ r : Fin h, α (μ.1 r)) = ∏ r : Fin h, t ^ ((h + 1) ^ (μ.1 r).1) :=
          Finset.prod_congr rfl fun r _ => by simp [α, hall r]
        rw [hprod, Finset.prod_pow_eq_pow_sum]
      · simp only [hμ, ↓reduceIte, evalMono]
        have hex : ∃ r : Fin h, μ.1 r ∉ S := by
          by_contra hall; push_neg at hall
          exact hμ (Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hall⟩)
        rcases hex with ⟨r, hr⟩
        exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [α, hr])
    have hPeq : P.eval t = ∑ μ : MonoBasis E h, c μ * evalMono μ α := by
      simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, hterm]
      have hmul_ite : ∀ x : MonoBasis E h,
          c x * (if x ∈ SuppM then t ^ monoCode x else 0) =
            if x ∈ SuppM then c x * t ^ monoCode x else 0 := fun x => by
        split_ifs <;> ring
      simp_rw [hmul_ite]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext μ; simp
    rw [hPeq, h0]
  -- A univariate real polynomial vanishing for all `t > 0` is identically zero!
  have hPzero : P = 0 := by
    by_contra hPne
    have hinf : Set.Infinite { t : ℝ | P.IsRoot t } := by
      refine Set.Infinite.mono (s := Set.range (fun n : ℕ => (n : ℝ) + 1)) ?_ ?_
      · rintro _ ⟨n, rfl⟩
        exact hPeval ((n : ℝ) + 1) (by positivity)
      · exact Set.infinite_range_of_injective fun a b h => by
          have : (a : ℝ) = (b : ℝ) := by linarith
          exact Nat.cast_injective this
    have hfin : { t : ℝ | P.IsRoot t }.Finite := by
      have hsub : { t : ℝ | P.IsRoot t } ⊆ ↑P.roots.toFinset := by
        intro t ht
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr ht))
      exact (P.roots.toFinset.finite_toSet).subset hsub
    exact hinf hfin
  -- Extract coefficient of `X ^ (monoCode μ₀)` using injectivity of `monoCode`!
  have hcoeff : P.coeff (monoCode μ₀) = 0 := by rw [hPzero, Polynomial.coeff_zero]
  have hcoeff_eq : P.coeff (monoCode μ₀) = c μ₀ := by
    simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single μ₀]
    · simp
    · intro μ _ hne
      have hne_code : monoCode μ₀ ≠ monoCode μ := fun h => hne (monoCode_injective h.symm)
      simp [hne_code]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ μ₀, hμ₀⟩) hnot
  linarith

/-- **UNIVERSAL ALL-LOOP PARITY-BLOCK VANISHING THEOREM (All `E, L, h : ℕ`):**
    If a PSD parity block `(π, G)` of half-degree `h` vanishes on EVERY nonnegative
    vector `α` supported on a set `S` of size `|S| ≤ L - 1`:
      1. For EVERY monomial `μ : MonoBasis E h` with `(π ∪ Finset.univ.image μ.1).card ≤ L - 1`,
         the ENTIRE row and column `μ` of `G` vanishes identically (`∀ ν, G μ ν = 0 ∧ G ν μ = 0`).
      2. **Lower-Parity-Layer Collapse (`|π| + 2 * h = L + 1` and `h ≥ 2`, i.e. `|π| ≤ L - 3`):**
         The ENTIRE PSD Gram matrix `G` vanishes identically: `∀ μ ν, G μ ν = 0`!
      3. **Top Quadratic Layer Reduction (`|π| = L - 1`, `h = 1`):**
         For EVERY `e ∈ π` (represented by `μ_e = const e`) and EVERY `ν`, rows & columns
         `μ_e` vanish identically, reducing full Level-0 Even-SOS_{2(L+1)} with ZERO loss
         of generality to `(E - L + 1) × (E - L + 1)` quadratic blocks! -/
theorem all_loop_parity_block_vanishing_real {E L h : ℕ}
    (π : Finset (Fin E))
    (G : Matrix (MonoBasis E h) (MonoBasis E h) ℝ) (hG : IsPSDFin G)
    (hVanish : ∀ (S : Finset (Fin E)) (α : Fin E → ℝ),
      S.card ≤ L - 1 → (∀ e, 0 ≤ α e) → (∀ e, e ∉ S → α e = 0) →
      evalParityBlock π G α = 0) :
    (∀ μ : MonoBasis E h, (π ∪ Finset.univ.image μ.1).card ≤ L - 1 →
      ∀ ν : MonoBasis E h, G μ ν = 0 ∧ G ν μ = 0) ∧
    (π.card + 2 * h = L + 1 → 2 ≤ h → ∀ μ ν : MonoBasis E h, G μ ν = 0) := by
  have h1 : ∀ μ : MonoBasis E h, (π ∪ Finset.univ.image μ.1).card ≤ L - 1 →
      ∀ ν : MonoBasis E h, G μ ν = 0 ∧ G ν μ = 0 := by
    intro μ hSmall ν
    classical
    let S : Finset (Fin E) := π ∪ Finset.univ.image μ.1
    have hmul0 : ∀ α : Fin E → ℝ, (∀ e ∈ S, 0 < α e) → (∀ e, e ∉ S → α e = 0) →
        (∑ τ : MonoBasis E h, G ν τ * evalMono τ α) = 0 := by
      intro α hpos hzero
      have hnn : ∀ e, 0 ≤ α e := fun e => by
        by_cases he : e ∈ S
        · exact le_of_lt (hpos e he)
        · rw [hzero e he]
      have heval := hVanish S α hSmall hnn hzero
      unfold evalParityBlock at heval
      have hprod_pos : 0 < ∏ e ∈ π, α e :=
        Finset.prod_pos fun e he => hpos e (Finset.mem_union_left _ he)
      have hquad0 : (∑ a : MonoBasis E h, ∑ b : MonoBasis E h,
          evalMono a α * G a b * evalMono b α) = 0 :=
        (mul_eq_zero.mp heval).resolve_left (ne_of_gt hprod_pos)
      exact psdFin_quad_zero_implies_mulVec_zero hG hquad0 ν
    have hνμ : G ν μ = 0 :=
      mono_coeff_zero_of_pos_support_vanish S (fun τ => G ν τ) hmul0 μ
        (fun r => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
    have hsym : G μ ν = G ν μ := by
      have := congrFun (congrFun hG.1 ν) μ
      simpa using this
    exact ⟨by rw [hsym, hνμ], hνμ⟩
  refine ⟨h1, fun hdeg hh2 μ ν => ?_⟩
  have hcard_img : (Finset.univ.image μ.1).card ≤ h := by
    calc (Finset.univ.image μ.1).card ≤ (Finset.univ : Finset (Fin h)).card := Finset.card_image_le
      _ = h := Finset.card_fin h
  have hcard_u : (π ∪ Finset.univ.image μ.1).card ≤ π.card + h :=
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left hcard_img _)
  have hSmall : (π ∪ Finset.univ.image μ.1).card ≤ L - 1 := by omega
  exact (h1 μ hSmall ν).1

/-- **All-Loop Symanzik `(L - 1)`-Coordinate Vanishing Theorem (All `L, E`, All Signatures):**
    For ANY `L`-loop Symanzik polynomial whose 1-tree terms `T1` have `L` distinct edges
    and whose 2-tree terms `T2` have `L + 1` distinct edges, `F(α) = 0` on EVERY vector `α`
    supported on a set `S` of cardinality `|S| ≤ L - 1`! -/
theorem all_loop_symanzik_vanishes_on_L_minus_1_coords {E L : ℕ}
    (T1 : Finset (Finset (Fin E))) (hT1 : ∀ t ∈ T1, t.card = L)
    (T2 : Finset (Finset (Fin E))) (hT2 : ∀ s ∈ T2, s.card = L + 1)
    (m2 : Fin E → ℝ) (c2 : Finset (Fin E) → ℝ)
    (S : Finset (Fin E)) (hS : S.card ≤ L - 1) (hL : 1 ≤ L)
    (α : Fin E → ℝ) (hsupp : ∀ e, e ∉ S → α e = 0) :
    ((∑ t ∈ T1, ∏ e ∈ t, α e) * (∑ e : Fin E, m2 e * α e) -
      ∑ s ∈ T2, c2 s * ∏ e ∈ s, α e) = 0 := by
  have hprod_zero : ∀ A : Finset (Fin E), S.card < A.card → (∏ e ∈ A, α e) = 0 := by
    intro A hlt
    have hnot : ¬ A ⊆ S := fun hsub => not_lt_of_ge (Finset.card_le_card hsub) hlt
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨e, heA, heS⟩
    exact Finset.prod_eq_zero heA (hsupp e heS)
  have h1 : (∑ t ∈ T1, ∏ e ∈ t, α e) = 0 :=
    Finset.sum_eq_zero fun t ht => hprod_zero t (by have := hT1 t ht; omega)
  have h2 : (∑ s ∈ T2, c2 s * ∏ e ∈ s, α e) = 0 :=
    Finset.sum_eq_zero fun s hs => by
      rw [hprod_zero s (by have := hT2 s hs; omega), mul_zero]
  rw [h1, h2]
  ring

end InertiaTwoMathlib
