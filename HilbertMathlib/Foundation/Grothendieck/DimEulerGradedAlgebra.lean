/-
Extracted from https://github.com/daviddhilbert/pseudo-exp%2D/blob/86825dbfd9b6ddf483b36f1f9be637bd59dcc4fb/section%204/PseudoExpSection4/GradedAlg.lean
Public declarations and hypotheses are preserved. Original source notices follow.
-/
module

public import HilbertMathlib.Foundation.Grothendieck.DimEuler
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.RingTheory.Congruence.Hom

/-!
# `gsk Λ[*] = 𝒪[X]` and the map onto `𝒪 ⌞ 𝒪`

The Grothendieck semiring of `Λ[*]` is identified with the polynomial semiring `𝒪[X]` (the
coefficient of `X^i` is the class of the degree-`i` part; the isomorphism of semirings is
`GLam.equiv`, module `GradedSemiring`). This file contains the algebra on `𝒪[X]` used in
Definition 4.8 and Remark 4.12.

* `gEuler : 𝒪[X] →+* ℤ`, `p ↦ Σ_i (−1)^i χ(p_i)`: the Euler characteristic `χ([U])` of
  Definition 4.8.
* `toDE2 : 𝒪[X] →+* 𝒪 ⌞ 𝒪`: a class of top degree `0` goes to its coefficient in the first copy of
  `𝒪`; a class of positive top degree `k` goes to `(k, χ)` in the dominator. It is a surjective
  semiring homomorphism (`toDE2_surjective`), and `toDE2_eq_iff` describes its kernel: equal top
  degree, and equal class in top degree `0`, equal Euler characteristic in positive top degree.
  Remark 4.12 identifies this kernel with `isp` (`Hyp4K.isp_iff`, `Hyp4K.ispLam_eq`).
-/

@[expose] public section

namespace PseudoExp.Section4

open Polynomial

namespace DimEuler

theorem add_eq_zero_iff' (a b : DimEuler) : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    cases a <;> cases b <;> simp_all [add_def, DimEuler.add]
  · rintro ⟨rfl, rfl⟩; rfl

instance : NoZeroDivisors DimEuler where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    cases a <;> cases b <;> simp_all [mul_def, DimEuler.mul]

theorem euler_eq_of_natDegree_zero {p : DimEuler[X]} (hp : p.natDegree = 0) :
    p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hp

end DimEuler

/-- The Euler characteristic `χ([U]) = Σ_i (−1)^i χ(U_i)` of a graded class (Definition 4.8). -/
noncomputable def gEuler : DimEuler[X] →+* ℤ := eval₂RingHom DimEuler.euler (-1)

theorem gEuler_C (a : DimEuler) : gEuler (C a) = DimEuler.euler a := by simp [gEuler]

theorem gEuler_monomial (a : DimEuler) (i : ℕ) :
    gEuler (C a * X ^ i) = (-1) ^ i * DimEuler.euler a := by
  show eval₂ DimEuler.euler (-1) (C a * X ^ i) = _
  rw [eval₂_mul, eval₂_C, eval₂_X_pow, mul_comm]

/-- No cancellation in `𝒪[X]`: the degree of a sum is the maximum. -/
theorem natDegree_add_dimEuler (p q : DimEuler[X]) :
    (p + q).natDegree = max p.natDegree q.natDegree := by
  apply le_antisymm (natDegree_add_le p q)
  rcases le_total p.natDegree q.natDegree with h | h
  · rw [max_eq_right h]
    by_cases hq : q = 0
    · subst hq; simp at h ⊢
    apply le_natDegree_of_ne_zero
    rw [coeff_add]
    intro h0
    exact hq (leadingCoeff_eq_zero.mp ((DimEuler.add_eq_zero_iff' _ _).mp h0).2)
  · rw [max_eq_left h]
    by_cases hp : p = 0
    · subst hp; simp at h ⊢
    apply le_natDegree_of_ne_zero
    rw [coeff_add]
    intro h0
    exact hp (leadingCoeff_eq_zero.mp ((DimEuler.add_eq_zero_iff' _ _).mp h0).1)

theorem natDegree_mul_dimEuler {p q : DimEuler[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).natDegree = p.natDegree + q.natDegree :=
  natDegree_mul' (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq))

namespace DimEuler2

theorem ofDE_add_dom (x : DimEuler) (k : ℕ) (b : ℤ) :
    ofDE x + dom k b = dom k (DimEuler.euler x + b) := rfl

theorem dom_add_ofDE (x : DimEuler) (k : ℕ) (b : ℤ) :
    dom k b + ofDE x = dom k (b + DimEuler.euler x) := rfl

theorem dom_add_dom (k l : ℕ) (b d : ℤ) : dom k b + dom l d = dom (max k l) (b + d) := rfl

theorem ofDE_add_ofDE (x y : DimEuler) : ofDE x + ofDE y = ofDE (x + y) := rfl

theorem ofDE_mul_ofDE (x y : DimEuler) : ofDE x * ofDE y = ofDE (x * y) :=
  (ofDEHom.map_mul x y).symm

theorem ofDE_mul_dom {x : DimEuler} (hx : x ≠ 0) (k : ℕ) (b : ℤ) :
    ofDE x * dom k b = dom k (DimEuler.euler x * b) := by
  cases x with
  | zero => exact absurd rfl hx
  | fin _ => rfl
  | pos _ _ => rfl

theorem dom_mul_dom (k l : ℕ) (b d : ℤ) : dom k b * dom l d = dom (k + l + 1) (b * d) := rfl

end DimEuler2

open DimEuler2 in
/-- The class in `𝒪 ⌞ 𝒪` of a graded class. -/
noncomputable def toDE2Fun (p : DimEuler[X]) : DimEuler2 :=
  if p.natDegree = 0 then ofDE (p.coeff 0) else dom (p.natDegree - 1) (gEuler p)

theorem toDE2Fun_of_natDegree_eq_zero {p : DimEuler[X]} (h : p.natDegree = 0) :
    toDE2Fun p = .ofDE (p.coeff 0) := by simp [toDE2Fun, h]

theorem toDE2Fun_of_natDegree_pos {p : DimEuler[X]} (h : 0 < p.natDegree) :
    toDE2Fun p = .dom (p.natDegree - 1) (gEuler p) := by simp [toDE2Fun, h.ne']

theorem gEuler_of_natDegree_eq_zero {p : DimEuler[X]} (h : p.natDegree = 0) :
    gEuler p = DimEuler.euler (p.coeff 0) := by
  rw [DimEuler.euler_eq_of_natDegree_zero h, gEuler_C, coeff_C_zero]

open DimEuler2 in
/-- **The map `gsk Λ[*] → 𝒪 ⌞ 𝒪`**, a semiring homomorphism. -/
noncomputable def toDE2 : DimEuler[X] →+* DimEuler2 where
  toFun := toDE2Fun
  map_one' := by rw [toDE2Fun_of_natDegree_eq_zero natDegree_one, coeff_one_zero]; rfl
  map_zero' := by rw [toDE2Fun_of_natDegree_eq_zero natDegree_zero, coeff_zero]; rfl
  map_add' p q := by
    have hd := natDegree_add_dimEuler p q
    rcases Nat.eq_zero_or_pos p.natDegree with hp | hp <;>
      rcases Nat.eq_zero_or_pos q.natDegree with hq | hq
    · rw [toDE2Fun_of_natDegree_eq_zero (by omega), toDE2Fun_of_natDegree_eq_zero hp,
        toDE2Fun_of_natDegree_eq_zero hq, coeff_add, ofDE_add_ofDE]
    · rw [toDE2Fun_of_natDegree_pos (by omega), toDE2Fun_of_natDegree_eq_zero hp,
        toDE2Fun_of_natDegree_pos hq, ofDE_add_dom, map_add, gEuler_of_natDegree_eq_zero hp, hd]
      congr 2; omega
    · rw [toDE2Fun_of_natDegree_pos (by omega), toDE2Fun_of_natDegree_pos hp,
        toDE2Fun_of_natDegree_eq_zero hq, dom_add_ofDE, map_add, gEuler_of_natDegree_eq_zero hq,
        hd]
      congr 2; omega
    · rw [toDE2Fun_of_natDegree_pos (by omega), toDE2Fun_of_natDegree_pos hp,
        toDE2Fun_of_natDegree_pos hq, dom_add_dom, map_add, hd]
      congr 1; omega
  map_mul' p q := by
    by_cases hp0 : p = 0
    · subst hp0
      rw [zero_mul, toDE2Fun_of_natDegree_eq_zero natDegree_zero, coeff_zero]
      rfl
    by_cases hq0 : q = 0
    · subst hq0
      rw [mul_zero, toDE2Fun_of_natDegree_eq_zero natDegree_zero, coeff_zero]
      show ofDE 0 = toDE2Fun p * ofDE DimEuler.zero
      rcases Nat.eq_zero_or_pos p.natDegree with hp | hp
      · rw [toDE2Fun_of_natDegree_eq_zero hp, ofDE_mul_ofDE,
          show (DimEuler.zero) = 0 from rfl, mul_zero]
      · rw [toDE2Fun_of_natDegree_pos hp]; rfl
    have hd := natDegree_mul_dimEuler hp0 hq0
    have hp0' : p.coeff 0 ≠ 0 ∨ 0 < p.natDegree := by
      rcases Nat.eq_zero_or_pos p.natDegree with hp | hp
      · left; intro h; apply hp0; rw [DimEuler.euler_eq_of_natDegree_zero hp, h, C_0]
      · right; exact hp
    have hq0' : q.coeff 0 ≠ 0 ∨ 0 < q.natDegree := by
      rcases Nat.eq_zero_or_pos q.natDegree with hq | hq
      · left; intro h; apply hq0; rw [DimEuler.euler_eq_of_natDegree_zero hq, h, C_0]
      · right; exact hq
    rcases Nat.eq_zero_or_pos p.natDegree with hp | hp <;>
      rcases Nat.eq_zero_or_pos q.natDegree with hq | hq
    · rw [toDE2Fun_of_natDegree_eq_zero (by omega), toDE2Fun_of_natDegree_eq_zero hp,
        toDE2Fun_of_natDegree_eq_zero hq, ofDE_mul_ofDE, DimEuler.euler_eq_of_natDegree_zero hp,
        DimEuler.euler_eq_of_natDegree_zero hq, ← C_mul, coeff_C_zero, coeff_C_zero, coeff_C_zero]
    · have hpc : p.coeff 0 ≠ 0 := hp0'.resolve_right (by omega)
      rw [toDE2Fun_of_natDegree_pos (by omega), toDE2Fun_of_natDegree_eq_zero hp,
        toDE2Fun_of_natDegree_pos hq, ofDE_mul_dom hpc, map_mul, gEuler_of_natDegree_eq_zero hp,
        hd]
      congr 1; omega
    · have hqc : q.coeff 0 ≠ 0 := hq0'.resolve_right (by omega)
      rw [toDE2Fun_of_natDegree_pos (by omega), toDE2Fun_of_natDegree_pos hp,
        toDE2Fun_of_natDegree_eq_zero hq, mul_comm (dom _ _), ofDE_mul_dom hqc, map_mul,
        gEuler_of_natDegree_eq_zero hq, hd, mul_comm (DimEuler.euler _)]
      congr 1; omega
    · rw [toDE2Fun_of_natDegree_pos (by omega), toDE2Fun_of_natDegree_pos hp,
        toDE2Fun_of_natDegree_pos hq, dom_mul_dom, map_mul, hd]
      congr 1; omega

theorem toDE2_apply (p : DimEuler[X]) : toDE2 p = toDE2Fun p := rfl

theorem toDE2_surjective : Function.Surjective toDE2 := by
  intro y
  cases y with
  | ofDE x => exact ⟨C x, by rw [toDE2_apply, toDE2Fun_of_natDegree_eq_zero (natDegree_C x),
      coeff_C_zero]⟩
  | dom k b =>
    -- `(1, b) X^k` with `(1, b) = pos 0 b`, up to the sign `(−1)^k`
    refine ⟨C (DimEuler.pos 0 ((-1) ^ (k + 1) * b)) * X ^ (k + 1) + C (DimEuler.pos 0 0), ?_⟩
    have hd : (C (DimEuler.pos 0 ((-1) ^ (k + 1) * b)) * X ^ (k + 1) +
        C (DimEuler.pos 0 0)).natDegree = k + 1 := by
      rw [natDegree_add_dimEuler, natDegree_C_mul_X_pow _ _ (by simp), natDegree_C]; simp
    rw [toDE2_apply, toDE2Fun_of_natDegree_pos (by omega), hd, map_add, gEuler_monomial,
      gEuler_C]
    simp only [DimEuler.euler_pos, Nat.add_sub_cancel, add_zero]
    congr 1
    rw [← mul_assoc, ← pow_add]
    have : (-1 : ℤ) ^ (k + 1 + (k + 1)) = 1 := by rw [← two_mul, pow_mul]; simp
    rw [this, one_mul]

/-- The kernel of `toDE2`: equal top degree, and equal class in top degree `0`, or equal Euler
characteristic in positive top degree. -/
theorem toDE2_eq_iff (p q : DimEuler[X]) :
    toDE2 p = toDE2 q ↔ p.natDegree = q.natDegree ∧
      (p.natDegree = 0 → p.coeff 0 = q.coeff 0) ∧ (0 < p.natDegree → gEuler p = gEuler q) := by
  rw [toDE2_apply, toDE2_apply]
  rcases Nat.eq_zero_or_pos p.natDegree with hp | hp <;>
    rcases Nat.eq_zero_or_pos q.natDegree with hq | hq
  · rw [toDE2Fun_of_natDegree_eq_zero hp, toDE2Fun_of_natDegree_eq_zero hq]
    simp [hp, hq]
  · rw [toDE2Fun_of_natDegree_eq_zero hp, toDE2Fun_of_natDegree_pos hq]
    simp only [reduceCtorEq, false_iff, not_and]; omega
  · rw [toDE2Fun_of_natDegree_pos hp, toDE2Fun_of_natDegree_eq_zero hq]
    simp only [reduceCtorEq, false_iff, not_and]; omega
  · rw [toDE2Fun_of_natDegree_pos hp, toDE2Fun_of_natDegree_pos hq]
    simp only [DimEuler2.dom.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, fun h => by omega, fun _ => h2⟩
    · rintro ⟨h1, -, h3⟩; exact ⟨by omega, h3 hp⟩

/-- The semiring congruence on `𝒪[X]` given by `toDE2`. Under `gsk Λ[*] ≅ 𝒪[X]` it is
`isp[*]` (Remark 4.12, `Hyp4K.ispLam_eq`). -/
noncomputable def ispCon : RingCon DimEuler[X] := RingCon.ker toDE2

/-- `𝒪[X] / ker toDE2 ≅ 𝒪 ⌞ 𝒪`; for `gsk Λ[*] / isp` itself see `Hyp4K.ispLamQuotEquiv`. -/
noncomputable def ispQuotEquiv : ispCon.Quotient ≃+* DimEuler2 :=
  RingCon.quotientKerEquivOfSurjective toDE2 toDE2_surjective

end PseudoExp.Section4
