/-
Extracted from https://github.com/daviddhilbert/pseudo-exp%2D/blob/86825dbfd9b6ddf483b36f1f9be637bd59dcc4fb/section%204/PseudoExpSection4/DimEuler.lean
Public declarations and hypotheses are preserved. Original source notices follow.
-/
module

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Order.WithBot
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The semirings `𝒪` and `𝒪 ⌞ 𝒪`

The paragraph after Theorem 4.2 describes the Grothendieck semiring of `Def^C_K` as the set
`({0} × ℕ) ∪ (ℕ⁺ × ℤ)` of pairs (dimension, Euler characteristic), with
`(a, b) + (c, d) = (max{a, c}, b + d)` and `(a, b)(c, d) = (a + c, bd)` for nonzero factors, the class
`(0, 0)` of the empty set being absorbing.

* `DimEuler` is this semiring. Its elements are `zero = (0, 0)`, `fin b = (0, b + 1)` (a finite set
  of `b + 1` points) and `pos a b = (a + 1, b)`. With this indexing no operation needs a case
  distinction on the value of an argument.
* `DimEuler2` is the semiring `𝒪 ⌞ 𝒪` of Remark 4.12: a copy of `𝒪` (`ofDE`) and the dominator
  `dom k b = (k + 1, b)`, glued along `{0} × ℕ`. Inside each copy the operations are those of `𝒪`;
  for `(c, d)` in the dominator, `(a, b) + (c, d) = (c, b + d)` and `(a, b)(c, d) = (c, bd)`, with
  `(0, 0)` absorbing.
* `DimEuler.euler`, `DimEuler2.euler` are the Euler characteristics, ring homomorphisms to `ℤ`.
-/

@[expose] public section

namespace PseudoExp.Section4

/-- Closes the arithmetic goals left by a case split of `DimEuler` or `DimEuler2`. -/
macro "de_fin" : tactic =>
  `(tactic| ((try simp only [true_and, and_true]) <;> (try constructor) <;>
    first | rfl | omega | ring1 | (push_cast <;> ring1) | (push_cast <;> omega)))

/-- The semiring `𝒪 = ({0} × ℕ) ∪ (ℕ⁺ × ℤ)`: `zero = (0, 0)`, `fin b = (0, b + 1)`,
`pos a b = (a + 1, b)`. -/
inductive DimEuler
  | zero
  | fin (b : ℕ)
  | pos (a : ℕ) (b : ℤ)
  deriving DecidableEq

namespace DimEuler

/-- Addition: maximum of the dimensions, sum of the Euler characteristics. -/
protected def add : DimEuler → DimEuler → DimEuler
  | zero, x => x
  | x, zero => x
  | fin b, fin d => fin (b + d + 1)
  | fin b, pos c d => pos c (b + 1 + d)
  | pos a b, fin d => pos a (b + (d + 1))
  | pos a b, pos c d => pos (max a c) (b + d)

/-- Multiplication: sum of the dimensions, product of the Euler characteristics; `zero` is
absorbing. -/
protected def mul : DimEuler → DimEuler → DimEuler
  | zero, _ => zero
  | _, zero => zero
  | fin b, fin d => fin (b * d + b + d)
  | fin b, pos c d => pos c ((b + 1) * d)
  | pos a b, fin d => pos a (b * (d + 1))
  | pos a b, pos c d => pos (a + c + 1) (b * d)

instance : Zero DimEuler := ⟨zero⟩
instance : One DimEuler := ⟨fin 0⟩
instance : Add DimEuler := ⟨DimEuler.add⟩
instance : Mul DimEuler := ⟨DimEuler.mul⟩

theorem zero_def : (0 : DimEuler) = zero := rfl
theorem one_def : (1 : DimEuler) = fin 0 := rfl
theorem add_def (x y : DimEuler) : x + y = DimEuler.add x y := rfl
theorem mul_def (x y : DimEuler) : x * y = DimEuler.mul x y := rfl

instance : CommSemiring DimEuler where
  add_assoc a b c := by
    cases a <;> cases b <;> cases c <;>
      simp only [add_def, DimEuler.add, reduceCtorEq, fin.injEq, pos.injEq] <;>
      de_fin
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by
    cases a <;> cases b <;>
      simp only [add_def, DimEuler.add, reduceCtorEq, fin.injEq, pos.injEq] <;>
      de_fin
  nsmul := nsmulRec
  left_distrib a b c := by
    cases a <;> cases b <;> cases c <;>
      simp only [add_def, mul_def, DimEuler.add, DimEuler.mul, reduceCtorEq, fin.injEq,
        pos.injEq] <;>
      de_fin
  right_distrib a b c := by
    cases a <;> cases b <;> cases c <;>
      simp only [add_def, mul_def, DimEuler.add, DimEuler.mul, reduceCtorEq, fin.injEq,
        pos.injEq] <;>
      de_fin
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;>
      simp only [mul_def, DimEuler.mul, reduceCtorEq, fin.injEq, pos.injEq] <;>
      de_fin
  one_mul a := by
    cases a <;> simp only [mul_def, one_def, DimEuler.mul, fin.injEq, pos.injEq] <;>
      de_fin
  mul_one a := by
    cases a <;> simp only [mul_def, one_def, DimEuler.mul, fin.injEq, pos.injEq] <;>
      de_fin
  mul_comm a b := by
    cases a <;> cases b <;>
      simp only [mul_def, DimEuler.mul, reduceCtorEq, fin.injEq, pos.injEq] <;>
      de_fin

/-- The dimension: `⊥` for the empty class. -/
def dim : DimEuler → WithBot ℕ
  | zero => ⊥
  | fin _ => WithBot.some 0
  | pos a _ => WithBot.some (a + 1)

/-- The Euler characteristic. -/
def eulerFun : DimEuler → ℤ
  | zero => 0
  | fin b => b + 1
  | pos _ b => b

/-- The Euler characteristic, a ring homomorphism `𝒪 → ℤ`; it is the groupification. -/
def euler : DimEuler →+* ℤ where
  toFun := eulerFun
  map_one' := rfl
  map_mul' x y := by
    cases x <;> cases y <;> simp [mul_def, DimEuler.mul, eulerFun] <;> ring
  map_zero' := rfl
  map_add' x y := by
    cases x <;> cases y <;> simp [add_def, DimEuler.add, eulerFun] <;> ring

@[simp] theorem euler_zero' : euler zero = 0 := rfl
@[simp] theorem euler_fin (b : ℕ) : euler (fin b) = b + 1 := rfl
@[simp] theorem euler_pos (a : ℕ) (b : ℤ) : euler (pos a b) = b := rfl

@[simp] theorem dim_zero' : dim zero = ⊥ := rfl
@[simp] theorem dim_fin (b : ℕ) : dim (fin b) = WithBot.some 0 := rfl
@[simp] theorem dim_pos (a : ℕ) (b : ℤ) : dim (pos a b) = WithBot.some (a + 1) := rfl

/-- An element of `𝒪` is determined by its dimension and Euler characteristic. -/
theorem ext_dim_euler {x y : DimEuler} (hd : dim x = dim y) (he : euler x = euler y) : x = y := by
  cases x <;> cases y <;>
    simp only [dim, euler_zero', euler_fin, euler_pos, fin.injEq, pos.injEq, WithBot.coe_inj,
      WithBot.bot_ne_coe, WithBot.coe_ne_bot, reduceCtorEq] at hd he ⊢ <;> omega

theorem dim_add (x y : DimEuler) : dim (x + y) = max (dim x) (dim y) := by
  cases x <;> cases y <;> simp only [add_def, DimEuler.add, dim, bot_le, max_eq_right,
    max_eq_left] <;>
    first | rfl | (rw [← (WithBot.coe_mono (α := ℕ)).map_max]; congr 1; omega)

theorem dim_mul (x y : DimEuler) : dim (x * y) = dim x + dim y := by
  cases x <;> cases y <;> simp only [mul_def, DimEuler.mul, dim, WithBot.bot_add,
    WithBot.add_bot] <;>
    first | rfl | (rw [← WithBot.coe_add]; congr 1; omega)

theorem eq_zero_iff_dim (x : DimEuler) : x = 0 ↔ dim x = ⊥ := by
  cases x <;> simp [dim, zero_def]

/-- The finite classes `{0} × ℕ`: `b ↦ (0, b)`, an injective semiring homomorphism `ℕ → 𝒪`. -/
def ofNat : ℕ → DimEuler
  | 0 => zero
  | b + 1 => fin b

theorem ofNat_injective : Function.Injective ofNat := by
  intro a b h
  cases a <;> cases b <;> simp_all [ofNat]

@[simp] theorem euler_ofNat (b : ℕ) : euler (ofNat b) = b := by
  cases b <;> simp [ofNat]

theorem ofNat_add (a b : ℕ) : ofNat (a + b) = ofNat a + ofNat b := by
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · simp [ofNat]; rfl
  · simp [ofNat]; rfl
  · show fin (a + 1 + b) = fin (a + b + 1); congr 1; omega

theorem ofNat_mul (a b : ℕ) : ofNat (a * b) = ofNat a * ofNat b := by
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · simp [ofNat]; rfl
  · simp [ofNat]; rfl
  · show ofNat ((a + 1) * (b + 1)) = fin (a * b + a + b)
    have : (a + 1) * (b + 1) = (a * b + a + b) + 1 := by ring
    rw [this]; rfl

/-- The sub-semiring of `𝒪` on `{0} × ℕ` is `ℕ`. -/
def ofNatHom : ℕ →+* DimEuler where
  toFun := ofNat
  map_one' := rfl
  map_mul' := ofNat_mul
  map_zero' := rfl
  map_add' := ofNat_add

theorem range_ofNat : Set.range ofNat = {x | x = zero ∨ dim x = WithBot.some 0} := by
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    cases b <;> simp [ofNat, dim]
  · intro hx
    cases x with
    | zero => exact ⟨0, rfl⟩
    | fin b => exact ⟨b + 1, rfl⟩
    | pos a b =>
      simp only [Set.mem_setOf_eq, reduceCtorEq, dim, false_or, WithBot.coe_inj] at hx

end DimEuler

/-- The semiring `𝒪 ⌞ 𝒪`: a copy `ofDE` of `𝒪`, and the dominator `dom k b = (k + 1, b)`. -/
inductive DimEuler2
  | ofDE (x : DimEuler)
  | dom (k : ℕ) (b : ℤ)
  deriving DecidableEq

namespace DimEuler2

open DimEuler (euler)

protected def add : DimEuler2 → DimEuler2 → DimEuler2
  | ofDE x, ofDE y => ofDE (x + y)
  | ofDE x, dom k d => dom k (euler x + d)
  | dom k b, ofDE y => dom k (b + euler y)
  | dom k b, dom l d => dom (max k l) (b + d)

protected def mul : DimEuler2 → DimEuler2 → DimEuler2
  | ofDE .zero, _ => ofDE .zero
  | _, ofDE .zero => ofDE .zero
  | ofDE x, ofDE y => ofDE (x * y)
  | ofDE x, dom k d => dom k (euler x * d)
  | dom k b, ofDE y => dom k (b * euler y)
  | dom k b, dom l d => dom (k + l + 1) (b * d)

instance : Zero DimEuler2 := ⟨ofDE 0⟩
instance : One DimEuler2 := ⟨ofDE 1⟩
instance : Add DimEuler2 := ⟨DimEuler2.add⟩
instance : Mul DimEuler2 := ⟨DimEuler2.mul⟩

theorem zero_def : (0 : DimEuler2) = ofDE .zero := rfl
theorem one_def : (1 : DimEuler2) = ofDE (.fin 0) := rfl
theorem add_def (x y : DimEuler2) : x + y = DimEuler2.add x y := rfl
theorem mul_def (x y : DimEuler2) : x * y = DimEuler2.mul x y := rfl

/-- A case split of `DimEuler2` into its four shapes. -/
theorem cases4 {P : DimEuler2 → Prop} (h0 : P (ofDE .zero)) (h1 : ∀ b, P (ofDE (.fin b)))
    (h2 : ∀ a b, P (ofDE (.pos a b))) (h3 : ∀ k b, P (dom k b)) : ∀ x, P x
  | ofDE .zero => h0
  | ofDE (.fin b) => h1 b
  | ofDE (.pos a b) => h2 a b
  | dom k b => h3 k b

/-- Unfolds the operations of `DimEuler2` and `DimEuler` after a case split, then closes the
arithmetic goals. -/
macro "de2_tac" : tactic =>
  `(tactic| ((try simp only [PseudoExp.Section4.DimEuler2.add_def,
    PseudoExp.Section4.DimEuler2.mul_def, PseudoExp.Section4.DimEuler2.one_def,
    PseudoExp.Section4.DimEuler2.zero_def,
    PseudoExp.Section4.DimEuler2.add, PseudoExp.Section4.DimEuler2.mul,
    PseudoExp.Section4.DimEuler2.ofDE.injEq, PseudoExp.Section4.DimEuler2.dom.injEq,
    reduceCtorEq, PseudoExp.Section4.DimEuler.euler_zero', PseudoExp.Section4.DimEuler.euler_fin,
    PseudoExp.Section4.DimEuler.euler_pos, PseudoExp.Section4.DimEuler.add_def,
    PseudoExp.Section4.DimEuler.mul_def, PseudoExp.Section4.DimEuler.add,
    PseudoExp.Section4.DimEuler.mul, PseudoExp.Section4.DimEuler.fin.injEq,
    PseudoExp.Section4.DimEuler.pos.injEq]) <;> de_fin))

instance : CommSemiring DimEuler2 where
  add_assoc a b c := by
    induction a using cases4 <;> induction b using cases4 <;> induction c using cases4 <;> de2_tac
  zero_add a := by induction a using cases4 <;> de2_tac
  add_zero a := by induction a using cases4 <;> de2_tac
  add_comm a b := by induction a using cases4 <;> induction b using cases4 <;> de2_tac
  nsmul := nsmulRec
  left_distrib a b c := by
    induction a using cases4 <;> induction b using cases4 <;> induction c using cases4 <;> de2_tac
  right_distrib a b c := by
    induction a using cases4 <;> induction b using cases4 <;> induction c using cases4 <;> de2_tac
  zero_mul a := by induction a using cases4 <;> rfl
  mul_zero a := by induction a using cases4 <;> rfl
  mul_assoc a b c := by
    induction a using cases4 <;> induction b using cases4 <;> induction c using cases4 <;> de2_tac
  one_mul a := by induction a using cases4 <;> de2_tac
  mul_one a := by induction a using cases4 <;> de2_tac
  mul_comm a b := by induction a using cases4 <;> induction b using cases4 <;> de2_tac

/-- The Euler characteristic of `𝒪 ⌞ 𝒪`. -/
def eulerFun : DimEuler2 → ℤ
  | ofDE x => euler x
  | dom _ b => b

/-- The Euler characteristic, a ring homomorphism `𝒪 ⌞ 𝒪 → ℤ`; it is the groupification. -/
def euler : DimEuler2 →+* ℤ where
  toFun := eulerFun
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := by
    induction x using cases4 <;> induction y using cases4 <;>
      simp [add_def, DimEuler2.add, eulerFun, DimEuler.add_def, DimEuler.add] <;> ring
  map_mul' x y := by
    induction x using cases4 <;> induction y using cases4 <;>
      simp [mul_def, DimEuler2.mul, eulerFun, DimEuler.mul_def, DimEuler.mul] <;> ring

/-- `ofDE` is a semiring homomorphism `𝒪 → 𝒪 ⌞ 𝒪`. -/
def ofDEHom : DimEuler →+* DimEuler2 where
  toFun := ofDE
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by cases x <;> cases y <;> rfl

end DimEuler2

end PseudoExp.Section4
