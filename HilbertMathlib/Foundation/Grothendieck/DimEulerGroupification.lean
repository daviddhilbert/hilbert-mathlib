/-
Extracted from https://github.com/daviddhilbert/pseudo-exp%2D/blob/86825dbfd9b6ddf483b36f1f9be637bd59dcc4fb/section%204/PseudoExpSection4/Groupification.lean
Public declarations and hypotheses are preserved. Original source notices follow.
-/
module

public import HilbertMathlib.Foundation.Grothendieck.DimEuler
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Group.Int.TypeTags

/-!
# Groupifications (decision U3)

The groupification `ggk` of a Grothendieck semiring is stated through Mathlib's
`Algebra.GrothendieckAddGroup` (the groupification of an additive commutative monoid).

* `groupEquivOfFactor`: if every additive map from `A` to an abelian group factors through a
  surjective additive map `e : A → B` into an abelian group, then the groupification of `A` is `B`.
* `DimEuler.groupEquiv`: the groupification of `𝒪` is `ℤ`, through the Euler characteristic
  (paragraph after Theorem 4.2).
* `DimEuler2.groupEquiv`: the groupification of `𝒪 ⌞ 𝒪` is `ℤ` (Remark 4.12, Theorem 4.26).
-/

@[expose] public section

namespace PseudoExp.Section4

open Algebra

/-- The groupification of `A` is `B`, if every additive map from `A` to an abelian group factors
through the surjective additive map `e : A → B`. -/
noncomputable def groupEquivOfFactor {A B : Type*} [AddCommMonoid A] [AddCommGroup B]
    (e : A →+ B) (he : Function.Surjective e)
    (hfac : ∀ f : A →+ GrothendieckAddGroup A, ∃ g : B →+ GrothendieckAddGroup A,
      g.comp e = f) :
    GrothendieckAddGroup A ≃+ B := by
  classical
  let g₀ := (hfac GrothendieckAddGroup.of).choose
  have hg₀ : g₀.comp e = GrothendieckAddGroup.of := (hfac GrothendieckAddGroup.of).choose_spec
  refine
    { toFun := GrothendieckAddGroup.lift e
      invFun := g₀
      left_inv := fun x => ?_
      right_inv := fun b => ?_
      map_add' := map_add _ }
  · have : g₀.comp (GrothendieckAddGroup.lift e) = AddMonoidHom.id _ := by
      apply GrothendieckAddGroup.lift.symm.injective
      ext a
      simp only [GrothendieckAddGroup.lift_symm_apply, AddMonoidHom.coe_comp, Function.comp_apply,
        AddMonoidHom.id_apply]
      rw [show GrothendieckAddGroup.lift e (GrothendieckAddGroup.of a) = e a from by
        simp [GrothendieckAddGroup.lift]]
      exact congrFun (congrArg DFunLike.coe hg₀) a
    exact DFunLike.congr_fun this x
  · obtain ⟨a, rfl⟩ := he b
    have h1 : g₀ (e a) = GrothendieckAddGroup.of a := congrFun (congrArg DFunLike.coe hg₀) a
    rw [h1]
    simp [GrothendieckAddGroup.lift]

namespace DimEuler

/-- Every additive map from `𝒪` to an abelian group is a multiple of the Euler characteristic. -/
theorem addHom_eq {G : Type*} [AddCommGroup G] (f : DimEuler →+ G) (x : DimEuler) :
    f x = euler x • f 1 := by
  have hpos0 : ∀ a, f (pos a 0) = 0 := fun a => by
    have h : pos a 0 + pos a 0 = pos a 0 := by
      show DimEuler.add (pos a 0) (pos a 0) = pos a 0; simp [DimEuler.add]
    have := congrArg f h
    rw [map_add] at this
    exact left_eq_add.mp this.symm
  have hfin : ∀ b : ℕ, f (fin b) = ((b : ℤ) + 1) • f 1 := fun b => by
    induction b with
    | zero => simp; rfl
    | succ b ih =>
      have h : fin (b + 1) = fin b + 1 := rfl
      rw [h, map_add, ih]; push_cast; simp only [add_smul, one_smul]
  cases x with
  | zero => show f 0 = euler 0 • f 1; rw [map_zero, map_zero, zero_smul]
  | fin b => rw [hfin]; simp
  | pos a b =>
    rcases le_or_gt 0 b with hb | hb
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb
      cases n with
      | zero => simp [hpos0]
      | succ n =>
        have h : pos a ((n + 1 : ℕ) : ℤ) = pos a 0 + fin n := by
          show _ = DimEuler.add _ _; simp [DimEuler.add]
        rw [h, map_add, hpos0, hfin]; simp
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, b = -((n : ℤ) + 1) := ⟨(-b - 1).toNat, by omega⟩
      subst hn
      have h : pos a (-((n : ℤ) + 1)) + fin n = pos a 0 := by
        show DimEuler.add _ _ = _; simp [DimEuler.add]
      have := congrArg f h
      rw [map_add, hpos0, hfin] at this
      simp only [euler_pos]
      rw [eq_neg_of_add_eq_zero_left this, neg_smul]

/-- **The groupification of `𝒪` is `ℤ`**, through the Euler characteristic. -/
noncomputable def groupEquiv : GrothendieckAddGroup DimEuler ≃+ ℤ :=
  groupEquivOfFactor euler.toAddMonoidHom
    (fun n => by
      rcases le_or_gt 0 n with hn | hn
      · exact ⟨pos 0 n, rfl⟩
      · exact ⟨pos 0 n, rfl⟩)
    (fun f => ⟨(zmultiplesHom _ (f 1)), by
      ext x
      simp [addHom_eq f x]⟩)

theorem groupEquiv_of (x : DimEuler) : groupEquiv (GrothendieckAddGroup.of x) = euler x := by
  simp [groupEquiv, groupEquivOfFactor, GrothendieckAddGroup.lift]

end DimEuler

namespace DimEuler2

/-- Every additive map from `𝒪 ⌞ 𝒪` to an abelian group is a multiple of the Euler
characteristic. -/
theorem addHom_eq {G : Type*} [AddCommGroup G] (f : DimEuler2 →+ G) (x : DimEuler2) :
    f x = euler x • f 1 := by
  have hbase : ∀ y : DimEuler, f (ofDE y) = DimEuler.euler y • f 1 := fun y =>
    DimEuler.addHom_eq (f.comp ofDEHom.toAddMonoidHom) y
  cases x with
  | ofDE y => exact hbase y
  | dom k b =>
    -- `dom k 0` is idempotent, and `dom k b = dom k 0 + ofDE (pos 0 b)`
    have h0 : f (dom k 0) = 0 := by
      have h : dom k 0 + dom k 0 = dom k 0 := by
        show DimEuler2.add _ _ = _; simp [DimEuler2.add]
      have := congrArg f h
      rw [map_add] at this
      exact left_eq_add.mp this.symm
    have h : dom k b = dom k 0 + ofDE (.pos 0 b) := by
      show _ = DimEuler2.add _ _; simp [DimEuler2.add]
    conv_lhs => rw [h, map_add, h0, hbase, zero_add]
    rfl

/-- **The groupification of `𝒪 ⌞ 𝒪` is `ℤ`**, through the Euler characteristic. -/
noncomputable def groupEquiv : GrothendieckAddGroup DimEuler2 ≃+ ℤ :=
  groupEquivOfFactor euler.toAddMonoidHom
    (fun n => ⟨ofDE (.pos 0 n), rfl⟩)
    (fun f => ⟨(zmultiplesHom _ (f 1)), by
      ext x
      simp [addHom_eq f x]⟩)

theorem groupEquiv_of (x : DimEuler2) : groupEquiv (GrothendieckAddGroup.of x) = euler x := by
  simp [groupEquiv, groupEquivOfFactor, GrothendieckAddGroup.lift]

end DimEuler2

end PseudoExp.Section4
