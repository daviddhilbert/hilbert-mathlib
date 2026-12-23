/-
Extracted from https://github.com/daviddhilbert/pseudo-exp%2D/blob/86825dbfd9b6ddf483b36f1f9be637bd59dcc4fb/section%201/PseudoExpSection1/Universal.lean
Public declarations and hypotheses are preserved. Original source notices follow.
Definitions are exposed to importing modules (`@[expose]`).
-/
module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Semantics

/-!
# Universal theories

Section 2's `Hypogenous` and `Epigenous` ask for `Theory.IsUniversal`, Mathlib's syntactic notion:
every sentence of the theory is universal. A complete theory of a nonempty structure is never
universal in this sense, since it contains `∃ x, x = x` (`not_isUniversal_completeTheory`). So the
intended theories of Section 1 are the universal parts of complete theories (`univTheory`), which
axiomatize them by the cited results of van den Dries, Macintyre and Marker.
-/

@[expose] public section

namespace PseudoExp.Section1

open FirstOrder FirstOrder.Language

universe u v w

/-- A complete theory of a nonempty structure is never syntactically universal: it contains the
sentence `∃ x, x = x`. -/
theorem not_isUniversal_completeTheory (L : Language.{u, v}) (M : Type w) [L.Structure M]
    [Nonempty M] : ¬ (L.completeTheory M).IsUniversal := by
  intro h
  let ψ : L.BoundedFormula Empty 1 := (Term.var (Sum.inr 0)).bdEqual (Term.var (Sum.inr 0))
  have hmem : (BoundedFormula.ex ψ : L.Sentence) ∈ L.completeTheory M := by
    show M ⊨ (BoundedFormula.ex ψ : L.Sentence)
    simp [ψ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex]
  have hu := h.isUniversal_of_mem hmem
  change BoundedFormula.IsUniversal ((ψ.not.all).imp ⊥) at hu
  cases hu with
  | of_isQF hq =>
    cases hq with
    | of_isAtomic ha => cases ha
    | imp h1 _ => cases h1 with
      | of_isAtomic ha => cases ha

/-- The universal closure of a universal formula is universal. -/
theorem isUniversal_alls {L : Language.{u, v}} {α : Type*} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsUniversal → φ.alls.IsUniversal
  | 0, _, h => h
  | _ + 1, φ, h => (isUniversal_alls (φ := ∀' φ) h.all :)

/-- The universal part of the complete theory of `M`: the universal sentences true in `M`. -/
@[expose] def univTheory (L : Language.{u, v}) (M : Type w) [L.Structure M] : L.Theory :=
  {φ | M ⊨ φ ∧ φ.IsUniversal}

instance (L : Language.{u, v}) (M : Type w) [L.Structure M] : (univTheory L M).IsUniversal :=
  ⟨fun _ h => h.2⟩

instance model_univTheory (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    M ⊨ univTheory L M :=
  ⟨fun _ h => h.1⟩

theorem univTheory_subset_completeTheory (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    univTheory L M ⊆ L.completeTheory M :=
  fun _ h => h.1

/-- **Transfer of quantifier-free statements.** A quantifier-free formula that holds for all
tuples of `M` holds for all tuples of every model of the universal part of `Th(M)`. -/
theorem realize_of_univTheory {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {N : Type*} [L.Structure N] [hN : N ⊨ univTheory L M] {n : ℕ}
    (φ : L.BoundedFormula Empty n) (hφ : φ.IsQF)
    (hM : ∀ (v : Empty → M) (xs : Fin n → M), φ.Realize v xs)
    (v : Empty → N) (xs : Fin n → N) : φ.Realize v xs := by
  have hmem : (φ.alls : L.Sentence) ∈ univTheory L M := by
    refine ⟨?_, isUniversal_alls hφ.isUniversal⟩
    show (φ.alls : L.Formula Empty).Realize default
    rw [BoundedFormula.realize_alls]
    exact hM _
  have hN' : (φ.alls : L.Formula Empty).Realize v := by
    have h := hN.realize_of_mem _ hmem
    have hv : v = default := Subsingleton.elim _ _
    subst hv
    exact h
  rw [BoundedFormula.realize_alls] at hN'
  exact hN' xs

end PseudoExp.Section1
