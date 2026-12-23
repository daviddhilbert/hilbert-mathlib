/-
Extracted from https://github.com/daviddhilbert/pseudo-exp%2D/blob/86825dbfd9b6ddf483b36f1f9be637bd59dcc4fb/section%202/PseudoExpSection2/Relativize.lean
Public declarations and hypotheses are preserved. Original source notices follow.
Definitions are exposed to importing modules (`@[expose]`).
-/
module

public import Mathlib.ModelTheory.Semantics
public import Mathlib.Tactic.FinCases

/-!
# Relativization of formulas to a predicate

(Ax. 1) of Definition 2.11 says that the predicate `K`, with `exp` and `log`, is a model of
`T_exp`. As a set of first-order sentences, this is the relativization of the sentences of
`T_exp` to `K`, read in `L_TK` through the language map `L_exp → L_TK`.

`relativizeMap g P φ` translates an `L`-formula `φ` along `g : L →ᴸ L'` and bounds each quantifier
by the unary `L'`-relation `P`. If the set `S` defined by `P` is closed under the function
symbols coming from `L`, and `S` carries the induced `L`-structure, then a relativized sentence
holds in `M` exactly when the sentence holds in `S` (`model_relativizeMap_iff`).

The construction does not depend on the paper; it is stated for arbitrary languages.
-/

@[expose] public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure

variable {L : Language} {L' : Language} (g : L →ᴸ L') (P : L'.Relations 1)

/-- Translate along `g` and bound every quantifier by `P`. -/
@[expose] def relativizeMap {α : Type*} : ∀ {n}, L.BoundedFormula α n → L'.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (g.onTerm t₁) (g.onTerm t₂)
  | _, .rel R ts => .rel (g.onRelation R) (fun i => g.onTerm (ts i))
  | _, .imp φ ψ => .imp (relativizeMap φ) (relativizeMap ψ)
  | n, .all φ => .all (.imp (P.boundedFormula₁ (Term.var (Sum.inr (Fin.last n))))
      (relativizeMap φ))

variable {M : Type*} [L'.Structure M] {S : Set M} [L.Structure S]

theorem realize_onTerm_val
    (hfun : ∀ {n} (f : L.Functions n) (x : Fin n → S),
      ((funMap f x : S) : M) = funMap (g.onFunction f) (fun i => (x i : M)))
    {β : Type*} (t : L.Term β) (w : β → S) :
    (g.onTerm t).realize (fun b => (w b : M)) = ((t.realize w : S) : M) := by
  induction t with
  | var => rfl
  | func f ts ih =>
    simp only [LHom.onTerm, Term.realize_func, hfun]
    congr 1
    funext i
    exact ih i

theorem realize_relativizeMap
    (hP : ∀ x : M, RelMap P ![x] ↔ x ∈ S)
    (hfun : ∀ {n} (f : L.Functions n) (x : Fin n → S),
      ((funMap f x : S) : M) = funMap (g.onFunction f) (fun i => (x i : M)))
    (hrel : ∀ {n} (r : L.Relations n) (x : Fin n → S),
      RelMap r x ↔ RelMap (g.onRelation r) (fun i => (x i : M)))
    {α : Type*} {n : ℕ} (φ : L.BoundedFormula α n) (v : α → S) (xs : Fin n → S) :
    (relativizeMap g P φ).Realize (fun a => (v a : M)) (fun i => (xs i : M)) ↔
      φ.Realize v xs := by
  have helim : ∀ {k} (ys : Fin k → S),
      Sum.elim (fun a => (v a : M)) (fun i => (ys i : M)) = fun b => ((Sum.elim v ys b : S) : M) := by
    intro k ys; funext b; cases b <;> rfl
  induction φ with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    simp only [relativizeMap, BoundedFormula.Realize, helim, realize_onTerm_val g hfun]
    exact Subtype.val_injective.eq_iff
  | rel R ts =>
    simp only [relativizeMap, BoundedFormula.Realize, helim, realize_onTerm_val g hfun, hrel]
  | imp φ ψ ih₁ ih₂ =>
    simp only [relativizeMap, BoundedFormula.Realize]
    exact imp_congr (ih₁ xs) (ih₂ xs)
  | all φ ih =>
    rename_i k
    simp only [relativizeMap, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_rel₁, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
    have hsnoc : ∀ y : S, (Fin.snoc (fun i => (xs i : M)) (y : M) : Fin (k + 1) → M) =
        fun i => ((Fin.snoc (α := fun _ => S) xs y i : S) : M) := by
      intro y
      exact (Fin.comp_snoc (Subtype.val : S → M) xs y).symm
    constructor
    · intro h y
      have hy := h (y : M) ((hP _).mpr y.2)
      rw [hsnoc y] at hy
      exact (ih _).mp hy
    · intro h x hx
      have hxS : x ∈ S := (hP x).mp hx
      have := (ih (Fin.snoc xs ⟨x, hxS⟩)).mpr (h ⟨x, hxS⟩)
      rwa [← hsnoc ⟨x, hxS⟩] at this

/-- A relativized sentence holds in `M` exactly when the sentence holds in `S`. -/
theorem model_relativizeMap_iff
    (hP : ∀ x : M, RelMap P ![x] ↔ x ∈ S)
    (hfun : ∀ {n} (f : L.Functions n) (x : Fin n → S),
      ((funMap f x : S) : M) = funMap (g.onFunction f) (fun i => (x i : M)))
    (hrel : ∀ {n} (r : L.Relations n) (x : Fin n → S),
      RelMap r x ↔ RelMap (g.onRelation r) (fun i => (x i : M)))
    (φ : L.Sentence) : M ⊨ relativizeMap g P φ ↔ S ⊨ φ := by
  have h := realize_relativizeMap g P hP hfun hrel φ (default : Empty → S) (default : Fin 0 → S)
  have h1 : (fun a => ((default : Empty → S) a : M)) = default := funext (fun a => a.elim)
  have h2 : (fun i => ((default : Fin 0 → S) i : M)) = default := funext (fun i => i.elim0)
  rw [h1, h2] at h
  exact h

end PseudoExp.Section2
