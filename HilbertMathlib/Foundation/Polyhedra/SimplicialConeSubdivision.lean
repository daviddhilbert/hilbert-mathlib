/-
Extracted from https://github.com/daviddhilbert/Thom-Sebastiani-formula/blob/8f94557b176f45d19d84065db5f94c4d97e7c128/section%207/AllExponentSection7/ContactSimplicial.lean
(generic core: source lines 48-320; the remaining declarations stay in
Thom-Sebastiani-formula). Public declarations and hypotheses are preserved.
Made public here (private in the source): ratOpenSpan, ratCone_subdivision.
-/
import HilbertMathlib.Foundation.Polyhedra.Triangulation

/-!
# Simplicial subdivision of rational cones

A rational cone cut out by integral linear equations and strict inequalities is a finite disjoint
union of open positive spans of linearly independent rational vectors (`ratCone_subdivision`): cone
off a triangulation of its trace on the boundary of the unit box, and add the origin if needed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace AllExponent.Section7

open Classical


/-- The open positive span of a family of rational vectors. -/
def ratOpenSpan {r k : ℕ} (G : Fin r → Fin k → ℚ) : Set (Fin k → ℚ) :=
  {t | ∃ x : Fin r → ℚ, (∀ j, 0 < x j) ∧ ∀ i, t i = ∑ j, G j i * x j}

section

open DiamondIntegral.Section8.Prism
open DiamondIntegral.Section8

private theorem ratOpenSpan_iff_ray {k d : ℕ} (v : Fin (d + 1) → Fin k → ℚ)
    (t : Fin k → ℚ) :
    t ∈ ratOpenSpan v ↔
      ∃ a : ℚ, 0 < a ∧ ∃ z ∈ SimplexSeries.openSimplex v, ∀ i, t i = a * z i := by
  constructor
  · rintro ⟨x, hx, ht⟩
    let a := ∑ j, x j
    have ha : 0 < a := Finset.sum_pos (fun j _ => hx j) Finset.univ_nonempty
    let b := fun j => x j / a
    have hb (j) : 0 < b j := div_pos (hx j) ha
    have hsum : ∑ j, b j = 1 := by
      dsimp [b]
      rw [← Finset.sum_div]
      exact div_self ha.ne'
    let z := fun i => ∑ j, b j * v j i
    refine ⟨a, ha, z, ⟨b, hb, hsum, fun _ => rfl⟩, fun i => ?_⟩
    rw [ht i]
    simp only [z, b, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  · rintro ⟨a, ha, z, ⟨b, hb, _, hz⟩, ht⟩
    refine ⟨fun j => a * b j, fun j => mul_pos ha (hb j), fun i => ?_⟩
    rw [ht i, hz i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

private def unitBoxBoundary (k : ℕ) : Set (Fin k → ℚ) :=
  {x | (∀ i, |x i| ≤ 1) ∧ ∃ i, |x i| = 1}

private theorem unitBoxBoundary_ray_unique {k : ℕ} {t z w : Fin k → ℚ} {a b : ℚ}
    (hz : z ∈ unitBoxBoundary k) (hw : w ∈ unitBoxBoundary k)
    (ha : 0 < a) (hb : 0 < b) (htz : ∀ i, t i = a * z i)
    (htw : ∀ i, t i = b * w i) : z = w := by
  have habs {x : Fin k → ℚ} {c : ℚ} (hc : 0 < c) (htx : ∀ i, t i = c * x i) (i) :
      |t i| = c * |x i| := by rw [htx, abs_mul, abs_of_pos hc]
  obtain ⟨i, hi⟩ := hz.2
  obtain ⟨j, hj⟩ := hw.2
  have hab : a ≤ b := calc
    a = |t i| := by rw [habs ha htz, hi, mul_one]
    _ = b * |w i| := habs hb htw i
    _ ≤ b := mul_le_of_le_one_right hb.le (hw.1 i)
  have hba : b ≤ a := calc
    b = |t j| := by rw [habs hb htw, hj, mul_one]
    _ = a * |z j| := habs ha htz j
    _ ≤ a := mul_le_of_le_one_right ha.le (hz.1 j)
  have heq := le_antisymm hab hba
  funext i
  exact mul_left_cancel₀ ha.ne' ((htz i).symm.trans (heq ▸ htw i))

private theorem unitBoxBoundary_exists_ray {k : ℕ} (t : Fin k → ℚ) (ht : t ≠ 0) :
    ∃ a : ℚ, 0 < a ∧ ∃ z ∈ unitBoxBoundary k, ∀ i, t i = a * z i := by
  classical
  have hnonzero : ∃ i, t i ≠ 0 := by
    by_contra! h
    exact ht (funext h)
  obtain ⟨i, hi⟩ := hnonzero
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_max_image Finset.univ (fun j => |t j|) ⟨i, Finset.mem_univ i⟩
  let a := |t j|
  have ha : 0 < a := (abs_pos.mpr hi).trans_le (hj i (Finset.mem_univ i))
  have habs (l : Fin k) : |t l / a| = |t l| / a := by
    rw [abs_div, abs_of_pos ha]
  refine ⟨a, ha, fun l => t l / a, ⟨fun l => ?_, ⟨j, ?_⟩⟩, fun l => ?_⟩
  · rw [habs]
    exact (div_le_one ha).2 (hj l (Finset.mem_univ l))
  · rw [habs]
    exact div_self ha.ne'
  · field_simp

private theorem ratOpenSpan_zero_dim {k : ℕ} (v : Fin 0 → Fin k → ℚ) :
    ratOpenSpan v = {0} := by
  ext t
  simp [ratOpenSpan, funext_iff]

/-- Coning the simplices of a triangulation on the unit box boundary and adding the origin
when it belongs to the cone yields a disjoint simplicial subdivision. -/
theorem ratCone_subdivision {k : ℕ} (E I : Finset (Fin k → ℤ)) :
    ∃ (L : ℕ) (r : Fin L → ℕ) (G : ∀ l, Fin (r l) → Fin k → ℚ),
      (∀ l, LinearIndependent ℚ (G l)) ∧
      (∀ i j, i ≠ j → Disjoint (ratOpenSpan (G i)) (ratOpenSpan (G j))) ∧
      (⋃ l, ratOpenSpan (G l)) =
        {t | (∀ a ∈ E, ∑ i, (a i : ℚ) * t i = 0) ∧
          ∀ a ∈ I, 0 < ∑ i, (a i : ℚ) * t i} := by
  classical
  let D : Set (Fin k → ℚ) :=
    {t | (∀ a ∈ E, ∑ i, (a i : ℚ) * t i = 0) ∧
      ∀ a ∈ I, 0 < ∑ i, (a i : ℚ) * t i}
  have hscale {a : ℚ} (ha : 0 < a) {t z : Fin k → ℚ} (ht : ∀ i, t i = a * z i) :
      t ∈ D ↔ z ∈ D := by
    have hf (b : Fin k → ℤ) : ∑ i, (b i : ℚ) * t i = a * ∑ i, (b i : ℚ) * z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [ht i]; ring
    simp only [D, Set.mem_ofPred_eq, hf, mul_eq_zero, ha.ne', false_or,
      mul_pos_iff_of_pos_left ha]
  let form : (Fin k → ℤ) → AffFun k := fun a => ⟨fun i => a i, 0⟩
  let coord : Fin k → ℚ → AffFun k := fun i b => ⟨Pi.single i 1, -b⟩
  have hform (a : Fin k → ℤ) (t : Fin k → ℚ) :
      (form a).eval t = ∑ i, (a i : ℚ) * t i := by simp [form, AffFun.eval]
  have hcoord (i : Fin k) (b : ℚ) (t : Fin k → ℚ) :
      (coord i b).eval t = t i - b := by
    simp [coord, AffFun.eval, Pi.single_apply, ite_mul, sub_eq_add_neg]
  let F := (E.toList ++ I.toList).map form ++
    (List.finRange k).map (fun i => coord i 1) ++
    (List.finRange k).map (fun i => coord i (-1))
  have hform_mem {a : Fin k → ℤ} (ha : a ∈ E ∨ a ∈ I) : form a ∈ F := by
    have h : a ∈ E.toList ++ I.toList := by simpa using ha
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h))
  have hpos_mem (i : Fin k) : coord i 1 ∈ F :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i)))
  have hneg_mem (i : Fin k) : coord i (-1) ∈ F :=
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i))
  have hsignZero {a b : ℚ} (h : SignType.sign a = SignType.sign b) : a = 0 ↔ b = 0 := by
    rw [← sign_eq_zero_iff, h, sign_eq_zero_iff]
  have hsignPos {a b : ℚ} (h : SignType.sign a = SignType.sign b) : 0 < a ↔ 0 < b := by
    rw [← sign_eq_one_iff, h, sign_eq_one_iff]
  have hsignNeg {a b : ℚ} (h : SignType.sign a = SignType.sign b) : a < 0 ↔ b < 0 := by
    rw [← sign_eq_neg_one_iff, h, sign_eq_neg_one_iff]
  let B := D ∩ unitBoxBoundary k
  have hB : Constructible F B := by
    intro x y hxy
    have hlineq (a) (ha : a ∈ E) :
        (∑ i, (a i : ℚ) * x i = 0) ↔ ∑ i, (a i : ℚ) * y i = 0 := by
      simpa [hform] using hsignZero (hxy (form a) (hform_mem (Or.inl ha)))
    have hlinlt (a) (ha : a ∈ I) :
        (0 < ∑ i, (a i : ℚ) * x i) ↔ 0 < ∑ i, (a i : ℚ) * y i := by
      simpa [hform] using hsignPos (hxy (form a) (hform_mem (Or.inr ha)))
    have hD : x ∈ D ↔ y ∈ D := by
      change ((_ ∧ _) ↔ (_ ∧ _))
      exact and_congr
        (forall₂_congr fun a ha => hlineq a ha)
        (forall₂_congr fun a ha => hlinlt a ha)
    have hxyPos (i) := hxy (coord i 1) (hpos_mem i)
    have hxyNeg (i) := hxy (coord i (-1)) (hneg_mem i)
    have hupper (i) : x i ≤ 1 ↔ y i ≤ 1 := by
      simpa [hcoord, sub_pos, not_lt] using not_congr (hsignPos (hxyPos i))
    have hlower (i) : -1 ≤ x i ↔ -1 ≤ y i := by
      simpa only [hcoord, sub_neg, not_lt] using not_congr (hsignNeg (hxyNeg i))
    have heqPos (i) : x i = 1 ↔ y i = 1 := by
      simpa only [hcoord, sub_eq_zero] using hsignZero (hxyPos i)
    have heqNeg (i) : x i = -1 ↔ y i = -1 := by
      simpa only [hcoord, sub_eq_zero] using hsignZero (hxyNeg i)
    change (x ∈ D ∧ x ∈ unitBoxBoundary k) ↔ (y ∈ D ∧ y ∈ unitBoxBoundary k)
    exact and_congr hD (by
      simp only [unitBoxBoundary, Set.mem_ofPred_eq, abs_le, abs_eq zero_le_one]
      simp only [hupper, hlower, heqPos, heqNeg])
  obtain ⟨T, hT, -⟩ :=
    exists_triangulation_of_constructible F 1 zero_le_one B (fun _ h => h.2.1) hB
  have hsub (l : T.κ) {x : Fin k → ℚ} (hx : x ∈ SimplexSeries.openSimplex (T.vert l)) :
      x ∈ B := by
    rw [← T.cover]
    exact Set.mem_iUnion.mpr ⟨l, hx⟩
  have hlinear (l : T.κ) : LinearIndependent ℚ (T.vert l) := by
    let t : Fin (T.dim l + 1) → ℚ := fun _ => 1 / Fintype.card (Fin (T.dim l + 1))
    let z : Fin k → ℚ := fun i => ∑ j, t j * T.vert l j i
    have ht : HeightChains.IsBary t := HeightChains.isBary_barycentre
    have hz : z ∈ SimplexSeries.openSimplex (T.vert l) := ⟨t, ht.1, ht.2, fun _ => rfl⟩
    obtain ⟨i, hi⟩ := (hsub l hz).2.2
    let b := z i
    have hbm : coord i b ∈ F := by
      rcases (abs_eq (zero_le_one : (0 : ℚ) ≤ 1)).mp hi with h | h
      · rw [show b = 1 from h]
        exact hpos_mem i
      · rw [show b = -1 from h]
        exact hneg_mem i
    have hfix {w : Fin k → ℚ} (hw : w ∈ SimplexSeries.openSimplex (T.vert l)) : w i = b := by
      have hs := hT l (coord i b) hbm w hw z hz
      rw [hcoord, hcoord] at hs
      have h := (hsignZero hs).2 (sub_self b)
      exact sub_eq_zero.mp h
    have hb (j : Fin (T.dim l + 1)) : T.vert l j i = b := by
      have he : (fun j => T.vert l j i - b) = 0 := by
        apply HeightChains.eq_zero_of_zero
        intro w hw
        change HeightChains.ev w ((fun j => T.vert l j i) - (fun _ => b)) = 0
        rw [HeightChains.ev_sub, HeightChains.ev_const hw]
        let x : Fin k → ℚ := fun i => ∑ j, w j * T.vert l j i
        have hx : x ∈ SimplexSeries.openSimplex (T.vert l) := ⟨w, hw.1, hw.2, fun _ => rfl⟩
        exact sub_eq_zero.mpr (hfix hx)
      exact sub_eq_zero.mp (congrFun he j)
    have hb0 : b ≠ 0 := by
      intro h
      have h0 : z i = 0 := h
      simp [h0] at hi
    apply Fintype.linearIndependent_iff.mpr
    intro w hw
    have hsum : (∑ j, w j) = 0 := by
      have hh := congrFun hw i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb, Pi.zero_apply,
        ← Finset.sum_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_right hb0
    apply (affineIndependent_iff_of_fintype ℚ (T.vert l)).mp (T.indep l) w hsum
    rw [Finset.weightedVSub_eq_linear_combination Finset.univ hsum]
    exact hw
  let J := {u : Unit // (0 : Fin k → ℚ) ∈ D} ⊕ T.κ
  let r : J → ℕ := Sum.elim (fun _ => 0) (fun l => T.dim l + 1)
  let v (l : J) : Fin (r l) → Fin k → ℚ :=
    Sum.rec (motive := fun l => Fin (r l) → Fin k → ℚ)
      (fun _ => Fin.elim0) T.vert l
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have hv0 (u : {u : Unit // (0 : Fin k → ℚ) ∈ D}) :
      ratOpenSpan (v (Sum.inl u)) = {0} := ratOpenSpan_zero_dim _
  have hv_mem (l : T.κ) (x : Fin k → ℚ) :
      x ∈ ratOpenSpan (v (Sum.inr l)) ↔
        ∃ a : ℚ, 0 < a ∧ ∃ z ∈ SimplexSeries.openSimplex (T.vert l), ∀ i, x i = a * z i :=
    ratOpenSpan_iff_ray _ _
  have hnotzero (l : T.κ) : (0 : Fin k → ℚ) ∉ ratOpenSpan (v (Sum.inr l)) := by
    intro h
    obtain ⟨a, ha, z, hz, h⟩ := (hv_mem l 0).mp h
    obtain ⟨i, hi⟩ := (hsub l hz).2.2
    have hzi : z i = 0 := (mul_eq_zero.mp (h i).symm).resolve_left ha.ne'
    simp [hzi] at hi
  refine ⟨Fintype.card J, r ∘ e, fun l => v (e l), ?_, ?_, ?_⟩
  · intro l
    change LinearIndependent ℚ (v (e l))
    rcases e l with u | u
    · change LinearIndependent ℚ (fun j : Fin 0 => Fin.elim0 j : Fin 0 → Fin k → ℚ)
      exact linearIndependent_empty_type
    · exact hlinear u
  · intro l l' hne
    have he : e l ≠ e l' := fun h => hne (e.injective h)
    change Disjoint (ratOpenSpan (v (e l))) (ratOpenSpan (v (e l')))
    cases hu : e l <;> cases hw : e l' <;> rename_i u w <;> rw [hu, hw] at he
    · exact (he (congrArg Sum.inl (Subsingleton.elim u w))).elim
    · rw [hv0]
      exact Set.disjoint_singleton_left.mpr (hnotzero w)
    · rw [hv0]
      exact Set.disjoint_singleton_right.mpr (hnotzero u)
    · rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨a, ha, z, hz, hab⟩ := (hv_mem u x).mp hx
      obtain ⟨b, hb, z', hz', hab'⟩ := (hv_mem w x).mp hx'
      have hzz := unitBoxBoundary_ray_unique (hsub u hz).2 (hsub w hz').2 ha hb hab hab'
      exact Set.disjoint_left.mp (T.disjoint u w (fun h => he (congrArg Sum.inr h)))
        hz (hzz ▸ hz')
  · change (⋃ l, ratOpenSpan (v (e l))) = D
    ext x
    constructor
    · intro hx
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx
      cases hu : e l with
      | inl u =>
        rw [hu, hv0, Set.mem_singleton_iff] at hl
        rw [hl]
        exact u.2
      | inr u =>
        rw [hu] at hl
        obtain ⟨a, ha, z, hz, hab⟩ := (hv_mem u x).mp hl
        exact (hscale ha hab).mpr (hsub u hz).1
    · intro hx
      by_cases h0 : x = 0
      · subst x
        let j : J := Sum.inl ⟨(), hx⟩
        refine Set.mem_iUnion.mpr ⟨e.symm j, ?_⟩
        rw [e.apply_symm_apply]
        simp [j, hv0]
      · obtain ⟨a, ha, z, hz, hab⟩ := unitBoxBoundary_exists_ray x h0
        have hzB : z ∈ B := ⟨(hscale ha hab).mp hx, hz⟩
        rw [← T.cover] at hzB
        obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hzB
        refine Set.mem_iUnion.mpr ⟨e.symm (Sum.inr l), ?_⟩
        rw [e.apply_symm_apply]
        exact (hv_mem l x).mpr ⟨a, ha, z, hl, hab⟩

end

end AllExponent.Section7
