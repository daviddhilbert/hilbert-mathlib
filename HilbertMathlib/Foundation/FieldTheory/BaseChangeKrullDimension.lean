/-
Extracted from https://github.com/daviddhilbert/motivic-integration-and-milnor/blob/c16eb7b6f662cff47d02fb2e6aaaeaacf60ee08112f0afd1c798b6477c439070/section%203/MilnorSection3/Poincare/BaseChangeDimension.lean
(generic core: source lines 12-46; the remaining declarations stay in
motivic-integration-and-milnor). Public declarations and hypotheses are preserved.
-/
import HilbertMathlib.Foundation.FieldTheory.AffineKrullDimension
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization

/-!
# Krull dimension under field extension

Noether normalization and flatness over a field show that extending the coefficients of a
finitely generated algebra preserves its Krull dimension.
-/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace MotivicMilnor.Section3.BaseChangeDimension

/-- The Krull dimension of a finite-type algebra over a field is unchanged after scalar
extension to any larger field. -/
theorem ringKrullDim_tensorProduct (k K A : Type) [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] [Algebra.FiniteType k A] :
    ringKrullDim (K ⊗[k] A) = ringKrullDim A := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · have : Subsingleton (K ⊗[k] A) := subsingleton_iff_zero_eq_one.mp (by
      change 0 = (1 : K) ⊗ₜ[k] (1 : A)
      rw [Subsingleton.elim (1 : A) 0, TensorProduct.tmul_zero])
    rw [ringKrullDim_eq_bot_of_subsingleton, ringKrullDim_eq_bot_of_subsingleton]
  · obtain ⟨d, f, hf, hfinite⟩ := exists_finite_inj_algHom_of_fg k A
    let idK := AlgHom.id k K
    let fK := Algebra.TensorProduct.map idK f
    have hid : idK.Finite := RingHom.Finite.of_surjective _ Function.surjective_id
    have hfKfinite : fK.Finite := RingHom.Finite.tensorProductMap hid hfinite
    have hfK : Function.Injective fK :=
      Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf
    calc
      ringKrullDim (K ⊗[k] A) = ringKrullDim (K ⊗[k] MvPolynomial (Fin d) k) :=
        (hfKfinite.to_isIntegral.ringKrullDim_eq_of_injective hfK).symm
      _ = ringKrullDim (MvPolynomial (Fin d) K) :=
        ringKrullDim_eq_of_ringEquiv (MvPolynomial.algebraTensorAlgEquiv k K).toRingEquiv
      _ = ringKrullDim (MvPolynomial (Fin d) k) := by
        simp
      _ = ringKrullDim A := hfinite.to_isIntegral.ringKrullDim_eq_of_injective hf

end MotivicMilnor.Section3.BaseChangeDimension
