import GaussianZ.Extensions.Contact
import GaussianZ.Extensions.Support
import GaussianZ.Extensions.Region
import GaussianZ.Extensions.CriticalSlope

/-!
# Cross-module contact and Costa-example adapters

This file checks that the independently developed contact, support and region
modules use the same traditional formulas. The numerical Costa certificate is
proved at raw parameters `A=N=1`, `Q=65`, `ell=8`. Its analytic scalar facts
are separate from `CostaContactInput`: a physical contact upper bound and
endpoint attainment are still required for the weighted-support conclusion.
-/

noncomputable section

namespace GaussianZ.Integration

open GaussianZ ContactAlgebra

/-- The normalized and traditional contact weights are definitionally the same
formula after the proved field normalization. -/
theorem degradedWeight_eq_supportContactWeight {a P₂ v : ℝ}
    (ha : a ≠ 0) (hP₂ : P₂ ≠ 0) (hA : 1 + v ≠ 0) :
    ContactAlgebra.degradedContactWeight (1 + v) (1 / a ^ 2 - 1) (P₂ / a ^ 2) =
      Support.contactWeight a P₂ v := by
  simpa only [Support.contactWeight] using
    ContactAlgebra.degradedContactWeight_traditional ha hP₂ hA

/-- The extension's `(a²,a⁻²,v,P₂)` weight is the same traditional weight. -/
theorem extensionsWeight_eq_supportContactWeight {a P₂ v : ℝ}
    (ha : a ≠ 0) (hP₂ : P₂ ≠ 0) :
    Extensions.contactWeight (a ^ 2) (1 / a ^ 2) v P₂ =
      Support.contactWeight a P₂ v := by
  unfold Extensions.contactWeight Support.contactWeight
  field_simp
  ring

/-- Region geometry and scalar support use the same contact weight. -/
theorem region_contactBeta_eq_supportContactWeight (p : Region.Params) (v : ℝ) :
    Region.contactBeta p v = Support.contactWeight p.a p.P₂ v := rfl

/-- Region geometry and scalar support use the same Gaussian curve point. -/
theorem region_gaussianPoint_eq_supportPoint (p : Region.Params) (v : ℝ) :
    Region.gaussianPoint p v =
      (Support.supportRate1 p.a p.P₁ p.P₂ v, Support.supportRate2 p.a p.P₂ v) := rfl

/-- Region geometry and scalar support use the same Costa endpoint. -/
theorem region_costaPoint_eq_supportCosta (p : Region.Params) :
    Region.costaPoint p = Support.costaEndpoint p.a p.P₁ p.P₂ := rfl

/-- Region geometry and scalar support use the same Sato endpoint. -/
theorem region_satoPoint_eq_supportSato (p : Region.Params) :
    Region.satoPoint p = Support.satoEndpoint p.a p.P₁ p.P₂ := rfl

/-- Region and support weighted objectives are interchangeable. -/
theorem region_weighted_eq_supportWeighted (_p : Region.Params) (β : ℝ)
    (r : Region.RatePair) :
    Region.weightedValue β r = Support.weightedObjective β r := rfl

/-- The critical-slope comparison's degraded weight is the contact weight. -/
theorem critical_degradedBeta_eq_contactWeight {A N Q : ℝ}
    (hA : A ≠ 0) (hQ : Q ≠ 0) :
    CriticalSlope.Comparison.degradedBeta A N Q =
      ContactAlgebra.degradedContactWeight A N Q := by
  symm
  exact ContactAlgebra.degradedContactWeight_eq_source hA hQ

/-- Its companion quadratic coefficient is the same corrected coefficient. -/
theorem critical_companionQuadCoeff_eq {A N Q : ℝ}
    (hA : A ≠ 0) (hQ : Q ≠ 0) :
    CriticalSlope.Comparison.companionQuadCoeff A N Q =
      ContactAlgebra.contactLinearCoeff A N Q := by
  unfold CriticalSlope.Comparison.companionQuadCoeff ContactAlgebra.contactLinearCoeff
  rw [critical_degradedBeta_eq_contactWeight hA hQ]
  rfl

/-- Consequently there is only one `B²-64AQ` discriminant across the two
source developments. -/
theorem critical_companionDiscriminant_eq {A N Q : ℝ}
    (hA : A ≠ 0) (hQ : Q ≠ 0) :
    CriticalSlope.Comparison.companionDiscriminant A N Q =
      ContactAlgebra.contactDiscriminant A N Q := by
  unfold CriticalSlope.Comparison.companionDiscriminant ContactAlgebra.contactDiscriminant
  rw [critical_companionQuadCoeff_eq hA hQ]

/-- The old sufficient certificate really is infeasible at the attachment's
Sato test contact. This does not refute the separate proposed critical dual. -/
theorem critical_sato_no_old_intermediate_certificate :
    ¬ ∃ ell : ℝ, 0 < ell ∧
      ContactAlgebra.GeneralizedIntermediate (2 : ℝ) (9 / 16) 5 ell := by
  intro h
  have hconditions := (ContactAlgebra.contact_feasibility
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 9 / 16)
    (by norm_num : (0 : ℝ) < 5)).mp h
  have heq := critical_companionDiscriminant_eq
    (A := (2 : ℝ)) (N := 9 / 16) (Q := 5) (by norm_num) (by norm_num)
  rw [← heq, CriticalSlope.Comparison.test_companion_sato_discriminant] at hconditions
  norm_num at hconditions

/-- The same old certificate is infeasible at the Costa test contact, again
without any conclusion about the attachment's proposed new dual. -/
theorem critical_costa_no_old_intermediate_certificate :
    ¬ ∃ ell : ℝ, 0 < ell ∧
      ContactAlgebra.GeneralizedIntermediate (1 : ℝ) (9 / 16) 5 ell := by
  intro h
  have hconditions := (ContactAlgebra.contact_feasibility
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 9 / 16)
    (by norm_num : (0 : ℝ) < 5)).mp h
  have heq := critical_companionDiscriminant_eq
    (A := (1 : ℝ)) (N := 9 / 16) (Q := 5) (by norm_num) (by norm_num)
  rw [← heq, CriticalSlope.Comparison.test_companion_costa_discriminant] at hconditions
  norm_num at hconditions

namespace CostaExample

/-- The exact fixed-`8A` threshold is met at `Q=65`, although `65<68`. -/
theorem boundary_at_Q65 : ContactAlgebra.fixedBoundary (1 : ℝ) 1 ≤ 65 := by
  apply (ContactAlgebra.fixedBoundary_nonneg_iff
    (by norm_num) (by norm_num) (by norm_num)).mp
  norm_num [ContactAlgebra.fixedBoundaryPoly,
    ContactAlgebra.fixedBoundaryB, ContactAlgebra.fixedBoundaryC]

/-- The raw corrected quadratic at the Costa example is negative. -/
theorem quadratic_at_ell_eight :
    ContactAlgebra.contactQuadratic (1 : ℝ) 1 65 8 = -124 / 33 := by
  norm_num [ContactAlgebra.contactQuadratic, ContactAlgebra.contactLinearCoeff,
    ContactAlgebra.contactWidth, ContactAlgebra.contactTheta,
    ContactAlgebra.degradedContactWeight]

/-- The example satisfies the actual generalized-intermediate predicate. -/
theorem intermediate :
    ContactAlgebra.GeneralizedIntermediate (1 : ℝ) 1 65 8 := by
  apply (ContactAlgebra.generalizedIntermediate_iff_quadratic
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
  rw [quadratic_at_ell_eight]
  norm_num

/-- The same certificate follows through the fixed-boundary adapter. -/
theorem intermediate_via_boundary :
    ContactAlgebra.GeneralizedIntermediate (1 : ℝ) 1 65 8 := by
  simpa only [mul_one] using
    (ContactAlgebra.fixedEll_intermediate_iff_threshold
      (by norm_num) (by norm_num) (by norm_num)).mpr boundary_at_Q65

/-- The exact rotation coefficient, not an approximation, is at most one. -/
theorem ou_coefficient :
    ContactAlgebra.fixedEllRotationCoefficient (1 : ℝ) 1 65 ≤ 1 := by
  apply (ContactAlgebra.fixedEllRotationCoefficient_iff
    (by norm_num) (by norm_num) (by norm_num)).mpr
  exact ContactAlgebra.fixedEll_ou_of_threshold
    (by norm_num) (by norm_num) (by norm_num) boundary_at_Q65

/-- The general-`ell` OU interface specializes to the same coefficient. -/
theorem general_ou_at_ell_eight :
    ContactAlgebra.generalRotationCoefficient (1 : ℝ) 1 65 (max (8 / (1 : ℝ)) 1) ≤ 1 := by
  have hmax : max (8 / (1 : ℝ)) 1 = 8 := by norm_num
  rw [hmax]
  simpa only [generalRotationCoefficient, fixedEllRotationCoefficient] using ou_coefficient

/-- The simple per-contact line is not available at this example. -/
theorem simple_line_not_available : ¬ (62 * (1 : ℝ) + 6 * 1 ≤ 65) := by
  norm_num

/-- The strengthened full-region line is not available at `P₂=65/2`. -/
theorem strengthened_full_line_not_available :
    ¬ (6 + 56 * (1 / 2 : ℝ) + 62 * (1 / 2 : ℝ) * (1 / 5 : ℝ) ≤ 65 / 2) := by
  norm_num

/-- The older full-region line is not available either. -/
theorem old_full_line_not_available :
    ¬ (7 + 56 * (1 / 2 : ℝ) + 63 * (1 / 2 : ℝ) * (1 / 5 : ℝ) ≤ 65 / 2) := by
  norm_num

/-- Package of scalar checks. There is deliberately no capacity consequence
in this theorem's conclusion. -/
theorem analytic_certificate :
    ContactAlgebra.GeneralizedIntermediate (1 : ℝ) 1 65 8 ∧
      ContactAlgebra.fixedEllRotationCoefficient (1 : ℝ) 1 65 ≤ 1 ∧
      ContactAlgebra.fixedBoundary (1 : ℝ) 1 ≤ 65 ∧
      ¬ (62 * (1 : ℝ) + 6 * 1 ≤ 65) :=
  ⟨intermediate, ou_coefficient, boundary_at_Q65, simple_line_not_available⟩

end CostaExample
end GaussianZ.Integration

#print axioms GaussianZ.Integration.degradedWeight_eq_supportContactWeight
#print axioms GaussianZ.Integration.extensionsWeight_eq_supportContactWeight
#print axioms GaussianZ.Integration.region_gaussianPoint_eq_supportPoint
#print axioms GaussianZ.Integration.critical_companionQuadCoeff_eq
#print axioms GaussianZ.Integration.critical_companionDiscriminant_eq
#print axioms GaussianZ.Integration.critical_sato_no_old_intermediate_certificate
#print axioms GaussianZ.Integration.critical_costa_no_old_intermediate_certificate
#print axioms GaussianZ.Integration.CostaExample.quadratic_at_ell_eight
#print axioms GaussianZ.Integration.CostaExample.intermediate
#print axioms GaussianZ.Integration.CostaExample.ou_coefficient
#print axioms GaussianZ.Integration.CostaExample.analytic_certificate

end
