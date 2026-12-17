import GaussianZ.Extensions.Contact
import GaussianZ.Extensions.Residual
import GaussianZ.Extensions.Support
import GaussianZ.Extensions.CriticalSlope

/-!
# Raw-parameter and degenerate-case regressions

These checks deliberately exercise boundaries rather than merely restating the
positive-domain theorems. The first example distinguishes the corrected
`B²-64AQ` discriminant from the retracted `B²-16AQ` expression. The residual
identity is checked at vector dimension zero, and the geometric zero-rate and
zero-weight cases are checked separately. No singular-Gaussian KL assertion or
empty-message coding assertion is made by these scalar tests.
-/

noncomputable section

namespace GaussianZ.EdgeCases

open GaussianZ ContactAlgebra
open scoped Matrix

/-- At `A=N=1,Q=20`, the retracted discriminant is positive while the correct
one is negative. Thus this is a real regression against reintroducing the old
formula, not just a check that both expressions happen to have one sign. -/
theorem discriminant_correction_regression :
    ContactAlgebra.contactDiscriminant (1 : ℝ) 1 20 = -389756 / 441 ∧
      0 < (ContactAlgebra.contactLinearCoeff (1 : ℝ) 1 20) ^ 2 - 16 * 1 * 20 := by
  constructor <;>
    norm_num [ContactAlgebra.contactDiscriminant, ContactAlgebra.contactLinearCoeff,
      ContactAlgebra.contactWidth, ContactAlgebra.contactTheta,
      ContactAlgebra.degradedContactWeight]

/-- Consequently no positive `ell` passes the exact quadratic test at those
raw parameters, despite positivity of the old discriminant expression. -/
theorem no_positive_ell_at_discriminant_regression :
    ¬ ∃ ell : ℝ, 0 < ell ∧
      ContactAlgebra.GeneralizedIntermediate (1 : ℝ) 1 20 ell := by
  rw [ContactAlgebra.contact_feasibility (by norm_num) (by norm_num) (by norm_num)]
  rw [discriminant_correction_regression.1]
  norm_num [ContactAlgebra.contactLinearCoeff, ContactAlgebra.contactWidth,
    ContactAlgebra.contactTheta, ContactAlgebra.degradedContactWeight]

/-- At zero vector dimension the width logarithm has coefficient zero, so no
positivity or nonzero-width premise is required for this algebraic identity. -/
theorem normalizedCloudResidual_zero_dimension (u w B I2 D2 : ℝ) :
    Residual.normalizedCloudResidual 0 u w B I2 D2 =
      Residual.cloudResidual B I2 D2 := by
  simp [Residual.normalizedCloudResidual, Residual.cloudResidual]

/-- The zero-dimensional matrix instance is covered by the same Hessian sign
proof; its posterior-covariance premise is genuine even though the matrix is
empty. -/
theorem empty_matrix_hessian {t w : ℝ} (ht : 0 < t) (hwt : w ≤ t) (hw : 0 < w) :
    (-Residual.cloudHessian (n := Fin 0) t w 0).PosSemidef := by
  exact Residual.neg_cloudHessian_posSemidef ht hwt hw Matrix.PosSemidef.zero

/-- The scalar point-to-point expression vanishes at zero power. -/
theorem zero_power_rate : Support.gaussianCapacity 0 = 0 :=
  Support.gaussianCapacity_zero

/-- Exact support on the singleton zero-rate region is valid at every scalar
weight. This is geometry of a specified set, not an empty-message code claim. -/
theorem zero_rate_support (β : ℝ) :
    Extensions.HasWeightedSupport ({(0, 0)} : Set Extensions.RatePair) β 0 := by
  constructor
  · exact ⟨(0, 0), rfl, by simp [Extensions.weighted]⟩
  · rintro _ ⟨r, hr, rfl⟩
    have hr0 : r = (0, 0) := by simpa using hr
    subst r
    simp [Extensions.weighted]

/-- The Sato-ray geometric argument includes weight zero. -/
theorem sato_ray_zero_weight {C : Set Support.RatePair}
    {βS C₁ R₂star : ℝ} (hβS : 0 < βS)
    (hbase : Support.ExactWeightedSupport C βS (C₁ + βS * R₂star))
    (hfirst : ∀ r ∈ C, r.1 ≤ C₁) (hendpoint : (C₁, R₂star) ∈ C) :
    Support.ExactWeightedSupport C 0 (C₁ + 0 * R₂star) :=
  Support.sato_endpoint_ray hβS hbase hfirst hendpoint le_rfl hβS.le

/-- The totalized variance formula is not a real-valued singular-Gaussian KL
extension: at actual variance zero it is negative (Mathlib has `log 0 = 0`).
Nonsingular variance hypotheses therefore cannot be dropped silently. -/
theorem singular_variance_formula_negative : Residual.scalarGaussianKL 0 1 < 0 := by
  norm_num [Residual.scalarGaussianKL, Real.log_zero]

/-- At the degenerate reproduction, the scalar post and physical-width cloud
slacks vanish. This is the source's atom-like residual boundary, stated without
promoting it to a measure-theoretic atom/KL attainment theorem. -/
theorem degenerate_reproduction_zero_slacks (beta Rrot : ℝ) :
    Residual.intermediateResidual beta 0 0 0 = 0 ∧
      Residual.cloudResidual 0 0 0 = 0 := by
  have h := Residual.degenerate_reproduction_original_slacks beta Rrot
  exact ⟨h.1, h.2.1⟩

/-- The two different test widths have opposite cloud-residual signs. -/
theorem different_widths_have_opposite_signs :
    Residual.normalizedCloudResidual 1 (1 / 2) 4
      (Residual.gaussianKernelB (1 / 2) (1 / 2))
      (Residual.gaussianMutualInformation (1 / 2) 4) 0 < 0 ∧
    0 < Residual.normalizedCloudResidual 1 4 4
      (Residual.gaussianKernelB (1 / 2) 4)
      (Residual.gaussianMutualInformation (1 / 2) 4) 0 :=
  ⟨Residual.smaller_width_cloud_neg, Residual.physical_width_cloud_pos⟩

/-- The covariance defect persists in its complete reduced domain. -/
theorem covariance_defect_witness :
    CriticalSlope.CovarianceAudit.ReducedCovarianceDomain
      (1 / 2) (1 / 4) 2 2 2 1 (1 / 2) 1 3 ∧
      (1 / 2 : ℝ) ≠ 19 / 16 :=
  ⟨CriticalSlope.CovarianceAudit.counterexample_in_reducedCovarianceDomain,
    CriticalSlope.CovarianceAudit.manuscript_outputTwoStep_counterexample.2.2⟩

end GaussianZ.EdgeCases

#print axioms GaussianZ.EdgeCases.discriminant_correction_regression
#print axioms GaussianZ.EdgeCases.no_positive_ell_at_discriminant_regression
#print axioms GaussianZ.EdgeCases.normalizedCloudResidual_zero_dimension
#print axioms GaussianZ.EdgeCases.empty_matrix_hessian
#print axioms GaussianZ.EdgeCases.zero_rate_support
#print axioms GaussianZ.EdgeCases.sato_ray_zero_weight
#print axioms GaussianZ.EdgeCases.singular_variance_formula_negative
#print axioms GaussianZ.EdgeCases.degenerate_reproduction_zero_slacks
#print axioms GaussianZ.EdgeCases.different_widths_have_opposite_signs
#print axioms GaussianZ.EdgeCases.covariance_defect_witness
