import GaussianZ.RD.AtomVariation
import GaussianZ.RD.GaussianCloud

/-! # Gaussian instantiations of the atomic cloud variation -/

namespace GaussianZ.RD

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal InnerProductSpace

variable {ι : Type*} [Fintype ι]

lemma gaussian_atomMixture_cloud_toReal (ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ξ] {ell : ℝ} (hell : 0 < ell)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (j y : EuclideanSpace ℝ ι) :
    gaussianCloud (atomMixture ξ ε j) ell y =
      gaussianCloud ξ ell y *
        (1 + ε * (atomRatio ξ (gaussianWeight ell) y j - 1)) := by
  exact atomMixture_cloudMass_toReal ξ (measurable_gaussianWeight ell) hε hε1 j y
    (gaussianCloudMass_pos ξ ell y).ne' (gaussianCloudMass_lt_top ξ hell y).ne
    ENNReal.ofReal_ne_top

/-- Gaussian form of the pointwise one-sided atom logarithm bound. -/
theorem neg_two_le_gaussian_atomMixture_log_div
    (ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) {ε : ℝ} (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (j y : EuclideanSpace ℝ ι) :
    -2 ≤ Real.log (gaussianCloud (atomMixture ξ ε j) ell y /
      gaussianCloud ξ ell y) / ε := by
  exact neg_two_le_atomMixture_log_div ξ (measurable_gaussianWeight ell) hε hεhalf j y
    (gaussianCloudMass_pos ξ ell y).ne' (gaussianCloudMass_lt_top ξ hell y).ne
    ENNReal.ofReal_ne_top

end
end GaussianZ.RD
