import GaussianZ.Analysis.Intermediate.BAverage
import GaussianZ.Analysis.Intermediate.RightReference
import GaussianZ.RD.GaussianNormalization
import GaussianZ.ConditionalInformation

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

set_option maxHeartbeats 400000

namespace GaussianZ.Analysis.Intermediate

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Centered finite-dimensional isotropic Gaussian noise, built from its exact
normalized density. -/
def gaussianNoiseDensity (ell : ℝ) (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  RD.gaussianWeight ell 0 x

lemma measurable_gaussianNoiseDensity (ell : ℝ) :
    Measurable (@gaussianNoiseDensity ι _ ell) := by
  change Measurable (RD.gaussianWeight ell (0 : EuclideanSpace ℝ ι))
  exact (RD.measurable_gaussianWeight ell).of_uncurry_left

/-- The actual additive channel law used by the A-term. -/
def gaussianNoise (ell : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  volume.withDensity (gaussianNoiseDensity ell)

lemma gaussianNoise_eq_withDensity (ell : ℝ) :
    gaussianNoise (ι := ι) ell = volume.withDensity (gaussianNoiseDensity ell) := rfl

lemma lintegral_gaussianNoiseDensity {ell : ℝ} (hell : 0 < ell) :
    ∫⁻ x, gaussianNoiseDensity ell x ∂(volume : Measure (EuclideanSpace ℝ ι)) = 1 := by
  exact RD.lintegral_gaussianWeight_volume hell 0

lemma isProbabilityMeasure_gaussianNoise {ell : ℝ} (hell : 0 < ell) :
    IsProbabilityMeasure (gaussianNoise (ι := ι) ell) := by
  constructor
  rw [gaussianNoise, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_gaussianNoiseDensity hell]

end
end GaussianZ.Analysis.Intermediate
