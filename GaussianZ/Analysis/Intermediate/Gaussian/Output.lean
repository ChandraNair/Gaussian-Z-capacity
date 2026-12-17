import GaussianZ.Analysis.Intermediate.Gaussian.ConvolutionDensity

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

namespace GaussianZ.Analysis.Intermediate

noncomputable section

variable {ι : Type*} [Fintype ι]

lemma gaussianNoiseDensity_shift (ell : ℝ) (y q : EuclideanSpace ℝ ι) :
    gaussianNoiseDensity ell (y - q) = RD.gaussianWeight ell y q := by
  unfold gaussianNoiseDensity RD.gaussianWeight RD.gaussianLogDensity
  simp only [zero_sub, norm_neg]

/-- The genuine output law of an arbitrary input convolved with the normalized
isotropic Gaussian channel.  Its density is exactly the normalized Gaussian
cloud; no input density or self-consistency is assumed. -/
theorem translationJoint_snd_gaussianNoise
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {ell : ℝ} (hell : 0 < ell) :
    (GaussianZ.translationJoint ν (gaussianNoise ell)).snd =
      volume.withDensity (RD.cloudMass ν (RD.gaussianWeight ell)) := by
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) hell
  calc
    (GaussianZ.translationJoint ν (gaussianNoise ell)).snd =
        volume.withDensity (fun y ↦ ∫⁻ q, gaussianNoiseDensity ell (y - q) ∂ν) := by
      rw [GaussianZ.translationJoint_snd, gaussianNoise,
        conv_withDensity_right volume ν (gaussianNoiseDensity ell)
          (measurable_gaussianNoiseDensity ell)]
    _ = volume.withDensity (RD.cloudMass ν (RD.gaussianWeight ell)) := by
      apply congrArg (fun m : EuclideanSpace ℝ ι → ℝ≥0∞ ↦ volume.withDensity m)
      funext y
      apply lintegral_congr
      intro q
      exact gaussianNoiseDensity_shift ell y q

end
end GaussianZ.Analysis.Intermediate
