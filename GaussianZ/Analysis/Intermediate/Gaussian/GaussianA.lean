import GaussianZ.Analysis.Intermediate.Gaussian.Output

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

namespace GaussianZ.Analysis.Intermediate

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Completing the square identifies the normalized Gaussian cloud with the
intermediate-A tilted integral, up to the channel Gaussian density. -/
lemma gaussianCloud_eq_tiltedIntegral_mul_exp
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {ell : ℝ} (hell : 0 < ell) (q z : EuclideanSpace ℝ ι) :
    RD.gaussianCloud ν ell (q + z) =
      tiltedIntegral ν ell 1 1 q z * Real.exp (RD.gaussianLogDensity ell z) := by
  rw [RD.gaussianCloud_eq_integral, tiltedIntegral, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with j
  rw [tiltedKernel, ← Real.exp_add]
  congr 1
  unfold RD.gaussianLogDensity
  rw [show q + z - j = (q - j) + z by abel, norm_add_sq_real,
    real_inner_comm (q - j) z]
  ring

/-- The A-term is exactly the log channel density minus the log normalized
cloud density. -/
theorem tiltedLog_one_one_eq_logDensity_sub_log_cloud
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {ell : ℝ} (hell : 0 < ell) (q z : EuclideanSpace ℝ ι) :
    tiltedLog ν ell 1 1 q z =
      RD.gaussianLogDensity ell z - Real.log (RD.gaussianCloud ν ell (q + z)) := by
  have hInt : tiltedIntegral ν ell 1 1 q z =
      RD.gaussianCloud ν ell (q + z) / Real.exp (RD.gaussianLogDensity ell z) := by
    apply (eq_div_iff (Real.exp_ne_zero _)).2
    exact (gaussianCloud_eq_tiltedIntegral_mul_exp ν hell q z).symm
  rw [tiltedLog, hInt, Real.log_div (RD.gaussianCloud_pos ν hell (q + z)).ne'
    (Real.exp_ne_zero _), Real.log_exp]
  ring

lemma log_gaussianNoiseDensity_toReal (ell : ℝ) (z : EuclideanSpace ℝ ι) :
    Real.log ((gaussianNoiseDensity ell z).toReal) = RD.gaussianLogDensity ell z := by
  unfold gaussianNoiseDensity RD.gaussianWeight
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  unfold RD.gaussianLogDensity
  simp only [zero_sub, norm_neg]

end
end GaussianZ.Analysis.Intermediate
