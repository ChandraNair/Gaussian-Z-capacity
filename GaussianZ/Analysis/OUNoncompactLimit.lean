import GaussianZ.Analysis.OURegularity
import GaussianZ.Analysis.OUCompactC1

namespace GaussianZ.OUModel.DeBruijn
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
open GaussianZ.OUModel GaussianZ.OUModel.Dissipation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Unconditional compact-cutoff approximation of the OU dissipation.  No
interchange on the time-derivative side is asserted here. -/
theorem tendsto_two_z_integral_timeDeriv_ouNoncompactTest
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    Tendsto (fun n : ℕ ↦ (2 * z) * (∫ y : E,
      (∫ h : E, ouDensityTimeDeriv z h y ∂μ) *
        ouNoncompactTest (ouLogRatio μ z) n y ∂volume)) atTop
      (𝓝 (z * ouConditionalSourceScoreSq μ s z)) := by
  have hsecond := integrable_norm_sq_of_smoothFiniteRelativeFisherSetting μ s
  have heq : (fun n : ℕ ↦ (2 * z) * (∫ y : E,
      (∫ h : E, ouDensityTimeDeriv z h y ∂μ) *
        ouNoncompactTest (ouLogRatio μ z) n y ∂volume)) =
      (fun n : ℕ ↦ ∫ y : E,
        vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z) y *
          inner ℝ (vectorMixtureRelativeScore μ (Real.sqrt z) (ouNoiseVariance z) y)
            (gradient (ouNoncompactTest (ouLogRatio μ z) n) y) ∂volume) := by
    funext n
    exact integral_ouDensityTimeDeriv_mul_compact_mixture_c1 μ hsecond hz0 hz1 _
      (ouNoncompactTest_contDiff_one (contDiff_one_ouLogRatio μ hz1) n)
      (ouNoncompactTest_hasCompactSupport _ _)
  rw [heq]
  exact tendsto_integral_ouNoncompactTest_score μ s hz0 hz1

/-- The remaining output-side interchange, isolated as one integrability
statement.  Under it, the noncompact weak identity follows. -/
theorem integral_two_z_timeDeriv_mul_logRatio_eq_zMulConditional_of_integrable
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (houtput : Integrable (fun y : E ↦
      (∫ h : E, ouDensityTimeDeriv z h y ∂μ) * ouLogRatio μ z y) volume) :
    (2 * z) * (∫ y : E, (∫ h : E, ouDensityTimeDeriv z h y ∂μ) *
      ouLogRatio μ z y ∂volume) = z * ouConditionalSourceScoreSq μ s z := by
  let D : E → ℝ := fun y ↦ ∫ h : E, ouDensityTimeDeriv z h y ∂μ
  let L : E → ℝ := ouLogRatio μ z
  have hL : ContDiff ℝ 1 L := contDiff_one_ouLogRatio μ hz1
  have hD : Measurable D := measurable_ouVolumeTimeDeriv μ z
  have hdct : Tendsto (fun n : ℕ ↦ ∫ y : E, D y * ouNoncompactTest L n y ∂volume)
      atTop (𝓝 (∫ y : E, D y * L y ∂volume)) := by
    apply tendsto_integral_of_dominated_convergence
      (bound := fun y : E ↦ ‖D y * L y‖)
    · intro n
      exact (hD.mul (ouNoncompactTest_contDiff_one hL n).continuous.measurable).aestronglyMeasurable
    · exact houtput.norm
    · intro n
      filter_upwards with y
      change |D y * ouNoncompactTest L n y| ≤ |D y * L y|
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_ouNoncompactTest_le L n y) (abs_nonneg _)
    · filter_upwards with y
      exact tendsto_const_nhds.mul (tendsto_ouNoncompactTest L y)
  have hscaled : Tendsto (fun n : ℕ ↦ (2 * z) *
      (∫ y : E, D y * ouNoncompactTest L n y ∂volume)) atTop
      (𝓝 ((2 * z) * ∫ y : E, D y * L y ∂volume)) := tendsto_const_nhds.mul hdct
  exact tendsto_nhds_unique hscaled
    (tendsto_two_z_integral_timeDeriv_ouNoncompactTest μ s hz0 hz1)

end
end GaussianZ.OUModel.DeBruijn

#print axioms GaussianZ.OUModel.DeBruijn.tendsto_two_z_integral_timeDeriv_ouNoncompactTest
#print axioms GaussianZ.OUModel.DeBruijn.integral_two_z_timeDeriv_mul_logRatio_eq_zMulConditional_of_integrable
