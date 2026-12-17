import GaussianZ.Analysis.OUStrengthenedLSI
import GaussianZ.Analysis.OUStrengthenedRegularization
import GaussianZ.Analysis.OUGaussianMixtureSmooth

/-!
# Strengthened OU log-Sobolev inequality and contraction

General positive-variance Gaussian mixtures are smooth by the Fourier proof in
`OUGaussianMixtureSmooth`.  That discharges the only remaining analytic
premise of the previously conditional smooth LSI and regularization theorems.
The final contraction uses the original frozen directional MGF and finite
Gaussian-reference KL hypotheses, not an additional smoothness or moment
assumption on the original source.
-/

namespace GaussianZ.OUModel.Strengthened

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators Interval
open GaussianZ.OUModel GaussianZ.OUModel.Dissipation

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Strengthened smooth Gaussian log-Sobolev inequality with no additional
smoothness premise.  Fourier inversion supplies the half-mixture regularity. -/
theorem strengthened_lsi_of_subgaussianMGF
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {K : ℝ} (hK : 1 ≤ K)
    (hmgf : HasSubgaussianMGF μ K) :
    2 * (1 + 1 / (K + 2)) * (klDiv μ (stdGaussian E)).toReal ≤
      relativeFisher μ s.density := by
  exact strengthened_lsi_of_half_contDiff μ s hK hmgf
    (contDiff_vectorMixtureDensity_half μ)

end
end GaussianZ.OUModel.Strengthened

namespace GaussianZ.OUModel.Dissipation

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators Interval
open GaussianZ.OUModel GaussianZ.OUModel.Strengthened

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Strengthened OU contraction under the original frozen hypotheses.**
Only the centered directional K-subGaussian MGF and finite original Gaussian KL
occur as inputs.  The Gaussian-mixture C∞ needed at each regularization is
proved, not assumed; no source moment is added beyond its MGF consequences. -/
theorem ouDeficit_le_rpow_of_subgaussianMGF
    (μ : Measure E) [IsProbabilityMeasure μ] {K : ℝ} (hK : 1 ≤ K)
    (hmgf : HasSubgaussianMGF μ K)
    (hD : klDiv μ (stdGaussian E) ≠ (∞ : ℝ≥0∞))
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ouDeficit μ z ≤ z ^ (1 + 1 / (K + 2)) *
      (klDiv μ (stdGaussian E)).toReal := by
  exact ouDeficit_le_rpow_mul_of_strengthenedLSI_of_contDiff μ hK hmgf hD
    (fun (ν : Measure E) [IsProbabilityMeasure ν]
        (q : SmoothFiniteRelativeFisherSetting ν)
        (hν : HasSubgaussianMGF ν K) ↦
      strengthened_lsi_of_subgaussianMGF ν q hK hν)
    (fun {y} hy ↦ contDiff_vectorMixtureDensity_ou μ y hy) hz0 hz1

/-- The frozen physical K=8 specialization, with exponent 11/10. -/
theorem ouDeficit_le_rpow_eleven_div_ten_of_subgaussianMGF8
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hmgf : HasSubgaussianMGF μ (8 : ℝ))
    (hD : klDiv μ (stdGaussian E) ≠ (∞ : ℝ≥0∞))
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ouDeficit μ z ≤ z ^ (11 / 10 : ℝ) *
      (klDiv μ (stdGaussian E)).toReal := by
  have h := ouDeficit_le_rpow_of_subgaussianMGF μ (K := (8 : ℝ))
    (by norm_num) hmgf hD hz0 hz1
  rw [GaussianZ.OUModel.Referee.frozen_rotation_exponent] at h
  exact h

end
end GaussianZ.OUModel.Dissipation

#print axioms GaussianZ.OUModel.Strengthened.strengthened_lsi_of_subgaussianMGF
#print axioms GaussianZ.OUModel.Dissipation.ouDeficit_le_rpow_of_subgaussianMGF
#print axioms GaussianZ.OUModel.Dissipation.ouDeficit_le_rpow_eleven_div_ten_of_subgaussianMGF8
