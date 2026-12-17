import GaussianZ.Analysis.FiniteFisherMoments
import GaussianZ.Analysis.GlobalSobolevEntropy

/-!
# Finite Fisher to finite Gaussian KL in dimension at least two

The compact-cutoff Stein estimate gives both weighted moments.  A Young
inequality gives global `L¹` control of the Fréchet derivative.  The global
Sobolev theorem and the one-sided entropy/KL bridge finish the proof.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Forget only the finite-Fisher field, retaining the genuine density law. -/
def SmoothFiniteRelativeFisherSetting.toSmoothPositiveDensityGeneral
    {μ : Measure E} (h : SmoothFiniteRelativeFisherSetting μ) :
    SmoothPositiveDensity μ where
  density := h.density
  density_law := h.density_law
  density_positive := h.density_positive
  density_contDiff := h.density_contDiff

lemma integrable_density_volume_general {μ : Measure E} [IsProbabilityMeasure μ]
    (h : SmoothFiniteRelativeFisherSetting μ) : Integrable h.density volume := by
  have hi : Integrable (fun _ : E ↦ (1 : ℝ)) μ := integrable_const _
  rw [h.density_law, integrable_withDensity_iff
    h.density_contDiff.continuous.measurable.ennreal_ofReal (by simp)] at hi
  simpa only [Pi.one_apply, one_mul, ENNReal.toReal_ofReal (h.density_positive _).le] using hi

lemma integral_density_volume_general {μ : Measure E} [IsProbabilityMeasure μ]
    (h : SmoothFiniteRelativeFisherSetting μ) : (∫ x, h.density x) = 1 := by
  have hi : (∫ _ : E, (1 : ℝ) ∂μ) = 1 := by simp
  conv_lhs at hi => rw [h.density_law]
  rw [integral_withDensity_eq_integral_toReal_smul
    h.density_contDiff.continuous.measurable.ennreal_ofReal (by simp)] at hi
  simpa only [ENNReal.toReal_ofReal (h.density_positive _).le, smul_eq_mul, mul_one] using hi

lemma integrable_weighted_relativeFisher_general {μ : Measure E}
    (h : SmoothFiniteRelativeFisherSetting μ) :
    Integrable (fun x ↦ ‖densityRelativeScore h.density x‖ ^ 2 * h.density x) volume := by
  have hi := h.finiteRelativeFisher
  have hi' : Integrable (fun x ↦ ‖densityRelativeScore h.density x‖ ^ 2)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (h.density x))) := by
    rw [← h.density_law]
    exact hi
  rw [integrable_withDensity_iff
    h.density_contDiff.continuous.measurable.ennreal_ofReal (by simp)] at hi'
  simpa only [ENNReal.toReal_ofReal (h.density_positive _).le, smul_eq_mul, mul_comm] using hi' 

lemma integrable_secondMoment_general {μ : Measure E} [IsProbabilityMeasure μ]
    (h : SmoothFiniteRelativeFisherSetting μ) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
  have hG := integrable_weighted_norm_sq_and_logGradient_sq h.density_contDiff
    h.density_positive (integrable_weighted_relativeFisher_general h)
    (integrable_density_volume_general h) (integral_density_volume_general h)
  rw [h.density_law, integrable_withDensity_iff
    h.density_contDiff.continuous.measurable.ennreal_ofReal (by simp)]
  simpa only [ENNReal.toReal_ofReal (h.density_positive _).le, smul_eq_mul] using hG.1

lemma differentiable_density_one_general {μ : Measure E}
    (h : SmoothFiniteRelativeFisherSetting μ) : ContDiff ℝ 1 h.density :=
  h.density_contDiff.of_le (by simp)

lemma fderiv_norm_density_eq_general (p : E → ℝ) (hp : ContDiff ℝ ∞ p)
    (hpos : ∀ x, 0 < p x) (x : E) :
    ‖fderiv ℝ p x‖ = p x * ‖logDensityGradient p x‖ := by
  have hfd : fderiv ℝ p x = p x • fderiv ℝ (fun y ↦ Real.log (p y)) x := by
    ext v
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul,
      fderiv_density_eq_mul_fderiv_log hp hpos]
  rw [hfd, norm_smul, Real.norm_of_nonneg (hpos x).le]
  congr 1
  exact ((InnerProductSpace.toDual ℝ E).symm.norm_map (fderiv ℝ (fun y ↦ Real.log (p y)) x)).symm

lemma integrable_fderiv_norm_general {μ : Measure E} [IsProbabilityMeasure μ]
    (h : SmoothFiniteRelativeFisherSetting μ) :
    Integrable (fun x ↦ ‖fderiv ℝ h.density x‖) volume := by
  have hpint := integrable_density_volume_general h
  have hG := (integrable_weighted_norm_sq_and_logGradient_sq h.density_contDiff
    h.density_positive (integrable_weighted_relativeFisher_general h)
    hpint (integral_density_volume_general h)).2
  apply Integrable.mono' ((hpint.add hG).const_mul (1 / 2 : ℝ))
  · exact (h.density_contDiff.continuous_fderiv (by simp)).norm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (norm_nonneg _), fderiv_norm_density_eq_general h.density
    h.density_contDiff h.density_positive]
  simp only [Pi.add_apply, Pi.mul_apply]
  have hsquare : 0 ≤ h.density x * (‖logDensityGradient h.density x‖ - 1) ^ 2 :=
    mul_nonneg (h.density_positive x).le (sq_nonneg _)
  nlinarith

/-- **Finite-dimensional endpoint in dimension at least two.** -/
theorem klDiv_stdGaussian_ne_top_smoothFiniteRelativeFisher_of_two_le_finrank
    {μ : Measure E} [IsProbabilityMeasure μ]
    (h : SmoothFiniteRelativeFisherSetting μ)
    (hdim : 2 ≤ Module.finrank ℝ E) :
    klDiv μ (stdGaussian E) ≠ (∞ : ℝ≥0∞) := by
  let r : ℝ := (Module.finrank ℝ E : ℝ).conjExponent
  have hd : (1 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hdim)
  have hr : Real.HolderConjugate (Module.finrank ℝ E : ℝ) r :=
    Real.HolderConjugate.conjExponent hd
  have hr1 : 1 < r := (Real.holderConjugate_iff.mp hr.symm).1
  have hpder := integrable_fderiv_norm_general h
  have hpow0 := integrable_rpow_of_fderiv hr (differentiable_density_one_general h)
    (fun x ↦ (h.density_positive x).le) (integrable_density_volume_general h) hpder
  have hpow : Integrable (fun x ↦ h.density x ^ (1 + (r - 1))) volume := by
    simpa only [show 1 + (r - 1) = r by ring] using hpow0
  exact klDiv_stdGaussian_ne_top_of_rpow_of_secondMoment
    h.toSmoothPositiveDensityGeneral (sub_pos.mpr hr1) hpow (integrable_secondMoment_general h)

end
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.integrable_secondMoment_general
#print axioms GaussianZ.OUModel.integrable_fderiv_norm_general
#print axioms GaussianZ.OUModel.klDiv_stdGaussian_ne_top_smoothFiniteRelativeFisher_of_two_le_finrank
