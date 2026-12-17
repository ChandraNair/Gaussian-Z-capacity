import GaussianZ.Analysis.FiniteFisherReal
import GaussianZ.Analysis.FiniteKLEntropyBridge

/-!
# Scalar finite Fisher implies finite original Gaussian KL

The second-moment estimate is the separately verified `FiniteFisherReal`
component.  This file derives finite classical Fisher information, global
`L¹` control of the density derivative, a global density bound from FTC, and
then applies the exact one-sided entropy/KL bridge.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff

/-- FTC gives a global bound from global `L¹` derivative control, without
requiring compact support or a separately proved limit at infinity. -/
lemma exists_abs_le_of_integrable_deriv {p : ℝ → ℝ}
    (hp : Differentiable ℝ p) (hp' : Integrable (deriv p)) :
    ∃ C : ℝ, ∀ x, |p x| ≤ C := by
  refine ⟨|p 0| + ∫ x, |deriv p x|, fun x ↦ ?_⟩
  have hftc : (∫ y in (0 : ℝ)..x, deriv p y) = p x - p 0 :=
    intervalIntegral.integral_deriv_eq_sub
      (fun y _ ↦ hp y) (hp'.intervalIntegrable)
  have hlocal : ‖∫ y in (0 : ℝ)..x, deriv p y‖ ≤ ∫ y, |deriv p y| := by
    calc
      ‖∫ y in (0 : ℝ)..x, deriv p y‖ ≤ ∫ y in Set.uIoc 0 x, ‖deriv p y‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ y, |deriv p y| := by
        simpa only [Real.norm_eq_abs] using
          (setIntegral_le_integral hp'.norm (ae_of_all _ fun y ↦ norm_nonneg _))
  rw [hftc, Real.norm_eq_abs] at hlocal
  calc
    |p x| = |p 0 + (p x - p 0)| := by ring_nf
    _ ≤ |p 0| + |p x - p 0| := abs_add_le _ _
    _ ≤ |p 0| + ∫ y, |deriv p y| := add_le_add_right hlocal _

/-- A finite relative score second moment and a finite source second moment
control the classical score in `L²(μ)`. -/
lemma integrable_classicalScore_sq_real
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : SmoothFiniteRelativeFisherSetting μ)
    (hsecond : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) μ) :
    Integrable (fun x : ℝ ↦ ‖densityRelativeScore h.density x - x‖ ^ 2) μ := by
  let S : ℝ → ℝ := densityRelativeScore h.density
  have hS : Integrable (fun x ↦ ‖S x‖ ^ 2) μ := h.finiteRelativeFisher
  apply Integrable.mono' ((hS.const_mul 2).add (hsecond.const_mul 2))
  · exact (((continuous_densityRelativeScore_real h.density_contDiff
      h.density_positive).sub continuous_id).norm.pow 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri : ‖S x - x‖ ≤ ‖S x‖ + ‖x‖ := norm_sub_le _ _
  have htri_sq : ‖S x - x‖ ^ 2 ≤ (‖S x‖ + ‖x‖) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  change ‖S x - x‖ ^ 2 ≤ 2 * ‖S x‖ ^ 2 + 2 * ‖x‖ ^ 2 at *
  nlinarith [sq_nonneg (‖S x‖ - ‖x‖)]

/-- Scalar global derivative integrability from the two moment controls. -/
lemma integrable_deriv_density_real
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : SmoothFiniteRelativeFisherSetting μ)
    (hsecond : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) μ) :
    Integrable (deriv h.density) := by
  let hsp : SmoothPositiveDensity μ := h.toSmoothPositiveDensityReal
  let p : ℝ → ℝ := h.density
  let T : ℝ → ℝ := fun x ↦ densityRelativeScore p x - x
  have hpint : Integrable p := by
    have hi := (integrable_smoothPositiveDensity_real_iff hsp 1).mp (integrable_const 1)
    change Integrable (fun x ↦ p x * (1 : ℝ)) at hi
    simpa only [mul_one] using hi
  have hTμ : Integrable (fun x ↦ ‖T x‖ ^ 2) μ :=
    integrable_classicalScore_sq_real h hsecond
  have hTvol : Integrable (fun x ↦ p x * ‖T x‖ ^ 2) := by
    have hi := (integrable_smoothPositiveDensity_real_iff hsp
      (fun x ↦ ‖T x‖ ^ 2)).mp hTμ
    change Integrable (fun x ↦ p x * ‖T x‖ ^ 2) at hi
    exact hi
  have hp'T (x : ℝ) : deriv p x = p x * T x := by
    have hs := densityRelativeScore_real_eq_div_add h.density_contDiff
      h.density_positive x
    change deriv h.density x = h.density x * (densityRelativeScore h.density x - x)
    rw [hs]
    field_simp [(h.density_positive x).ne'] <;> ring
  apply Integrable.mono' ((hpint.add hTvol).const_mul (1 / 2 : ℝ))
  · exact (contDiff_infty_iff_deriv.mp h.density_contDiff).2.continuous.aestronglyMeasurable
  filter_upwards with x
  rw [hp'T, Real.norm_eq_abs]
  have hp0 := h.density_positive x
  have ht0 : 0 ≤ |T x| := abs_nonneg _
  have hsquare : 0 ≤ p x * (|T x| - 1) ^ 2 := mul_nonneg hp0.le (sq_nonneg _)
  rw [abs_mul, abs_of_pos hp0]
  change p x * |T x| ≤ (1 / 2 : ℝ) * (p x + p x * ‖T x‖ ^ 2)
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (T x)]

/-- A global `L²` moment of the density follows from its global `L¹`
derivative control and its probability normalization. -/
lemma integrable_density_sq_real
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : SmoothFiniteRelativeFisherSetting μ)
    (hsecond : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) μ) :
    Integrable (fun x : ℝ ↦ h.density x ^ (1 + (1 : ℝ))) := by
  let hsp : SmoothPositiveDensity μ := h.toSmoothPositiveDensityReal
  have hp' : Integrable (deriv h.density) := integrable_deriv_density_real h hsecond
  obtain ⟨C, hC⟩ := exists_abs_le_of_integrable_deriv
    ((contDiff_infty_iff_deriv.mp h.density_contDiff).1) hp'
  have hpint : Integrable h.density := by
    have hi := (integrable_smoothPositiveDensity_real_iff hsp 1).mp (integrable_const 1)
    change Integrable (fun x ↦ h.density x * (1 : ℝ)) at hi
    simpa only [mul_one] using hi
  simp_rw [show (1 + (1 : ℝ)) = (2 : ℝ) by norm_num, Real.rpow_two]
  apply Integrable.mono' (hpint.const_mul C)
  · exact (h.density_contDiff.continuous.measurable.pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hx := hC x
  rw [abs_of_pos (h.density_positive x)] at hx
  simpa only [pow_two, mul_comm] using
    (mul_le_mul_of_nonneg_left hx (h.density_positive x).le)

/-- **Complete scalar endpoint:** smooth positivity and finite original
relative Fisher information imply finite original Gaussian-reference KL. -/
theorem klDiv_stdGaussian_ne_top_smoothFiniteRelativeFisher_real
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : SmoothFiniteRelativeFisherSetting μ) :
    klDiv μ (stdGaussian ℝ) ≠ (∞ : ℝ≥0∞) := by
  have hsecond : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) μ :=
    (integrable_sq_and_integral_sq_le_two_add_relativeFisher_real μ h).1
  let hsp : SmoothPositiveDensity μ := h.toSmoothPositiveDensityReal
  exact klDiv_stdGaussian_ne_top_of_rpow_of_secondMoment hsp one_pos
    (integrable_density_sq_real h hsecond) hsecond

end
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.exists_abs_le_of_integrable_deriv
#print axioms GaussianZ.OUModel.integrable_classicalScore_sq_real
#print axioms GaussianZ.OUModel.integrable_deriv_density_real
#print axioms GaussianZ.OUModel.integrable_density_sq_real
#print axioms GaussianZ.OUModel.klDiv_stdGaussian_ne_top_smoothFiniteRelativeFisher_real
