import GaussianZ.Analysis.Intermediate.Cloud

/-!
# Finite-second-moment majorants for Gaussian clouds

This module turns the pointwise cloud bounds into genuine Bochner
integrability statements.  Its only probabilistic input is a probability law
with integrable squared norm.  No density, independence, centering, or product
coordinate law is assumed.
-/

namespace GaussianZ.Analysis.Intermediate

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Tangent-line Jensen for logarithms on an arbitrary probability space. -/
theorem integral_log_le_log_integral
    (ν : Measure E) [IsProbabilityMeasure ν] (f : E → ℝ)
    (hfpos : ∀ x, 0 < f x) (hfi : Integrable f ν)
    (hlogi : Integrable (fun x => Real.log (f x)) ν)
    (hm : 0 < ∫ x, f x ∂ν) :
    (∫ x, Real.log (f x) ∂ν) ≤ Real.log (∫ x, f x ∂ν) := by
  have htangent : ∀ {x m : ℝ}, 0 < x → 0 < m →
      Real.log x ≤ Real.log m + (x - m) / m := by
    intro x m hx hm'
    have h := Real.log_le_sub_one_of_pos (div_pos hx hm')
    rw [Real.log_div (ne_of_gt hx) (ne_of_gt hm')] at h
    have hid : (x - m) / m = x / m - 1 := by field_simp
    rw [hid]
    linarith
  let m : ℝ := ∫ x, f x ∂ν
  have hlin : Integrable (fun x => (f x - m) / m) ν :=
    (hfi.sub (integrable_const m)).div_const m
  have hmajor : Integrable (fun x => Real.log m + (f x - m) / m) ν :=
    (integrable_const (Real.log m)).add hlin
  have hle := integral_mono hlogi hmajor
    (fun x => htangent (hfpos x) hm)
  rw [integral_add (integrable_const (Real.log m)) hlin, integral_div,
    integral_sub hfi (integrable_const m)] at hle
  simpa [m] using hle

/-- The direction used after a fixed-fiber expectation: negative log of the
integral is bounded by the integral of negative log. -/
theorem neg_log_integral_le_integral_neg_log
    (ν : Measure E) [IsProbabilityMeasure ν] (f : E → ℝ)
    (hfpos : ∀ x, 0 < f x) (hfi : Integrable f ν)
    (hlogi : Integrable (fun x => Real.log (f x)) ν)
    (hm : 0 < ∫ x, f x ∂ν) :
    -Real.log (∫ x, f x ∂ν) ≤ ∫ x, -Real.log (f x) ∂ν := by
  have h := neg_le_neg (integral_log_le_log_integral ν f hfpos hfi hlogi hm)
  simpa only [integral_neg, neg_neg] using h

lemma norm_sub_sq_le_two_mul (q j : E) :
    ‖q - j‖^2 ≤ 2 * ‖q‖^2 + 2 * ‖j‖^2 := by
  calc
    ‖q - j‖^2 ≤ (‖q‖ + ‖j‖)^2 := by
      gcongr
      exact norm_sub_le q j
    _ ≤ 2 * ‖q‖^2 + 2 * ‖j‖^2 := by
      nlinarith [sq_nonneg (‖q‖ - ‖j‖)]

lemma integrable_norm_sub_sq (ν : Measure E) [IsProbabilityMeasure ν]
    (hsecond : Integrable (fun j : E => ‖j‖^2) ν) (q : E) :
    Integrable (fun j => ‖q - j‖^2) ν := by
  have hbound : Integrable (fun j : E => 2 * ‖q‖^2 + 2 * ‖j‖^2) ν :=
    (integrable_const (2 * ‖q‖^2)).add (hsecond.const_mul 2)
  apply Integrable.mono' hbound
  · exact (continuous_const.sub continuous_id).norm.pow 2 |>.aestronglyMeasurable
  · filter_upwards [] with j
    rw [Real.norm_of_nonneg (sq_nonneg ‖q - j‖)]
    exact norm_sub_sq_le_two_mul q j

/-- The fixed-`q` logarithmic majorant in `prop:logintegrability`, specialized
to the cloud exponent `(c,d₀)=(1,0)`. -/
theorem cloudLog_le_distance_integral (ν : Measure E) [IsProbabilityMeasure ν]
    {w : ℝ} (hw : 0 < w) (q : E)
    (hsecond : Integrable (fun j => ‖q - j‖^2 / (2 * w)) ν) :
    cloudLog ν w q ≤ ∫ j, ‖q - j‖^2 / (2 * w) ∂ν := by
  have hfi : Integrable (fun j => gaussianKernel w q j) ν :=
    integrable_gaussianKernel ν hw q
  have hlogi : Integrable (fun j => Real.log (gaussianKernel w q j)) ν := by
    have heq : (fun j => Real.log (gaussianKernel w q j)) =
        (fun j => -(‖q - j‖^2 / (2 * w))) := by
      funext j
      simp only [gaussianKernel, Real.log_exp, neg_div]
    rw [heq]
    exact hsecond.neg
  have h := neg_log_integral_le_integral_neg_log ν
    (fun j => gaussianKernel w q j) (fun j => gaussianKernel_pos w q j)
    hfi hlogi (cloudIntegral_pos ν hw q)
  simpa only [cloudLog, cloudIntegral, gaussianKernel, Real.log_exp, neg_div, neg_neg] using h

lemma distance_integral_le (ν : Measure E) [IsProbabilityMeasure ν]
    (hsecond : Integrable (fun j : E => ‖j‖^2) ν) {w : ℝ}
    (hw : 0 < w) (q : E) :
    (∫ j, ‖q - j‖^2 / (2 * w) ∂ν) ≤
      (‖q‖^2 + ∫ j, ‖j‖^2 ∂ν) / w := by
  have hdist := integrable_norm_sub_sq ν hsecond q
  have hbound : Integrable (fun j : E => 2 * ‖q‖^2 + 2 * ‖j‖^2) ν :=
    (integrable_const (2 * ‖q‖^2)).add (hsecond.const_mul 2)
  calc
    (∫ j, ‖q - j‖^2 / (2 * w) ∂ν) =
        (∫ j, ‖q - j‖^2 ∂ν) / (2 * w) := by rw [integral_div]
    _ ≤ (∫ j, (2 * ‖q‖^2 + 2 * ‖j‖^2) ∂ν) / (2 * w) := by
      exact div_le_div_of_nonneg_right
        (integral_mono hdist hbound (norm_sub_sq_le_two_mul q)) (by positivity)
    _ = (‖q‖^2 + ∫ j, ‖j‖^2 ∂ν) / w := by
      rw [integral_add (integrable_const (2 * ‖q‖^2)) (hsecond.const_mul 2),
        integral_const, integral_const_mul]
      simp
      field_simp

/-- Finite second moment gives the explicit integrable quadratic majorant
`q ↦ (‖q‖² + ∫‖j‖²dν)/w` for every cloud logarithm. -/
theorem cloudLog_le_secondMoment_majorant
    (ν : Measure E) [IsProbabilityMeasure ν] {w : ℝ} (hw : 0 < w)
    (hsecond : Integrable (fun j : E => ‖j‖^2) ν) (q : E) :
    cloudLog ν w q ≤ (‖q‖^2 + ∫ j, ‖j‖^2 ∂ν) / w := by
  calc
    cloudLog ν w q ≤ ∫ j, ‖q - j‖^2 / (2 * w) ∂ν :=
      cloudLog_le_distance_integral ν hw q ((integrable_norm_sub_sq ν hsecond q).div_const _)
    _ ≤ (‖q‖^2 + ∫ j, ‖j‖^2 ∂ν) / w := distance_integral_le ν hsecond hw q

/-- The frozen cloud logarithm is integrable under the finite-second-moment
hypothesis.  The proof supplies its majorant rather than assuming it. -/
theorem integrable_cloudLog_of_secondMoment
    (ν : Measure E) [IsProbabilityMeasure ν] {w : ℝ} (hw : 0 < w)
    (hsecond : Integrable (fun j : E => ‖j‖^2) ν) :
    Integrable (cloudLog ν w) ν := by
  have hmajor : Integrable (fun q : E => (‖q‖^2 + ∫ j, ‖j‖^2 ∂ν) / w) ν :=
    (hsecond.add (integrable_const (∫ j, ‖j‖^2 ∂ν))).div_const w
  apply Integrable.mono' hmajor (continuous_cloudLog ν hw).aestronglyMeasurable
  filter_upwards [] with q
  rw [Real.norm_of_nonneg (cloudLog_nonneg ν hw q)]
  exact cloudLog_le_secondMoment_majorant ν hw hsecond q

/-- Finite second moment makes `B_w(ν)` a genuine real integral and gives an
explicit finite upper bound.  The factor two is the general, non-centered
bound obtained from `‖q-j‖² ≤ 2‖q‖²+2‖j‖²`; no independent-copy or centering
assumption is inserted to obtain the sharper centered formula. -/
theorem integrable_and_cloudInformation_le_of_secondMoment
    (ν : Measure E) [IsProbabilityMeasure ν] {w : ℝ} (hw : 0 < w)
    (hsecond : Integrable (fun j : E => ‖j‖^2) ν) :
    Integrable (cloudLog ν w) ν ∧
      cloudInformation ν w ≤ 2 * (∫ q, ‖q‖^2 ∂ν) / w := by
  have hmajor : Integrable (fun q : E => (‖q‖^2 + ∫ j, ‖j‖^2 ∂ν) / w) ν :=
    (hsecond.add (integrable_const (∫ j, ‖j‖^2 ∂ν))).div_const w
  refine ⟨integrable_cloudLog_of_secondMoment ν hw hsecond, ?_⟩
  calc
    cloudInformation ν w ≤ ∫ q, (‖q‖^2 + ∫ j, ‖j‖^2 ∂ν) / w ∂ν := by
      exact integral_mono (integrable_cloudLog_of_secondMoment ν hw hsecond) hmajor
        (cloudLog_le_secondMoment_majorant ν hw hsecond)
    _ = 2 * (∫ q, ‖q‖^2 ∂ν) / w := by
      rw [integral_div, integral_add hsecond (integrable_const (∫ j, ‖j‖^2 ∂ν)),
        integral_const]
      simp
      ring

#print axioms GaussianZ.Analysis.Intermediate.integral_log_le_log_integral
#print axioms GaussianZ.Analysis.Intermediate.neg_log_integral_le_integral_neg_log
#print axioms GaussianZ.Analysis.Intermediate.norm_sub_sq_le_two_mul
#print axioms GaussianZ.Analysis.Intermediate.integrable_norm_sub_sq
#print axioms GaussianZ.Analysis.Intermediate.cloudLog_le_distance_integral
#print axioms GaussianZ.Analysis.Intermediate.distance_integral_le
#print axioms GaussianZ.Analysis.Intermediate.cloudLog_le_secondMoment_majorant
#print axioms GaussianZ.Analysis.Intermediate.integrable_cloudLog_of_secondMoment
#print axioms GaussianZ.Analysis.Intermediate.integrable_and_cloudInformation_le_of_secondMoment

end
end GaussianZ.Analysis.Intermediate
