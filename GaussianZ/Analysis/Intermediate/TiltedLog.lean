import GaussianZ.Analysis.Intermediate.CloudBounds

/-!
# Two-sided logarithmic bounds for tilted Gaussian kernels

This is the pointwise content of `prop:logintegrability` for arbitrary
positive `c` and arbitrary real tilt `d₀`.  The reference law is a genuine
probability measure on an inner-product space.  Completing the square gives a
uniform exponential majorant; log-Jensen gives the other side.  Finite second
moment of the reference supplies every required real integral.

No joint-law expectation is taken in this module, so no independence or
conditional-law assumption is hidden.  An outer expectation must separately
supply measurability and integrability of the displayed majorants.
-/

namespace GaussianZ.Analysis.Intermediate

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The source family with quadratic coefficient `c` and linear tilt `d₀`. -/
def tiltedKernel (ℓ c d₀ : ℝ) (q z j : E) : ℝ :=
  Real.exp (-c * ‖q - j‖^2 / (2 * ℓ) - d₀ * ⟪z, q - j⟫_ℝ / ℓ)

/-- The fixed-fiber tilted integral. -/
def tiltedIntegral (ν : Measure E) (ℓ c d₀ : ℝ) (q z : E) : ℝ :=
  ∫ j, tiltedKernel ℓ c d₀ q z j ∂ν

/-- `L_{c,d₀}(q,z)` in the frozen proposition. -/
def tiltedLog (ν : Measure E) (ℓ c d₀ : ℝ) (q z : E) : ℝ :=
  -Real.log (tiltedIntegral ν ℓ c d₀ q z)

lemma tiltedKernel_pos (ℓ c d₀ : ℝ) (q z j : E) : 0 < tiltedKernel ℓ c d₀ q z j :=
  Real.exp_pos _

lemma continuous_tiltedKernel (ℓ c d₀ : ℝ) (q z : E) :
    Continuous (fun j => tiltedKernel ℓ c d₀ q z j) := by
  unfold tiltedKernel
  fun_prop

/-- Exact square completion used for the uniform exponential bound. -/
lemma tilted_exponent_complete_square {ℓ c d₀ : ℝ}
    (hℓ : ℓ ≠ 0) (hc : c ≠ 0) (q z j : E) :
    -c * ‖q - j‖^2 / (2 * ℓ) - d₀ * ⟪z, q - j⟫_ℝ / ℓ =
      d₀^2 * ‖z‖^2 / (2 * c * ℓ) -
        c * ‖(q - j) + (d₀ / c) • z‖^2 / (2 * ℓ) := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  rw [real_inner_comm (q - j) z]
  field_simp
  ring

lemma tiltedKernel_le_exp {ℓ c d₀ : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c) (q z j : E) :
    tiltedKernel ℓ c d₀ q z j ≤ Real.exp (d₀^2 * ‖z‖^2 / (2 * c * ℓ)) := by
  rw [tiltedKernel, tilted_exponent_complete_square hℓ.ne' hc.ne']
  apply Real.exp_le_exp.mpr
  have hs : 0 ≤ c * ‖(q - j) + (d₀ / c) • z‖^2 / (2 * ℓ) := by positivity
  linarith

lemma integrable_tiltedKernel (ν : Measure E) [IsFiniteMeasure ν]
    {ℓ c d₀ : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c) (q z : E) :
    Integrable (fun j => tiltedKernel ℓ c d₀ q z j) ν := by
  apply Integrable.mono'
    (integrable_const (Real.exp (d₀^2 * ‖z‖^2 / (2 * c * ℓ))))
    (continuous_tiltedKernel ℓ c d₀ q z).aestronglyMeasurable
  filter_upwards [] with j
  rw [Real.norm_of_nonneg (tiltedKernel_pos ℓ c d₀ q z j).le]
  exact tiltedKernel_le_exp hℓ hc q z j

lemma tiltedIntegral_pos (ν : Measure E) [IsProbabilityMeasure ν]
    {ℓ c d₀ : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c) (q z : E) :
    0 < tiltedIntegral ν ℓ c d₀ q z := by
  rw [tiltedIntegral]
  apply (integral_pos_iff_support_of_nonneg
    (fun j => (tiltedKernel_pos ℓ c d₀ q z j).le)
    (integrable_tiltedKernel ν hℓ hc q z)).2
  have hsupp : Function.support (fun j => tiltedKernel ℓ c d₀ q z j) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro j
    exact (tiltedKernel_pos ℓ c d₀ q z j).ne'
  rw [hsupp]
  simp

lemma tiltedIntegral_le_exp (ν : Measure E) [IsProbabilityMeasure ν]
    {ℓ c d₀ : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c) (q z : E) :
    tiltedIntegral ν ℓ c d₀ q z ≤ Real.exp (d₀^2 * ‖z‖^2 / (2 * c * ℓ)) := by
  calc
    tiltedIntegral ν ℓ c d₀ q z ≤
        ∫ _j : E, Real.exp (d₀^2 * ‖z‖^2 / (2 * c * ℓ)) ∂ν :=
      integral_mono (integrable_tiltedKernel ν hℓ hc q z) (integrable_const _)
        (tiltedKernel_le_exp hℓ hc q z)
    _ = Real.exp (d₀^2 * ‖z‖^2 / (2 * c * ℓ)) := by simp

/-- A linear inner-product tilt is integrable under finite second moment.
Young's inequality supplies the domination without first-moment, centering, or
independence assumptions. -/
lemma integrable_inner_of_secondMoment (ν : Measure E) [IsProbabilityMeasure ν]
    (hsecond : Integrable (fun j : E => ‖j‖^2) ν) (q z : E) :
    Integrable (fun j => ⟪z, q - j⟫_ℝ) ν := by
  have hdist := integrable_norm_sub_sq ν hsecond q
  have hbound : Integrable (fun j : E => (‖z‖^2 + ‖q - j‖^2) / 2) ν :=
    ((integrable_const (‖z‖^2)).add hdist).div_const 2
  apply Integrable.mono' hbound
    (continuous_const.inner (continuous_const.sub continuous_id)).aestronglyMeasurable
  filter_upwards [] with j
  calc
    ‖⟪z, q - j⟫_ℝ‖ = |⟪z, q - j⟫_ℝ| := Real.norm_eq_abs _
    _ ≤ ‖z‖ * ‖q - j‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖z‖^2 + ‖q - j‖^2) / 2 := by
      nlinarith [sq_nonneg (‖z‖ - ‖q - j‖)]

/-- The fixed-fiber upper logarithmic bound, with its exact linear term. -/
theorem tiltedLog_le_integral (ν : Measure E) [IsProbabilityMeasure ν]
    {ℓ c d₀ : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c)
    (hsecond : Integrable (fun j : E => ‖j‖^2) ν) (q z : E) :
    tiltedLog ν ℓ c d₀ q z ≤
      ∫ j, (c * ‖q - j‖^2 / (2 * ℓ) + d₀ * ⟪z, q - j⟫_ℝ / ℓ) ∂ν := by
  have hdist := integrable_norm_sub_sq ν hsecond q
  have hinner := integrable_inner_of_secondMoment ν hsecond q z
  have hlogi : Integrable (fun j => Real.log (tiltedKernel ℓ c d₀ q z j)) ν := by
    have hi := ((hdist.const_mul (-c)).div_const (2 * ℓ)).sub
      ((hinner.const_mul d₀).div_const ℓ)
    apply hi.congr
    filter_upwards [] with j
    simp only [Pi.sub_apply, tiltedKernel, Real.log_exp]
  have h := neg_log_integral_le_integral_neg_log ν
    (fun j => tiltedKernel ℓ c d₀ q z j) (tiltedKernel_pos ℓ c d₀ q z)
    (integrable_tiltedKernel ν hℓ hc q z) hlogi (tiltedIntegral_pos ν hℓ hc q z)
  calc
    tiltedLog ν ℓ c d₀ q z ≤ ∫ j, -Real.log (tiltedKernel ℓ c d₀ q z j) ∂ν := h
    _ = ∫ j, (c * ‖q - j‖^2 / (2 * ℓ) + d₀ * ⟪z, q - j⟫_ℝ / ℓ) ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with j
      simp only [tiltedKernel, Real.log_exp]
      ring

/-- The lower bound follows from the completed-square exponential majorant. -/
theorem neg_tilt_sq_le_tiltedLog (ν : Measure E) [IsProbabilityMeasure ν]
    {ℓ c d₀ : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c) (q z : E) :
    -d₀^2 * ‖z‖^2 / (2 * c * ℓ) ≤ tiltedLog ν ℓ c d₀ q z := by
  have hlog := Real.log_le_log (tiltedIntegral_pos (d₀ := d₀) ν hℓ hc q z)
    (tiltedIntegral_le_exp (d₀ := d₀) ν hℓ hc q z)
  rw [Real.log_exp] at hlog
  simpa only [tiltedLog, neg_mul, neg_div] using neg_le_neg hlog

/-- The exact pair of bounds asserted by the frozen logarithmic-integrability
proposition, now at a genuine probability-measure fiber. -/
theorem tiltedLog_bounds (ν : Measure E) [IsProbabilityMeasure ν]
    {ℓ c d₀ : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c)
    (hsecond : Integrable (fun j : E => ‖j‖^2) ν) (q z : E) :
    -d₀^2 * ‖z‖^2 / (2 * c * ℓ) ≤ tiltedLog ν ℓ c d₀ q z ∧
      tiltedLog ν ℓ c d₀ q z ≤
        ∫ j, (c * ‖q - j‖^2 / (2 * ℓ) + d₀ * ⟪z, q - j⟫_ℝ / ℓ) ∂ν := by
  exact ⟨neg_tilt_sq_le_tiltedLog ν hℓ hc q z,
    tiltedLog_le_integral ν hℓ hc hsecond q z⟩

/-- The cloud test kernel is the `d₀=0`, `c=ℓ/w` specialization. -/
lemma tiltedKernel_cloud_specialization {ℓ w : ℝ} (hℓ : ℓ ≠ 0) (hw : w ≠ 0)
    (q j : E) :
    tiltedKernel ℓ (ℓ / w) 0 q 0 j = gaussianKernel w q j := by
  rw [tiltedKernel, gaussianKernel]
  simp only [inner_zero_left, sub_zero, mul_zero, zero_div]
  congr 1
  field_simp

/-- A generic outer expectation can use the sum of the absolute lower and
upper bounds as an explicit integrable dominator.  This keeps outer-law measurability and moment
assumptions visible rather than asserting them from the fiber theorem. -/
theorem integrable_tiltedLog_of_outer_bounds
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Q Z : Ω → E)
    (ν : Measure E) (ℓ c d₀ : ℝ)
    (hmeas : AEStronglyMeasurable (fun ω => tiltedLog ν ℓ c d₀ (Q ω) (Z ω)) P)
    (hlower : Integrable (fun ω => -d₀^2 * ‖Z ω‖^2 / (2 * c * ℓ)) P)
    (hupper : Integrable (fun ω =>
      ∫ j, (c * ‖Q ω - j‖^2 / (2 * ℓ) + d₀ * ⟪Z ω, Q ω - j⟫_ℝ / ℓ) ∂ν) P)
    (hbounds : ∀ᵐ ω ∂P,
      -d₀^2 * ‖Z ω‖^2 / (2 * c * ℓ) ≤ tiltedLog ν ℓ c d₀ (Q ω) (Z ω) ∧
        tiltedLog ν ℓ c d₀ (Q ω) (Z ω) ≤
          ∫ j, (c * ‖Q ω - j‖^2 / (2 * ℓ) + d₀ * ⟪Z ω, Q ω - j⟫_ℝ / ℓ) ∂ν) :
    Integrable (fun ω => tiltedLog ν ℓ c d₀ (Q ω) (Z ω)) P := by
  apply Integrable.mono' (hlower.norm.add hupper.norm) hmeas
  filter_upwards [hbounds] with ω hω
  simp only [Real.norm_eq_abs, Pi.add_apply, abs_le]
  constructor
  · have hlow := neg_abs_le (-d₀^2 * ‖Z ω‖^2 / (2 * c * ℓ))
    have hup0 := abs_nonneg (∫ j, (c * ‖Q ω - j‖^2 / (2 * ℓ) + d₀ * ⟪Z ω, Q ω - j⟫_ℝ / ℓ) ∂ν)
    linarith [hω.1]
  · have hup := le_abs_self
      (∫ j, (c * ‖Q ω - j‖^2 / (2 * ℓ) + d₀ * ⟪Z ω, Q ω - j⟫_ℝ / ℓ) ∂ν)
    have hlow0 := abs_nonneg (-d₀^2 * ‖Z ω‖^2 / (2 * c * ℓ))
    have hup0 := abs_nonneg (∫ j, (c * ‖Q ω - j‖^2 / (2 * ℓ) + d₀ * ⟪Z ω, Q ω - j⟫_ℝ / ℓ) ∂ν)
    linarith [hω.2]

#print axioms GaussianZ.Analysis.Intermediate.tiltedKernel_pos
#print axioms GaussianZ.Analysis.Intermediate.continuous_tiltedKernel
#print axioms GaussianZ.Analysis.Intermediate.tilted_exponent_complete_square
#print axioms GaussianZ.Analysis.Intermediate.tiltedKernel_le_exp
#print axioms GaussianZ.Analysis.Intermediate.integrable_tiltedKernel
#print axioms GaussianZ.Analysis.Intermediate.tiltedIntegral_pos
#print axioms GaussianZ.Analysis.Intermediate.tiltedIntegral_le_exp
#print axioms GaussianZ.Analysis.Intermediate.integrable_inner_of_secondMoment
#print axioms GaussianZ.Analysis.Intermediate.tiltedLog_le_integral
#print axioms GaussianZ.Analysis.Intermediate.neg_tilt_sq_le_tiltedLog
#print axioms GaussianZ.Analysis.Intermediate.tiltedLog_bounds
#print axioms GaussianZ.Analysis.Intermediate.tiltedKernel_cloud_specialization
#print axioms GaussianZ.Analysis.Intermediate.integrable_tiltedLog_of_outer_bounds

end
end GaussianZ.Analysis.Intermediate
