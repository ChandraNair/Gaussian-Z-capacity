import Mathlib

/-!
# Unnormalized Gaussian clouds and the general-measure `B_w`

The definitions here are exactly the unnormalized kernel quantities in
`eq:Bw`.  They make sense for probability measures with atoms; no Lebesgue
density, differential entropy, or finite-dimensional Gaussian density is
assumed.  Positivity of widths is explicit throughout.

The monotonicity theorem keeps the necessary log-integrability hypothesis at
the smaller width.  This both matches the frozen analytic argument and avoids
an invalid unconditional monotonicity assertion for totalized real integrals.
-/

namespace GaussianZ.Analysis.Intermediate

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- The unnormalized Gaussian test kernel `exp (-‖q-j‖²/(2w))`. -/
def gaussianKernel (w : ℝ) (q j : E) : ℝ :=
  Real.exp (-‖q - j‖^2 / (2 * w))

/-- The inner cloud integral at fixed `q`. -/
def cloudIntegral (ν : Measure E) (w : ℝ) (q : E) : ℝ :=
  ∫ j, gaussianKernel w q j ∂ν

/-- The pointwise negative logarithm of the inner cloud integral. -/
def cloudLog (ν : Measure E) (w : ℝ) (q : E) : ℝ :=
  -Real.log (cloudIntegral ν w q)

/-- The general-measure cloud quantity `B_w(ν)` from `eq:Bw`. -/
def cloudInformation (ν : Measure E) (w : ℝ) : ℝ :=
  ∫ q, cloudLog ν w q ∂ν

lemma gaussianKernel_pos (w : ℝ) (q j : E) : 0 < gaussianKernel w q j := by
  exact Real.exp_pos _

lemma gaussianKernel_nonneg (w : ℝ) (q j : E) : 0 ≤ gaussianKernel w q j :=
  (gaussianKernel_pos w q j).le

lemma gaussianKernel_le_one {w : ℝ} (hw : 0 < w) (q j : E) :
    gaussianKernel w q j ≤ 1 := by
  rw [gaussianKernel, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg ‖q - j‖)) (by positivity)

lemma continuous_gaussianKernel_left {w : ℝ} (hw : w ≠ 0) (j : E) :
    Continuous (fun q => gaussianKernel w q j) := by
  unfold gaussianKernel
  fun_prop

lemma continuous_gaussianKernel_right {w : ℝ} (hw : w ≠ 0) (q : E) :
    Continuous (fun j => gaussianKernel w q j) := by
  unfold gaussianKernel
  fun_prop

lemma integrable_gaussianKernel (ν : Measure E) [IsFiniteMeasure ν]
    {w : ℝ} (hw : 0 < w) (q : E) :
    Integrable (fun j => gaussianKernel w q j) ν := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    (continuous_gaussianKernel_right hw.ne' q).aestronglyMeasurable
  filter_upwards [] with j
  rw [Real.norm_of_nonneg (gaussianKernel_nonneg w q j)]
  exact gaussianKernel_le_one hw q j

/-- Uniform domination by one gives continuity of the inner cloud integral. -/
lemma continuous_cloudIntegral (ν : Measure E) [IsFiniteMeasure ν]
    {w : ℝ} (hw : 0 < w) : Continuous (cloudIntegral ν w) := by
  apply continuous_of_dominated (bound := fun _ => (1 : ℝ))
  · intro q
    exact (continuous_gaussianKernel_right hw.ne' q).aestronglyMeasurable
  · intro q
    filter_upwards [] with j
    rw [Real.norm_of_nonneg (gaussianKernel_nonneg w q j)]
    exact gaussianKernel_le_one hw q j
  · exact integrable_const 1
  · filter_upwards [] with j
    exact continuous_gaussianKernel_left hw.ne' j

lemma cloudIntegral_pos (ν : Measure E) [IsProbabilityMeasure ν]
    {w : ℝ} (hw : 0 < w) (q : E) : 0 < cloudIntegral ν w q := by
  rw [cloudIntegral]
  apply (integral_pos_iff_support_of_nonneg
    (fun j => gaussianKernel_nonneg w q j) (integrable_gaussianKernel ν hw q)).2
  have hsupp : Function.support (fun j => gaussianKernel w q j) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro j
    exact (gaussianKernel_pos w q j).ne'
  rw [hsupp]
  simp

lemma cloudIntegral_le_one (ν : Measure E) [IsProbabilityMeasure ν]
    {w : ℝ} (hw : 0 < w) (q : E) : cloudIntegral ν w q ≤ 1 := by
  calc
    cloudIntegral ν w q ≤ ∫ _j : E, (1 : ℝ) ∂ν :=
      integral_mono (integrable_gaussianKernel ν hw q) (integrable_const 1)
        (gaussianKernel_le_one hw q)
    _ = 1 := by simp

lemma continuous_cloudLog (ν : Measure E) [IsProbabilityMeasure ν]
    {w : ℝ} (hw : 0 < w) : Continuous (cloudLog ν w) := by
  exact ((continuous_cloudIntegral ν hw).log
    (fun q => (cloudIntegral_pos ν hw q).ne')).neg

lemma cloudLog_nonneg (ν : Measure E) [IsProbabilityMeasure ν]
    {w : ℝ} (hw : 0 < w) (q : E) : 0 ≤ cloudLog ν w q := by
  exact neg_nonneg.mpr (Real.log_nonpos (cloudIntegral_pos ν hw q).le
    (cloudIntegral_le_one ν hw q))

/-- `B_w` is nonnegative even for atomic source laws. -/
theorem cloudInformation_nonneg (ν : Measure E) [IsProbabilityMeasure ν]
    {w : ℝ} (hw : 0 < w) : 0 ≤ cloudInformation ν w := by
  exact integral_nonneg (cloudLog_nonneg ν hw)

lemma gaussianKernel_mono {w W : ℝ} (hw : 0 < w) (h : w ≤ W) (q j : E) :
  gaussianKernel w q j ≤ gaussianKernel W q j := by
  have hW : 0 < W := lt_of_lt_of_le hw h
  rw [gaussianKernel, gaussianKernel, Real.exp_le_exp]
  have hd : 2 * w ≤ 2 * W := by linarith
  have hfrac : ‖q - j‖^2 / (2 * W) ≤ ‖q - j‖^2 / (2 * w) := by
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hd
  simpa only [neg_div] using neg_le_neg hfrac

lemma cloudIntegral_mono (ν : Measure E) [IsProbabilityMeasure ν]
    {w W : ℝ} (hw : 0 < w) (h : w ≤ W) (q : E) :
    cloudIntegral ν w q ≤ cloudIntegral ν W q := by
  have hW : 0 < W := lt_of_lt_of_le hw h
  exact integral_mono (integrable_gaussianKernel ν hw q)
    (integrable_gaussianKernel ν hW q) (gaussianKernel_mono hw h q)

lemma cloudLog_mono (ν : Measure E) [IsProbabilityMeasure ν]
    {w W : ℝ} (hw : 0 < w) (h : w ≤ W) (q : E) :
    cloudLog ν W q ≤ cloudLog ν w q := by
  have hW : 0 < W := lt_of_lt_of_le hw h
  exact neg_le_neg (Real.log_le_log (cloudIntegral_pos ν hw q)
    (cloudIntegral_mono ν hw h q))

/-- Log-integrability propagates from a smaller positive width to every larger
width, using the explicit domination `0 ≤ cloudLog W ≤ cloudLog w`. -/
theorem integrable_cloudLog_of_le (ν : Measure E) [IsProbabilityMeasure ν]
    {w W : ℝ} (hw : 0 < w) (h : w ≤ W)
    (hint : Integrable (cloudLog ν w) ν) : Integrable (cloudLog ν W) ν := by
  have hW : 0 < W := lt_of_lt_of_le hw h
  apply Integrable.mono' hint (continuous_cloudLog ν hW).aestronglyMeasurable
  filter_upwards [] with q
  rw [Real.norm_of_nonneg (cloudLog_nonneg ν hW q)]
  exact cloudLog_mono ν hw h q

/-- The general-kernel cloud quantity is nonincreasing in the width.  Only the
smaller-width log-integrability is needed; the larger-width integrability is
proved by domination. -/
theorem cloudInformation_le_of_le (ν : Measure E) [IsProbabilityMeasure ν]
    {w W : ℝ} (hw : 0 < w) (h : w ≤ W)
    (hint : Integrable (cloudLog ν w) ν) :
    cloudInformation ν W ≤ cloudInformation ν w := by
  have hW : 0 < W := lt_of_lt_of_le hw h
  exact integral_mono (integrable_cloudLog_of_le ν hw h hint) hint
    (cloudLog_mono ν hw h)

/-- An atom has zero cloud information at every width.  This computation does
not invoke any density or entropy formula. -/
theorem cloudInformation_dirac [MeasurableSingletonClass E] (w : ℝ) (a : E) :
    cloudInformation (Measure.dirac a) w = 0 := by
  simp [cloudInformation, cloudLog, cloudIntegral, gaussianKernel]

/-- In a zero-dimensional/singleton state space the cloud information is zero
for every probability law, not merely for a designated Dirac law. -/
theorem cloudInformation_of_unique [Unique E] (ν : Measure E)
    [IsProbabilityMeasure ν] (w : ℝ) : cloudInformation ν w = 0 := by
  have hk : ∀ q j : E, gaussianKernel w q j = 1 := by
    intro q j
    rw [gaussianKernel, Subsingleton.elim q j]
    simp
  have hi : ∀ q : E, cloudIntegral ν w q = 1 := by
    intro q
    simp_rw [cloudIntegral, hk q]
    simp
  simp_rw [cloudInformation, cloudLog, hi]
  simp

#print axioms GaussianZ.Analysis.Intermediate.gaussianKernel_pos
#print axioms GaussianZ.Analysis.Intermediate.gaussianKernel_nonneg
#print axioms GaussianZ.Analysis.Intermediate.gaussianKernel_le_one
#print axioms GaussianZ.Analysis.Intermediate.continuous_gaussianKernel_left
#print axioms GaussianZ.Analysis.Intermediate.continuous_gaussianKernel_right
#print axioms GaussianZ.Analysis.Intermediate.integrable_gaussianKernel
#print axioms GaussianZ.Analysis.Intermediate.continuous_cloudIntegral
#print axioms GaussianZ.Analysis.Intermediate.cloudIntegral_pos
#print axioms GaussianZ.Analysis.Intermediate.cloudIntegral_le_one
#print axioms GaussianZ.Analysis.Intermediate.continuous_cloudLog
#print axioms GaussianZ.Analysis.Intermediate.cloudLog_nonneg
#print axioms GaussianZ.Analysis.Intermediate.cloudInformation_nonneg
#print axioms GaussianZ.Analysis.Intermediate.gaussianKernel_mono
#print axioms GaussianZ.Analysis.Intermediate.cloudIntegral_mono
#print axioms GaussianZ.Analysis.Intermediate.cloudLog_mono
#print axioms GaussianZ.Analysis.Intermediate.integrable_cloudLog_of_le
#print axioms GaussianZ.Analysis.Intermediate.cloudInformation_le_of_le
#print axioms GaussianZ.Analysis.Intermediate.cloudInformation_dirac
#print axioms GaussianZ.Analysis.Intermediate.cloudInformation_of_unique

end
end GaussianZ.Analysis.Intermediate
