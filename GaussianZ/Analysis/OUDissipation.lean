import GaussianZ.Analysis.OUDissipationVolume
import GaussianZ.Analysis.ZeroMass

namespace GaussianZ.OUModel.Dissipation
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
open GaussianZ.OUModel GaussianZ.OUModel.DeBruijn
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Source-mixed time derivative of the actual OU volume density. -/
def ouVolumeTimeDeriv (μ : Measure E) [IsProbabilityMeasure μ] (z : ℝ) (y : E) : ℝ :=
  ∫ h : E, ouGaussianDensityDeriv z h y ∂μ

/-- The actual volume KL integrand. -/
def ouVolumeCrossEntropy (μ : Measure E) [IsProbabilityMeasure μ] (z : ℝ) (y : E) : ℝ :=
  ouVolumeDensity μ z y * ouLogRatio μ z y

/-- Pointwise `z`-derivative of the actual volume KL integrand. -/
def ouVolumeCrossEntropyDeriv (μ : Measure E) [IsProbabilityMeasure μ]
    (z : ℝ) (y : E) : ℝ :=
  ouVolumeTimeDeriv μ z y * ouLogRatio μ z y +
    ouVolumeDensity μ z y * (ouVolumeTimeDeriv μ z y / ouVolumeDensity μ z y)

lemma measurable_ouLogRatio (μ : Measure E) [IsProbabilityMeasure μ] (z : ℝ) :
    Measurable (ouLogRatio μ z) := by
  rw [ouLogRatio_def]
  exact (measurable_ouVolumeDensity μ z).log.sub
    (measurable_vectorGaussianDensity 1 0).log

lemma measurable_ouVolumeTimeDeriv (μ : Measure E) [IsProbabilityMeasure μ] (z : ℝ) :
    Measurable (ouVolumeTimeDeriv μ z) := by
  unfold ouVolumeTimeDeriv
  apply StronglyMeasurable.measurable
  have hm : Measurable (fun p : E × E ↦ ouGaussianDensityDeriv z p.2 p.1) := by
    unfold ouGaussianDensityDeriv ouGaussianDensity vectorGaussianDensity
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right' (ν := μ)

lemma measurable_ouVolumeCrossEntropyDeriv
    (μ : Measure E) [IsProbabilityMeasure μ] (z : ℝ) :
    Measurable (ouVolumeCrossEntropyDeriv μ z) := by
  unfold ouVolumeCrossEntropyDeriv
  exact ((measurable_ouVolumeTimeDeriv μ z).mul (measurable_ouLogRatio μ z)).add
    ((measurable_ouVolumeDensity μ z).mul
      ((measurable_ouVolumeTimeDeriv μ z).div (measurable_ouVolumeDensity μ z)))

/-- Pointwise product rule for the genuine OU cross-entropy integrand. -/
lemma hasDerivAt_ouVolumeCrossEntropy
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (y : E) : HasDerivAt (fun w ↦ ouVolumeCrossEntropy μ w y)
      (ouVolumeCrossEntropyDeriv μ z y) z := by
  have hq : HasDerivAt (fun w ↦ ouVolumeDensity μ w y) (ouVolumeTimeDeriv μ z y) z := by
    exact (integrable_ouGaussianDensityDeriv_and_hasDerivAt_vectorMixtureDensity_of_smoothFiniteRelativeFisher
      μ s hz0 hz1 y).2
  have hL : HasDerivAt (fun w ↦ ouLogRatio μ w y)
      (ouVolumeTimeDeriv μ z y / ouVolumeDensity μ z y) z := by
    have hlog := hasDerivAt_log_vectorMixtureDensity_ou_of_smoothFiniteRelativeFisher
      μ s hz0 hz1 y
    exact hlog.sub_const (Real.log (vectorGaussianDensity (E := E) 1 0 y))
  exact hq.mul hL

/-- The precise interior domination input needed to pass the pointwise product
rule through Lebesgue integration.  One fixed integrable function bounds the
actual derivative on the whole compact interval. -/
def HasInteriorCrossEntropyBound (μ : Measure E) [IsProbabilityMeasure μ]
    (a b : ℝ) : Prop :=
  ∃ B : E → ℝ, Integrable B volume ∧ ∀ y : E, ∀ w ∈ Set.Icc a b,
    ‖ouVolumeCrossEntropyDeriv μ w y‖ ≤ B y

/-- Differentiation of the genuine volume integral under an explicit,
parameter-independent interior majorant. -/
theorem integrable_and_hasDerivAt_integral_volumeCrossEntropy_of_bound
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {a b z : ℝ}
    (ha : 0 < a) (hb : b < 1) (hz : z ∈ Set.Ioo a b)
    (hbound : HasInteriorCrossEntropyBound μ a b) :
    Integrable (ouVolumeCrossEntropyDeriv μ z) volume ∧
      HasDerivAt (fun w ↦ ∫ y, ouVolumeCrossEntropy μ w y ∂volume)
        (∫ y, ouVolumeCrossEntropyDeriv μ z y ∂volume) z := by
  rcases hbound with ⟨B, hBint, hB⟩
  have hz0 : 0 < z := ha.trans hz.1
  have hz1 : z < 1 := hz.2.trans hb
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun w y ↦ ouVolumeCrossEntropy μ w y)
    (F' := fun w y ↦ ouVolumeCrossEntropyDeriv μ w y)
    (bound := B) (s := Set.Icc a b) (Icc_mem_nhds hz.1 hz.2)
  · exact Eventually.of_forall fun w ↦
      ((measurable_ouVolumeDensity μ w).mul (measurable_ouLogRatio μ w)).aestronglyMeasurable
  · exact integrable_volume_ouKLIntegrand μ s hz0.le hz1
  · exact (measurable_ouVolumeCrossEntropyDeriv μ z).aestronglyMeasurable
  · exact ae_of_all _ fun y w hw ↦ hB y w hw
  · exact hBint
  · exact ae_of_all _ fun y w hw ↦ hasDerivAt_ouVolumeCrossEntropy μ s
      (ha.trans_le hw.1) (hw.2.trans_lt hb) y

/-- Volume integrability of the mixed time derivative itself. -/
lemma integrable_ouVolumeTimeDeriv_volume
    (μ : Measure E) [IsProbabilityMeasure μ] {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) :
    Integrable (ouVolumeTimeDeriv μ z) volume := by
  have hj := integrable_ouGaussianDensityDeriv_prod μ hz0 hz1 hsecond
  exact hj.integral_prod_left

/-- The mixed derivative times the log ratio is integrable whenever the full
cross-entropy derivative is integrable. -/
lemma integrable_timeDeriv_mul_ouLogRatio_of_crossEntropyDeriv
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hint : Integrable (ouVolumeCrossEntropyDeriv μ z) volume) :
    Integrable (fun y ↦ ouVolumeTimeDeriv μ z y * ouLogRatio μ z y) volume := by
  have hq : Integrable (ouVolumeTimeDeriv μ z) volume :=
    integrable_ouVolumeTimeDeriv_volume μ hz0 hz1
      (integrable_norm_sq_of_smoothFiniteRelativeFisherSetting μ s)
  have hsecond : Integrable (fun y ↦ ouVolumeDensity μ z y *
      (ouVolumeTimeDeriv μ z y / ouVolumeDensity μ z y)) volume := by
    apply hq.congr
    filter_upwards with y
    field_simp [(ouVolumeDensity_pos μ hz1 y).ne']
  apply (hint.sub hsecond).congr
  filter_upwards with y
  unfold ouVolumeCrossEntropyDeriv
  simp only [Pi.sub_apply]
  ring

/-- The exact derivative integrand simplifies to the noncompact weak-side term:
the other term has zero integral by the Gaussian/Fubini mass calculation. -/
theorem integral_volumeCrossEntropyDeriv_eq_timeDeriv_mul_logRatio
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hint : Integrable (ouVolumeCrossEntropyDeriv μ z) volume) :
    (∫ y, ouVolumeCrossEntropyDeriv μ z y ∂volume) =
      ∫ y, ouVolumeTimeDeriv μ z y * ouLogRatio μ z y ∂volume := by
  have hq : Integrable (ouVolumeTimeDeriv μ z) volume :=
    integrable_ouVolumeTimeDeriv_volume μ hz0 hz1
      (integrable_norm_sq_of_smoothFiniteRelativeFisherSetting μ s)
  have hsecond : Integrable (fun y ↦ ouVolumeDensity μ z y *
      (ouVolumeTimeDeriv μ z y / ouVolumeDensity μ z y)) volume := by
    apply hq.congr
    filter_upwards with y
    field_simp [(ouVolumeDensity_pos μ hz1 y).ne']
  have hfirst := integrable_timeDeriv_mul_ouLogRatio_of_crossEntropyDeriv μ s hz0 hz1 hint
  have heq : (fun y ↦ ouVolumeDensity μ z y *
      (ouVolumeTimeDeriv μ z y / ouVolumeDensity μ z y)) = ouVolumeTimeDeriv μ z := by
    funext y
    field_simp [(ouVolumeDensity_pos μ hz1 y).ne']
  unfold ouVolumeCrossEntropyDeriv
  have hsplit : (∫ y, ouVolumeTimeDeriv μ z y * ouLogRatio μ z y +
      ouVolumeDensity μ z y * (ouVolumeTimeDeriv μ z y / ouVolumeDensity μ z y) ∂volume) =
      (∫ y, ouVolumeTimeDeriv μ z y * ouLogRatio μ z y ∂volume) +
        ∫ y, ouVolumeDensity μ z y *
          (ouVolumeTimeDeriv μ z y / ouVolumeDensity μ z y) ∂volume :=
    integral_add hfirst hsecond
  rw [hsplit, heq]
  have hmass : (∫ y, ouVolumeTimeDeriv μ z y ∂volume) = 0 :=
    integral_volume_ouGaussianDensityDeriv_mixture μ hz0 hz1
      (integrable_norm_sq_of_smoothFiniteRelativeFisherSetting μ s)
  rw [hmass, add_zero]

/-- **Conditional dissipation reduction.** The first premise is only the
 stated interior L1 majorant; the second is only direction (A)'s noncompact
 weak OU identity. Everything else, including the actual KL volume formula and
 zero-mass derivative, is proved here. -/
theorem hasDerivAt_ouDeficit_of_bound_and_noncompactWeak
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {a b z : ℝ}
    (ha : 0 < a) (hb : b < 1) (hz : z ∈ Set.Ioo a b)
    (hbound : HasInteriorCrossEntropyBound μ a b)
    (hweak : (2 * z) * (∫ y, ouVolumeTimeDeriv μ z y * ouLogRatio μ z y ∂volume) =
      z * ouConditionalSourceScoreSq μ s z) :
    HasDerivAt (ouDeficit μ) (ouConditionalSourceScoreSq μ s z / 2) z := by
  have hz0 : 0 < z := ha.trans hz.1
  have hz1 : z < 1 := hz.2.trans hb
  obtain ⟨hint, hderiv⟩ := integrable_and_hasDerivAt_integral_volumeCrossEntropy_of_bound
    μ s ha hb hz hbound
  have heval := integral_volumeCrossEntropyDeriv_eq_timeDeriv_mul_logRatio
    μ s hz0 hz1 hint
  have hval : (∫ y, ouVolumeCrossEntropyDeriv μ z y ∂volume) =
      ouConditionalSourceScoreSq μ s z / 2 := by
    rw [heval]
    have hzne : z ≠ 0 := hz0.ne'
    field_simp at hweak ⊢
    linarith
  rw [hval] at hderiv
  have heq : (fun w ↦ ∫ y, ouVolumeCrossEntropy μ w y ∂volume) =ᶠ[𝓝 z] ouDeficit μ := by
    filter_upwards [Ioi_mem_nhds hz0, Iio_mem_nhds hz1] with w hw0 hw1
    exact (ouDeficit_eq_integral_volume_ouKLIntegrand μ s hw0.le hw1).symm
  exact hderiv.congr_of_eventuallyEq heq.symm

end
end GaussianZ.OUModel.Dissipation

#print axioms GaussianZ.OUModel.Dissipation.integrable_and_hasDerivAt_integral_volumeCrossEntropy_of_bound
#print axioms GaussianZ.OUModel.Dissipation.integral_volumeCrossEntropyDeriv_eq_timeDeriv_mul_logRatio
#print axioms GaussianZ.OUModel.Dissipation.hasDerivAt_ouDeficit_of_bound_and_noncompactWeak
