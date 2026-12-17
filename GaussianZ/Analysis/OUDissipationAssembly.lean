import GaussianZ.Analysis.OUDissipation
import GaussianZ.Analysis.OUEndpointOne

/-!
# OU dissipation: global integration and the ordinary log-Sobolev inequality

This file contains only the final time-analysis layer.  Its two inputs are the
actual noncompact weak identity and the actual interior cross-entropy majorant
from `OUDissipation`.  The time integral is genuine: nonnegativity of the
conditional score square supplies derivative integrability by the fundamental
theorem of calculus, and the already proved OU limits supply both endpoints.
No time-measurability or extra source integrability hypothesis is added.
-/

namespace GaussianZ.OUModel.Dissipation

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators Interval

open GaussianZ.OUModel GaussianZ.OUModel.DeBruijn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The conditional source score square is nonnegative at every time, including
both endpoints.  This does not use an integrability convention at an endpoint. -/
lemma ouConditionalSourceScoreSq_nonneg
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) (z : ℝ) :
    0 ≤ ouConditionalSourceScoreSq μ s z := by
  unfold ouConditionalSourceScoreSq
  exact integral_nonneg fun y ↦ sq_nonneg _

/-- The interior noncompact weak identity and a majorant on every compact
subinterval give the genuine conditional dissipation formula throughout
`0 < z < 1`. -/
theorem hasDerivAt_ouDeficit_interior_of_components
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ)
    (hbound : ∀ {a b : ℝ}, 0 < a → a < b → b < 1 →
      HasInteriorCrossEntropyBound μ a b)
    (hweak : ∀ z : ℝ, 0 < z → z < 1 →
      (2 * z) * (∫ y, ouVolumeTimeDeriv μ z y * ouLogRatio μ z y ∂volume) =
        z * ouConditionalSourceScoreSq μ s z)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (ouDeficit μ) (ouConditionalSourceScoreSq μ s z / 2) z := by
  let a : ℝ := z / 2
  let b : ℝ := (z + 1) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hb : b < 1 := by dsimp [b]; linarith
  have hz : z ∈ Set.Ioo a b := by constructor <;> dsimp [a, b] <;> linarith
  exact hasDerivAt_ouDeficit_of_bound_and_noncompactWeak μ s ha hb hz
    (hbound ha hab hb) (hweak z hz0 hz1)

/-- Continuity on the closed unit time interval.  The interior comes from the
actual derivative, while the two one-sided limits are the genuine OU limits. -/
theorem continuousOn_ouDeficit_unit_of_components
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ)
    (hbound : ∀ {a b : ℝ}, 0 < a → a < b → b < 1 →
      HasInteriorCrossEntropyBound μ a b)
    (hweak : ∀ z : ℝ, 0 < z → z < 1 →
      (2 * z) * (∫ y, ouVolumeTimeDeriv μ z y * ouLogRatio μ z y ∂volume) =
        z * ouConditionalSourceScoreSq μ s z) :
    ContinuousOn (ouDeficit μ) (Set.Icc 0 1) := by
  intro z hz
  rcases hz.1.eq_or_lt with hz0 | hz0
  · subst z
    have hclosed : ContinuousWithinAt (ouDeficit μ) (Set.Ici 0) 0 := by
      change Tendsto (ouDeficit μ) (𝓝[≥] (0 : ℝ)) (𝓝 (ouDeficit μ 0))
      simpa only [ouDeficit_zero] using
        tendsto_ouDeficit_zero_right_smoothFiniteRelativeFisher μ s
    exact hclosed.mono Set.Icc_subset_Ici_self
  rcases hz.2.eq_or_lt with hz1 | hz1
  · subst z
    have hleft : ContinuousWithinAt (ouDeficit μ) (Set.Iio 1) 1 :=
      tendsto_ouDeficit_one_left_smoothFiniteRelativeFisher μ s
    have hclosed : ContinuousWithinAt (ouDeficit μ) (Set.Iic 1) 1 := by
      rw [← Set.Iio_insert]
      exact hleft.insert
    exact hclosed.mono Set.Icc_subset_Iic_self
  exact (hasDerivAt_ouDeficit_interior_of_components μ s hbound hweak hz0 hz1).continuousAt.continuousWithinAt

/-- Derivative integrability on the whole time interval follows from the
nonnegative conditional score, not from a new global majorant. -/
theorem intervalIntegrable_conditionalSourceScoreSq_div_two_of_components
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ)
    (hbound : ∀ {a b : ℝ}, 0 < a → a < b → b < 1 →
      HasInteriorCrossEntropyBound μ a b)
    (hweak : ∀ z : ℝ, 0 < z → z < 1 →
      (2 * z) * (∫ y, ouVolumeTimeDeriv μ z y * ouLogRatio μ z y ∂volume) =
        z * ouConditionalSourceScoreSq μ s z) :
    IntervalIntegrable (fun z ↦ ouConditionalSourceScoreSq μ s z / 2) volume 0 1 := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (g := ouDeficit μ)
  · simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
      continuousOn_ouDeficit_unit_of_components μ s hbound hweak
  · intro z hz
    norm_num at hz
    exact hasDerivAt_ouDeficit_interior_of_components μ s hbound hweak hz.1 hz.2
  · intro z hz
    norm_num at hz
    exact div_nonneg (ouConditionalSourceScoreSq_nonneg μ s z) (by norm_num)

/-- Exact entropy-production integral, including both genuine OU endpoints. -/
theorem integral_conditionalSourceScoreSq_div_two_of_components
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ)
    (hbound : ∀ {a b : ℝ}, 0 < a → a < b → b < 1 →
      HasInteriorCrossEntropyBound μ a b)
    (hweak : ∀ z : ℝ, 0 < z → z < 1 →
      (2 * z) * (∫ y, ouVolumeTimeDeriv μ z y * ouLogRatio μ z y ∂volume) =
        z * ouConditionalSourceScoreSq μ s z) :
    (∫ z in (0 : ℝ)..1, ouConditionalSourceScoreSq μ s z / 2) = ouDeficit μ 1 := by
  have hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (ouDeficit μ) (ouConditionalSourceScoreSq μ s z / 2) z :=
    fun z hz ↦ hasDerivAt_ouDeficit_interior_of_components μ s hbound hweak hz.1 hz.2
  have hint := intervalIntegrable_conditionalSourceScoreSq_div_two_of_components
    μ s hbound hweak
  have hzero : Tendsto (ouDeficit μ) (𝓝[>] (0 : ℝ)) (𝓝 (ouDeficit μ 0)) := by
    simpa only [ouDeficit_zero] using
      (tendsto_ouDeficit_zero_right_smoothFiniteRelativeFisher μ s).mono_left
        (nhdsWithin_mono (0 : ℝ) Set.Ioi_subset_Ici_self)
  have hone : Tendsto (ouDeficit μ) (𝓝[<] (1 : ℝ)) (𝓝 (ouDeficit μ 1)) :=
    tendsto_ouDeficit_one_left_smoothFiniteRelativeFisher μ s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (zero_lt_one : (0 : ℝ) < 1) hderiv hint hzero hone, ouDeficit_zero, sub_zero]

/-- The ordinary Gaussian log-Sobolev inequality in the original smooth finite
relative-Fisher setting. -/
theorem ouDeficit_one_le_relativeFisher_div_two_of_components
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ)
    (hbound : ∀ {a b : ℝ}, 0 < a → a < b → b < 1 →
      HasInteriorCrossEntropyBound μ a b)
    (hweak : ∀ z : ℝ, 0 < z → z < 1 →
      (2 * z) * (∫ y, ouVolumeTimeDeriv μ z y * ouLogRatio μ z y ∂volume) =
        z * ouConditionalSourceScoreSq μ s z) :
    ouDeficit μ 1 ≤ relativeFisher μ s.density / 2 := by
  have hint := intervalIntegrable_conditionalSourceScoreSq_div_two_of_components
    μ s hbound hweak
  have hconst : IntervalIntegrable
      (fun _ : ℝ ↦ relativeFisher μ s.density / 2) volume 0 1 :=
    intervalIntegrable_const
  have hle : (∫ z in (0 : ℝ)..1, ouConditionalSourceScoreSq μ s z / 2) ≤
      ∫ _z in (0 : ℝ)..1, relativeFisher μ s.density / 2 := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hint hconst
    intro z hz
    exact div_le_div_of_nonneg_right
      (ouConditionalSourceScoreSq_integrable_and_vectorOURelativeFisher
        μ s hz.1 hz.2).2.2.2 (by norm_num)
  rw [integral_conditionalSourceScoreSq_div_two_of_components μ s hbound hweak] at hle
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hle

/-- The same LSI stated directly for the source's genuine Gaussian KL. -/
theorem klDiv_toReal_le_relativeFisher_div_two_of_components
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ)
    (hbound : ∀ {a b : ℝ}, 0 < a → a < b → b < 1 →
      HasInteriorCrossEntropyBound μ a b)
    (hweak : ∀ z : ℝ, 0 < z → z < 1 →
      (2 * z) * (∫ y, ouVolumeTimeDeriv μ z y * ouLogRatio μ z y ∂volume) =
        z * ouConditionalSourceScoreSq μ s z) :
    (klDiv μ (stdGaussian E)).toReal ≤ relativeFisher μ s.density / 2 := by
  rw [← ouDeficit_one]
  exact ouDeficit_one_le_relativeFisher_div_two_of_components μ s hbound hweak

end
end GaussianZ.OUModel.Dissipation

#print axioms GaussianZ.OUModel.Dissipation.ouConditionalSourceScoreSq_nonneg
#print axioms GaussianZ.OUModel.Dissipation.hasDerivAt_ouDeficit_interior_of_components
#print axioms GaussianZ.OUModel.Dissipation.continuousOn_ouDeficit_unit_of_components
#print axioms GaussianZ.OUModel.Dissipation.intervalIntegrable_conditionalSourceScoreSq_div_two_of_components
#print axioms GaussianZ.OUModel.Dissipation.integral_conditionalSourceScoreSq_div_two_of_components
#print axioms GaussianZ.OUModel.Dissipation.ouDeficit_one_le_relativeFisher_div_two_of_components
#print axioms GaussianZ.OUModel.Dissipation.klDiv_toReal_le_relativeFisher_div_two_of_components
