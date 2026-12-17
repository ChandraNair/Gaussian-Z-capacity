import GaussianZ.Analysis.OUFourthMoment
import GaussianZ.Analysis.OUHalfRegularity
import GaussianZ.Analysis.OURotationBoundary

/-!
# Strengthened smooth LSI from the corrected rotation boundary

The general theorem in this file has exactly one additional analytic premise:
`C∞` of the genuine half-time Gaussian-mixture density.  Finite original KL,
all moment bounds, the ordinary OU differentiation chain, and the finite
half-time Fisher integral are obtained from the current public results.

The corrected residual average is `J = D_H - 2 D_half`.  In particular, this
file never uses the erroneous `J = D_H - D_half` alias.
-/

namespace GaussianZ.OUModel.Strengthened

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators Interval

open GaussianZ.OUModel GaussianZ.OUModel.DeBruijn GaussianZ.OUModel.Dissipation
open GaussianZ.OUModel.Referee

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Entropy production on the second half of the OU interval.  This is a
restriction of the public ordinary derivative chain, not a redifferentiation
of the finite-Fisher integrals. -/
theorem two_mul_second_half_deficit_le
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {K : ℝ} (hK : 1 ≤ K)
    (hmgf : HasSubgaussianMGF μ K) :
    2 * (ouDeficit μ 1 - ouDeficit μ (1 / 2)) ≤
      relativeFisher μ s.density / 2 := by
  have hbound : ∀ {a b : ℝ}, 0 < a → a < b → b < 1 →
      HasInteriorCrossEntropyBound μ a b :=
    fun ha hab hb ↦ hasInteriorCrossEntropyBound_of_subgaussianMGF μ hK hmgf ha hab hb
  have hweak : ∀ z : ℝ, 0 < z → z < 1 →
      (2 * z) * (∫ y, ouVolumeTimeDeriv μ z y * ouLogRatio μ z y ∂volume) =
        z * ouConditionalSourceScoreSq μ s z :=
    fun z hz0 hz1 ↦ noncompactWeak_of_thirdMoment μ s hz0 hz1
      (integrable_norm_pow_of_vector_hasSubgaussianMGF (zero_le_one.trans hK) hmgf 3)
  have hderiv : ∀ z : ℝ, 0 < z → z < 1 →
      HasDerivAt (ouDeficit μ) (ouConditionalSourceScoreSq μ s z / 2) z :=
    fun z hz0 hz1 ↦ hasDerivAt_ouDeficit_of_subgaussianMGF μ s hK hmgf hz0 hz1
  have hint01 : IntervalIntegrable
      (fun z ↦ ouConditionalSourceScoreSq μ s z / 2) volume 0 1 :=
    intervalIntegrable_conditionalSourceScoreSq_div_two_of_components μ s hbound hweak
  have hint : IntervalIntegrable
      (fun z ↦ ouConditionalSourceScoreSq μ s z / 2) volume (1 / 2) 1 := by
    apply hint01.mono_set
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1),
      uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)]
    intro z hz
    exact ⟨by linarith [hz.1], hz.2⟩
  have ha : Tendsto (ouDeficit μ) (𝓝[>] ((1 : ℝ) / 2))
      (𝓝 (ouDeficit μ (1 / 2))) :=
    (hderiv (1 / 2) (by norm_num) (by norm_num)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hb : Tendsto (ouDeficit μ) (𝓝[<] (1 : ℝ)) (𝓝 (ouDeficit μ 1)) :=
    tendsto_ouDeficit_one_left_smoothFiniteRelativeFisher μ s
  have hftc : (∫ z in (1 : ℝ) / 2..1, ouConditionalSourceScoreSq μ s z / 2) =
      ouDeficit μ 1 - ouDeficit μ (1 / 2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (by norm_num : (1 : ℝ) / 2 < 1) _ hint ha hb
    intro z hz
    exact hderiv z (by linarith [hz.1]) hz.2
  have hconst : IntervalIntegrable
      (fun _ : ℝ ↦ relativeFisher μ s.density / 2) volume (1 / 2) 1 :=
    intervalIntegrable_const
  have hle : (∫ z in (1 : ℝ) / 2..1, ouConditionalSourceScoreSq μ s z / 2) ≤
      ∫ _z in (1 : ℝ) / 2..1, relativeFisher μ s.density / 2 := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hint hconst
    intro z hz
    exact div_le_div_of_nonneg_right
      (ouConditionalSourceScoreSq_integrable_and_vectorOURelativeFisher
        μ s (by linarith [hz.1]) hz.2).2.2.2 (by norm_num)
  rw [hftc] at hle
  norm_num [intervalIntegral.integral_const] at hle
  linarith

/-- Integrating the genuine conditional-score Gibbs estimate gives the
half-mixture Fisher bound.  Both sides are genuinely integrable; no integral
of a nonintegrable function is used. -/
theorem half_relativeFisher_div_le_rotationInformation
    (μ : Measure E) [IsProbabilityMeasure μ] {K : ℝ} (hK : 1 ≤ K)
    (hmgf : HasSubgaussianMGF μ K)
    (hD : klDiv μ (stdGaussian E) ≠ (∞ : ℝ≥0∞)) :
    relativeFisher (ouLaw μ (1 / 2))
        (vectorMixtureDensity μ vectorHalfScale vectorHalfVariance) / (K + 1) ≤
      (rotationInformation μ).toReal := by
  have hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ :=
    integrable_norm_pow_of_vector_hasSubgaussianMGF (zero_le_one.trans hK) hmgf 2
  have hscoreInt : Integrable
      (fun y : E ↦ ‖vectorMixtureRelativeScore μ vectorHalfScale
        vectorHalfVariance y‖ ^ 2) (ouLaw μ (1 / 2)) :=
    finiteRelativeFisher_half μ hsecond
  have havg := rotationInformation_average_of_kl_ne_top μ hD
  have hle := integral_mono_ae (hscoreInt.div_const (K + 1)) havg.1
    (vector_score_sq_le_conditional_kl_of_mgf_and_kl_ne_top μ hK hmgf hD)
  rw [integral_div] at hle
  change relativeFisher (ouLaw μ (1 / 2))
      (vectorMixtureDensity μ vectorHalfScale vectorHalfVariance) / (K + 1) ≤ _ at hle
  rw [havg.2.2]
  exact hle

/-- Strengthened Gaussian log-Sobolev inequality under the frozen directional
MGF and smooth finite-Fisher hypotheses.  The *only* added premise is full
smoothness of the actual half-time mixture density.  The proof divides by the
strictly positive constants `K+1` and `K+2`, never by the deficit. -/
theorem strengthened_lsi_of_half_contDiff
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {K : ℝ} (hK : 1 ≤ K)
    (hmgf : HasSubgaussianMGF μ K)
    (hsmooth : ContDiff ℝ ∞
      (vectorMixtureDensity μ vectorHalfScale vectorHalfVariance)) :
    2 * (1 + 1 / (K + 2)) * (klDiv μ (stdGaussian E)).toReal ≤
      relativeFisher μ s.density := by
  have hDfin : klDiv μ (stdGaussian E) ≠ (∞ : ℝ≥0∞) :=
    klDiv_stdGaussian_ne_top_smoothFiniteRelativeFisher μ s
  have hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ :=
    integrable_norm_pow_of_vector_hasSubgaussianMGF (zero_le_one.trans hK) hmgf 2
  letI : NeZero vectorHalfVariance := ⟨vectorHalfVariance_ne_zero⟩
  letI : IsProbabilityMeasure (ouLaw μ (1 / 2)) := by
    unfold ouLaw
    infer_instance
  let sh : SmoothFiniteRelativeFisherSetting (ouLaw μ (1 / 2)) :=
    { density := vectorMixtureDensity μ vectorHalfScale vectorHalfVariance
      density_law := by
        rw [← vectorMixtureLaw_half_eq_ouLaw μ]
        exact vectorMixtureLaw_eq_withDensity μ vectorHalfScale
      density_positive := vectorMixtureDensity_pos μ vectorHalfScale
        vectorHalfVariance_ne_zero
      density_contDiff := hsmooth
      finiteRelativeFisher := finiteRelativeFisher_half μ hsecond }
  have hhalfMGF : HasSubgaussianMGF (ouLaw μ (1 / 2)) K :=
    hasSubgaussianMGF_ouLaw hmgf hK (by norm_num) (by norm_num)
  have hhalfLSI := klDiv_toReal_le_relativeFisher_div_two_of_subgaussianMGF
    (ouLaw μ (1 / 2)) sh hK hhalfMGF
  change (klDiv (ouLaw μ (1 / 2)) (stdGaussian E)).toReal ≤
    relativeFisher (ouLaw μ (1 / 2))
      (vectorMixtureDensity μ vectorHalfScale vectorHalfVariance) / 2 at hhalfLSI
  have hFisherJ := half_relativeFisher_div_le_rotationInformation μ hK hmgf hDfin
  have hrot := (rotationInformation_ne_top_and_identity_of_kl_ne_top μ hDfin).2.2
  have hprod := two_mul_second_half_deficit_le μ s hK hmgf
  simp only [ouDeficit, ouLaw_one] at hprod
  have hk1 : 0 < K + 1 := by linarith
  have hc : 0 < K + 2 := by linarith
  set D : ℝ := (klDiv μ (stdGaussian E)).toReal with hDdef
  set Dh : ℝ := (klDiv (ouLaw μ (1 / 2)) (stdGaussian E)).toReal with hDhdef
  set F : ℝ := relativeFisher μ s.density with hFdef
  set Fh : ℝ := relativeFisher (ouLaw μ (1 / 2))
    (vectorMixtureDensity μ vectorHalfScale vectorHalfVariance) with hFhdef
  set J : ℝ := (rotationInformation μ).toReal with hJdef
  have hFhalf : Fh ≤ (K + 1) * J := by
    have h := (div_le_iff₀ hk1).mp hFisherJ
    nlinarith
  have hrot' : D = 2 * Dh + J := by nlinarith [hrot]
  have hDJ : D ≤ (K + 2) * J := by nlinarith [hhalfLSI, hFhalf, hrot']
  have hFJ : D + J ≤ F / 2 := by nlinarith [hprod, hrot']
  have hJupper : J ≤ F / 2 - D := by linarith
  have hmain : D ≤ (K + 2) * (F / 2 - D) :=
    hDJ.trans (mul_le_mul_of_nonneg_left hJupper hc.le)
  have hDdiv : D / (K + 2) ≤ J := by
    apply (div_le_iff₀ hc).mpr
    nlinarith [hDJ]
  have hbound : D + D / (K + 2) ≤ F / 2 := by linarith [hFJ, hDdiv]
  calc
    2 * (1 + 1 / (K + 2)) * D = 2 * (D + D / (K + 2)) := by ring
    _ ≤ 2 * (F / 2) := mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = F := by ring

/-- In dimension zero the half-mixture density is constant, hence the
strengthened smooth LSI is unconditional under the original frozen hypotheses. -/
theorem strengthened_lsi_of_subsingleton [Subsingleton E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {K : ℝ} (hK : 1 ≤ K)
    (hmgf : HasSubgaussianMGF μ K) :
    2 * (1 + 1 / (K + 2)) * (klDiv μ (stdGaussian E)).toReal ≤
      relativeFisher μ s.density :=
  strengthened_lsi_of_half_contDiff μ s hK hmgf
    (contDiff_vectorMixtureDensity_of_subsingleton μ _ _)

#print axioms GaussianZ.OUModel.Strengthened.two_mul_second_half_deficit_le
#print axioms GaussianZ.OUModel.Strengthened.half_relativeFisher_div_le_rotationInformation
#print axioms GaussianZ.OUModel.Strengthened.strengthened_lsi_of_half_contDiff
#print axioms GaussianZ.OUModel.Strengthened.strengthened_lsi_of_subsingleton

end
end GaussianZ.OUModel.Strengthened
