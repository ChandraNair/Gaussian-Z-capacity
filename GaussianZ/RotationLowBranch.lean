import GaussianZ.Analysis.OUStrengthenedContraction

/-!
# The low-attenuation half-rotation branch

This file is deliberately independent of the scalar frontier gates. It uses
only the actual OU law, its MGF and the corrected rotation residual.
-/

namespace GaussianZ.OUModel.RotationLowBranch

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators Interval

open GaussianZ.OUModel GaussianZ.OUModel.Dissipation GaussianZ.OUModel.Strengthened

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The sharp one-half rotation step under the genuine directional MGF and
finite original Gaussian-reference KL. Unlike the older power law, this is
the actual coefficient used by the expanded two-branch estimate. -/
theorem half_step_of_subgaussianMGF
    (μ : Measure E) [IsProbabilityMeasure μ] {K : ℝ} (hK : 1 ≤ K)
    (hmgf : HasSubgaussianMGF μ K)
    (hD : klDiv μ (stdGaussian E) ≠ (∞ : ℝ≥0∞)) :
    ouDeficit μ (1 / 2) ≤
      (1 / 2 : ℝ) * (1 - 1 / (K + 2)) *
        (klDiv μ (stdGaussian E)).toReal := by
  have hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ :=
    integrable_norm_pow_of_vector_hasSubgaussianMGF (zero_le_one.trans hK) hmgf 2
  letI : NeZero vectorHalfVariance := ⟨vectorHalfVariance_ne_zero⟩
  let sh : SmoothFiniteRelativeFisherSetting (ouLaw μ (1 / 2)) :=
    { density := vectorMixtureDensity μ vectorHalfScale vectorHalfVariance
      density_law := by
        rw [← vectorMixtureLaw_half_eq_ouLaw μ]
        exact vectorMixtureLaw_eq_withDensity μ vectorHalfScale
      density_positive := vectorMixtureDensity_pos μ vectorHalfScale
        vectorHalfVariance_ne_zero
      density_contDiff := contDiff_vectorMixtureDensity_half μ
      finiteRelativeFisher := finiteRelativeFisher_half μ hsecond }
  letI : IsProbabilityMeasure (ouLaw μ (1 / 2)) := by
    unfold ouLaw
    infer_instance
  have hhalfMGF : HasSubgaussianMGF (ouLaw μ (1 / 2)) K :=
    hasSubgaussianMGF_ouLaw hmgf hK (by norm_num) (by norm_num)
  have hhalfLSI := klDiv_toReal_le_relativeFisher_div_two_of_subgaussianMGF
    (ouLaw μ (1 / 2)) sh hK hhalfMGF
  change (klDiv (ouLaw μ (1 / 2)) (stdGaussian E)).toReal ≤
    relativeFisher (ouLaw μ (1 / 2))
      (vectorMixtureDensity μ vectorHalfScale vectorHalfVariance) / 2 at hhalfLSI
  have hFisherJ := half_relativeFisher_div_le_rotationInformation μ hK hmgf hD
  have hrot := (rotationInformation_ne_top_and_identity_of_kl_ne_top μ hD).2.2
  let D : ℝ := (klDiv μ (stdGaussian E)).toReal
  let Dh : ℝ := (klDiv (ouLaw μ (1 / 2)) (stdGaussian E)).toReal
  let Fh : ℝ := relativeFisher (ouLaw μ (1 / 2))
    (vectorMixtureDensity μ vectorHalfScale vectorHalfVariance)
  let J : ℝ := (rotationInformation μ).toReal
  have hk1 : 0 < K + 1 := by linarith
  have hk2 : 0 < K + 2 := by linarith
  have hFhalf : Fh ≤ (K + 1) * J := by
    have h := (div_le_iff₀ hk1).mp hFisherJ
    exact h.trans_eq (mul_comm _ _)
  have hrot' : D = 2 * Dh + J := hrot
  have hDJ : 2 * (K + 2) * Dh ≤ (K + 1) * D := by
    dsimp only [D, Dh, Fh, J] at *
    nlinarith
  have hDh : Dh ≤ ((K + 1) * D) / (2 * (K + 2)) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * (K + 2))).2
    nlinarith
  change Dh ≤ (1 / 2 : ℝ) * (1 - 1 / (K + 2)) * D
  calc
    Dh ≤ ((K + 1) * D) / (2 * (K + 2)) := hDh
    _ = (1 / 2 : ℝ) * (1 - 1 / (K + 2)) * D := by
      field_simp
      ring

/-- The chord consequence of the already verified OU power law. This is only
an interpolation input to the new half-step theorem; its exponent does not
appear in the resulting two-branch coefficient. -/
theorem ouDeficit_le_attenuation_mul_of_subgaussianMGF
    (μ : Measure E) [IsProbabilityMeasure μ] {K : ℝ} (hK : 1 ≤ K)
    (hmgf : HasSubgaussianMGF μ K)
    (hD : klDiv μ (stdGaussian E) ≠ (∞ : ℝ≥0∞))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ouDeficit μ r ≤ r * (klDiv μ (stdGaussian E)).toReal := by
  have hold := ouDeficit_le_rpow_of_subgaussianMGF μ hK hmgf hD hr0 hr1
  have hp : 1 ≤ 1 + 1 / (K + 2) := by
    have : 0 ≤ 1 / (K + 2) := by positivity
    linarith
  have hrpow := Real.rpow_le_self_of_le_one hr0 hr1 hp
  exact hold.trans (mul_le_mul_of_nonneg_right hrpow ENNReal.toReal_nonneg)

/-- **Low-attenuation branch of the single-rotation bound.** Re-base the
half-step at `H_(2z)`. The exact OU MGF constant for this base is
`K*(2z) + (1-2z) = 1 + 2z*(K-1)`, and semigroup composition identifies its
half output with `H_z`. -/
theorem low_branch_of_subgaussianMGF
    (μ : Measure E) [IsProbabilityMeasure μ] {K : ℝ} (hK : 1 ≤ K)
    (hmgf : HasSubgaussianMGF μ K)
    (hD : klDiv μ (stdGaussian E) ≠ (∞ : ℝ≥0∞))
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    ouDeficit μ z ≤
      z * (1 - 1 / (3 + 2 * z * (K - 1))) *
        (klDiv μ (stdGaussian E)).toReal := by
  let r : ℝ := 2 * z
  let ν : Measure E := ouLaw μ r
  let K' : ℝ := 1 + r * (K - 1)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have hK' : 1 ≤ K' := by
    dsimp [K']
    have h := mul_nonneg hr0 (sub_nonneg.mpr hK)
    linarith
  letI : IsProbabilityMeasure ν := by
    dsimp [ν]
    unfold ouLaw
    infer_instance
  have hνmgf : HasSubgaussianMGF ν K' := by
    have h := hasSubgaussianMGF_ouLaw_of_unit hmgf hr0 hr1
    have heq : K * r + (1 - r) = K' := by dsimp [K']; ring
    rwa [heq] at h
  have hνD : klDiv ν (stdGaussian E) ≠ (∞ : ℝ≥0∞) := by
    dsimp [ν]
    exact klDiv_ouLaw_ne_top_of_kl_ne_top μ r hr0 hr1 hD
  have hhalf := half_step_of_subgaussianMGF ν hK' hνmgf hνD
  have hlaw : ouLaw ν (1 / 2) = ouLaw μ z := by
    dsimp [ν]
    rw [ouLaw_mul μ hr0 hr1 (by norm_num) (by norm_num)]
    congr 1
    dsimp [r]
    ring
  have hleft : ouDeficit ν (1 / 2) = ouDeficit μ z := by
    unfold ouDeficit
    rw [hlaw]
  rw [hleft] at hhalf
  change ouDeficit μ z ≤ (1 / 2 : ℝ) * (1 - 1 / (K' + 2)) * ouDeficit μ r at hhalf
  have hlin := ouDeficit_le_attenuation_mul_of_subgaussianMGF μ hK hmgf hD hr0 hr1
  have hc : 0 ≤ (1 / 2 : ℝ) * (1 - 1 / (K' + 2)) := by
    have hpos : 0 < K' + 2 := by linarith
    have hinv : 1 / (K' + 2) ≤ 1 := by
      apply (div_le_one hpos).2
      linarith
    positivity
  calc
    ouDeficit μ z ≤ (1 / 2 : ℝ) * (1 - 1 / (K' + 2)) * ouDeficit μ r := hhalf
    _ ≤ (1 / 2 : ℝ) * (1 - 1 / (K' + 2)) *
        (r * (klDiv μ (stdGaussian E)).toReal) :=
      mul_le_mul_of_nonneg_left hlin hc
    _ = z * (1 - 1 / (3 + 2 * z * (K - 1))) *
        (klDiv μ (stdGaussian E)).toReal := by
      dsimp [K', r]
      ring

end
end GaussianZ.OUModel.RotationLowBranch

#print axioms GaussianZ.OUModel.RotationLowBranch.half_step_of_subgaussianMGF
#print axioms GaussianZ.OUModel.RotationLowBranch.ouDeficit_le_attenuation_mul_of_subgaussianMGF
#print axioms GaussianZ.OUModel.RotationLowBranch.low_branch_of_subgaussianMGF
