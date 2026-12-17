import GaussianZ.V11.Theorem
import GaussianZ.Analysis.OUEndpointOne
import Mathlib.Analysis.Convex.Deriv

/-! # The single half-rotation estimate -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace NNReal
namespace GaussianZ.V11.SingleRotation
open GaussianZ.V11
open GaussianZ.V11.RotationIdentity
variable {n : ℕ}

/-- The real mutual information of the two half-rotated outputs. -/
def rotationInformation (P : Measure (Block n)) : ℝ :=
  (mutualInformation (Ppm P)).toReal

/-- Convert V11's real directional subgaussian hypothesis to its MGF package. -/
lemma hasDirectionalMGF (P : Measure (Block n)) (K : ℝ) (hK : 0 ≤ K)
    (hSub : DirectionalSubgaussian K P) :
    Rotation.HasDirectionalSubgaussianMGF (id : Block n → Block n) K.toNNReal P := by
  apply Rotation.HasDirectionalSubgaussianMGF.of_exp_bound
  · exact fun t => (hSub t).1
  · intro t
    simpa [Real.coe_toNNReal _ hK] using (hSub t).2

/-- De Bruijn's formula in attenuation, for every directional MGF constant. -/
theorem hasDerivAt_ouD (P : Measure (Block n)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P)
    (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (ouD P) (ouFisher P z / (2 * z)) z := by
  have hS := hasDirectionalMGF P K (zero_le_one.trans hK) hSub
  apply ouD_derivative_of_time P _ z hz
  intro t ht
  have h := Dissipation.actual_ou_dissipation P K.toNNReal hS t ht
  have hgain (s : ℝ) : OUKernelTime.gain s ^ 2 = Real.exp (-2 * s) := by
    unfold OUKernelTime.gain
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hgain] at h
  exact h

/-- The unit endpoint of V11's channel is the original distribution. -/
lemma ouSmoothing_one (P : Measure (Block n)) : ouSmoothing P 1 = P := by
  simp [ouSmoothing]

lemma ouD_one (P : Measure (Block n)) :
    ouD P 1 = KLReal P (stdGaussian (Block n)) := by
  rw [ouD, ouSmoothing_one]

/-- Continuity on the closed unit interval, including the finite-KL endpoint. -/
theorem continuousOn_ouD_unit (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P)
    (hKL : KL P (stdGaussian (Block n)) ≠ ⊤)
    (hderiv : ∀ z ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (ouD P) (ouFisher P z / (2 * z)) z) :
    ContinuousOn (ouD P) (Icc 0 1) := by
  intro z hz
  rcases hz.1.eq_or_lt with hz0 | hz0
  · subst z
    have h := (ouD_continuousOn P hP hderiv) 0 (by norm_num)
    apply h.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      (nhdsWithin_le_nhds : 𝓝[Icc (0 : ℝ) 1] 0 ≤ 𝓝 0)
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with w hw hw1
    exact ⟨hw.1, hw1⟩
  rcases hz.2.eq_or_lt with hz1 | hz1
  · subst z
    have ht := GaussianZ.OUModel.tendsto_ouDeficit_one_left P hKL
    have hleft : ContinuousWithinAt (ouD P) (Iio 1) 1 := ht
    have hclosed : ContinuousWithinAt (ouD P) (Iic 1) 1 := by
      rw [← Set.Iio_insert]
      exact hleft.insert
    exact hclosed.mono Icc_subset_Iic_self
  exact (hderiv z ⟨hz0, hz1⟩).continuousAt.continuousWithinAt

/-- Exact entropy convexity from monotonicity of normalized Fisher information. -/
theorem convexOn_ouD_unit (P : Measure (Block n)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : KL P (stdGaussian (Block n)) ≠ ⊤) :
    ConvexOn ℝ (Icc 0 1) (ouD P) := by
  have hP := directionalSubgaussian_finiteMoment P K (zero_le_one.trans hK) hSub
  have hderiv := hasDerivAt_ouD P K hK hSub
  have hmono (z w : ℝ) (hz : 0 < z) (hzw : z ≤ w) (hw : w < 1) :
      ouFisher P z / z ≤ ouFisher P w / w :=
    ouFisher_div_mono P hP z w hz hzw hw
  apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
    (continuousOn_ouD_unit P hP hKL hderiv)
  · intro z hz
    rw [interior_Icc] at hz
    exact (hderiv z hz).differentiableAt.differentiableWithinAt
  · intro z hz w hw hzw
    rw [interior_Icc] at hz hw
    rw [(hderiv z hz).deriv, (hderiv w hw).deriv]
    have h := hmono z w hz.1 hzw hw.2
    rw [show ouFisher P z / (2 * z) = (ouFisher P z / z) / 2 by ring,
      show ouFisher P w / (2 * w) = (ouFisher P w / w) / 2 by ring]
    linarith

/-- Entropy production on the first half is bounded by half-time Fisher information. -/
theorem two_half_ouD_le_ouFisher (P : Measure (Block n)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P) :
    2 * ouD P (1 / 2) ≤ ouFisher P (1 / 2) := by
  have hP := directionalSubgaussian_finiteMoment P K (zero_le_one.trans hK) hSub
  have hderiv := hasDerivAt_ouD P K hK hSub
  have hcont := ouD_continuousOn P hP hderiv
  have hmono (z w : ℝ) (hz : 0 < z) (hzw : z ≤ w) (hw : w < 1) :
      ouFisher P z / z ≤ ouFisher P w / w :=
    ouFisher_div_mono P hP z w hz hzw hw
  have h := Rotation.ou_slope_upper (ouD P) (ouFisher P) hcont hderiv hmono
    0 (1 / 2) le_rfl (by norm_num) (by norm_num)
  rw [ouD_zero P hP, sub_zero] at h
  norm_num at h
  linarith

/-- The exact midpoint/rotation identity `D(1) = 2 D(1/2) + J`. -/
theorem ouD_one_eq_two_half_add_information (P : Measure (Block n))
    [IsProbabilityMeasure P] (hKL : KL P (stdGaussian (Block n)) ≠ ⊤) :
    ouD P 1 = 2 * ouD P (1 / 2) + rotationInformation P := by
  rw [ouD_one]
  exact rotation_kl_identity_halfSmoothing_real P hKL

/-- The genuine conditional-mean/variational comparison. -/
theorem half_information_comparison (P : Measure (Block n)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : KL P (stdGaussian (Block n)) ≠ ⊤) :
    2 * ouD P (1 / 2) / (K + 1) ≤ rotationInformation P := by
  have hP := directionalSubgaussian_finiteMoment P K (zero_le_one.trans hK) hSub
  have hF := two_half_ouD_le_ouFisher P K hK hSub
  have hI := HalfFisher.halfFisher_le_information P K (zero_le_one.trans hK) hSub
    (integrable_id_of_finiteMoment P hP) hKL
  change ouFisher P (1 / 2) ≤ (K + 1) * rotationInformation P at hI
  have hK1 : 0 < K + 1 := by linarith
  apply (div_le_iff₀ hK1).2
  nlinarith

/-- The sharp half-step coefficient obtained from the exact residual identity. -/
theorem ouD_half_le (P : Measure (Block n)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : KL P (stdGaussian (Block n)) ≠ ⊤) :
    ouD P (1 / 2) ≤ (1 / 2) * (1 - 1 / (K + 2)) * ouD P 1 := by
  have hrot := ouD_one_eq_two_half_add_information P hKL
  have hJ := half_information_comparison P K hK hSub hKL
  have hK1 : 0 < K + 1 := by linarith
  have hK2 : 0 < K + 2 := by linarith
  have hprod : 2 * ouD P (1 / 2) ≤ (K + 1) * rotationInformation P := by
    simpa [mul_comm] using (div_le_iff₀ hK1).1 hJ
  have hmain : (K + 2) * (2 * ouD P (1 / 2)) ≤ (K + 1) * ouD P 1 := by
    nlinarith
  have heq : (1 / 2) * (1 - 1 / (K + 2)) * ouD P 1 =
      ((K + 1) * ouD P 1) / (2 * (K + 2)) := by
    field_simp [ne_of_gt hK2]
    ring
  rw [heq]
  apply (le_div_iff₀ (show 0 < 2 * (K + 2) by positivity)).2
  nlinarith

/-- The linear interpolation bound `D(t) ≤ t D(1)`, including endpoints. -/
theorem ouD_le_attenuation_mul (P : Measure (Block n)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : KL P (stdGaussian (Block n)) ≠ ⊤)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ouD P t ≤ t * ouD P 1 := by
  have hP := directionalSubgaussian_finiteMoment P K (zero_le_one.trans hK) hSub
  have hconv := convexOn_ouD_unit P K hK hSub hKL
  have hinterp := hconv.2 (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (sub_nonneg.mpr ht1) ht0
    (show 1 - t + t = 1 by ring)
  have heq : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t := by simp
  rw [heq, ouD_zero P hP] at hinterp
  simpa using hinterp

/-- The high-attenuation branch, including both endpoints. -/
theorem ouD_le_high_branch (P : Measure (Block n)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : KL P (stdGaussian (Block n)) ≠ ⊤)
    (z : ℝ) (hzHalf : 1 / 2 ≤ z) (hz1 : z ≤ 1) :
    ouD P z ≤ (z - (1 - z) / (K + 2)) * ouD P 1 := by
  have hconv := convexOn_ouD_unit P K hK hSub hKL
  have hhalf := ouD_half_le P K hK hSub hKL
  have ha : 0 ≤ 2 * (1 - z) := by linarith
  have hb : 0 ≤ 2 * z - 1 := by linarith
  have hab : 2 * (1 - z) + (2 * z - 1) = 1 := by ring
  have hinterp := hconv.2 (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) ha hb hab
  have heq : 2 * (1 - z) * (1 / 2 : ℝ) + (2 * z - 1) * 1 = z := by
    ring
  simp only [smul_eq_mul] at hinterp heq
  rw [heq] at hinterp
  have hweight := mul_le_mul_of_nonneg_left hhalf ha
  have hK2 : 0 < K + 2 := by linarith
  field_simp at hweight ⊢
  nlinarith

end GaussianZ.V11.SingleRotation

#print axioms GaussianZ.V11.SingleRotation.convexOn_ouD_unit
#print axioms GaussianZ.V11.SingleRotation.half_information_comparison
#print axioms GaussianZ.V11.SingleRotation.ouD_le_attenuation_mul
#print axioms GaussianZ.V11.SingleRotation.ouD_le_high_branch
