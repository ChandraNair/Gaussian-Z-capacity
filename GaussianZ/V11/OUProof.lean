import GaussianZ.V11.OUFisherBridge
import GaussianZ.V11.OUCalculus
import GaussianZ.V11.HalfFisher
import GaussianZ.V11.Final

/-! # Actual measure-level reduction of the remaining OU contraction
All distributional, information-theoretic and endpoint pieces are proved.
The remaining smooth-time obligations are the entropy derivative and
monotonicity of normalized Fisher information. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set Filter Topology
open scoped ENNReal
namespace GaussianZ.V11
variable {n : ℕ}

def ouD (P : Measure (Block n)) (z : ℝ) : ℝ :=
  KLReal (ouSmoothing P z) (stdGaussian (Block n))

def ouJ (P : Measure (Block n)) (z : ℝ) : ℝ :=
  (mutualInformation (RotationIdentity.Ppm (ouSmoothing P z))).toReal

/-- The two smooth-time identities sufficient for the entire result. These
are explicit statements about the actual Gaussian semigroup and score. -/
structure OUSmoothCalculus (n : ℕ) : Prop where
  derivative : ∀ (P : Measure (Block n)) [IsProbabilityMeasure P], DirectionalSubgaussian 8 P →
    ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt (ouD P) (ouFisher P z/(2*z)) z
  fisher_monotone : ∀ (P : Measure (Block n)) [IsProbabilityMeasure P], DirectionalSubgaussian 8 P →
    ∀ z w, 0 < z → z ≤ w → w < 1 → ouFisher P z/z ≤ ouFisher P w/w

theorem ouD_zero (P : Measure (Block n)) [IsProbabilityMeasure P] (hP : HasFiniteSecondMoment P) : ouD P 0 = 0 := by
  have h := (OUEndpoints.ouSmoothing_KL_upper P hP 0 le_rfl (by norm_num)).2
  change ouD P 0 ≤ _ at h
  simp at h
  exact le_antisymm h ENNReal.toReal_nonneg

theorem ouD_continuousOn (P : Measure (Block n)) [IsProbabilityMeasure P] (hP : HasFiniteSecondMoment P)
    (hderiv : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt (ouD P) (ouFisher P z/(2*z)) z) :
    ContinuousOn (ouD P) (Ico (0:ℝ) 1) := by
  intro z hz
  rcases eq_or_lt_of_le hz.1 with h | h
  · subst z
    have ht := OUEndpoints.ouSmoothing_KL_tendsto_zero P hP
    change Tendsto (ouD P) _ (𝓝 0) at ht
    change Tendsto (ouD P) (𝓝[Ico (0:ℝ) 1] 0) (𝓝 (ouD P 0))
    rw [ouD_zero P hP]
    exact ht
  · exact (hderiv z ⟨h,hz.2⟩).continuousAt.continuousWithinAt

theorem ouD_rotation (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hKL : KL P (stdGaussian (Block n)) ≠ ⊤) (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) :
    ouD P z = 2*ouD P (z/2) + ouJ P z := by
  have hf : KL (ouSmoothing P z) (stdGaussian (Block n)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (OUEndpoints.ouSmoothing_KL_le P z hz.1.le hz.2.le) (lt_top_iff_ne_top.mpr hKL))
  have h := RotationIdentity.rotation_kl_identity_halfSmoothing_real (ouSmoothing P z) hf
  rw [OUEndpoints.ouSmoothing_semigroup P z (1/2) hz.1.le hz.2.le (by norm_num) (by norm_num),
    show z*(1/2) = z/2 by ring] at h
  exact h

theorem ouFisher_half_information (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hSub : DirectionalSubgaussian 8 P) (hKL : KL P (stdGaussian (Block n)) ≠ ⊤)
    (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) : ouFisher P (z/2) ≤ 9*ouJ P z := by
  have hP := directionalSubgaussian_finiteMoment P 8 (by norm_num) hSub
  have hZ := ouSmoothing_finiteMoment P hP z
  have hKLZ : KL (ouSmoothing P z) (stdGaussian (Block n)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (OUEndpoints.ouSmoothing_KL_le P z hz.1.le hz.2.le) (lt_top_iff_ne_top.mpr hKL))
  have hh := HalfFisher.halfFisher_le_information (ouSmoothing P z) 8 (by norm_num)
    (ouSmoothing_subgaussian8 P hSub z hz.1.le hz.2.le)
    (integrable_id_of_finiteMoment _ hZ) hKLZ
  change ouFisher (ouSmoothing P z) (1/2) ≤ (8+1)*ouJ P z at hh
  rw [ouFisher_semigroup P hP z (1/2) hz.1.le hz.2.le (by norm_num) (by norm_num),
    show z*(1/2) = z/2 by ring] at hh
  norm_num at hh
  exact hh

/-- Actual contraction from the two smooth-time analytic facts, no endpoint
KL lower-semicontinuity assumption and no further information identities. -/
theorem ouContraction_of_smoothCalculus (n : ℕ) (h : OUSmoothCalculus n) : OUContraction n := by
  intro P hprob _ hSub hKL z hz₀ hz₁
  have hP := directionalSubgaussian_finiteMoment P 8 (by norm_num) hSub
  have hDPI := OUEndpoints.ouSmoothing_KL_le P z hz₀ hz₁
  have hFin : KL (ouSmoothing P z) (stdGaussian (Block n)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hDPI (lt_top_iff_ne_top.mpr hKL))
  refine ⟨hFin,?_⟩
  change ouD P z ≤ z^((11:ℝ)/10)*KLReal P (stdGaussian (Block n))
  rcases eq_or_lt_of_le hz₀ with h0|h0
  · subst z
    rw [ouD_zero P hP, Real.zero_rpow (by norm_num : ((11:ℝ)/10) ≠ 0), zero_mul]
  rcases eq_or_lt_of_le hz₁ with h1|h1
  · subst z
    rw [Real.one_rpow, one_mul]
    exact ENNReal.toReal_mono hKL hDPI
  exact Rotation.ou_contraction_of_fisher_calculus (ouD P) (ouFisher P) (ouJ P) (KLReal P (stdGaussian (Block n)))
    (ouD_zero P hP) (ouD_continuousOn P hP (h.derivative P hSub)) (h.derivative P hSub) (h.fisher_monotone P hSub)
    (ouD_rotation P hKL) (ouFisher_half_information P hSub hKL)
    (fun w hw => ENNReal.toReal_mono hKL (OUEndpoints.ouSmoothing_KL_le P w hw.1.le hw.2.le)) z ⟨h0,h1⟩

/-- The entire channel theorem is reduced to only the two smooth-time analytic
facts. -/
theorem gaussianOptimality_of_OUSmoothCalculus (R : Reference) (n : ℕ) (h : OUSmoothCalculus n) :
    GaussianOptimality R n := gaussianOptimality_of_OUContraction R n (ouContraction_of_smoothCalculus n h)

/-- Convert the usual time-parameter entropy dissipation to differentiation
in the attenuation parameter. -/
theorem ouD_derivative_of_time (P : Measure (Block n))
    (htime : ∀ t : ℝ, 0 < t → HasDerivAt
      (fun s => ouD P (Real.exp (-2*s))) (-ouFisher P (Real.exp (-2*t))) t)
    (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) : HasDerivAt (ouD P) (ouFisher P z/(2*z)) z := by
  let t := -Real.log z/2
  have ht : 0 < t := by dsimp [t]; linarith [Real.log_neg hz.1 hz.2]
  have hzEq : Real.exp (-2*t) = z := by
    have he : -2*t = Real.log z := by dsimp [t]; ring
    rw [he, Real.exp_log hz.1]
  have hinner : HasDerivAt (fun w => -Real.log w/2) (-1/(2*z)) z := by
    have h := ((Real.hasDerivAt_log hz.1.ne').neg).div_const 2
    have he : -(z⁻¹)/2 = -1/(2*z) := by field_simp [hz.1.ne']
    rw [he] at h
    exact h
  have h := (htime t ht).comp z hinner
  rw [hzEq] at h
  have hd : -ouFisher P z * (-1/(2*z)) = ouFisher P z/(2*z) := by ring
  rw [hd] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hz.1] with w hw
  change ouD P w = ouD P (Real.exp (-2*(-Real.log w/2)))
  rw [show -2*(-Real.log w/2) = Real.log w by ring, Real.exp_log hw]

end GaussianZ.V11
