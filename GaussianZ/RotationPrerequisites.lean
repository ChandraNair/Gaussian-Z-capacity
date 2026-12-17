import GaussianZ.V11.OUFisherBridge
import GaussianZ.Analysis.SubGaussianMoments
import Mathlib.Tactic

/-!
# General analytic prerequisites for the single-rotation estimate

The `V11` and `Analysis/OUModel` developments use the same actual OU law and
the same directional MGF predicate.  This file makes that compatibility
explicit and packages the general-`K` regularity facts needed by the rotation
proof.  None of the contraction inequalities is assumed here.
-/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace GaussianZ.V11.RotationPrerequisites

variable {n : ℕ}

/-- The two public OU models are definitionally the same measure. -/
theorem ouSmoothing_eq_ouLaw (P : Measure (Block n)) (z : ℝ) :
    ouSmoothing P z = GaussianZ.OUModel.ouLaw P z := rfl

/-- The two public directional subgaussian predicates are definitionally the
same exponential-integrability and MGF-bound requirements. -/
theorem directionalSubgaussian_iff_ouModel (P : Measure (Block n)) (K : ℝ) :
    DirectionalSubgaussian K P ↔ GaussianZ.OUModel.HasSubgaussianMGF P K := Iff.rfl

/-- Real V11 Gaussian-reference divergence is definitionally the OUModel
OU deficit at the same law and attenuation. -/
theorem klReal_ouSmoothing_eq_ouDeficit (P : Measure (Block n)) (z : ℝ) :
    KLReal (ouSmoothing P z) (stdGaussian (Block n)) =
      GaussianZ.OUModel.ouDeficit P z := rfl

/-- The exact amalgamated MGF constant for an OU output.  In particular this
holds at both endpoints and does not require `1 ≤ K`. -/
theorem ouSmoothing_subgaussian_exact (P : Measure (Block n))
    [IsProbabilityMeasure P] (K z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (hSub : DirectionalSubgaussian K P) :
    DirectionalSubgaussian (K * z + (1 - z)) (ouSmoothing P z) := by
  exact GaussianZ.OUModel.hasSubgaussianMGF_ouLaw_of_unit hSub hz₀ hz₁

/-- When `K ≥ 1`, Gaussian smoothing preserves the original directional
constant, including at `z = 0` and `z = 1`. -/
theorem ouSmoothing_subgaussian (P : Measure (Block n))
    [IsProbabilityMeasure P] (K z : ℝ) (hK : 1 ≤ K) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (hSub : DirectionalSubgaussian K P) :
    DirectionalSubgaussian K (ouSmoothing P z) := by
  exact GaussianZ.OUModel.hasSubgaussianMGF_ouLaw hSub hK hz₀ hz₁

/-- The exact half-time constant, in the form used by the residual test. -/
theorem halfSmoothing_subgaussian (P : Measure (Block n))
    [IsProbabilityMeasure P] (K : ℝ) (hSub : DirectionalSubgaussian K P) :
    DirectionalSubgaussian ((K + 1) / 2) (ouSmoothing P (1 / 2)) := by
  convert ouSmoothing_subgaussian_exact P K (1 / 2) (by norm_num) (by norm_num) hSub using 1 <;> ring

/-- All finite vector `Lᵖ` moments follow from directional subgaussianity. -/
theorem memLp_id_of_directionalSubgaussian (P : Measure (Block n))
    [IsProbabilityMeasure P] (K : ℝ) (hK : 0 ≤ K)
    (hSub : DirectionalSubgaussian K P) (p : ℝ≥0) :
    MemLp (fun x : Block n => x) p P := by
  exact GaussianZ.OUModel.memLp_id_of_vector_hasSubgaussianMGF hK hSub p

/-- All finite polynomial norm moments follow from directional subgaussianity. -/
theorem integrable_norm_pow_of_directionalSubgaussian (P : Measure (Block n))
    [IsProbabilityMeasure P] (K : ℝ) (hK : 0 ≤ K)
    (hSub : DirectionalSubgaussian K P) (m : ℕ) :
    Integrable (fun x : Block n => ‖x‖ ^ m) P := by
  exact GaussianZ.OUModel.integrable_norm_pow_of_vector_hasSubgaussianMGF hK hSub m

/-- In particular the finite-second-moment interface needs no extra premise. -/
theorem finiteMoment_of_directionalSubgaussian (P : Measure (Block n))
    [IsProbabilityMeasure P] (K : ℝ) (hK : 0 ≤ K)
    (hSub : DirectionalSubgaussian K P) : HasFiniteSecondMoment P := by
  exact integrable_norm_pow_of_directionalSubgaussian P K hK hSub 2

/-- OU outputs have all finite polynomial moments, with the exact regularized
constant providing the required nonnegativity even if `K < 1`. -/
theorem integrable_norm_pow_ouSmoothing_exact (P : Measure (Block n))
    [IsProbabilityMeasure P] (K z : ℝ) (hK : 0 ≤ K) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (hSub : DirectionalSubgaussian K P) (m : ℕ) :
    Integrable (fun x : Block n => ‖x‖ ^ m) (ouSmoothing P z) := by
  letI : IsProbabilityMeasure (ouSmoothing P z) := inferInstance
  apply integrable_norm_pow_of_directionalSubgaussian _ (K * z + (1 - z))
  · exact add_nonneg (mul_nonneg hK hz₀) (sub_nonneg.mpr hz₁)
  · exact ouSmoothing_subgaussian_exact P K z hz₀ hz₁ hSub

/-- With `K ≥ 1`, all OU outputs have all finite moments uniformly in `z`. -/
theorem integrable_norm_pow_ouSmoothing (P : Measure (Block n))
    [IsProbabilityMeasure P] (K z : ℝ) (hK : 1 ≤ K) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (hSub : DirectionalSubgaussian K P) (m : ℕ) :
    Integrable (fun x : Block n => ‖x‖ ^ m) (ouSmoothing P z) := by
  exact GaussianZ.OUModel.integrable_norm_pow_ouLaw hK hSub hz₀ hz₁ m

/-- Directional subgaussianity itself forces centering; no mean hypothesis or
MGF differentiation is needed. -/
theorem mean_eq_zero_of_directionalSubgaussian (P : Measure (Block n))
    [IsProbabilityMeasure P] (K : ℝ) (hK : 0 ≤ K)
    (hSub : DirectionalSubgaussian K P) : mean P = 0 := by
  have hMGF : Rotation.HasDirectionalSubgaussianMGF
      (id : Block n → Block n) (Real.toNNReal K) P := by
    apply Rotation.HasDirectionalSubgaussianMGF.of_exp_bound
    · exact fun t => (hSub t).1
    · intro t
      simpa [Real.coe_toNNReal _ hK] using (hSub t).2
  exact hMGF.mean_zero

/-- Every OU output in the rotation range is centered when the source is
directionally subgaussian. -/
theorem mean_ouSmoothing_eq_zero (P : Measure (Block n))
    [IsProbabilityMeasure P] (K z : ℝ) (hK : 0 ≤ K) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (hSub : DirectionalSubgaussian K P) : mean (ouSmoothing P z) = 0 := by
  letI : IsProbabilityMeasure (ouSmoothing P z) := inferInstance
  exact mean_eq_zero_of_directionalSubgaussian _ (K * z + (1 - z))
    (add_nonneg (mul_nonneg hK hz₀) (sub_nonneg.mpr hz₁))
    (ouSmoothing_subgaussian_exact P K z hz₀ hz₁ hSub)

/-- The zero OU law is exactly the standard Gaussian, with no moment
hypothesis and no limiting identification of an infinite divergence. -/
theorem ouSmoothing_zero (P : Measure (Block n)) [IsProbabilityMeasure P] :
    ouSmoothing P 0 = stdGaussian (Block n) := by
  exact GaussianZ.OUModel.ouLaw_zero P

/-- The unit OU law is exactly the source law. -/
theorem ouSmoothing_one (P : Measure (Block n)) : ouSmoothing P 1 = P := by
  exact GaussianZ.OUModel.ouLaw_one P

/-- The real divergence at the zero endpoint is genuinely zero. -/
theorem klReal_ouSmoothing_zero (P : Measure (Block n)) [IsProbabilityMeasure P] :
    KLReal (ouSmoothing P 0) (stdGaussian (Block n)) = 0 := by
  rw [ouSmoothing_zero]
  simp [KLReal]

/-- The real divergence at the unit endpoint is the source divergence. -/
theorem klReal_ouSmoothing_one (P : Measure (Block n)) :
    KLReal (ouSmoothing P 1) (stdGaussian (Block n)) =
      KLReal P (stdGaussian (Block n)) := by
  rw [ouSmoothing_one]

/-- Finite source Gaussian-reference KL propagates to every rotation time. -/
theorem kl_ouSmoothing_ne_top (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hKL : KL P (stdGaussian (Block n)) ≠ ⊤) (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    KL (ouSmoothing P z) (stdGaussian (Block n)) ≠ ⊤ := by
  exact ne_top_of_le_ne_top hKL (OUEndpoints.ouSmoothing_KL_le P z hz₀ hz₁)

/-- Before the unit endpoint, finite KL already follows from directional
subgaussianity, even if no finite source KL is supplied. -/
theorem kl_ouSmoothing_ne_top_of_subgaussian (P : Measure (Block n))
    [IsProbabilityMeasure P] (K z : ℝ) (hK : 0 ≤ K) (hz₀ : 0 ≤ z) (hz₁ : z < 1)
    (hSub : DirectionalSubgaussian K P) :
    KL (ouSmoothing P z) (stdGaussian (Block n)) ≠ ⊤ := by
  exact (OUEndpoints.ouSmoothing_KL_upper P
    (finiteMoment_of_directionalSubgaussian P K hK hSub) z hz₀ hz₁).1

/-- Real-valued data processing for the Gaussian-reference divergence. -/
theorem klReal_ouSmoothing_le (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hKL : KL P (stdGaussian (Block n)) ≠ ⊤) (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    KLReal (ouSmoothing P z) (stdGaussian (Block n)) ≤
      KLReal P (stdGaussian (Block n)) := by
  exact ENNReal.toReal_mono hKL (OUEndpoints.ouSmoothing_KL_le P z hz₀ hz₁)

/-- Finite source KL and subgaussian moments give a genuine integrable
Lebesgue log-density, not merely a real-valued total entropy expression. -/
theorem finiteEntropy_of_directionalSubgaussian (P : Measure (Block n))
    [IsProbabilityMeasure P] (K : ℝ) (hK : 0 ≤ K)
    (hSub : DirectionalSubgaussian K P)
    (hKL : KL P (stdGaussian (Block n)) ≠ ⊤) :
    HasFiniteDifferentialEntropy P := by
  apply ComponentIdentity.finiteDifferentialEntropy_of_finiteKL_gaussian P
    (finiteMoment_of_directionalSubgaussian P K hK hSub) 0 (by norm_num : (0 : ℝ) < 1)
  rwa [OUEndpoints.isotropicGaussian_zero_one]

/-- Every positive-noise OU output has finite differential entropy solely from
source directional subgaussianity. -/
theorem finiteEntropy_ouSmoothing_of_subgaussian (P : Measure (Block n))
    [IsProbabilityMeasure P] (K z : ℝ) (hK : 0 ≤ K) (hz₀ : 0 ≤ z) (hz₁ : z < 1)
    (hSub : DirectionalSubgaussian K P) :
    HasFiniteDifferentialEntropy (ouSmoothing P z) := by
  letI : IsProbabilityMeasure (ouSmoothing P z) := inferInstance
  apply ComponentIdentity.finiteDifferentialEntropy_of_finiteKL_gaussian
    (ouSmoothing P z)
    (integrable_norm_pow_ouSmoothing_exact P K z hK hz₀ hz₁.le hSub 2)
    0 (by norm_num : (0 : ℝ) < 1)
  rw [OUEndpoints.isotropicGaussian_zero_one]
  exact kl_ouSmoothing_ne_top_of_subgaussian P K z hK hz₀ hz₁ hSub

end GaussianZ.V11.RotationPrerequisites

#print axioms GaussianZ.V11.RotationPrerequisites.ouSmoothing_subgaussian_exact
#print axioms GaussianZ.V11.RotationPrerequisites.ouSmoothing_subgaussian
#print axioms GaussianZ.V11.RotationPrerequisites.halfSmoothing_subgaussian
#print axioms GaussianZ.V11.RotationPrerequisites.memLp_id_of_directionalSubgaussian
#print axioms GaussianZ.V11.RotationPrerequisites.integrable_norm_pow_of_directionalSubgaussian
#print axioms GaussianZ.V11.RotationPrerequisites.finiteMoment_of_directionalSubgaussian
#print axioms GaussianZ.V11.RotationPrerequisites.integrable_norm_pow_ouSmoothing_exact
#print axioms GaussianZ.V11.RotationPrerequisites.integrable_norm_pow_ouSmoothing
#print axioms GaussianZ.V11.RotationPrerequisites.mean_eq_zero_of_directionalSubgaussian
#print axioms GaussianZ.V11.RotationPrerequisites.mean_ouSmoothing_eq_zero
#print axioms GaussianZ.V11.RotationPrerequisites.klReal_ouSmoothing_zero
#print axioms GaussianZ.V11.RotationPrerequisites.kl_ouSmoothing_ne_top
#print axioms GaussianZ.V11.RotationPrerequisites.kl_ouSmoothing_ne_top_of_subgaussian
#print axioms GaussianZ.V11.RotationPrerequisites.klReal_ouSmoothing_le
#print axioms GaussianZ.V11.RotationPrerequisites.finiteEntropy_of_directionalSubgaussian
#print axioms GaussianZ.V11.RotationPrerequisites.finiteEntropy_ouSmoothing_of_subgaussian
