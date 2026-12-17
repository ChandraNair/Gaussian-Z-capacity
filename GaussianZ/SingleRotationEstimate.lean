import GaussianZ.SingleRotation
import GaussianZ.RotationLowBranch
import GaussianZ.AffineRotationEndpoints

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

namespace GaussianZ.V11.SingleRotationEstimate

open GaussianZ GaussianZ.V11

/-- Unified lower branch, using the OU-model proof through the definitional
identity between its OU deficit and V11's real `ouD`. -/
theorem low_branch {n : ℕ} (P : Measure (Block n)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : KL P (stdGaussian (Block n)) ≠ ⊤)
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    ouD P z ≤ z * (1 - 1 / (3 + 2 * z * (K - 1))) * ouD P 1 := by
  have hLow := GaussianZ.OUModel.RotationLowBranch.low_branch_of_subgaussianMGF
    P hK hSub hKL hz0 hz1
  have hOne : ouD P 1 = KLReal P (stdGaussian (Block n)) := by
    rw [ouD, SingleRotation.ouSmoothing_one]
  rw [hOne]
  exact hLow

/-- The two-branch single-rotation bound in V11's real information notation. -/
theorem ouD_le_two_branch {n : ℕ} (P : Measure (Block n)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : KL P (stdGaussian (Block n)) ≠ ⊤)
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ouD P z ≤
      (if 1 / 2 ≤ z then z - (1 - z) / (K + 2)
       else z * (1 - 1 / (3 + 2 * z * (K - 1)))) * ouD P 1 := by
  split_ifs with hz
  · exact SingleRotation.ouD_le_high_branch P K hK hSub hKL z hz hz1
  · exact low_branch P K hK hSub hKL z hz0 (le_of_not_ge hz)

/-- Physical component form of the two-branch estimate, including zero added
noise.  The coefficient is expressed using the physical branch test `N₂ ≤ a`;
nothing here assumes an old power threshold or a Gaussian input law. -/
theorem component_rotation_two_branch {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (q : Block n) {a N₂ K : ℝ}
    (ha : 0 < a) (hN₂ : 0 ≤ N₂) (hK : 1 ≤ K)
    (hSub : DirectionalSubgaussianAbout (K * a) P q)
    (hFin : KL P (isotropicGaussian q a) ≠ ∞) :
    KL (independentSum P (isotropicGaussian 0 N₂))
        (isotropicGaussian q (a + N₂)) ≠ ∞ ∧
      KLReal (independentSum P (isotropicGaussian 0 N₂))
          (isotropicGaussian q (a + N₂)) ≤
        (if N₂ ≤ a then
            a / (a + N₂) - (1 - a / (a + N₂)) / (K + 2)
          else
            (a / (a + N₂)) *
              (1 - 1 / (3 + 2 * (a / (a + N₂)) * (K - 1)))) *
          KLReal P (isotropicGaussian q a) := by
  let H := P.map (normalizationEquiv q a ha)
  let T := independentSum P (isotropicGaussian 0 N₂)
  let z := a / (a + N₂)
  have hNorm : DirectionalSubgaussian K H :=
    normalization_subgaussian P q ha hSub
  have hUnitKL : KL H (stdGaussian (Block n)) ≠ ∞ := by
    rw [normalization_kl P q ha]
    exact hFin
  have hids := normalized_affine_klReal_identities P q ha hN₂
  have hz0 : 0 ≤ z := (signalFraction_mem_unit_interval ha hN₂).1
  have hz1 : z ≤ 1 := (signalFraction_mem_unit_interval ha hN₂).2
  refine ⟨noised_affine_kl_ne_top P q ha hN₂ hFin, ?_⟩
  split_ifs with hna
  · have hz : 1 / 2 ≤ z := (half_le_signalFraction_iff ha hN₂).2 hna
    have h := SingleRotation.ouD_le_high_branch H K hK hNorm hUnitKL z hz hz1
    have hOne : ouD H 1 = KLReal P (isotropicGaussian q a) := by
      rw [ouD, SingleRotation.ouSmoothing_one, hids.1]
    rw [hOne] at h
    exact hids.2 ▸ h
  · have hz : z ≤ 1 / 2 := (signalFraction_le_half_iff ha hN₂).2 (le_of_not_ge hna)
    have h := low_branch H K hK hNorm hUnitKL z hz0 hz
    have hOne : ouD H 1 = KLReal P (isotropicGaussian q a) := by
      rw [ouD, SingleRotation.ouSmoothing_one, hids.1]
    rw [hOne] at h
    exact hids.2 ▸ h

end GaussianZ.V11.SingleRotationEstimate

#print axioms GaussianZ.V11.SingleRotationEstimate.low_branch
#print axioms GaussianZ.V11.SingleRotationEstimate.ouD_le_two_branch
#print axioms GaussianZ.V11.SingleRotationEstimate.component_rotation_two_branch
