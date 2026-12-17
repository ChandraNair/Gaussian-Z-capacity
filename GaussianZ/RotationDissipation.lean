import GaussianZ.V11.OUProof
import GaussianZ.V11.ActualDissipation
import GaussianZ.V11.SmoothedProjection
import Mathlib.Tactic

/-!
# General-`K` dissipation prerequisites for the single rotation

The public V11 dissipation theorem already accepts an arbitrary nonnegative
NNREAL subgaussian parameter.  This file exposes its real-parameter form and
removes the unrelated specialization to `K = 8` from the derivative,
continuity, and Fisher-monotonicity prerequisites.  It does not assert the
new one-half or two-branch contraction.
-/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace GaussianZ.V11.RotationPrerequisites

variable {n : ℕ}

/-- Exact de Bruijn derivative in attenuation, under the real directional
MGF premise for any nonnegative `K`. -/
theorem hasDerivAt_ouD_of_directionalSubgaussian (P : Measure (Block n))
    [IsProbabilityMeasure P] (K : ℝ) (hK : 0 ≤ K)
    (hSub : DirectionalSubgaussian K P) (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (ouD P) (ouFisher P z / (2 * z)) z := by
  have hS : Rotation.HasDirectionalSubgaussianMGF
      (id : Block n → Block n) (Real.toNNReal K) P := by
    apply Rotation.HasDirectionalSubgaussianMGF.of_exp_bound
    · exact fun t => (hSub t).1
    · intro t
      simpa [Real.coe_toNNReal _ hK] using (hSub t).2
  apply ouD_derivative_of_time P _ z hz
  intro t ht
  have h := Dissipation.actual_ou_dissipation P (Real.toNNReal K) hS t ht
  have hgain (s : ℝ) : OUKernelTime.gain s ^ 2 = Real.exp (-2 * s) := by
    unfold OUKernelTime.gain
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hgain] at h
  exact h

/-- Continuity on the half-open attenuation interval follows from the exact
zero-noise estimate together with the interior derivative. -/
theorem continuousOn_ouD_of_directionalSubgaussian (P : Measure (Block n))
    [IsProbabilityMeasure P] (K : ℝ) (hK : 0 ≤ K)
    (hSub : DirectionalSubgaussian K P) :
    ContinuousOn (ouD P) (Ico (0 : ℝ) 1) := by
  exact ouD_continuousOn P (directionalSubgaussian_finiteMoment P K hK hSub)
    (hasDerivAt_ouD_of_directionalSubgaussian P K hK hSub)

/-- Monotonicity of normalized relative Fisher information needs only the
second moment supplied by directional subgaussianity. -/
theorem ouFisher_div_mono_of_directionalSubgaussian (P : Measure (Block n))
    [IsProbabilityMeasure P] (K : ℝ) (hK : 0 ≤ K)
    (hSub : DirectionalSubgaussian K P) (z w : ℝ)
    (hz : 0 < z) (hzw : z ≤ w) (hw : w < 1) :
    ouFisher P z / z ≤ ouFisher P w / w := by
  exact ouFisher_div_mono P (directionalSubgaussian_finiteMoment P K hK hSub)
    z w hz hzw hw

/-- The analytic prerequisites in one package, with no residual positivity or
contraction statement hidden in the interface. -/
theorem analytic_bundle_of_directionalSubgaussian (P : Measure (Block n))
    [IsProbabilityMeasure P] (K : ℝ) (hK : 0 ≤ K)
    (hSub : DirectionalSubgaussian K P) :
    ouD P 0 = 0 ∧
      ContinuousOn (ouD P) (Ico (0 : ℝ) 1) ∧
      (∀ z ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (ouD P) (ouFisher P z / (2 * z)) z) ∧
      (∀ z w, 0 < z → z ≤ w → w < 1 →
        ouFisher P z / z ≤ ouFisher P w / w) := by
  refine ⟨?_, continuousOn_ouD_of_directionalSubgaussian P K hK hSub,
    hasDerivAt_ouD_of_directionalSubgaussian P K hK hSub,
    ouFisher_div_mono_of_directionalSubgaussian P K hK hSub⟩
  exact ouD_zero P (directionalSubgaussian_finiteMoment P K hK hSub)

end GaussianZ.V11.RotationPrerequisites

#print axioms GaussianZ.V11.RotationPrerequisites.hasDerivAt_ouD_of_directionalSubgaussian
#print axioms GaussianZ.V11.RotationPrerequisites.continuousOn_ouD_of_directionalSubgaussian
#print axioms GaussianZ.V11.RotationPrerequisites.ouFisher_div_mono_of_directionalSubgaussian
#print axioms GaussianZ.V11.RotationPrerequisites.analytic_bundle_of_directionalSubgaussian
