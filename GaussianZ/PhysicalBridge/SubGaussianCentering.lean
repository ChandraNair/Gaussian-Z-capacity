import GaussianZ.PhysicalBridge.Bridge
import GaussianZ.Analysis.SubGaussianMoments

/-!
# Centering is a separate consequence of the frozen MGF bound

Polynomial integrability alone does not prove centering. Here the existing
MGF-differentiation theorem is applied after the first moment has been obtained
in `MGFMoments`. The zero-mean conclusion is then transported through the
existing OU MGF bound. No centered hypothesis is added.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A zero-centered directional MGF bound forces a zero Bochner mean. -/
theorem integral_id_eq_zero_of_vector_hasSubgaussianMGF
    {μ : Measure E} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    (h : HasSubgaussianMGF μ K) : (∫ x : E, x ∂μ) = 0 := by
  have hid : Integrable (fun x : E ↦ x) μ :=
    (memLp_id_of_vector_hasSubgaussianMGF hK h 1).integrable (by norm_num)
  apply GaussianZ.PhysicalBridge.integral_eq_center_of_centered_mgf μ 0 hK hid
  intro t
  simpa using h t

/-- If the source has the manuscript's frozen MGF bound, every OU output is
also centered. This uses the output MGF, not a new centering assumption. -/
theorem integral_id_ouLaw_eq_zero {μ : Measure E} [IsProbabilityMeasure μ]
    {K z : ℝ} (hK : 1 ≤ K) (h : HasSubgaussianMGF μ K)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : (∫ x : E, x ∂(ouLaw μ z)) = 0 := by
  letI : IsProbabilityMeasure (ouLaw μ z) := by
    unfold ouLaw
    infer_instance
  exact integral_id_eq_zero_of_vector_hasSubgaussianMGF (zero_le_one.trans hK)
    (hasSubgaussianMGF_ouLaw h hK hz0 hz1)

/-- The vector standard Gaussian is centered by the same argument. -/
theorem integral_id_stdGaussian_eq_zero : (∫ x : E, x ∂(stdGaussian E)) = 0 :=
  integral_id_eq_zero_of_vector_hasSubgaussianMGF zero_le_one
    hasSubgaussianMGF_stdGaussian

end
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.integral_id_eq_zero_of_vector_hasSubgaussianMGF
#print axioms GaussianZ.OUModel.integral_id_ouLaw_eq_zero
#print axioms GaussianZ.OUModel.integral_id_stdGaussian_eq_zero
