import GaussianZ.Analysis.OUGibbs
import GaussianZ.Analysis.OURotation
import GaussianZ.ConditionalInformation

/-!
# Exact regular-conditional interface for the OU residual

`rotationMean` is the actual conditional Bochner mean of `H₋` given `H₊`.
The compiled inequality below is the pointwise variational input to the
source's half-rotation estimate.  The smooth identification of this mean with
the relative score remains an analytic boundary; it is not a hypothesis used
by any theorem in this file.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Mutual information of the actual rotated pair. -/
def rotationInformation (ν : Measure E) : ℝ≥0∞ :=
  GaussianZ.jointMutualInformation (rotatedPairLaw ν)

/-- Regular conditional mean `E[H₋ | H₊ = y]`, represented by the actual
conditional kernel of the rotated joint law. -/
def rotationMean (ν : Measure E) [IsProbabilityMeasure ν] (y : E) : E :=
  ∫ h, h ∂(rotatedPairLaw ν).condKernel y

/-- The exact pointwise bound used after the source's rotated-score identity.
Every exceptional-fiber hypothesis is stated separately; no almost-everywhere
or integrability convention is hidden. -/
theorem rotationMean_sq_div_add_one_le_conditional_kl
    {ξ : Measure E} [IsProbabilityMeasure ξ]
    {K : ℝ} (hK : 1 ≤ K) (hξ : HasSubgaussianMGF ξ K) (y : E)
    (hac : (rotatedPairLaw ξ).condKernel y ≪ ouLaw ξ (1 / 2))
    (hllr : Integrable
      (llr ((rotatedPairLaw ξ).condKernel y) (ouLaw ξ (1 / 2)))
      ((rotatedPairLaw ξ).condKernel y))
    (hid : Integrable (fun h : E ↦ h) ((rotatedPairLaw ξ).condKernel y)) :
    ‖rotationMean ξ y‖ ^ 2 / (K + 1) ≤
      (klDiv ((rotatedPairLaw ξ).condKernel y) (ouLaw ξ (1 / 2))).toReal := by
  unfold rotationMean
  exact norm_integral_sq_div_add_one_le_toReal_klDiv_ouLaw_half
    hK hξ hac hllr hid

/-- The conditional mean is zero in a zero-dimensional/subsingleton block. -/
theorem rotationMean_eq_zero_of_subsingleton [Subsingleton E]
    (ν : Measure E) [IsProbabilityMeasure ν] (y : E) : rotationMean ν y = 0 := by
  unfold rotationMean
  exact integral_id_eq_zero_of_subsingleton _

#print axioms GaussianZ.OUModel.rotationInformation
#print axioms GaussianZ.OUModel.rotationMean
#print axioms GaussianZ.OUModel.rotationMean_sq_div_add_one_le_conditional_kl
#print axioms GaussianZ.OUModel.rotationMean_eq_zero_of_subsingleton

end
end GaussianZ.OUModel
