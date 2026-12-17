import GaussianZ.Analysis.OUStrengthenedRegularization
import GaussianZ.Analysis.OUGaussianMixtureSmooth
import GaussianZ.Analysis.SubGaussianMoments
import Mathlib.Tactic

/-!
# Unconditional positive-noise regularity from directional MGF bounds

The Fourier smoothness theorem applies to the actual Gaussian mixture of an
arbitrary source law.  Together with the MGF moment bounds it constructs the
full smooth finite-relative-Fisher interface at every positive-noise OU law.
No smoothness or finite Fisher information is imposed on the original source.
-/

namespace GaussianZ.OUModel.RotationPrerequisites

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators

open GaussianZ.OUModel GaussianZ.OUModel.Dissipation

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- OU preserves probability laws, also in the generic OUModel interface. -/
instance ouLaw_probability (ν : Measure E) [IsProbabilityMeasure ν] (z : ℝ) :
    IsProbabilityMeasure (ouLaw ν z) := by
  unfold ouLaw
  infer_instance

/-- Canonical smooth finite-Fisher data for an OU output.  The Fourier theorem
supplies `C∞`; directional subgaussianity supplies the second moment used for
finite Fisher information. -/
def smoothSetting_ouLaw_of_subgaussianMGF
    (μ : Measure E) [IsProbabilityMeasure μ] {K r : ℝ} (hK : 0 ≤ K)
    (hmgf : HasSubgaussianMGF μ K) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    SmoothFiniteRelativeFisherSetting (ouLaw μ r) :=
  smoothFiniteRelativeFisherSetting_ouLaw_of_contDiff μ hr0 hr1
    (integrable_norm_pow_of_vector_hasSubgaussianMGF hK hmgf 2)
    (contDiff_vectorMixtureDensity_ou μ r hr1)

/-- The density Fisher value of the canonical data is the genuine OU mixture
Fisher information, by definition rather than by a surrogate law. -/
theorem relativeFisher_smoothSetting_ouLaw
    (μ : Measure E) [IsProbabilityMeasure μ] {K r : ℝ} (hK : 0 ≤ K)
    (hmgf : HasSubgaussianMGF μ K) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    relativeFisher (ouLaw μ r)
      (smoothSetting_ouLaw_of_subgaussianMGF μ hK hmgf hr0 hr1).density =
        vectorOURelativeFisher μ r := rfl

/-- Ordinary Gaussian log-Sobolev inequality at every positive-noise OU
output, with no regularity hypothesis on the source. -/
theorem klDiv_ouLaw_le_vectorOURelativeFisher_div_two
    (μ : Measure E) [IsProbabilityMeasure μ] {K r : ℝ} (hK : 1 ≤ K)
    (hmgf : HasSubgaussianMGF μ K) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (klDiv (ouLaw μ r) (stdGaussian E)).toReal ≤
      vectorOURelativeFisher μ r / 2 := by
  letI : IsProbabilityMeasure (ouLaw μ r) := by
    unfold ouLaw
    infer_instance
  let s := smoothSetting_ouLaw_of_subgaussianMGF μ (zero_le_one.trans hK)
    hmgf hr0 hr1
  have h := klDiv_toReal_le_relativeFisher_div_two_of_subgaussianMGF
    (ouLaw μ r) s hK (hasSubgaussianMGF_ouLaw hmgf hK hr0 hr1.le)
  exact h

/-- Entropy dissipation for a regularly smoothed base law.  This is the exact
public conditional-source-score derivative; the smooth setting is constructed
internally rather than supplied as an extra premise. -/
theorem hasDerivAt_ouDeficit_ouLaw_of_subgaussianMGF
    (μ : Measure E) [IsProbabilityMeasure μ] {K r : ℝ} (hK : 1 ≤ K)
    (hmgf : HasSubgaussianMGF μ K) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (ouDeficit (ouLaw μ r))
      (ouConditionalSourceScoreSq (ouLaw μ r)
        (smoothSetting_ouLaw_of_subgaussianMGF μ (zero_le_one.trans hK)
          hmgf hr0 hr1) x / 2) x := by
  letI : IsProbabilityMeasure (ouLaw μ r) := by
    unfold ouLaw
    infer_instance
  exact hasDerivAt_ouDeficit_of_subgaussianMGF (ouLaw μ r)
    (smoothSetting_ouLaw_of_subgaussianMGF μ (zero_le_one.trans hK)
      hmgf hr0 hr1) hK (hasSubgaussianMGF_ouLaw hmgf hK hr0 hr1.le) hx0 hx1

/-- The derivative in the preceding result has the equivalent genuine OU
Fisher form `F_μ(r*x)/(2*x)`. -/
theorem hasDerivAt_ouDeficit_ouLaw_fisher
    (μ : Measure E) [IsProbabilityMeasure μ] {K r : ℝ} (hK : 1 ≤ K)
    (hmgf : HasSubgaussianMGF μ K) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (ouDeficit (ouLaw μ r))
      (vectorOURelativeFisher μ (r * x) / (2 * x)) x := by
  let s := smoothSetting_ouLaw_of_subgaussianMGF μ (zero_le_one.trans hK)
    hmgf hr0 hr1
  have hd := hasDerivAt_ouDeficit_ouLaw_of_subgaussianMGF
    μ hK hmgf hr0 hr1 hx0 hx1
  have hscore := (ouConditionalSourceScoreSq_integrable_and_vectorOURelativeFisher
    (ouLaw μ r) s hx0 hx1).2.2.1
  have hsemi := vectorOURelativeFisher_mul μ hr0 hr1.le hx0.le hx1
  have heq : ouConditionalSourceScoreSq (ouLaw μ r) s x / 2 =
      vectorOURelativeFisher μ (r * x) / (2 * x) := by
    rw [← hsemi]
    have hx : x ≠ 0 := ne_of_gt hx0
    field_simp
    nlinarith [hscore]
  rw [heq] at hd
  exact hd

end
end GaussianZ.OUModel.RotationPrerequisites

#print axioms GaussianZ.OUModel.RotationPrerequisites.smoothSetting_ouLaw_of_subgaussianMGF
#print axioms GaussianZ.OUModel.RotationPrerequisites.relativeFisher_smoothSetting_ouLaw
#print axioms GaussianZ.OUModel.RotationPrerequisites.klDiv_ouLaw_le_vectorOURelativeFisher_div_two
#print axioms GaussianZ.OUModel.RotationPrerequisites.hasDerivAt_ouDeficit_ouLaw_of_subgaussianMGF
#print axioms GaussianZ.OUModel.RotationPrerequisites.hasDerivAt_ouDeficit_ouLaw_fisher
