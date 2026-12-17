import GaussianZ.Analysis.FiniteFisherRankOne

/-!
# Smooth finite relative Fisher information gives finite Gaussian KL

The rank-zero case is the unique probability law on a subsingleton, the rank-one
case is supplied by a Gaussian product lift, and dimension at least two uses
the global Sobolev entropy estimate.  No extra source moment, growth, entropy,
or finite-KL hypothesis is added.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Smooth positive density with finite original relative Fisher information
has finite original Gaussian-reference KL in every finite dimension. -/
theorem klDiv_stdGaussian_ne_top_smoothFiniteRelativeFisher
    (μ : Measure E) [IsProbabilityMeasure μ]
    (h : SmoothFiniteRelativeFisherSetting μ) :
    klDiv μ (stdGaussian E) ≠ (∞ : ℝ≥0∞) := by
  by_cases hzero : Module.finrank ℝ E = 0
  · letI : Subsingleton E := Module.finrank_zero_iff.mp hzero
    have hμ : μ = stdGaussian E :=
      (GaussianZ.measure_eq_dirac_of_subsingleton μ 0).trans
        (GaussianZ.measure_eq_dirac_of_subsingleton (stdGaussian E) 0).symm
    rw [hμ, klDiv_self]
    exact ENNReal.zero_ne_top
  by_cases hone : Module.finrank ℝ E = 1
  · exact klDiv_stdGaussian_ne_top_smoothFiniteRelativeFisher_of_finrank_eq_one
      h hone
  · apply klDiv_stdGaussian_ne_top_smoothFiniteRelativeFisher_of_two_le_finrank h
    omega

end
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.klDiv_stdGaussian_ne_top_smoothFiniteRelativeFisher
