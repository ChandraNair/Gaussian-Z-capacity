import GaussianZ.RD.CloudReference
import GaussianZ.RD.GaussianCloudMGF
import GaussianZ.RD.GaussianAtomVariation
import GaussianZ.RD.GaussianNormalization

/-!
# Edge-case instantiation checks for the RD/cloud layer

These examples are compilation checks, not additional hypotheses.  In particular
`ι = Empty` is the genuine zero-dimensional product, and the atomic tests use an
actual Dirac reference rather than a smooth approximation.
-/

namespace GaussianZ.RD

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal InnerProductSpace

/-- Zero-dimensional Gaussian normalization. -/
example {ell : ℝ} (hell : 0 < ell) (y : EuclideanSpace ℝ Empty) :
    ∫⁻ q, gaussianWeight ell y q ∂volume = 1 :=
  lintegral_gaussianWeight_volume hell y

/-- Two distinct widths normalize exactly; no `ell = 8A` special case is built in. -/
example (y : EuclideanSpace ℝ (Fin 2)) : ∫⁻ q, gaussianWeight 1 y q ∂volume = 1 :=
  lintegral_gaussianWeight_volume (by norm_num) y

example (y : EuclideanSpace ℝ (Fin 2)) : ∫⁻ q, gaussianWeight 2 y q ∂volume = 1 :=
  lintegral_gaussianWeight_volume (by norm_num) y

/-- An atomic/singular reference gives an actual normalized cloud Markov kernel. -/
example {ell : ℝ} (hell : 0 < ell) :
    IsMarkovKernel (cloudKernel (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)))
      (gaussianWeight ell)) :=
  isMarkovKernel_gaussianCloud _ hell

/-- The atomic posterior has finite quadratic distortion under the general moment theorem. -/
example {ell : ℝ} (hell : 0 < ell) (y : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun q ↦ ‖y - q‖ ^ 2 / (2 * ell))
      (cloudKernel (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) (gaussianWeight ell) y) := by
  apply gaussianCloud_distortion_integrable_of_secondMoment _ hell y
  exact integrable_dirac (by simp)

/-- The two endpoint mixtures remain probability measures. -/
example (ξ : Measure ℝ) [IsProbabilityMeasure ξ] (j : ℝ) :
    IsProbabilityMeasure (atomMixture ξ 0 j) :=
  isProbabilityMeasure_atomMixture ξ le_rfl zero_le_one j

example (ξ : Measure ℝ) [IsProbabilityMeasure ξ] (j : ℝ) :
    IsProbabilityMeasure (atomMixture ξ 1 j) :=
  isProbabilityMeasure_atomMixture ξ zero_le_one le_rfl j

/-- The Gaussian atom logarithm bound is usable at `ε = 1/2`, its actual upper endpoint. -/
example {ell : ℝ} (hell : 0 < ell) (j y : EuclideanSpace ℝ (Fin 0)) :
    -2 ≤ Real.log (gaussianCloud (atomMixture (Measure.dirac (0 : EuclideanSpace ℝ (Fin 0))) 
      (1 / 2) j) ell y / gaussianCloud (Measure.dirac (0 : EuclideanSpace ℝ (Fin 0))) ell y) /
      (1 / 2) := by
  apply neg_two_le_gaussian_atomMixture_log_div
  · exact hell
  · norm_num
  · norm_num

end
end GaussianZ.RD
