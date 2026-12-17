import GaussianZ.Analysis.Intermediate.Split
import GaussianZ.Analysis.Intermediate.Holder
import GaussianZ.Analysis.Intermediate.RightReference

/-!
# Source-specialized fixed-fiber comparison

This module combines the exact exponential split with real fixed-`ν` Hölder.
It does not take an outer expectation and therefore cannot be confused with
the previously rejected global product-measure Hölder argument.
-/

namespace GaussianZ.Analysis.Intermediate

noncomputable section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The real fixed-fiber negative-log comparison in the notation of `lem:rho7`.
Finiteness and positivity of all three integrals are proved from the physical
parameter hypothesis, rather than added as unrelated regularity assumptions. -/
theorem neg_log_postNoise_comparison
    (ν : Measure E) [IsProbabilityMeasure ν]
    {θ α ℓ w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 ≤ α) (hℓ : 0 < ℓ) (hw : 0 < w)
    (h : 4 * α * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ))
    (q z : E) :
    -θ * Real.log (∫ j, intermediateA ℓ q z j ∂ν) -
        (1 - θ) * Real.log (∫ j, intermediateB ℓ θ α q z j ∂ν) ≤
      -Real.log (∫ j, postNoiseKernel ℓ θ α q z j ∂ν) := by
  have hv : 0 < vCoeff θ α := v_pos_of_source_hypothesis hθ0 hθ1 hα hℓ hw h
  have hr : 0 < rStar θ α - α * (rStar θ α)^2 :=
    r_sub_alpha_r_sq_pos_of_source_hypothesis hθ0 hθ1 hα hℓ hw h
  have hsplit : (∫ j, postNoiseKernel ℓ θ α q z j ∂ν) =
      ∫ j, intermediateA ℓ q z j ^ θ * intermediateB ℓ θ α q z j ^ (1 - θ) ∂ν := by
    apply integral_congr_ae
    filter_upwards [] with j
    exact postNoiseKernel_eq_rpow ℓ θ α hθ1.ne q z j
  have hmixpos : 0 < ∫ j, intermediateA ℓ q z j ^ θ *
      intermediateB ℓ θ α q z j ^ (1 - θ) ∂ν := by
    rw [← hsplit]
    exact tiltedIntegral_pos ν hℓ hr q z
  have hholder := neg_log_integral_of_pointwise_holder ν
    (fun j => (intermediateA_pos ℓ q z j).le)
    (fun j => (intermediateB_pos ℓ θ α q z j).le)
    (integrable_intermediateA ν hℓ q z)
    (integrable_intermediateB_of_source ν hθ0 hθ1 hα hℓ hw h q z)
    hθ0.le hθ1.le
    (tiltedIntegral_pos ν hℓ zero_lt_one q z)
    (tiltedIntegral_pos ν hℓ hv q z)
    hmixpos
  rw [hsplit]
  exact hholder

#print axioms GaussianZ.Analysis.Intermediate.neg_log_postNoise_comparison

end
end GaussianZ.Analysis.Intermediate
