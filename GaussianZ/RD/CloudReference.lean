import GaussianZ.RD.NormalizedCloud

/-!
# Cloud trials and product-reference KL chains

This file combines the actual normalized cloud kernel with the independently
checked reference-chain module.  In particular, the averaged fiber KL is not
identified with mutual information until the joint divergence is proved finite.
-/

namespace GaussianZ.RD

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal

variable {Y Q : Type*} [MeasurableSpace Y] [MeasurableSpace Q]
variable [MeasurableSpace.CountableOrCountablyGenerated Y Q]

/-- Product-reference chain rule specialized to a normalized cloud trial. -/
lemma klDiv_cloud_product_reference_ne_top_and_toReal_eq
    (μ : Measure Y) (ξ ζ : Measure Q) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ξ] [IsProbabilityMeasure ζ] {w : Y → Q → ℝ≥0∞}
    [IsMarkovKernel (cloudKernel ξ w)]
    (h_info : klDiv (μ ⊗ₘ cloudKernel ξ w) (μ.prod (cloudOutput μ ξ w)) ≠ ∞)
    (h_marginal : klDiv (cloudOutput μ ξ w) ζ ≠ ∞) :
    klDiv (μ ⊗ₘ cloudKernel ξ w) (μ.prod ζ) ≠ ∞ ∧
      (klDiv (μ ⊗ₘ cloudKernel ξ w) (μ.prod ζ)).toReal =
        (klDiv (μ ⊗ₘ cloudKernel ξ w) (μ.prod (cloudOutput μ ξ w))).toReal +
          (klDiv (cloudOutput μ ξ w) ζ).toReal := by
  simpa only [cloudOutput] using
    (klDiv_compProd_const_ne_top_and_toReal_eq μ (cloudKernel ξ w) ζ
      (by simpa only [cloudOutput] using h_info) h_marginal)

/-- **Averaged conditional cloud KL.** Under the two finite-KL inputs,
`E D(K_y||ζ)` is finite and its real value is `I + D(output||ζ)`.  This is the
measure identity `E_Q D(P_{Y|Q}||ζ) = I(Q;Y)+D(P_Y||ζ)`. -/
theorem cloud_conditional_kl_ne_top_and_toReal_eq
    (μ : Measure Y) (ξ ζ : Measure Q) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ξ] [IsProbabilityMeasure ζ] {w : Y → Q → ℝ≥0∞}
    [IsMarkovKernel (cloudKernel ξ w)]
    (h_info : klDiv (μ ⊗ₘ cloudKernel ξ w) (μ.prod (cloudOutput μ ξ w)) ≠ ∞)
    (h_marginal : klDiv (cloudOutput μ ξ w) ζ ≠ ∞) :
    (∫⁻ y, klDiv (cloudKernel ξ w y) ζ ∂μ) ≠ ∞ ∧
      (∫⁻ y, klDiv (cloudKernel ξ w y) ζ ∂μ).toReal =
        (klDiv (μ ⊗ₘ cloudKernel ξ w) (μ.prod (cloudOutput μ ξ w))).toReal +
          (klDiv (cloudOutput μ ξ w) ζ).toReal := by
  have hjoint := klDiv_cloud_product_reference_ne_top_and_toReal_eq μ ξ ζ h_info h_marginal
  have h_ac : μ ⊗ₘ cloudKernel ξ w ≪ μ.prod ζ := (klDiv_ne_top_iff.mp hjoint.1).1
  have h_ac' : μ ⊗ₘ cloudKernel ξ w ≪ μ ⊗ₘ Kernel.const Y ζ := by
    simpa only [Measure.compProd_const] using h_ac
  have h_average : (∫⁻ y, klDiv (cloudKernel ξ w y) ζ ∂μ) =
      klDiv (μ ⊗ₘ cloudKernel ξ w) (μ.prod ζ) := by
    have h := klDiv_compProd_right_eq_lintegral μ (cloudKernel ξ w)
      (Kernel.const Y ζ) h_ac'
    simpa only [Measure.compProd_const, Kernel.const_apply] using h.symm
  refine ⟨?_, ?_⟩
  · rw [h_average]
    exact hjoint.1
  · rw [h_average]
    exact hjoint.2

end
end GaussianZ.RD
