import GaussianZ.Analysis.Intermediate.Gaussian.GaussianMI

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

namespace GaussianZ.Analysis.Intermediate

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The source-width intermediate comparison after discharging the A-term as
actual Gaussian-channel mutual information.  No entropy or source-density
hypothesis is used.  The remaining post-noise/Ihat comparison is deliberately
not asserted here. -/
theorem weighted_sourceWidth_cloudInformation_le_postNoiseLog_of_gaussianA
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {θ α ℓ w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 ≤ α) (hℓ : 0 < ℓ) (hw : 0 < w)
    (h : 4 * α * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ))
    (hsecond : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ν)
    (hZ2 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.2‖ ^ 2) (ν.prod (gaussianNoise ℓ)))
    (hMGF : ∀ᵐ q ∂ν, OUModel.HasSubgaussianMGF (gaussianNoise (ι := ι) ℓ) ℓ) :
    let γ := gaussianNoise ℓ
    letI := isProbabilityMeasure_gaussianNoise (ι := ι) hℓ
    let P := GaussianZ.translationJoint ν γ
    klDiv P (ν.prod P.snd) ≠ ∞ ∧
      θ * (klDiv P (ν.prod P.snd)).toReal +
          (1 - θ) * cloudInformation ν w ≤
        ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          tiltedLog ν ℓ (rStar θ α - α * (rStar θ α)^2)
            (rStar θ α) p.1 p.2 ∂(ν.prod γ) := by
  let γ := gaussianNoise (ι := ι) ℓ
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) hℓ
  let P := GaussianZ.translationJoint ν γ
  have hZ2' : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.2‖ ^ 2) (ν ⊗ₘ (Kernel.const _ γ)) := by
    rwa [Measure.compProd_const]
  have hMGF' : ∀ᵐ q ∂ν, OUModel.HasSubgaussianMGF ((Kernel.const _ γ) q) ℓ := by
    simpa only [Kernel.const_apply] using hMGF
  have hJA := gaussian_jointInformation_ne_top_and_centered_aTerm_integral
    ν hℓ hsecond hZ2
  have hbase := weighted_sourceWidth_cloudInformation_le_integral_postNoiseLog
    ν (Kernel.const _ γ) hθ0 hθ1 hα hℓ hw h hsecond hZ2' hMGF'
  rw [Measure.compProd_const] at hbase
  refine ⟨hJA.1, ?_⟩
  rw [hJA.2]
  exact hbase

end
end GaussianZ.Analysis.Intermediate

#print axioms GaussianZ.Analysis.Intermediate.weighted_sourceWidth_cloudInformation_le_postNoiseLog_of_gaussianA
