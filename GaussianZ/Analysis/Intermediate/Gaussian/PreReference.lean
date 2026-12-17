import GaussianZ.Analysis.Intermediate.Gaussian.PostAverage

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

namespace GaussianZ.Analysis.Intermediate

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Rescaling the synthetic width identifies its A-term with the coefficients
`(r,r)` at the original width. -/
lemma tiltedLog_div_width_one_one
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) (q z : EuclideanSpace ℝ ι) :
    tiltedLog ν (ℓ / r) 1 1 q z = tiltedLog ν ℓ r r q z := by
  unfold tiltedLog tiltedIntegral tiltedKernel
  congr 2
  apply integral_congr_ae
  filter_upwards [] with j
  congr 1
  field_simp

/-- LLR of the synthetic receiver against its own product of marginals,
written on centered coordinates. -/
theorem llr_syntheticJoint_eq_preNoiseA
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) :
    let ζ := gaussianNoise (ℓ / r)
    letI := isProbabilityMeasure_gaussianNoise (ι := ι) (div_pos hℓ hr)
    let S := GaussianZ.translationJoint ν ζ
    (fun p ↦ llr S (ν.prod S.snd) p) =ᵐ[S]
      fun p ↦ tiltedLog ν ℓ r r p.1 (p.2 - p.1) := by
  let ζ := gaussianNoise (ι := ι) (ℓ / r)
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) (div_pos hℓ hr)
  let S := GaussianZ.translationJoint ν ζ
  have h := llr_gaussianJoint_eq_aTerm ν (div_pos hℓ hr)
  dsimp only at h ⊢
  filter_upwards [h] with p hp
  rw [hp, tiltedLog_div_width_one_one ν hℓ hr]

end
end GaussianZ.Analysis.Intermediate
