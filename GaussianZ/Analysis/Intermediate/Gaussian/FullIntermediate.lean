import GaussianZ.Analysis.Intermediate.Gaussian.PreInformation

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

namespace GaussianZ.Analysis.Intermediate

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The complete post-noise bound on the actual noised mutual information. -/
theorem integral_postNoiseLog_le_toReal_noisedInformation
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) [IsMarkovKernel κ]
    (η : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure η]
    {N ℓ r : ℝ} (hN : 0 ≤ N) (hℓ : 0 < ℓ) (hr : 0 < r)
    (hc : 0 < r - N * r ^ 2 / ℓ)
    (hsecond : Integrable (fun j : EuclideanSpace ℝ ι ↦ ‖j‖ ^ 2) ν)
    (hN2 : Integrable (fun n : EuclideanSpace ℝ ι ↦ ‖n‖ ^ 2) η)
    (hmgf : ∀ t : EuclideanSpace ℝ ι,
      Integrable (fun n : EuclideanSpace ℝ ι ↦ Real.exp (inner ℝ t n)) η ∧
        (∫ n, Real.exp (inner ℝ t n) ∂η) = Real.exp (N * ‖t‖ ^ 2 / 2))
    (hZ20 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.2‖ ^ 2) (ν ⊗ₘ κ))
    (hZ22 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.2‖ ^ 2) (additiveNoiseJoint (ν ⊗ₘ κ) η))
    (hPSfin : klDiv (noisedUncenteredJoint ν κ η) (syntheticJoint ν ℓ r) ≠ ∞)
    (hIhatFin : klDiv (noisedUncenteredJoint ν κ η)
      ((noisedUncenteredJoint ν κ η).fst.prod (noisedUncenteredJoint ν κ η).snd) ≠ ∞)
    (hOutFin : klDiv (noisedUncenteredJoint ν κ η).snd (syntheticJoint ν ℓ r).snd ≠ ∞) :
    (∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      tiltedLog ν ℓ (r - N * r ^ 2 / ℓ) r p.1 p.2 ∂(ν ⊗ₘ κ)) ≤
        (klDiv (noisedUncenteredJoint ν κ η)
          ((noisedUncenteredJoint ν κ η).fst.prod
            (noisedUncenteredJoint ν κ η).snd)).toReal := by
  have hpostpre := integral_postNoiseLog_le_integral_preNoiseLog
    ν κ η hN hℓ hr hc hsecond hN2 hmgf hZ20 hZ22
  have hpreI := integral_preNoiseLog_le_toReal_noisedInformation
    ν κ η hℓ hr hsecond hZ22 hPSfin hIhatFin hOutFin
  exact hpostpre.trans hpreI

/-- Actual source-width intermediate comparison after both `JA = IY` and
`Jpost ≤ Ihat`.  Here `N = α ℓ`; the extra-noise law is explicit through its
exact centered isotropic MGF. -/
theorem gaussianZ_weighted_sourceWidth_cloudInformation_le_noisedInformation
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    (η : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure η]
    {θ N ℓ w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hN : 0 ≤ N) (hℓ : 0 < ℓ) (hw : 0 < w)
    (h : 4 * (N / ℓ) * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ))
    (hsecond : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ν)
    (hN2 : Integrable (fun n : EuclideanSpace ℝ ι ↦ ‖n‖ ^ 2) η)
    (hmgf : ∀ t : EuclideanSpace ℝ ι,
      Integrable (fun n : EuclideanSpace ℝ ι ↦ Real.exp (inner ℝ t n)) η ∧
        (∫ n, Real.exp (inner ℝ t n) ∂η) = Real.exp (N * ‖t‖ ^ 2 / 2))
    (hZ20 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.2‖ ^ 2) (ν.prod (gaussianNoise ℓ)))
    (hZ22 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.2‖ ^ 2) (additiveNoiseJoint
        (ν ⊗ₘ (Kernel.const _ (gaussianNoise ℓ))) η))
    (hPSfin : klDiv (noisedUncenteredJoint ν (Kernel.const _ (gaussianNoise ℓ)) η)
      (syntheticJoint ν ℓ (rStar θ (N / ℓ))) ≠ ∞)
    (hIhatFin : klDiv (noisedUncenteredJoint ν (Kernel.const _ (gaussianNoise ℓ)) η)
      ((noisedUncenteredJoint ν (Kernel.const _ (gaussianNoise ℓ)) η).fst.prod
        (noisedUncenteredJoint ν (Kernel.const _ (gaussianNoise ℓ)) η).snd) ≠ ∞)
    (hOutFin : klDiv (noisedUncenteredJoint ν (Kernel.const _ (gaussianNoise ℓ)) η).snd
      (syntheticJoint ν ℓ (rStar θ (N / ℓ))).snd ≠ ∞) :
    let P := GaussianZ.translationJoint ν (gaussianNoise ℓ)
    let Un := noisedUncenteredJoint ν (Kernel.const _ (gaussianNoise ℓ)) η
    klDiv P (ν.prod P.snd) ≠ ∞ ∧
      θ * (klDiv P (ν.prod P.snd)).toReal + (1 - θ) * cloudInformation ν w ≤
        (klDiv Un (Un.fst.prod Un.snd)).toReal := by
  let γ := gaussianNoise (ι := ι) ℓ
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) hℓ
  let κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) := Kernel.const _ γ
  let Un := noisedUncenteredJoint ν κ η
  have hα : 0 ≤ N / ℓ := div_nonneg hN hℓ.le
  have hαsource : 4 * (N / ℓ) * (ℓ * (1 - θ)^2 + w * θ) ≤
      (1 - θ) * (w - 4 * ℓ) := h
  have hMGFbase : ∀ᵐ q ∂ν, OUModel.HasSubgaussianMGF (gaussianNoise (ι := ι) ℓ) ℓ :=
    ae_of_all _ fun _ ↦ hasSubgaussianMGF_gaussianNoise (ι := ι) hℓ
  have hA := weighted_sourceWidth_cloudInformation_le_postNoiseLog_of_gaussianA
    ν hθ0 hθ1 hα hℓ hw hαsource hsecond (by simpa only [γ] using hZ20) hMGFbase
  have hr : 0 < rStar θ (N / ℓ) := rStar_pos hθ0 hθ1 hα
  have hc0 := r_sub_alpha_r_sq_pos_of_source_hypothesis
    hθ0 hθ1 hα hℓ hw hαsource
  have hcoef : rStar θ (N / ℓ) - N * (rStar θ (N / ℓ)) ^ 2 / ℓ =
      rStar θ (N / ℓ) - (N / ℓ) * (rStar θ (N / ℓ)) ^ 2 := by
    field_simp
  have hc : 0 < rStar θ (N / ℓ) - N * (rStar θ (N / ℓ)) ^ 2 / ℓ := by
    rwa [hcoef]
  have hpostI := integral_postNoiseLog_le_toReal_noisedInformation
    ν κ η hN hℓ hr hc hsecond hN2 hmgf
    (by simpa only [κ, Measure.compProd_const, γ] using hZ20)
    (by simpa only [κ, γ] using hZ22)
    (by simpa only [κ, γ, Un] using hPSfin)
    (by simpa only [κ, γ, Un] using hIhatFin)
    (by simpa only [κ, γ] using hOutFin)
  rw [hcoef] at hpostI
  refine ⟨hA.1, hA.2.trans ?_⟩
  simpa only [κ, γ, Un, Measure.compProd_const] using hpostI

/-- The preceding automatically specialized Gaussian comparison at genuine
nonnegative Gaussian noise (Dirac at zero). This is the independent forward
Gaussian auxiliary model, not the arbitrary frozen backward-RD joint law;
a backward-forward-Gibbs application requires the additional kernel match and
its genuine finite guards. -/
theorem gaussianZ_weighted_sourceWidth_cloudInformation_le_actualGaussianInformation
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {θ N ℓ w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hN : 0 ≤ N) (hℓ : 0 < ℓ) (hw : 0 < w)
    (h : 4 * (N / ℓ) * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ))
    (hsecond : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ν)
    (hZ20 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.2‖ ^ 2) (ν.prod (gaussianNoise ℓ)))
    (hZ22 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.2‖ ^ 2) (additiveNoiseJoint
        (ν ⊗ₘ (Kernel.const _ (gaussianNoise ℓ))) (isotropicGaussianNoise N)))
    (hPSfin : klDiv
      (noisedUncenteredJoint ν (Kernel.const _ (gaussianNoise ℓ)) (isotropicGaussianNoise N))
      (syntheticJoint ν ℓ (rStar θ (N / ℓ))) ≠ ∞)
    (hIhatFin : klDiv
      (noisedUncenteredJoint ν (Kernel.const _ (gaussianNoise ℓ)) (isotropicGaussianNoise N))
      ((noisedUncenteredJoint ν (Kernel.const _ (gaussianNoise ℓ))
        (isotropicGaussianNoise N)).fst.prod
        (noisedUncenteredJoint ν (Kernel.const _ (gaussianNoise ℓ))
          (isotropicGaussianNoise N)).snd) ≠ ∞)
    (hOutFin : klDiv
      (noisedUncenteredJoint ν (Kernel.const _ (gaussianNoise ℓ))
        (isotropicGaussianNoise N)).snd
      (syntheticJoint ν ℓ (rStar θ (N / ℓ))).snd ≠ ∞) :
    let P := GaussianZ.translationJoint ν (gaussianNoise ℓ)
    let Un := noisedUncenteredJoint ν (Kernel.const _ (gaussianNoise ℓ))
      (isotropicGaussianNoise N)
    klDiv P (ν.prod P.snd) ≠ ∞ ∧
      θ * (klDiv P (ν.prod P.snd)).toReal + (1 - θ) * cloudInformation ν w ≤
        (klDiv Un (Un.fst.prod Un.snd)).toReal := by
  letI := isProbabilityMeasure_isotropicGaussianNoise (ι := ι) hN
  exact gaussianZ_weighted_sourceWidth_cloudInformation_le_noisedInformation
    ν (isotropicGaussianNoise N) hθ0 hθ1 hN hℓ hw h hsecond
    (integrable_norm_sq_isotropicGaussianNoise hN)
    (integrable_and_integral_exp_inner_isotropicGaussianNoise hN)
    hZ20 hZ22 hPSfin hIhatFin hOutFin

end
end GaussianZ.Analysis.Intermediate

#print axioms GaussianZ.Analysis.Intermediate.integral_postNoiseLog_le_toReal_noisedInformation
#print axioms GaussianZ.Analysis.Intermediate.gaussianZ_weighted_sourceWidth_cloudInformation_le_noisedInformation
#print axioms GaussianZ.Analysis.Intermediate.gaussianZ_weighted_sourceWidth_cloudInformation_le_actualGaussianInformation
