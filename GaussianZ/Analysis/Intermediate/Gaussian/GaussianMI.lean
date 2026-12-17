import GaussianZ.Analysis.Intermediate.Gaussian.TranslationLLR

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

namespace GaussianZ.Analysis.Intermediate

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The actual joint LLR of the independent Gaussian test channel is the
intermediate-A logarithm on the centered coordinates. -/
theorem llr_gaussianJoint_eq_aTerm
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {ell : ℝ} (hell : 0 < ell) :
    let γ := gaussianNoise ell
    letI := isProbabilityMeasure_gaussianNoise (ι := ι) hell
    let P := GaussianZ.translationJoint ν γ
    (fun p ↦ llr P (ν.prod P.snd) p) =ᵐ[P]
      fun p ↦ tiltedLog ν ell 1 1 p.1 (p.2 - p.1) := by
  let γ := gaussianNoise (ι := ι) ell
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) hell
  let P := GaussianZ.translationJoint ν γ
  have hγdensity : γ = volume.withDensity (gaussianNoiseDensity ell) := rfl
  have hvolγ : (volume : Measure (EuclideanSpace ℝ ι)) ≪ γ := by
    rw [hγdensity]
    exact withDensity_absolutelyContinuous'
      (measurable_gaussianNoiseDensity ell).aemeasurable
      (ae_of_all _ fun x ↦ (RD.gaussianWeight_pos ell 0 x).ne')
  have houtput : P.snd = volume.withDensity (RD.cloudMass ν (RD.gaussianWeight ell)) :=
    translationJoint_snd_gaussianNoise ν hell
  have h := llr_translationJoint_eq_logNoise_sub_logOutput
    (volume : Measure (EuclideanSpace ℝ ι)) ν γ
    (gaussianNoiseDensity ell) (RD.cloudMass ν (RD.gaussianWeight ell))
    (measurable_gaussianNoiseDensity ell)
    (RD.measurable_cloudMass ν (RD.measurable_gaussianWeight ell))
    hγdensity hvolγ houtput
  dsimp only at h ⊢
  filter_upwards [h] with p hp
  rw [hp, log_gaussianNoiseDensity_toReal,
    tiltedLog_one_one_eq_logDensity_sub_log_cloud ν hell]
  have hqp : p.1 + (p.2 - p.1) = p.2 := by abel
  rw [hqp]
  rfl

/-- Finite mutual information and its A-term formula on the actual Gaussian
joint law.  The only integrability input is the A-log itself. -/
theorem gaussian_jointInformation_ne_top_and_aTerm_integral
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {ell : ℝ} (hell : 0 < ell)
    (hA : Integrable
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        tiltedLog ν ell 1 1 p.1 (p.2 - p.1))
      (GaussianZ.translationJoint ν (gaussianNoise ell))) :
    let γ := gaussianNoise ell
    letI := isProbabilityMeasure_gaussianNoise (ι := ι) hell
    let P := GaussianZ.translationJoint ν γ
    klDiv P (ν.prod P.snd) ≠ ∞ ∧
      (klDiv P (ν.prod P.snd)).toReal =
        ∫ p, tiltedLog ν ell 1 1 p.1 (p.2 - p.1) ∂P := by
  let γ := gaussianNoise (ι := ι) ell
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) hell
  let P := GaussianZ.translationJoint ν γ
  have hγdensity : γ = volume.withDensity (gaussianNoiseDensity ell) := rfl
  have hγvol : γ ≪ (volume : Measure (EuclideanSpace ℝ ι)) := by
    rw [hγdensity]
    exact withDensity_absolutelyContinuous _ _
  have hvolγ : (volume : Measure (EuclideanSpace ℝ ι)) ≪ γ := by
    rw [hγdensity]
    exact withDensity_absolutelyContinuous'
      (measurable_gaussianNoiseDensity ell).aemeasurable
      (ae_of_all _ fun x ↦ (RD.gaussianWeight_pos ell 0 x).ne')
  have hPR : P ≪ ν.prod P.snd :=
    GaussianZ.translationJoint_absolutelyContinuous_prod_marginals
      volume ν γ hγvol hvolγ
  have hllr : (fun p ↦ llr P (ν.prod P.snd) p) =ᵐ[P]
      fun p ↦ tiltedLog ν ell 1 1 p.1 (p.2 - p.1) :=
    llr_gaussianJoint_eq_aTerm ν hell
  have hllrInt : Integrable (llr P (ν.prod P.snd)) P :=
    Integrable.congr hA hllr.symm
  refine ⟨klDiv_ne_top hPR hllrInt, ?_⟩
  calc
    (klDiv P (ν.prod P.snd)).toReal = ∫ p, llr P (ν.prod P.snd) p ∂P := by
      rw [toReal_klDiv hPR hllrInt]
      simp [P, measureReal_def]
    _ = ∫ p, tiltedLog ν ell 1 1 p.1 (p.2 - p.1) ∂P := integral_congr_ae hllr

/-- **JA = IY for the genuine independent Gaussian test channel.**  The RHS is
exactly the centered A-integral in `BAverage`. -/
theorem gaussian_jointInformation_ne_top_and_centered_aTerm_integral
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {ell : ℝ} (hell : 0 < ell)
    (hsecond : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ν)
    (hZ2 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.2‖ ^ 2) (ν.prod (gaussianNoise ell))) :
    let γ := gaussianNoise ell
    letI := isProbabilityMeasure_gaussianNoise (ι := ι) hell
    let P := GaussianZ.translationJoint ν γ
    klDiv P (ν.prod P.snd) ≠ ∞ ∧
      (klDiv P (ν.prod P.snd)).toReal =
        ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          tiltedLog ν ell 1 1 p.1 p.2 ∂(ν.prod γ) := by
  let γ := gaussianNoise (ι := ι) ell
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) hell
  let P := GaussianZ.translationJoint ν γ
  let e : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃ᵐ
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    MeasurableEquiv.shearAddRight _
  have hZ2' : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.2‖ ^ 2) (ν ⊗ₘ (Kernel.const _ γ)) := by
    rwa [Measure.compProd_const]
  have hcenter : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      tiltedLog ν ell 1 1 p.1 p.2) (ν.prod γ) := by
    have h := integrable_tiltedLog_compProd_of_secondMoment ν (Kernel.const _ γ)
      hell zero_lt_one 1 hsecond hZ2'
    rwa [Measure.compProd_const] at h
  let A : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ := fun p ↦
    tiltedLog ν ell 1 1 p.1 (p.2 - p.1)
  have hAmeas : Measurable A := by
    exact (measurable_tiltedLog_joint ν ell 1 1).comp
      (measurable_fst.prodMk (measurable_snd.sub measurable_fst))
  have hcomp : (A ∘ e) =
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        tiltedLog ν ell 1 1 p.1 p.2) := by
    funext p
    simp [A, e, MeasurableEquiv.shearAddRight, Equiv.prodShear]
  have hA : Integrable A P := by
    change Integrable A ((ν.prod γ).map e)
    have hiff := integrable_map_measure (μ := ν.prod γ) (f := e) (g := A)
      hAmeas.aestronglyMeasurable e.measurable.aemeasurable
    apply hiff.mpr
    rw [hcomp]
    exact hcenter
  have hmain := gaussian_jointInformation_ne_top_and_aTerm_integral ν hell hA
  refine ⟨hmain.1, ?_⟩
  calc
    (klDiv P (ν.prod P.snd)).toReal = ∫ p, A p ∂P := hmain.2
    _ = ∫ p, A (e p) ∂(ν.prod γ) := by
      change (∫ p, A p ∂((ν.prod γ).map e)) = _
      exact integral_map_equiv e A
    _ = ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          tiltedLog ν ell 1 1 p.1 p.2 ∂(ν.prod γ) := by
      change (∫ p, (A ∘ e) p ∂(ν.prod γ)) = _
      rw [hcomp]

end
end GaussianZ.Analysis.Intermediate

#print axioms GaussianZ.Analysis.Intermediate.llr_gaussianJoint_eq_aTerm
#print axioms GaussianZ.Analysis.Intermediate.gaussian_jointInformation_ne_top_and_aTerm_integral
#print axioms GaussianZ.Analysis.Intermediate.gaussian_jointInformation_ne_top_and_centered_aTerm_integral
