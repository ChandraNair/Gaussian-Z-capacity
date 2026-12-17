import GaussianZ.Analysis.Intermediate.Gaussian.PreReference

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

namespace GaussianZ.Analysis.Intermediate

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Synthetic receiver of width ℓ/r. -/
def syntheticJoint (ν : Measure (EuclideanSpace ℝ ι)) (ℓ r : ℝ) :=
  GaussianZ.translationJoint ν (gaussianNoise (ℓ / r))

/-- Actual noised receiver on uncentered coordinates. -/
def noisedUncenteredJoint
    (ν : Measure (EuclideanSpace ℝ ι))
    (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    (η : Measure (EuclideanSpace ℝ ι)) :=
  (additiveNoiseJoint (ν ⊗ₘ κ) η).map (MeasurableEquiv.shearAddRight _)

/-- The pre-noise LLR average is bounded by the actual noised mutual
information.  The three finite-KL hypotheses are exactly the ones used for
the two reference changes and the conditional KL decomposition. -/
theorem integral_preNoiseLog_le_toReal_noisedInformation
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) [IsMarkovKernel κ]
    (η : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure η]
    {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r)
    (hsecond : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ν)
    (hZ22 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.2‖ ^ 2) (additiveNoiseJoint (ν ⊗ₘ κ) η))
    (hPSfin : klDiv (noisedUncenteredJoint ν κ η) (syntheticJoint ν ℓ r) ≠ ∞)
    (hIhatFin : klDiv (noisedUncenteredJoint ν κ η)
      ((noisedUncenteredJoint ν κ η).fst.prod (noisedUncenteredJoint ν κ η).snd) ≠ ∞)
    (hOutFin : klDiv (noisedUncenteredJoint ν κ η).snd (syntheticJoint ν ℓ r).snd ≠ ∞) :
    (∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      tiltedLog ν ℓ r r p.1 p.2 ∂(additiveNoiseJoint (ν ⊗ₘ κ) η)) ≤
        (klDiv (noisedUncenteredJoint ν κ η)
          ((noisedUncenteredJoint ν κ η).fst.prod
            (noisedUncenteredJoint ν κ η).snd)).toReal := by
  let ζ := gaussianNoise (ι := ι) (ℓ / r)
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) (div_pos hℓ hr)
  let S := syntheticJoint ν ℓ r
  let P2 := additiveNoiseJoint (ν ⊗ₘ κ) η
  let Un := noisedUncenteredJoint ν κ η
  letI : IsProbabilityMeasure P2 := by
    unfold P2 additiveNoiseJoint
    infer_instance
  letI : IsProbabilityMeasure Un := by
    unfold Un noisedUncenteredJoint
    infer_instance
  letI : IsProbabilityMeasure S := by
    unfold S syntheticJoint GaussianZ.translationJoint
    infer_instance
  have hP0fst : (ν ⊗ₘ κ).fst = ν := Measure.fst_compProd ν κ
  have hP2fst : P2.fst = ν := by
    dsimp only [P2]
    rw [additiveNoiseJoint_fst, hP0fst]
  have hUnfst : Un.fst = ν := by
    unfold Un noisedUncenteredJoint Measure.fst
    rw [Measure.map_map measurable_fst (MeasurableEquiv.shearAddRight _).measurable]
    change P2.map (Prod.fst ∘ (MeasurableEquiv.shearAddRight _)) = ν
    rw [show (Prod.fst ∘ (MeasurableEquiv.shearAddRight _)) = Prod.fst from rfl]
    exact hP2fst
  have hpreCenter : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      tiltedLog ν ℓ r r p.1 p.2) P2 :=
    integrable_tiltedLog_joint_of_marginal_snd_secondMoment ν P2
      hℓ hr r hP2fst hsecond hZ22
  let e : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃ᵐ
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := MeasurableEquiv.shearAddRight _
  let A : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ := fun p ↦
    tiltedLog ν ℓ r r p.1 (p.2 - p.1)
  have hAmeas : Measurable A := by
    exact (measurable_tiltedLog_joint ν ℓ r r).comp
      (measurable_fst.prodMk (measurable_snd.sub measurable_fst))
  have hcomp : (A ∘ e) = (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      tiltedLog ν ℓ r r p.1 p.2) := by
    funext p
    simp [A, e, MeasurableEquiv.shearAddRight, Equiv.prodShear]
  have hpreUn : Integrable A Un := by
    change Integrable A (P2.map e)
    have hiff := integrable_map_measure (μ := P2) (f := e) (g := A)
      hAmeas.aestronglyMeasurable e.measurable.aemeasurable
    apply hiff.mpr
    rw [hcomp]
    exact hpreCenter
  have hUS : Un ≪ S := (klDiv_ne_top_iff.mp hPSfin).1
  have hllrS : (fun p ↦ llr S (ν.prod S.snd) p) =ᵐ[S] A :=
    llr_syntheticJoint_eq_preNoiseA ν hℓ hr
  have hllr : (fun p ↦ llr S (ν.prod S.snd) p) =ᵐ[Un] A := hUS hllrS
  have hlogInt : Integrable (llr S (ν.prod S.snd)) Un :=
    Integrable.congr hpreUn hllr.symm
  have hζdensity : ζ = volume.withDensity (gaussianNoiseDensity (ℓ / r)) := rfl
  have hζvol : ζ ≪ (volume : Measure (EuclideanSpace ℝ ι)) := by
    rw [hζdensity]
    exact withDensity_absolutelyContinuous _ _
  have hvolζ : (volume : Measure (EuclideanSpace ℝ ι)) ≪ ζ := by
    rw [hζdensity]
    exact withDensity_absolutelyContinuous'
      (measurable_gaussianNoiseDensity (ℓ / r)).aemeasurable
      (ae_of_all _ fun x ↦ (RD.gaussianWeight_pos (ℓ / r) 0 x).ne')
  have hST : S ≪ ν.prod S.snd :=
    GaussianZ.translationJoint_absolutelyContinuous_prod_marginals
      volume ν ζ hζvol hvolζ
  have hcond : 0 ≤ (klDiv Un S).toReal - (klDiv Un.snd S.snd).toReal := by
    have hmap := klDiv_map_le Un S measurable_snd
    change klDiv Un.snd S.snd ≤ klDiv Un S at hmap
    exact sub_nonneg.mpr (ENNReal.toReal_mono hPSfin hmap)
  let χ := condDistrib Prod.snd Prod.fst Un
  have hdis0 : Un.fst ⊗ₘ χ = Un := by
    have h := compProd_map_condDistrib (μ := Un) (X := Prod.fst) (Y := Prod.snd)
      measurable_fst.aemeasurable measurable_snd.aemeasurable
    have hid : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (p.1, p.2)) = id := rfl
    rw [hid, Measure.map_id] at h
    exact h
  have hdis : ν ⊗ₘ χ = Un := by rwa [← hUnfst]
  have hinfo' : klDiv (ν ⊗ₘ χ) (ν.prod (ν ⊗ₘ χ).snd) ≠ ∞ := by
    rw [hdis, ← hUnfst]
    exact hIhatFin
  have hmarg' : klDiv (ν ⊗ₘ χ).snd S.snd ≠ ∞ := by
    rw [hdis]
    exact hOutFin
  have houtput : (klDiv Un (ν.prod S.snd)).toReal =
      (klDiv Un (Un.fst.prod Un.snd)).toReal + (klDiv Un.snd S.snd).toReal := by
    calc
      (klDiv Un (ν.prod S.snd)).toReal =
          (klDiv Un (Un.fst.prod S.snd)).toReal := by rw [hUnfst]
      _ = (klDiv Un (Un.fst.prod Un.snd)).toReal +
          (klDiv Un.snd S.snd).toReal := by
        have h := RD.toReal_klDiv_compProd_eq_add_output ν χ S.snd hinfo' hmarg'
        rw [hdis, ← hUnfst] at h
        exact h
  have hbound := integral_llr_le_toReal_jointInformation_of_output_nonneg
    Un S (ν.prod S.snd) S.snd hPSfin hST hlogInt houtput hcond
  calc
    (∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      tiltedLog ν ℓ r r p.1 p.2 ∂P2) = ∫ p, A p ∂Un := by
      rw [← hcomp]
      change (∫ p, (A ∘ e) p ∂P2) = ∫ p, A p ∂(P2.map e)
      exact (integral_map_equiv e A).symm
    _ = ∫ p, llr S (ν.prod S.snd) p ∂Un := integral_congr_ae hllr.symm
    _ ≤ (klDiv Un (Un.fst.prod Un.snd)).toReal := hbound

end
end GaussianZ.Analysis.Intermediate

#print axioms GaussianZ.Analysis.Intermediate.integral_preNoiseLog_le_toReal_noisedInformation
