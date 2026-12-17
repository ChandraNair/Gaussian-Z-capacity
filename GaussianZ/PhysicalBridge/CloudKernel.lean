import GaussianZ.RD.FullForward

set_option maxHeartbeats 800000

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

namespace GaussianZ.PhysicalBridge

noncomputable section

variable {ι : Type*} [Fintype ι]
open GaussianZ.Analysis.Intermediate
open GaussianZ.OUModel

lemma normalizedCloudDensity_swap_measurable
    (ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ξ] (ell : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      RD.normalizedCloudDensity ξ (RD.gaussianWeight ell) p.2 p.1) := by
  change Measurable ((Function.uncurry (RD.normalizedCloudDensity ξ
    (RD.gaussianWeight ell))) ∘ Prod.swap)
  exact (RD.measurable_normalizedCloudDensity ξ (RD.measurable_gaussianWeight ell)).comp
    measurable_swap

/-- The backward cloud as an actual (not yet globally normalized) kernel. -/
noncomputable def backwardCloudKernel
    (μ ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ξ] (ell : ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  Kernel.withDensity (Kernel.const _ μ)
    (fun q y ↦ RD.normalizedCloudDensity ξ (RD.gaussianWeight ell) y q)

instance backwardCloudKernel_instIsSFiniteKernel
    (μ ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ξ] (ell : ℝ) :
    IsSFiniteKernel (backwardCloudKernel μ ξ ell) := by
  rw [backwardCloudKernel]
  apply Kernel.IsSFiniteKernel.withDensity
  intro q y
  unfold RD.normalizedCloudDensity
  apply ENNReal.mul_ne_top
  · exact ENNReal.inv_ne_top.mpr (RD.gaussianCloudMass_pos ξ ell y).ne'
  · unfold RD.gaussianWeight
    exact ENNReal.ofReal_ne_top

lemma backwardCloudKernel_apply
    (μ ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    (ell : ℝ)
    (q : EuclideanSpace ℝ ι) :
    backwardCloudKernel μ ξ ell q =
      RD.backwardCloudMeasure μ ξ (RD.gaussianWeight ell) q := by
  rw [backwardCloudKernel, RD.backwardCloudMeasure,
    Kernel.withDensity_apply _ (normalizedCloudDensity_swap_measurable ξ ell)]
  rfl

lemma swap_forwardCloud_eq_compProd_backwardCloudKernel
    (μ ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ξ] {ell : ℝ} (hell : 0 < ell) :
    letI := RD.isMarkovKernel_gaussianCloud ξ hell
    (μ ⊗ₘ RD.cloudKernel ξ (RD.gaussianWeight ell)).map MeasurableEquiv.prodComm =
      ξ ⊗ₘ backwardCloudKernel μ ξ ell := by
  letI := RD.isMarkovKernel_gaussianCloud ξ hell
  have hnorm := RD.measurable_normalizedCloudDensity ξ
    (RD.measurable_gaussianWeight ell)
  have hnormS := normalizedCloudDensity_swap_measurable ξ ell
  refine Measure.ext_of_lintegral _ (fun φ hφ ↦ ?_)
  have hφS : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      φ (MeasurableEquiv.prodComm p)) := hφ.comp MeasurableEquiv.prodComm.measurable
  rw [lintegral_map_equiv, Measure.lintegral_compProd
    (f := fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ φ (MeasurableEquiv.prodComm p))
    hφS, Measure.lintegral_compProd hφ]
  calc
    (∫⁻ a, ∫⁻ b, φ (MeasurableEquiv.prodComm (a, b))
        ∂(RD.cloudKernel ξ (RD.gaussianWeight ell)) a ∂μ) =
        ∫⁻ a, ∫⁻ b, RD.normalizedCloudDensity ξ (RD.gaussianWeight ell) a b *
          φ (MeasurableEquiv.prodComm (a, b)) ∂ξ ∂μ := by
      apply lintegral_congr
      intro a
      rw [RD.cloudKernel, Kernel.lintegral_withDensity _ hnorm a (by fun_prop)]
      rfl
    _ = ∫⁻ q, ∫⁻ y, RD.normalizedCloudDensity ξ (RD.gaussianWeight ell) y q *
          φ (MeasurableEquiv.prodComm (y, q)) ∂μ ∂ξ := by
      exact lintegral_lintegral_swap (μ := μ) (ν := ξ)
        (f := fun y q ↦ RD.normalizedCloudDensity ξ (RD.gaussianWeight ell) y q *
          φ (MeasurableEquiv.prodComm (y, q)))
        (by exact (hnorm.mul hφS).aemeasurable)
    _ = ∫⁻ q, ∫⁻ y, φ (q, y) ∂(backwardCloudKernel μ ξ ell) q ∂ξ := by
      apply lintegral_congr
      intro q
      rw [backwardCloudKernel, Kernel.lintegral_withDensity _ hnormS q (by fun_prop)]
      rfl


lemma backwardCloudKernel_eq_condKernel_swap_ae
    (μ ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ξ] {ell : ℝ} (hell : 0 < ell)
    (hself : RD.cloudOutput μ ξ (RD.gaussianWeight ell) = ξ)
    (h_all : ∀ j : EuclideanSpace ℝ ι,
      (∫⁻ y, RD.normalizedCloudDensity ξ (RD.gaussianWeight ell) y j ∂μ) ≤ 1) :
    letI := RD.isMarkovKernel_gaussianCloud ξ hell
    let J := (μ ⊗ₘ RD.cloudKernel ξ (RD.gaussianWeight ell)).map MeasurableEquiv.prodComm
    ∀ᵐ q ∂ξ, backwardCloudKernel μ ξ ell q = J.condKernel q := by
  letI := RD.isMarkovKernel_gaussianCloud ξ hell
  let κ := backwardCloudKernel μ ξ ell
  letI : IsFiniteKernel κ := by
    refine ⟨⟨1, by simp, fun q ↦ ?_⟩⟩
    rw [backwardCloudKernel_apply, RD.backwardCloudMeasure_univ]
    exact h_all q
  let J := (μ ⊗ₘ RD.cloudKernel ξ (RD.gaussianWeight ell)).map MeasurableEquiv.prodComm
  change ∀ᵐ q ∂ξ, κ q = J.condKernel q
  have hswap : J = ξ ⊗ₘ κ := swap_forwardCloud_eq_compProd_backwardCloudKernel μ ξ hell
  have hfst : J.fst = ξ := by
    change ((μ ⊗ₘ RD.cloudKernel ξ (RD.gaussianWeight ell)).map Prod.swap).fst = ξ
    rw [Measure.fst_map_swap]
    exact hself
  have hk : J = J.fst ⊗ₘ κ := by rw [hfst, hswap]
  simpa only [hfst] using ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ hk



#print axioms GaussianZ.PhysicalBridge.swap_forwardCloud_eq_compProd_backwardCloudKernel
#print axioms GaussianZ.PhysicalBridge.backwardCloudKernel_eq_condKernel_swap_ae

end
end GaussianZ.PhysicalBridge
