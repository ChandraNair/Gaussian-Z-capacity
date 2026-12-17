import GaussianZ.RD.ForwardGibbs
import GaussianZ.InformationFiniteness

/-!
# Finite Gaussian-cloud reference divergences

The forward-Gibbs development already proves integrability of the real-valued
fiber KL from raw second moments.  This file converts that fact into finiteness
of the genuine joint reference divergence, then applies marginal DPI and the
existing information-finiteness theorem.  No minimizer or fixed-point law is
assumed.
-/

namespace GaussianZ.RD.Forward

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable [StandardBorelSpace X] [StandardBorelSpace Y]
variable [MeasurableSpace.CountableOrCountablyGenerated X Y]

/-- Integrable, pointwise-finite fiber divergences give a finite divergence
against the constant product reference.  The conclusion is `ENNReal`
finiteness of the actual joint KL, not merely finiteness of a real integral. -/
theorem klDiv_compProd_prod_ne_top_of_integrable_toReal
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (ξ : Measure Y) [IsProbabilityMeasure ξ]
    (hfin : ∀ x, klDiv (κ x) ξ ≠ ∞)
    (hint : Integrable (fun x ↦ (klDiv (κ x) ξ).toReal) μ) :
    klDiv (μ ⊗ₘ κ) (μ.prod ξ) ≠ ∞ := by
  have hmeas : AEMeasurable (fun x ↦ klDiv (κ x) ξ) μ := by
    exact hint.1.aemeasurable.ennreal_ofReal.congr
      (ae_of_all _ fun x ↦ ENNReal.ofReal_toReal (hfin x))
  have hac_right : μ ⊗ₘ κ ≪ μ ⊗ₘ Kernel.const X ξ :=
    Measure.absolutelyContinuous_compProd_right_iff.mpr
      (ae_of_all _ fun x ↦ (klDiv_ne_top_iff.mp (hfin x)).1)
  have hchain := GaussianZ.RD.klDiv_compProd_right_eq_lintegral
    μ κ (Kernel.const X ξ) hac_right
  have hlt := hint.lintegral_lt_top
  have hlt' : (∫⁻ x, klDiv (κ x) ξ ∂μ) < ∞ := by
    simpa only [ENNReal.ofReal_toReal (hfin _)] using hlt
  rw [Measure.compProd_const] at hchain
  rw [hchain]
  exact hlt'.ne

/-- Finite joint reference KL supplies both finiteness fields used by the
cloud-trial identity. -/
theorem klDiv_compProd_information_ne_top_of_integrable_toReal
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (ξ : Measure Y) [IsProbabilityMeasure ξ]
    (hfin : ∀ x, klDiv (κ x) ξ ≠ ∞)
    (hint : Integrable (fun x ↦ (klDiv (κ x) ξ).toReal) μ) :
    klDiv (μ ⊗ₘ κ) (μ.prod (μ ⊗ₘ κ).snd) ≠ ∞ ∧
      klDiv (μ ⊗ₘ κ).snd ξ ≠ ∞ :=
  GaussianZ.InformationFiniteness.klDiv_mi_ne_top_of_reference_ne_top μ κ ξ
    (klDiv_compProd_prod_ne_top_of_integrable_toReal μ κ ξ hfin hint)

end
end GaussianZ.RD.Forward

#print axioms GaussianZ.RD.Forward.klDiv_compProd_prod_ne_top_of_integrable_toReal
#print axioms GaussianZ.RD.Forward.klDiv_compProd_information_ne_top_of_integrable_toReal

namespace GaussianZ.RD.Forward

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace Topology

variable {ι : Type*} [Fintype ι]

/-- The real-valued averaged Gaussian posterior KL is integrable from raw
second moments.  This is the integrability argument already used inside the
cloud-reference identity, isolated before any joint-KL finiteness premise. -/
theorem integrable_gaussianCloud_kl_toReal_of_secondMoment
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ) :
    Integrable (fun y ↦ (klDiv (cloudKernel ξ (gaussianWeight ell) y) ξ).toReal) μ := by
  letI := isMarkovKernel_gaussianCloud ξ hell
  let C : ℝ := (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * ell)
  let D : EuclideanSpace ℝ ι → ℝ := fun y ↦
    ∫ q, ‖y - q‖ ^ 2 / (2 * ell) ∂(cloudKernel ξ (gaussianWeight ell) y)
  let K : EuclideanSpace ℝ ι → ℝ := fun y ↦
    (klDiv (cloudKernel ξ (gaussianWeight ell) y) ξ).toReal
  let L : EuclideanSpace ℝ ι → ℝ := fun y ↦
    -Real.log (gaussianCloud ξ ell y) - C
  have hpoint (y : EuclideanSpace ℝ ι) : K y + D y = L y := by
    simpa only [K, D, L] using gaussianCloud_kl_add_distortion_of_secondMoment ξ hell y hξ
  have hlog := integrable_log_gaussianCloud_of_secondMoment μ ξ hell hμ hξ
  have hL : Integrable L μ := hlog.neg.sub (integrable_const C)
  have hD_meas : AEStronglyMeasurable D μ := by
    have hFm : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖p.1 - p.2‖ ^ 2 / (2 * ell))
        (μ ⊗ₘ cloudKernel ξ (gaussianWeight ell)) := by fun_prop
    simpa [D] using hFm.integral_kernel_compProd
  have hD : Integrable D μ := by
    apply Integrable.mono' hL hD_meas
    filter_upwards [] with y
    have hD0 : 0 ≤ D y := by
      apply integral_nonneg
      intro q
      positivity
    rw [Real.norm_of_nonneg hD0]
    have hp := hpoint y
    have hk : 0 ≤ K y := ENNReal.toReal_nonneg
    dsimp only [L] at hp ⊢
    linarith
  have heq : K = fun y ↦ L y - D y := by
    funext y
    have hp := hpoint y
    linarith
  change Integrable K μ
  rw [heq]
  exact hL.sub hD

/-- Raw second moments imply finiteness of the genuine cloud joint law's KL
against its input/output-reference product. -/
theorem gaussianCloud_joint_reference_kl_ne_top_of_secondMoment
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ) :
    klDiv (μ ⊗ₘ cloudKernel ξ (gaussianWeight ell)) (μ.prod ξ) ≠ ∞ := by
  letI := isMarkovKernel_gaussianCloud ξ hell
  exact klDiv_compProd_prod_ne_top_of_integrable_toReal μ
    (cloudKernel ξ (gaussianWeight ell)) ξ
    (fun y ↦ klDiv_gaussianCloud_ne_top_of_secondMoment ξ hell y hξ)
    (integrable_gaussianCloud_kl_toReal_of_secondMoment μ ξ hell hμ hξ)

/-- Both finite-information fields in the cloud-trial identity follow from raw
second moments. -/
theorem gaussianCloud_information_ne_top_of_secondMoment
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ) :
    klDiv (μ ⊗ₘ cloudKernel ξ (gaussianWeight ell))
      (μ.prod (cloudOutput μ ξ (gaussianWeight ell))) ≠ ∞ ∧
    klDiv (cloudOutput μ ξ (gaussianWeight ell)) ξ ≠ ∞ := by
  letI := isMarkovKernel_gaussianCloud ξ hell
  exact GaussianZ.InformationFiniteness.klDiv_mi_ne_top_of_reference_ne_top μ
    (cloudKernel ξ (gaussianWeight ell)) ξ
    (gaussianCloud_joint_reference_kl_ne_top_of_secondMoment μ ξ hell hμ hξ)

/-- The cloud KL identity needs no separately postulated finite joint/output
KLs: both are proved from the raw second moments. -/
theorem gaussianReferenceValue_eq_cloudTrialObjective_add_output_kl_of_secondMoment
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ) :
    gaussianReferenceValue μ ξ ell = cloudTrialObjective μ ξ ell +
      (klDiv (cloudOutput μ ξ (gaussianWeight ell)) ξ).toReal := by
  have hfin := gaussianCloud_information_ne_top_of_secondMoment μ ξ hell hμ hξ
  exact gaussianReferenceValue_eq_cloudTrialObjective_add_output_kl
    μ ξ hell hμ hξ hfin.1 hfin.2

/-- Finiteness for every designated atom mixture, with its actual output
measure, also follows from the base reference's second moment. -/
theorem gaussianCloud_atomMixture_information_ne_top_of_secondMoment
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ)
    (j : EuclideanSpace ℝ ι) (n : ℕ) :
    klDiv (μ ⊗ₘ cloudKernel (atomMixture ξ (variationEps n) j) (gaussianWeight ell))
      (μ.prod (cloudOutput μ (atomMixture ξ (variationEps n) j) (gaussianWeight ell))) ≠ ∞ ∧
    klDiv (cloudOutput μ (atomMixture ξ (variationEps n) j) (gaussianWeight ell))
      (atomMixture ξ (variationEps n) j) ≠ ∞ := by
  letI : IsProbabilityMeasure (atomMixture ξ (variationEps n) j) :=
    isProbabilityMeasure_atomMixture ξ (variationEps_pos n).le
      ((variationEps_le_half n).trans (by norm_num)) j
  exact gaussianCloud_information_ne_top_of_secondMoment μ
    (atomMixture ξ (variationEps n) j) hell hμ
    (integrable_norm_sq_atomMixture ξ hξ (variationEps n) j)

end
end GaussianZ.RD.Forward

#print axioms GaussianZ.RD.Forward.integrable_gaussianCloud_kl_toReal_of_secondMoment
#print axioms GaussianZ.RD.Forward.gaussianCloud_joint_reference_kl_ne_top_of_secondMoment
#print axioms GaussianZ.RD.Forward.gaussianCloud_information_ne_top_of_secondMoment
#print axioms GaussianZ.RD.Forward.gaussianReferenceValue_eq_cloudTrialObjective_add_output_kl_of_secondMoment
#print axioms GaussianZ.RD.Forward.gaussianCloud_atomMixture_information_ne_top_of_secondMoment

namespace GaussianZ.RD.Forward

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace Topology

variable {ι : Type*} [Fintype ι]

/-- Self-consistency and actual cloud-trial optimality imply reference
optimality, with every finite-KL field discharged from second moments. -/
theorem gaussianReferenceValue_le_atomMixture_of_secondMoment_cloudTrial_optimality
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ)
    (hself : cloudOutput μ ξ (gaussianWeight ell) = ξ)
    (h_opt : ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
      cloudTrialObjective μ ξ ell ≤
        cloudTrialObjective μ (atomMixture ξ (variationEps n) j) ell) :
    ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
      gaussianReferenceValue μ ξ ell ≤
        gaussianReferenceValue μ (atomMixture ξ (variationEps n) j) ell := by
  apply gaussianReferenceValue_le_atomMixture_of_cloudTrial_optimality
    μ ξ hell hμ hξ hself
  · exact (gaussianCloud_information_ne_top_of_secondMoment μ ξ hell hμ hξ).1
  · intro j n
    exact (gaussianCloud_atomMixture_information_ne_top_of_secondMoment
      μ ξ hell hμ hξ j n).1
  · intro j n
    exact (gaussianCloud_atomMixture_information_ne_top_of_secondMoment
      μ ξ hell hμ hξ j n).2
  · exact h_opt

/-- Reduced cloud-optimality endpoint: no finite joint/output KL assumptions
remain.  self-consistency is still a genuine fixed-point premise, and the
optimality comparisons are the genuine real-valued cloud RD objectives. -/
theorem gaussian_all_actions_of_secondMoment_cloudTrial_optimality
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ)
    (hself : cloudOutput μ ξ (gaussianWeight ell) = ξ)
    (h_opt : ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
      cloudTrialObjective μ ξ ell ≤
        cloudTrialObjective μ (atomMixture ξ (variationEps n) j) ell) :
    ∀ j : EuclideanSpace ℝ ι,
      (∫⁻ y, normalizedCloudDensity ξ (gaussianWeight ell) y j ∂μ) ≤ 1 := by
  exact gaussian_all_actions_of_secondMoment_reference_optimality μ ξ hell hμ hξ
    (gaussianReferenceValue_le_atomMixture_of_secondMoment_cloudTrial_optimality
      μ ξ hell hμ hξ hself h_opt)

/-- The backward conditional Gaussian-MGF bound under the same reduced
assumptions. -/
theorem gaussian_backward_mgf_le_of_secondMoment_cloudTrial_optimality
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ)
    (hself : cloudOutput μ ξ (gaussianWeight ell) = ξ)
    (h_opt : ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
      cloudTrialObjective μ ξ ell ≤
        cloudTrialObjective μ (atomMixture ξ (variationEps n) j) ell)
    (q t : EuclideanSpace ℝ ι) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (⟪t, y - q⟫_ℝ))
      ∂(backwardCloudMeasure μ ξ (gaussianWeight ell) q)) ≤
        ENNReal.ofReal (Real.exp (ell * ‖t‖ ^ 2 / 2)) := by
  exact gaussian_backward_mgf_le_of_all_actions μ ξ hell q t
    (gaussian_all_actions_of_secondMoment_cloudTrial_optimality
      μ ξ hell hμ hξ hself h_opt)

/-- Zero-dimensional regression for the reduced cloud-optimality theorem.
The positive `ell` hypothesis is retained even though the space is a
singleton; no `log 0` or zero-width Gaussian convention is used. -/
theorem gaussian_all_actions_empty_of_secondMoment_cloudTrial_optimality
    (μ ξ : Measure (EuclideanSpace ℝ Empty))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ Empty ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ Empty ↦ ‖q‖ ^ 2) ξ)
    (hself : cloudOutput μ ξ (gaussianWeight ell) = ξ)
    (h_opt : ∀ (j : EuclideanSpace ℝ Empty) (n : ℕ),
      cloudTrialObjective μ ξ ell ≤
        cloudTrialObjective μ (atomMixture ξ (variationEps n) j) ell)
    (j : EuclideanSpace ℝ Empty) :
    (∫⁻ y, normalizedCloudDensity ξ (gaussianWeight ell) y j ∂μ) ≤ 1 :=
  gaussian_all_actions_of_secondMoment_cloudTrial_optimality
    μ ξ hell hμ hξ hself h_opt j

end
end GaussianZ.RD.Forward

#print axioms GaussianZ.RD.Forward.gaussianReferenceValue_le_atomMixture_of_secondMoment_cloudTrial_optimality
#print axioms GaussianZ.RD.Forward.gaussian_all_actions_of_secondMoment_cloudTrial_optimality
#print axioms GaussianZ.RD.Forward.gaussian_backward_mgf_le_of_secondMoment_cloudTrial_optimality
#print axioms GaussianZ.RD.Forward.gaussian_all_actions_empty_of_secondMoment_cloudTrial_optimality
