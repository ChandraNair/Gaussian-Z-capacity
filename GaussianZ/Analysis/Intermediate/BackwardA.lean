import GaussianZ.RD.FullForward
import GaussianZ.Analysis.Intermediate.Gaussian.GaussianA
import GaussianZ.RD.ForwardFiniteness

/-!
# A-term for the actual self-consistent backward cloud law

The joint law here is `μ ⊗ₘ cloudKernel ξ (gaussianWeight ell)`, not the
independent additive-Gaussian experiment. Self-consistency identifies its
second marginal with `ξ`; finite genuine mutual information supplies LLR
integrability. No density for `μ` or `ξ` is assumed.
-/

namespace GaussianZ.Analysis.Intermediate

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

section GeneralCloud

variable {Y Q : Type*} [MeasurableSpace Y] [MeasurableSpace Q]
variable [MeasurableSpace.CountableOrCountablyGenerated Y Q]

/-- A self-consistent cloud joint law is absolutely continuous with respect to
its product of genuine marginals. The proof uses the cloud posterior's AC to
the reference, not a density for either marginal. -/
theorem backwardCloud_absolutelyContinuous_prod_marginals
    (μ : Measure Y) (ξ : Measure Q) [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    (w : Y → Q → ℝ≥0∞) [IsMarkovKernel (RD.cloudKernel ξ w)]
    (hself : RD.cloudOutput μ ξ w = ξ) :
    μ ⊗ₘ RD.cloudKernel ξ w ≪
      (μ ⊗ₘ RD.cloudKernel ξ w).fst.prod (μ ⊗ₘ RD.cloudKernel ξ w).snd := by
  let κ := RD.cloudKernel ξ w
  let P := μ ⊗ₘ κ
  have hsnd : P.snd = ξ := hself
  have hac : μ ⊗ₘ κ ≪ μ ⊗ₘ Kernel.const Y ξ :=
    Measure.absolutelyContinuous_compProd_right_iff.mpr
      (ae_of_all _ fun y ↦ RD.cloudKernel_absolutelyContinuous ξ w y)
  change P ≪ P.fst.prod P.snd
  rw [Measure.fst_compProd, hsnd, ← Measure.compProd_const]
  exact hac

/-- The LLR of the actual self-consistent cloud joint law is the logarithm of
its normalized posterior density. Equality is with respect to that joint
law, including when `μ` or `ξ` has atoms. -/
theorem llr_backwardCloud_eq_log_normalizedCloudDensity
    (μ : Measure Y) (ξ : Measure Q) [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    (w : Y → Q → ℝ≥0∞) [IsMarkovKernel (RD.cloudKernel ξ w)]
    (hw : Measurable (Function.uncurry w))
    (hself : RD.cloudOutput μ ξ w = ξ) :
    let P := μ ⊗ₘ RD.cloudKernel ξ w
    (fun p ↦ llr P (P.fst.prod P.snd) p) =ᵐ[P]
      fun p ↦ Real.log ((RD.normalizedCloudDensity ξ w p.1 p.2).toReal) := by
  let κ := RD.cloudKernel ξ w
  let P := μ ⊗ₘ κ
  have hsnd : P.snd = ξ := hself
  have hac : μ ⊗ₘ κ ≪ μ ⊗ₘ Kernel.const Y ξ :=
    Measure.absolutelyContinuous_compProd_right_iff.mpr
      (ae_of_all _ fun y ↦ RD.cloudKernel_absolutelyContinuous ξ w y)
  have hacprod : μ ⊗ₘ κ ≪ μ.prod ξ := by
    rwa [← Measure.compProd_const]
  have hR : P.fst.prod P.snd = μ.prod ξ := by
    rw [show P.fst = μ from Measure.fst_compProd μ κ, hsnd]
  have hrn0 := ProbabilityTheory.rnDeriv_measure_compProd_right
    μ κ (Kernel.const Y ξ)
  rw [Measure.compProd_const] at hrn0
  have hfiber : (fun p : Y × Q ↦
      κ.rnDeriv (Kernel.const Y ξ) p.1 p.2) =ᵐ[μ.prod ξ]
      fun p ↦ RD.normalizedCloudDensity ξ w p.1 p.2 := by
    rw [← Measure.compProd_const]
    refine Measure.ae_compProd_of_ae_ae
      (measurableSet_eq_fun (Kernel.measurable_rnDeriv _ _)
        (RD.measurable_normalizedCloudDensity ξ hw)) ?_
    filter_upwards [] with y
    have hkernel := κ.rnDeriv_eq_rnDeriv_measure
      (η := Kernel.const Y ξ) (a := y)
    have hcloud := RD.rnDeriv_cloudKernel ξ hw y
    exact hkernel.trans hcloud
  have hrn : P.rnDeriv (P.fst.prod P.snd) =ᵐ[P]
      fun p ↦ RD.normalizedCloudDensity ξ w p.1 p.2 := by
    rw [hR]
    exact hacprod (hrn0.trans hfiber)
  filter_upwards [hrn] with p hp
  change Real.log ((P.rnDeriv (P.fst.prod P.snd) p).toReal) = _
  rw [hp]

end GeneralCloud

variable {ι : Type*} [Fintype ι]

/-- Pointwise normalized Gaussian coefficient, centering, and cloud
normalizer, written in the intermediate `A = L_{1,1}` coordinates. -/
lemma log_normalizedGaussianCloudDensity_eq_aTerm
    (ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) (y q : EuclideanSpace ℝ ι) :
    Real.log ((RD.normalizedCloudDensity ξ (RD.gaussianWeight ell) y q).toReal) =
      tiltedLog ξ ell 1 1 q (y - q) := by
  have hc : RD.gaussianCloud ξ ell y ≠ 0 := (RD.gaussianCloud_pos ξ hell y).ne'
  rw [RD.normalizedCloudDensity, RD.gaussianWeight, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  change Real.log ((RD.gaussianCloud ξ ell y)⁻¹ *
    Real.exp (RD.gaussianLogDensity ell (y - q))) = _
  rw [Real.log_mul (inv_ne_zero hc) (Real.exp_ne_zero _), Real.log_inv, Real.log_exp,
    tiltedLog_one_one_eq_logDensity_sub_log_cloud ξ hell q (y - q)]
  have hsum : q + (y - q) = y := by abel
  rw [hsum]
  ring

/-- The same pointwise formula with the exact finite-dimensional Gaussian
normalization and the squared centered displacement made explicit. -/
lemma log_normalizedGaussianCloudDensity_eq_expanded
    (ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) (y q : EuclideanSpace ℝ ι) :
    Real.log ((RD.normalizedCloudDensity ξ (RD.gaussianWeight ell) y q).toReal) =
      -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * ell) -
        ‖y - q‖ ^ 2 / (2 * ell) - Real.log (RD.gaussianCloud ξ ell y) := by
  rw [log_normalizedGaussianCloudDensity_eq_aTerm ξ hell,
    tiltedLog_one_one_eq_logDensity_sub_log_cloud ξ hell q (y - q)]
  have hsum : q + (y - q) = y := by abel
  rw [hsum, RD.gaussianLogDensity_sub]

/-- Actual backward-RD joint LLR equals the centered `A`-term. The outer
coordinates are `(y,q)`; thus the tilted-log arguments are `q` and `y-q`.
This is deliberately not the independent-forward translation-channel formula. -/
theorem llr_gaussianBackwardCloud_eq_aTerm
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hself : RD.cloudOutput μ ξ (RD.gaussianWeight ell) = ξ) :
    let P := μ ⊗ₘ RD.cloudKernel ξ (RD.gaussianWeight ell)
    (fun p ↦ llr P (P.fst.prod P.snd) p) =ᵐ[P]
      fun p ↦ tiltedLog ξ ell 1 1 p.2 (p.1 - p.2) := by
  letI := RD.isMarkovKernel_gaussianCloud ξ hell
  have h := llr_backwardCloud_eq_log_normalizedCloudDensity
    μ ξ (RD.gaussianWeight ell) (RD.measurable_gaussianWeight ell) hself
  dsimp only at h ⊢
  filter_upwards [h] with p hp
  rw [hp, log_normalizedGaussianCloudDensity_eq_aTerm ξ hell]

/-- Finite genuine mutual information gives finite A-integrability and the
exact `I = JA` identity for the actual backward cloud joint law.  The finite
information premise is not replaced by a real-valued or entropy placeholder. -/
theorem gaussianBackwardCloud_aTerm_integrable_and_information_integral
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hself : RD.cloudOutput μ ξ (RD.gaussianWeight ell) = ξ)
    (hinfo : let P := μ ⊗ₘ RD.cloudKernel ξ (RD.gaussianWeight ell)
      klDiv P (P.fst.prod P.snd) ≠ ∞) :
    let P := μ ⊗ₘ RD.cloudKernel ξ (RD.gaussianWeight ell)
    Integrable (fun p ↦ tiltedLog ξ ell 1 1 p.2 (p.1 - p.2)) P ∧
      (klDiv P (P.fst.prod P.snd)).toReal =
        ∫ p, tiltedLog ξ ell 1 1 p.2 (p.1 - p.2) ∂P := by
  letI := RD.isMarkovKernel_gaussianCloud ξ hell
  let P := μ ⊗ₘ RD.cloudKernel ξ (RD.gaussianWeight ell)
  have hPR : P ≪ P.fst.prod P.snd :=
    backwardCloud_absolutelyContinuous_prod_marginals μ ξ _ hself
  have hllrInt : Integrable (llr P (P.fst.prod P.snd)) P :=
    (klDiv_ne_top_iff.mp hinfo).2
  have hllr := llr_gaussianBackwardCloud_eq_aTerm μ ξ hell hself
  have hA : Integrable (fun p ↦ tiltedLog ξ ell 1 1 p.2 (p.1 - p.2)) P :=
    Integrable.congr hllrInt hllr
  refine ⟨hA, ?_⟩
  calc
    (klDiv P (P.fst.prod P.snd)).toReal =
        ∫ p, llr P (P.fst.prod P.snd) p ∂P := by
      rw [toReal_klDiv hPR hllrInt]
      simp [P, measureReal_def]
    _ = ∫ p, tiltedLog ξ ell 1 1 p.2 (p.1 - p.2) ∂P :=
      integral_congr_ae hllr

/-- Raw second moments discharge the finite-information premise through the
public Gaussian-cloud reference-finiteness theorem.  Self-consistency is still
an essential premise: without it, `μ.prod ξ` need not be the product of the
actual joint law's marginals. -/
theorem gaussianBackwardCloud_information_ne_top_and_aTerm_integral_of_secondMoment
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hself : RD.cloudOutput μ ξ (RD.gaussianWeight ell) = ξ)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ) :
    let P := μ ⊗ₘ RD.cloudKernel ξ (RD.gaussianWeight ell)
    klDiv P (P.fst.prod P.snd) ≠ ∞ ∧
      Integrable (fun p ↦ tiltedLog ξ ell 1 1 p.2 (p.1 - p.2)) P ∧
      (klDiv P (P.fst.prod P.snd)).toReal =
        ∫ p, tiltedLog ξ ell 1 1 p.2 (p.1 - p.2) ∂P := by
  letI := RD.isMarkovKernel_gaussianCloud ξ hell
  let P := μ ⊗ₘ RD.cloudKernel ξ (RD.gaussianWeight ell)
  have hsnd : P.snd = ξ := hself
  have hR : P.fst.prod P.snd = μ.prod ξ := by
    rw [show P.fst = μ from Measure.fst_compProd μ _, hsnd]
  have href : klDiv P (μ.prod ξ) ≠ ∞ :=
    RD.Forward.gaussianCloud_joint_reference_kl_ne_top_of_secondMoment
      μ ξ hell hμ hξ
  have hinfo : klDiv P (P.fst.prod P.snd) ≠ ∞ := by rwa [hR]
  have hmain := gaussianBackwardCloud_aTerm_integrable_and_information_integral
    μ ξ hell hself hinfo
  exact ⟨hinfo, hmain.1, hmain.2⟩

end
end GaussianZ.Analysis.Intermediate

namespace GaussianZ.RD.Forward

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- An attained original-RD minimizer has its actual backward-cloud LLR equal
to the centered A-term, and its genuine mutual information is exactly the
A-integral.  The joint measure is fixed to `Q` by the displayed equality;
there is no substitution of the independent-forward translation experiment. -/
theorem exists_original_minimizer_backward_aTerm_integral
    (μP : ProbabilityMeasure (EuclideanSpace ℝ ι))
    {ell : ℝ≥0} (hell : 0 < ell)
    (hsecond : RD.Attainment.secondMoment
      (μP : Measure (EuclideanSpace ℝ ι)) ≠ ∞) :
    ∃ Q : ProbabilityMeasure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
      Q.map Prod.fst = μP ∧
      RD.Attainment.rdObjective (ell : ℝ) Q = RD.Attainment.rdInf (ell : ℝ) μP ∧
      RD.Attainment.mutualInformation Q ≠ ∞ ∧
      let μ : Measure (EuclideanSpace ℝ ι) := μP
      let ξ : Measure (EuclideanSpace ℝ ι) :=
        (Q : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd
      let P := μ ⊗ₘ RD.cloudKernel ξ (RD.gaussianWeight (ell : ℝ))
      (Q : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) = P ∧
      RD.cloudOutput μ ξ (RD.gaussianWeight (ell : ℝ)) = ξ ∧
      (fun p ↦ llr (Q : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
        ((Q : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).fst.prod
          (Q : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd) p) =ᵐ[
        (Q : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))]
        (fun p ↦ GaussianZ.Analysis.Intermediate.tiltedLog
          ξ (ell : ℝ) 1 1 p.2 (p.1 - p.2)) ∧
      Integrable (fun p ↦ GaussianZ.Analysis.Intermediate.tiltedLog
        ξ (ell : ℝ) 1 1 p.2 (p.1 - p.2))
        (Q : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) ∧
      (RD.Attainment.mutualInformation Q).toReal =
        ∫ p, GaussianZ.Analysis.Intermediate.tiltedLog
          ξ (ell : ℝ) 1 1 p.2 (p.1 - p.2)
          ∂(Q : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) := by
  obtain ⟨Q, hfst, hmin, hMI, hker, hjoint, hself, hopt, hall, hmgf⟩ :=
    exists_original_minimizer_forwardGibbs_of_secondMoment μP hell hsecond
  have hellR : 0 < (ell : ℝ) := by exact_mod_cast hell
  let μ : Measure (EuclideanSpace ℝ ι) := μP
  let ξ : Measure (EuclideanSpace ℝ ι) :=
    (Q : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd
  let P := μ ⊗ₘ RD.cloudKernel ξ (RD.gaussianWeight (ell : ℝ))
  letI := RD.isMarkovKernel_gaussianCloud ξ hellR
  have hsnd : P.snd = ξ := hself
  have hR : P.fst.prod P.snd = μ.prod ξ := by
    rw [show P.fst = μ from Measure.fst_compProd μ _, hsnd]
  have hPRxi : P.fst.prod ξ = P.fst.prod P.snd := by rw [hsnd]
  have hQeq : (Q : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) = P := hjoint
  have hMIeq : RD.Attainment.mutualInformation Q = klDiv P (P.fst.prod P.snd) := by
    simp only [RD.Attainment.mutualInformation, RD.Attainment.productReference,
      ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_map]
    rw [hQeq]
    rfl
  have hinfo : klDiv P (P.fst.prod P.snd) ≠ ∞ := by
    rw [← hMIeq]
    exact hMI
  have hmain :=
    GaussianZ.Analysis.Intermediate.gaussianBackwardCloud_aTerm_integrable_and_information_integral
      μ ξ hellR hself hinfo
  refine ⟨Q, hfst, hmin, hMI, ?_⟩
  dsimp only
  refine ⟨hjoint, hself, ?_, ?_, ?_⟩
  · rw [hQeq, hsnd, hPRxi]
    exact GaussianZ.Analysis.Intermediate.llr_gaussianBackwardCloud_eq_aTerm
      μ ξ hellR hself
  · rw [hQeq, hsnd]
    exact hmain.1
  · calc
      (RD.Attainment.mutualInformation Q).toReal =
          (klDiv P (P.fst.prod P.snd)).toReal := congrArg ENNReal.toReal hMIeq
      _ = ∫ p, GaussianZ.Analysis.Intermediate.tiltedLog
          ξ (ell : ℝ) 1 1 p.2 (p.1 - p.2) ∂P := hmain.2
      _ = _ := by rw [hQeq, hsnd]

end
end GaussianZ.RD.Forward

#print axioms GaussianZ.Analysis.Intermediate.backwardCloud_absolutelyContinuous_prod_marginals
#print axioms GaussianZ.Analysis.Intermediate.llr_backwardCloud_eq_log_normalizedCloudDensity
#print axioms GaussianZ.Analysis.Intermediate.log_normalizedGaussianCloudDensity_eq_aTerm
#print axioms GaussianZ.Analysis.Intermediate.log_normalizedGaussianCloudDensity_eq_expanded
#print axioms GaussianZ.Analysis.Intermediate.llr_gaussianBackwardCloud_eq_aTerm
#print axioms GaussianZ.Analysis.Intermediate.gaussianBackwardCloud_aTerm_integrable_and_information_integral
#print axioms GaussianZ.Analysis.Intermediate.gaussianBackwardCloud_information_ne_top_and_aTerm_integral_of_secondMoment
#print axioms GaussianZ.RD.Forward.exists_original_minimizer_backward_aTerm_integral
