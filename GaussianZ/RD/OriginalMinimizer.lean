import GaussianZ.RD.CloudRigidity

/-!
# From an original RD minimizer to its Gaussian cloud law

This file supplies the exact extended-objective conversions and the original
RD minimality comparison needed by the forward-Gibbs rigidity theorem.
-/

namespace GaussianZ.RD.Forward

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace Topology

variable {ι : Type*} [Fintype ι]

/-- Averaged cloud posterior distortion is genuinely integrable from raw
second moments. -/
theorem integrable_gaussianCloud_distortion_of_secondMoment
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ) :
    Integrable (fun y ↦ ∫ q, ‖y - q‖ ^ 2 / (2 * ell)
      ∂(cloudKernel ξ (gaussianWeight ell) y)) μ := by
  letI := isMarkovKernel_gaussianCloud ξ hell
  let C : ℝ := (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * ell)
  let K : EuclideanSpace ℝ ι → ℝ := fun y ↦
    (klDiv (cloudKernel ξ (gaussianWeight ell) y) ξ).toReal
  let D : EuclideanSpace ℝ ι → ℝ := fun y ↦
    ∫ q, ‖y - q‖ ^ 2 / (2 * ell) ∂(cloudKernel ξ (gaussianWeight ell) y)
  let L : EuclideanSpace ℝ ι → ℝ := fun y ↦ -Real.log (gaussianCloud ξ ell y) - C
  have hpoint (y : EuclideanSpace ℝ ι) : K y + D y = L y := by
    simpa only [K, D, L] using gaussianCloud_kl_add_distortion_of_secondMoment ξ hell y hξ
  have hK := integrable_gaussianCloud_kl_toReal_of_secondMoment μ ξ hell hμ hξ
  have hlog := integrable_log_gaussianCloud_of_secondMoment μ ξ hell hμ hξ
  have hL : Integrable L μ := hlog.neg.sub (integrable_const C)
  change Integrable D μ
  apply Integrable.congr (hL.sub hK)
  filter_upwards [] with y
  change L y - K y = D y
  linarith [hpoint y]

/-- Joint priced distortion of the actual cloud trial is integrable. -/
theorem integrable_joint_gaussianCloud_distortion
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ) :
    Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.1 - p.2‖ ^ 2 / (2 * ell)) (μ ⊗ₘ cloudKernel ξ (gaussianWeight ell)) := by
  letI := isMarkovKernel_gaussianCloud ξ hell
  apply (Measure.integrable_compProd_iff (by fun_prop)).2
  constructor
  · exact ae_of_all _ fun y ↦ gaussianCloud_distortion_integrable_of_secondMoment ξ hell y hξ
  · have hD := integrable_gaussianCloud_distortion_of_secondMoment μ ξ hell hμ hξ
    convert hD using 1
    ext y
    apply integral_congr_ae
    filter_upwards [] with q
    rw [Real.norm_of_nonneg (by positivity)]

/-- The priced part of the extended RD objective, after `toReal`, is the real
joint priced-distortion integral whenever that integral is integrable. -/
lemma toReal_priced_sqDist_eq_integral
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
    (ρ : Measure (E × E)) {ell : ℝ} (hell : 0 < ell)
    (hdist : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2 / (2 * ell)) ρ) :
    (ENNReal.ofReal (1 / (2 * ell)) *
      ∫⁻ p, ENNReal.ofReal (RD.Attainment.sqDist p) ∂ρ).toReal =
      ∫ p, ‖p.1 - p.2‖ ^ 2 / (2 * ell) ∂ρ := by
  have hnonneg : 0 ≤ᵐ[ρ] (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2 / (2 * ell)) :=
    ae_of_all _ fun _ ↦ by positivity
  have heq : ENNReal.ofReal (1 / (2 * ell)) *
      (∫⁻ p, ENNReal.ofReal (RD.Attainment.sqDist p) ∂ρ) =
      ENNReal.ofReal (∫ p, ‖p.1 - p.2‖ ^ 2 / (2 * ell) ∂ρ) := by
    calc
      _ = ∫⁻ p, ENNReal.ofReal (1 / (2 * ell)) *
          ENNReal.ofReal (RD.Attainment.sqDist p) ∂ρ := by
        rw [lintegral_const_mul' _ (fun p : E × E ↦
          ENNReal.ofReal (RD.Attainment.sqDist p)) ENNReal.ofReal_ne_top]
      _ = ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 / (2 * ell)) ∂ρ := by
        apply lintegral_congr
        intro p
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * ell))]
        congr 1
        unfold RD.Attainment.sqDist
        rw [dist_eq_norm]
        ring
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hdist hnonneg).symm
  rw [heq, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)]

/-- The unscaled extended distortion is exactly the `ofReal` of the genuine
priced integral; in particular the extended priced term is finite. -/
lemma priced_sqDist_eq_ofReal_integral
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
    (ρ : Measure (E × E)) {ell : ℝ} (hell : 0 < ell)
    (hdist : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2 / (2 * ell)) ρ) :
    ENNReal.ofReal (1 / (2 * ell)) *
        (∫⁻ p, ENNReal.ofReal (RD.Attainment.sqDist p) ∂ρ) =
      ENNReal.ofReal (∫ p, ‖p.1 - p.2‖ ^ 2 / (2 * ell) ∂ρ) := by
  have hnonneg : 0 ≤ᵐ[ρ] (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2 / (2 * ell)) :=
    ae_of_all _ fun _ ↦ by positivity
  calc
    _ = ∫⁻ p, ENNReal.ofReal (1 / (2 * ell)) *
        ENNReal.ofReal (RD.Attainment.sqDist p) ∂ρ := by
      rw [lintegral_const_mul' _ (fun p : E × E ↦
        ENNReal.ofReal (RD.Attainment.sqDist p)) ENNReal.ofReal_ne_top]
    _ = ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 / (2 * ell)) ∂ρ := by
      apply lintegral_congr
      intro p
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * ell))]
      congr 1
      unfold RD.Attainment.sqDist
      rw [dist_eq_norm]
      ring
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hdist hnonneg).symm

/-- Algebraic form of the priced extended distortion with no integrability
premise. -/
lemma priced_sqDist_lintegral
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
    (ρ : Measure (E × E)) {ell : ℝ} (hell : 0 < ell) :
    ENNReal.ofReal (1 / (2 * ell)) *
        (∫⁻ p, ENNReal.ofReal (RD.Attainment.sqDist p) ∂ρ) =
      ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 / (2 * ell)) ∂ρ := by
  calc
    _ = ∫⁻ p, ENNReal.ofReal (1 / (2 * ell)) *
        ENNReal.ofReal (RD.Attainment.sqDist p) ∂ρ := by
      rw [lintegral_const_mul' _ (fun p : E × E ↦
        ENNReal.ofReal (RD.Attainment.sqDist p)) ENNReal.ofReal_ne_top]
    _ = _ := by
      apply lintegral_congr
      intro p
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * ell))]
      congr 1
      unfold RD.Attainment.sqDist
      rw [dist_eq_norm]
      ring

/-- Finite priced extended distortion and positive width give genuine real
integrability of the joint priced distortion. -/
lemma integrable_priced_sqDist_of_ne_top
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
    [SecondCountableTopology E]
    (ρ : Measure (E × E)) {ell : ℝ} (hell : 0 < ell)
    (hfin : ENNReal.ofReal (1 / (2 * ell)) *
      (∫⁻ p, ENNReal.ofReal (RD.Attainment.sqDist p) ∂ρ) ≠ ∞) :
    Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2 / (2 * ell)) ρ := by
  have hlin : (∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 / (2 * ell)) ∂ρ) ≠ ∞ := by
    rw [← priced_sqDist_lintegral ρ hell]
    exact hfin
  exact (lintegral_ofReal_ne_top_iff_integrable
    (show Continuous (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2 / (2 * ell)) by fun_prop).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by positivity)).mp hlin

/-- Exact real form of the extended RD objective under its two finiteness
premises. -/
theorem rdObjective_toReal_eq
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
    (ρ : ProbabilityMeasure (E × E)) {ell : ℝ} (hell : 0 < ell)
    (hinfo : RD.Attainment.mutualInformation ρ ≠ ∞)
    (hdist : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2 / (2 * ell))
      (ρ : Measure (E × E))) :
    (RD.Attainment.rdObjective ell ρ).toReal =
      (RD.Attainment.mutualInformation ρ).toReal +
        ∫ p, ‖p.1 - p.2‖ ^ 2 / (2 * ell) ∂(ρ : Measure (E × E)) := by
  have hprice : ENNReal.ofReal (1 / (2 * ell)) *
      (∫⁻ p, ENNReal.ofReal (RD.Attainment.sqDist p) ∂(ρ : Measure (E × E))) =
      ENNReal.ofReal (∫ p, ‖p.1 - p.2‖ ^ 2 / (2 * ell) ∂(ρ : Measure (E × E))) :=
    priced_sqDist_eq_ofReal_integral (ρ : Measure (E × E)) hell hdist
  have htop : ENNReal.ofReal (1 / (2 * ell)) *
      (∫⁻ p, ENNReal.ofReal (RD.Attainment.sqDist p) ∂(ρ : Measure (E × E))) ≠ ∞ := by
    rw [hprice]
    exact ENNReal.ofReal_ne_top
  unfold RD.Attainment.rdObjective
  rw [ENNReal.toReal_add hinfo htop]
  exact congrArg ((RD.Attainment.mutualInformation ρ).toReal + ·)
    (toReal_priced_sqDist_eq_integral (ρ : Measure (E × E)) hell hdist)

end
end GaussianZ.RD.Forward

#print axioms GaussianZ.RD.Forward.integrable_gaussianCloud_distortion_of_secondMoment
#print axioms GaussianZ.RD.Forward.integrable_joint_gaussianCloud_distortion
#print axioms GaussianZ.RD.Forward.toReal_priced_sqDist_eq_integral
#print axioms GaussianZ.RD.Forward.rdObjective_toReal_eq

namespace GaussianZ.RD.Forward

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace Topology

variable {ι : Type*} [Fintype ι]

/-- **Forward Gibbs law of an attained original RD minimizer.**  The only
optimality input is the actual extended `rdObjective = rdInf` equation.  No
cloud optimality, output self-consistency, separate finite-MI field, or
separate distortion-integrability field is assumed. -/
theorem original_minimizer_eq_gaussianCloud
    (P : ProbabilityMeasure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
    (μP : ProbabilityMeasure (EuclideanSpace ℝ ι)) (ell : ℝ) (hell : 0 < ell)
    (hfst : P.map Prod.fst = μP)
    (hmin : RD.Attainment.rdObjective ell P = RD.Attainment.rdInf ell μP)
    (hInf : RD.Attainment.rdInf ell μP ≠ ∞)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) (μP : Measure _))
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2)
      (P : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd) :
    let μ : Measure (EuclideanSpace ℝ ι) := μP
    let ξ : Measure (EuclideanSpace ℝ ι) :=
      (P : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd
    (∀ᵐ y ∂μ, (P : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).condKernel y =
      cloudKernel ξ (gaussianWeight ell) y) ∧
    (P : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) =
      μ ⊗ₘ cloudKernel ξ (gaussianWeight ell) ∧
    cloudOutput μ ξ (gaussianWeight ell) = ξ := by
  let μ : Measure (EuclideanSpace ℝ ι) := μP
  let ν : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := P
  let ξ : Measure (EuclideanSpace ℝ ι) := ν.snd
  let κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) := ν.condKernel
  letI : IsProbabilityMeasure ξ := by
    dsimp only [ξ, ν]
    infer_instance
  have hfstM : ν.fst = μ := by
    have h := congrArg (fun Q : ProbabilityMeasure (EuclideanSpace ℝ ι) ↦
      (Q : Measure (EuclideanSpace ℝ ι))) hfst
    change Measure.map Prod.fst ν = μ
    simpa only [ProbabilityMeasure.toMeasure_map, μ, ν] using h
  have hdis : μ ⊗ₘ κ = ν := by
    change μ ⊗ₘ ν.condKernel = ν
    rw [← hfstM]
    exact ν.disintegrate ν.condKernel
  have hPcost : RD.Attainment.rdObjective ell P ≠ ∞ := by
    rw [hmin]
    exact hInf
  have hPsplit : RD.Attainment.mutualInformation P +
      ENNReal.ofReal (1 / (2 * ell)) *
        (∫⁻ p, ENNReal.ofReal (RD.Attainment.sqDist p) ∂ν) ≠ ∞ := by
    simpa only [RD.Attainment.rdObjective, ν] using hPcost
  have hMI : RD.Attainment.mutualInformation P ≠ ∞ := (ENNReal.add_ne_top.mp hPsplit).1
  have hdistP : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.1 - p.2‖ ^ 2 / (2 * ell)) ν :=
    integrable_priced_sqDist_of_ne_top ν hell (ENNReal.add_ne_top.mp hPsplit).2
  have hMIeq : RD.Attainment.mutualInformation P = klDiv (μ ⊗ₘ κ) (μ.prod ξ) := by
    rw [hdis]
    change klDiv ν (ν.fst.prod ν.snd) = klDiv ν (μ.prod ξ)
    rw [hfstM]
  have hinfo : klDiv (μ ⊗ₘ κ) (μ.prod ξ) ≠ ∞ := by
    rw [← hMIeq]
    exact hMI
  have hout : (μ ⊗ₘ κ).snd = ξ := by
    rw [hdis]
  have hdistκ : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.1 - p.2‖ ^ 2 / (2 * ell)) (μ ⊗ₘ κ) := by
    rw [hdis]
    exact hdistP
  letI := isMarkovKernel_gaussianCloud ξ hell
  let R : ProbabilityMeasure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    ⟨μ ⊗ₘ cloudKernel ξ (gaussianWeight ell), inferInstance⟩
  have hRfstM : (R : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).fst = μ := by
    exact Measure.fst_compProd μ (cloudKernel ξ (gaussianWeight ell))
  have hRfst : R.map Prod.fst = μP := by
    apply ProbabilityMeasure.toMeasure_injective
    change (R : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).fst = μ
    exact hRfstM
  have hRMIeq : RD.Attainment.mutualInformation R =
      klDiv (μ ⊗ₘ cloudKernel ξ (gaussianWeight ell))
        (μ.prod (cloudOutput μ ξ (gaussianWeight ell))) := by
    unfold RD.Attainment.mutualInformation RD.Attainment.productReference
    simp only [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_map]
    change klDiv (μ ⊗ₘ cloudKernel ξ (gaussianWeight ell))
      ((R : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).fst.prod
        (R : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd) = _
    rw [hRfstM]
    rfl
  have hRdist : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.1 - p.2‖ ^ 2 / (2 * ell))
      (R : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) := by
    exact integrable_joint_gaussianCloud_distortion μ ξ hell hμ hξ
  have hRinfo : RD.Attainment.mutualInformation R ≠ ∞ := by
    rw [hRMIeq]
    exact (gaussianCloud_information_ne_top_of_secondMoment μ ξ hell hμ hξ).1
  have hRcost : RD.Attainment.rdObjective ell R ≠ ∞ := by
    unfold RD.Attainment.rdObjective
    apply ENNReal.add_ne_top.mpr
    refine ⟨hRinfo, ?_⟩
    rw [priced_sqDist_eq_ofReal_integral
      (R : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) hell hRdist]
    exact ENNReal.ofReal_ne_top
  have hcostle : RD.Attainment.rdObjective ell P ≤ RD.Attainment.rdObjective ell R := by
    rw [hmin]
    exact RD.Attainment.rdInf_le_rdObjective ell μP hRfst
  have hrealcost : (RD.Attainment.rdObjective ell P).toReal ≤
      (RD.Attainment.rdObjective ell R).toReal :=
    (ENNReal.toReal_le_toReal hPcost hRcost).2 hcostle
  have hPreal : (RD.Attainment.rdObjective ell P).toReal =
      (klDiv (μ ⊗ₘ κ) (μ.prod ξ)).toReal +
        ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          ‖p.1 - p.2‖ ^ 2 / (2 * ell) ∂(μ ⊗ₘ κ) := by
    rw [rdObjective_toReal_eq P hell hMI hdistP, hMIeq]
    change (klDiv (μ ⊗ₘ κ) (μ.prod ξ)).toReal +
      (∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ‖p.1 - p.2‖ ^ 2 / (2 * ell) ∂ν) = _
    rw [← hdis]
  have hRreal : (RD.Attainment.rdObjective ell R).toReal = cloudTrialObjective μ ξ ell := by
    rw [rdObjective_toReal_eq R hell hRinfo hRdist, hRMIeq]
    change (klDiv (μ ⊗ₘ cloudKernel ξ (gaussianWeight ell))
      (μ.prod (cloudOutput μ ξ (gaussianWeight ell)))).toReal +
        (∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          ‖p.1 - p.2‖ ^ 2 / (2 * ell)
          ∂(μ ⊗ₘ cloudKernel ξ (gaussianWeight ell))) = _
    rw [Measure.integral_compProd hRdist]
    rfl
  have h_opt : (klDiv (μ ⊗ₘ κ) (μ.prod ξ)).toReal +
      (∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ‖p.1 - p.2‖ ^ 2 / (2 * ell) ∂(μ ⊗ₘ κ)) ≤
      cloudTrialObjective μ ξ ell := by
    rw [← hPreal, ← hRreal]
    exact hrealcost
  obtain ⟨hker, hself⟩ := eq_cloudKernel_ae_and_cloudOutput_of_original_comparison
    μ ξ κ hell hμ hξ hout hinfo hdistκ h_opt
  refine ⟨hker, ?_, hself⟩
  calc
    ν = μ ⊗ₘ κ := hdis.symm
    _ = μ ⊗ₘ cloudKernel ξ (gaussianWeight ell) := Measure.compProd_congr hker

end
end GaussianZ.RD.Forward

#print axioms GaussianZ.RD.Forward.priced_sqDist_lintegral
#print axioms GaussianZ.RD.Forward.integrable_priced_sqDist_of_ne_top
#print axioms GaussianZ.RD.Forward.original_minimizer_eq_gaussianCloud

namespace GaussianZ.RD.Forward

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace Topology

variable {ι : Type*} [Fintype ι]

/-- The actual cloud joint law as a probability measure, with the positive
width supplying its Markov-kernel instance inside the definition. -/
def cloudJointProbability
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) :
    ProbabilityMeasure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := by
  letI := isMarkovKernel_gaussianCloud ξ hell
  exact ⟨μ ⊗ₘ cloudKernel ξ (gaussianWeight ell), inferInstance⟩

/-- The real cloud objective is literally the `toReal` of the extended RD
objective of the actual cloud joint law. -/
theorem cloudTrialObjective_eq_rdObjective_toReal
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ) :
    cloudTrialObjective μ ξ ell =
      (RD.Attainment.rdObjective ell (cloudJointProbability μ ξ hell)).toReal := by
  letI := isMarkovKernel_gaussianCloud ξ hell
  let R : ProbabilityMeasure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    cloudJointProbability μ ξ hell
  have hRfstM : (R : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).fst = μ :=
    Measure.fst_compProd μ (cloudKernel ξ (gaussianWeight ell))
  have hRMIeq : RD.Attainment.mutualInformation R =
      klDiv (μ ⊗ₘ cloudKernel ξ (gaussianWeight ell))
        (μ.prod (cloudOutput μ ξ (gaussianWeight ell))) := by
    unfold RD.Attainment.mutualInformation RD.Attainment.productReference
    simp only [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_map]
    change klDiv (μ ⊗ₘ cloudKernel ξ (gaussianWeight ell))
      ((R : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).fst.prod
        (R : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd) = _
    rw [hRfstM]
    rfl
  have hRdist : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.1 - p.2‖ ^ 2 / (2 * ell))
      (R : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :=
    integrable_joint_gaussianCloud_distortion μ ξ hell hμ hξ
  have hRinfo : RD.Attainment.mutualInformation R ≠ ∞ := by
    rw [hRMIeq]
    exact (gaussianCloud_information_ne_top_of_secondMoment μ ξ hell hμ hξ).1
  change cloudTrialObjective μ ξ ell = (RD.Attainment.rdObjective ell R).toReal
  rw [rdObjective_toReal_eq R hell hRinfo hRdist, hRMIeq]
  change _ = (klDiv (μ ⊗ₘ cloudKernel ξ (gaussianWeight ell))
    (μ.prod (cloudOutput μ ξ (gaussianWeight ell)))).toReal +
      (∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ‖p.1 - p.2‖ ^ 2 / (2 * ell)
        ∂(μ ⊗ₘ cloudKernel ξ (gaussianWeight ell)))
  rw [Measure.integral_compProd hRdist]
  rfl

/-- Original RD minimality, after identifying its own output cloud as the
minimizer, is exactly optimality among every designated atom-mixture cloud. -/
theorem original_minimizer_cloudTrial_optimality
    (P : ProbabilityMeasure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
    (μP : ProbabilityMeasure (EuclideanSpace ℝ ι)) (ell : ℝ) (hell : 0 < ell)
    (hfst : P.map Prod.fst = μP)
    (hmin : RD.Attainment.rdObjective ell P = RD.Attainment.rdInf ell μP)
    (hInf : RD.Attainment.rdInf ell μP ≠ ∞)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) (μP : Measure _))
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2)
      (P : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd) :
    let μ : Measure (EuclideanSpace ℝ ι) := μP
    let ξ : Measure (EuclideanSpace ℝ ι) :=
      (P : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd
    ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
      cloudTrialObjective μ ξ ell ≤
        cloudTrialObjective μ (atomMixture ξ (variationEps n) j) ell := by
  let μ : Measure (EuclideanSpace ℝ ι) := μP
  let ξ : Measure (EuclideanSpace ℝ ι) :=
    (P : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd
  obtain ⟨hker, hPjoint, hself⟩ := original_minimizer_eq_gaussianCloud
    P μP ell hell hfst hmin hInf hμ hξ
  letI := isMarkovKernel_gaussianCloud ξ hell
  let S : ProbabilityMeasure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    ⟨μ ⊗ₘ cloudKernel ξ (gaussianWeight ell), inferInstance⟩
  have hPS : P = S := by
    apply ProbabilityMeasure.toMeasure_injective
    exact hPjoint
  change ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
    cloudTrialObjective μ ξ ell ≤
      cloudTrialObjective μ (atomMixture ξ (variationEps n) j) ell
  intro j n
  let ξn := atomMixture ξ (variationEps n) j
  letI : IsProbabilityMeasure ξn :=
    isProbabilityMeasure_atomMixture ξ (variationEps_pos n).le
      ((variationEps_le_half n).trans (by norm_num)) j
  letI := isMarkovKernel_gaussianCloud ξn hell
  let T : ProbabilityMeasure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    ⟨μ ⊗ₘ cloudKernel ξn (gaussianWeight ell), inferInstance⟩
  have hTfstM : (T : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).fst = μ := by
    dsimp only [T]
    exact Measure.fst_compProd μ (cloudKernel ξn (gaussianWeight ell))
  have hTfst : T.map Prod.fst = μP := by
    apply ProbabilityMeasure.toMeasure_injective
    change (T : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).fst = μ
    exact hTfstM
  have hcostle : RD.Attainment.rdObjective ell S ≤ RD.Attainment.rdObjective ell T := by
    rw [← hPS, hmin]
    exact RD.Attainment.rdInf_le_rdObjective ell μP hTfst
  have hScost : RD.Attainment.rdObjective ell S ≠ ∞ := by
    rw [← hPS, hmin]
    exact hInf
  have hξn : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξn :=
    integrable_norm_sq_atomMixture ξ hξ (variationEps n) j
  have hTdist : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.1 - p.2‖ ^ 2 / (2 * ell))
      (T : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :=
    integrable_joint_gaussianCloud_distortion μ ξn hell hμ hξn
  have hTinfoRaw := gaussianCloud_information_ne_top_of_secondMoment μ ξn hell hμ hξn
  have hTfstMI : RD.Attainment.mutualInformation T =
      klDiv (μ ⊗ₘ cloudKernel ξn (gaussianWeight ell))
        (μ.prod (cloudOutput μ ξn (gaussianWeight ell))) := by
    unfold RD.Attainment.mutualInformation RD.Attainment.productReference
    simp only [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_map]
    change klDiv (μ ⊗ₘ cloudKernel ξn (gaussianWeight ell))
      ((T : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).fst.prod
        (T : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd) = _
    rw [hTfstM]
    rfl
  have hTcost : RD.Attainment.rdObjective ell T ≠ ∞ := by
    unfold RD.Attainment.rdObjective
    apply ENNReal.add_ne_top.mpr
    constructor
    · rw [hTfstMI]
      exact hTinfoRaw.1
    · rw [priced_sqDist_eq_ofReal_integral
        (T : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) hell hTdist]
      exact ENNReal.ofReal_ne_top
  have hreal := (ENNReal.toReal_le_toReal hScost hTcost).2 hcostle
  rw [cloudTrialObjective_eq_rdObjective_toReal μ ξ hell hμ hξ]
  change _ ≤ cloudTrialObjective μ ξn ell
  rw [cloudTrialObjective_eq_rdObjective_toReal μ ξn hell hμ hξn]
  exact hreal

/-- An attained original minimizer satisfies the backward Gaussian-MGF bound;
both output self-consistency and cloud-trial optimality are now conclusions
of the original RD problem rather than premises. -/
theorem original_minimizer_backward_mgf
    (P : ProbabilityMeasure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
    (μP : ProbabilityMeasure (EuclideanSpace ℝ ι)) (ell : ℝ) (hell : 0 < ell)
    (hfst : P.map Prod.fst = μP)
    (hmin : RD.Attainment.rdObjective ell P = RD.Attainment.rdInf ell μP)
    (hInf : RD.Attainment.rdInf ell μP ≠ ∞)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) (μP : Measure _))
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2)
      (P : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd)
    (q t : EuclideanSpace ℝ ι) :
    let μ : Measure (EuclideanSpace ℝ ι) := μP
    let ξ : Measure (EuclideanSpace ℝ ι) :=
      (P : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd
    (∫⁻ y, ENNReal.ofReal (Real.exp (⟪t, y - q⟫_ℝ))
      ∂(backwardCloudMeasure μ ξ (gaussianWeight ell) q)) ≤
        ENNReal.ofReal (Real.exp (ell * ‖t‖ ^ 2 / 2)) := by
  let μ : Measure (EuclideanSpace ℝ ι) := μP
  let ξ : Measure (EuclideanSpace ℝ ι) :=
    (P : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd
  obtain ⟨hker, hPjoint, hself⟩ := original_minimizer_eq_gaussianCloud
    P μP ell hell hfst hmin hInf hμ hξ
  have hopt := original_minimizer_cloudTrial_optimality
    P μP ell hell hfst hmin hInf hμ hξ
  exact gaussian_backward_mgf_le_of_secondMoment_cloudTrial_optimality
    μ ξ hell hμ hξ hself hopt q t

end
end GaussianZ.RD.Forward

#print axioms GaussianZ.RD.Forward.cloudTrialObjective_eq_rdObjective_toReal
#print axioms GaussianZ.RD.Forward.original_minimizer_cloudTrial_optimality
#print axioms GaussianZ.RD.Forward.original_minimizer_backward_mgf

namespace GaussianZ.RD.Forward

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace Topology

variable {ι : Type*} [Fintype ι]

/-- The attained original minimizer also satisfies the source's all-action
inequality for every trial point. -/
theorem original_minimizer_all_actions
    (P : ProbabilityMeasure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
    (μP : ProbabilityMeasure (EuclideanSpace ℝ ι)) (ell : ℝ) (hell : 0 < ell)
    (hfst : P.map Prod.fst = μP)
    (hmin : RD.Attainment.rdObjective ell P = RD.Attainment.rdInf ell μP)
    (hInf : RD.Attainment.rdInf ell μP ≠ ∞)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) (μP : Measure _))
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2)
      (P : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd) :
    let μ : Measure (EuclideanSpace ℝ ι) := μP
    let ξ : Measure (EuclideanSpace ℝ ι) :=
      (P : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd
    ∀ j : EuclideanSpace ℝ ι,
      (∫⁻ y, normalizedCloudDensity ξ (gaussianWeight ell) y j ∂μ) ≤ 1 := by
  let μ : Measure (EuclideanSpace ℝ ι) := μP
  let ξ : Measure (EuclideanSpace ℝ ι) :=
    (P : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd
  obtain ⟨hker, hPjoint, hself⟩ := original_minimizer_eq_gaussianCloud
    P μP ell hell hfst hmin hInf hμ hξ
  have hopt := original_minimizer_cloudTrial_optimality
    P μP ell hell hfst hmin hInf hμ hξ
  exact gaussian_all_actions_of_secondMoment_cloudTrial_optimality
    μ ξ hell hμ hξ hself hopt

end
end GaussianZ.RD.Forward

#print axioms GaussianZ.RD.Forward.original_minimizer_all_actions
