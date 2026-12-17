import GaussianZ.RD.FullForward
import Mathlib.Probability.Kernel.Posterior

set_option maxHeartbeats 800000

/-!
# Output self-consistency and reverse-cloud normalization

The output of a normalized cloud is a density against the reference law.  Thus
output self-consistency is exactly the almost-everywhere probability condition
for the reverse cloud.  The argument is Tonelli's theorem for nonnegative
`ENNReal`-valued functions; it does not assume that the reference has a density
with respect to Lebesgue measure.
-/

namespace GaussianZ.RD

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal

variable {Y Q : Type*} [MeasurableSpace Y] [MeasurableSpace Q]

/-- The density of the genuine cloud output with respect to its reference.
This identity holds for arbitrary measurable spaces and arbitrary references,
including atomic ones. -/
lemma cloudOutput_eq_withDensity_lintegral_normalizedCloudDensity
    (μ : Measure Y) [SFinite μ] (ξ : Measure Q) [SFinite ξ]
    {w : Y → Q → ℝ≥0∞} (hw : Measurable (Function.uncurry w))
    [IsSFiniteKernel (cloudKernel ξ w)] :
    cloudOutput μ ξ w = ξ.withDensity
      (fun q ↦ ∫⁻ y, normalizedCloudDensity ξ w y q ∂μ) := by
  have hf : Measurable (Function.uncurry (normalizedCloudDensity ξ w)) :=
    measurable_normalizedCloudDensity ξ hw
  have hout : Measurable (fun q ↦ ∫⁻ y, normalizedCloudDensity ξ w y q ∂μ) :=
    hf.lintegral_prod_left
  unfold cloudOutput
  rw [Measure.snd_compProd]
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  rw [Measure.lintegral_bind (Kernel.measurable _).aemeasurable hg.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hout hg]
  calc
    (∫⁻ y, ∫⁻ q, g q ∂(cloudKernel ξ w y) ∂μ) =
        ∫⁻ y, ∫⁻ q, normalizedCloudDensity ξ w y q * g q ∂ξ ∂μ := by
      apply lintegral_congr
      intro y
      rw [cloudKernel_apply ξ hw y,
        lintegral_withDensity_eq_lintegral_mul _ hf.of_uncurry_left hg]
      rfl
    _ = ∫⁻ q, ∫⁻ y, normalizedCloudDensity ξ w y q * g q ∂μ ∂ξ := by
      apply lintegral_lintegral_swap
      exact (hf.mul (hg.comp measurable_snd)).aemeasurable
    _ = ∫⁻ q, (∫⁻ y, normalizedCloudDensity ξ w y q ∂μ) * g q ∂ξ := by
      apply lintegral_congr
      intro q
      exact lintegral_mul_const _ hf.of_uncurry_right

/-- For a sigma-finite reference, output self-consistency is equivalent to
unit reverse-cloud mass almost everywhere. -/
lemma cloudOutput_eq_self_iff_lintegral_normalizedCloudDensity
    (μ : Measure Y) [SFinite μ] (ξ : Measure Q) [SFinite ξ] [SigmaFinite ξ]
    {w : Y → Q → ℝ≥0∞} (hw : Measurable (Function.uncurry w))
    [IsSFiniteKernel (cloudKernel ξ w)] :
    cloudOutput μ ξ w = ξ ↔
      (fun q ↦ ∫⁻ y, normalizedCloudDensity ξ w y q ∂μ) =ᵐ[ξ] 1 := by
  have hf : Measurable (Function.uncurry (normalizedCloudDensity ξ w)) :=
    measurable_normalizedCloudDensity ξ hw
  have hout : Measurable (fun q ↦ ∫⁻ y, normalizedCloudDensity ξ w y q ∂μ) :=
    hf.lintegral_prod_left
  have hiff := withDensity_eq_iff_of_sigmaFinite (μ := ξ)
    (f := fun q ↦ ∫⁻ y, normalizedCloudDensity ξ w y q ∂μ) (g := 1)
    hout.aemeasurable measurable_const.aemeasurable
  constructor
  · intro hself
    apply hiff.mp
    calc
      ξ.withDensity (fun q ↦ ∫⁻ y, normalizedCloudDensity ξ w y q ∂μ) =
          cloudOutput μ ξ w :=
        (cloudOutput_eq_withDensity_lintegral_normalizedCloudDensity μ ξ hw).symm
      _ = ξ := hself
      _ = ξ.withDensity 1 := MeasureTheory.withDensity_one.symm
  · intro hmass
    calc
      cloudOutput μ ξ w = ξ.withDensity
          (fun q ↦ ∫⁻ y, normalizedCloudDensity ξ w y q ∂μ) :=
        cloudOutput_eq_withDensity_lintegral_normalizedCloudDensity μ ξ hw
      _ = ξ.withDensity 1 := hiff.mpr hmass
      _ = ξ := MeasureTheory.withDensity_one

/-- Output self-consistency makes the unnormalized reverse cloud a probability
measure at almost every reference point. -/
lemma backwardCloudMeasure_univ_eq_one_ae_of_cloudOutput_eq_self
    (μ : Measure Y) [SFinite μ] (ξ : Measure Q) [SFinite ξ] [SigmaFinite ξ]
    {w : Y → Q → ℝ≥0∞} (hw : Measurable (Function.uncurry w))
    [IsSFiniteKernel (cloudKernel ξ w)]
    (hself : cloudOutput μ ξ w = ξ) :
    ∀ᵐ q ∂ξ, backwardCloudMeasure μ ξ w q Set.univ = 1 := by
  have hmass := (cloudOutput_eq_self_iff_lintegral_normalizedCloudDensity μ ξ hw).mp hself
  filter_upwards [hmass] with q hq
  rw [backwardCloudMeasure_univ]
  simpa using hq

/-- A point of unit reverse-cloud mass gives a genuine probability measure. -/
lemma isProbabilityMeasure_backwardCloudMeasure_of_univ_eq_one
    (μ : Measure Y) [SFinite μ] (ξ : Measure Q) [SFinite ξ]
    (w : Y → Q → ℝ≥0∞) {q : Q}
    (hq : backwardCloudMeasure μ ξ w q Set.univ = 1) :
    IsProbabilityMeasure (backwardCloudMeasure μ ξ w q) := ⟨hq⟩

/-- **Bayes for the frozen cloud.**  Under output self-consistency, the actual
posterior (the reversed composition-product disintegration) is the explicit
backward cloud almost everywhere.  In particular, no everywhere-normalization
assumption for the displayed reverse cloud is needed. -/
lemma posterior_cloudKernel_eq_backwardCloudMeasure_ae_of_cloudOutput_eq_self
    [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace Q] [Nonempty Q]
    (μ : Measure Y) [IsProbabilityMeasure μ] (ξ : Measure Q) [IsProbabilityMeasure ξ]
    {w : Y → Q → ℝ≥0∞} (hw : Measurable (Function.uncurry w))
    [IsMarkovKernel (cloudKernel ξ w)]
    (hself : cloudOutput μ ξ w = ξ) :
    ∀ᵐ q ∂ξ, posterior (cloudKernel ξ w) μ q = backwardCloudMeasure μ ξ w q := by
  have hf : Measurable (Function.uncurry (normalizedCloudDensity ξ w)) :=
    measurable_normalizedCloudDensity ξ hw
  have houtcomp : (cloudKernel ξ w) ∘ₘ μ = ξ := by
    rw [← Measure.snd_compProd]
    exact hself
  have h_ac : ∀ᵐ y ∂μ, cloudKernel ξ w y ≪ (cloudKernel ξ w) ∘ₘ μ := by
    apply Kernel.absolutelyContinuous_comp_of_absolutelyContinuous (ν := ξ)
    exact ae_of_all _ fun y ↦ cloudKernel_absolutelyContinuous ξ w y
  have hpost := posterior_eq_withDensity (κ := cloudKernel ξ w) (μ := μ) h_ac
  rw [houtcomp] at hpost
  let _ : IsFiniteKernel (Kernel.withDensity (Kernel.const Y ξ)
      (normalizedCloudDensity ξ w)) := by
    change IsFiniteKernel (cloudKernel ξ w)
    infer_instance
  have hrn_y (y : Y) :
      (cloudKernel ξ w).rnDeriv (Kernel.const Y ξ) y =ᵐ[ξ]
        normalizedCloudDensity ξ w y := by
    simpa only [cloudKernel, Kernel.const_apply] using
      (Kernel.rnDeriv_withDensity (κ := Kernel.const Y ξ)
        (f := normalizedCloudDensity ξ w) hf y)
  have hmeas : MeasurableSet {p : Y × Q |
      (cloudKernel ξ w).rnDeriv (Kernel.const Y ξ) p.1 p.2 =
        normalizedCloudDensity ξ w p.1 p.2} := by
    measurability
  have hrn : ∀ᵐ q ∂ξ, ∀ᵐ y ∂μ,
      (cloudKernel ξ w).rnDeriv (Kernel.const Y ξ) y q =
        normalizedCloudDensity ξ w y q :=
    (Measure.ae_ae_comm hmeas).mp (ae_of_all _ hrn_y)
  filter_upwards [hpost, hrn] with q hpostq hrnq
  rw [hpostq]
  exact withDensity_congr_ae hrnq

/-- The matching reversed factorization of the genuine joint law. -/
lemma compProd_posterior_cloudKernel_of_cloudOutput_eq_self
    [StandardBorelSpace Y] [Nonempty Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (ξ : Measure Q) [IsProbabilityMeasure ξ]
    {w : Y → Q → ℝ≥0∞} [IsMarkovKernel (cloudKernel ξ w)]
    (hself : cloudOutput μ ξ w = ξ) :
    ξ ⊗ₘ posterior (cloudKernel ξ w) μ =
      ((μ ⊗ₘ cloudKernel ξ w).map Prod.swap) := by
  have houtcomp : (cloudKernel ξ w) ∘ₘ μ = ξ := by
    rw [← Measure.snd_compProd]
    exact hself
  calc
    ξ ⊗ₘ posterior (cloudKernel ξ w) μ =
        ((cloudKernel ξ w) ∘ₘ μ) ⊗ₘ posterior (cloudKernel ξ w) μ :=
      congrArg (fun ρ : Measure Q ↦ ρ ⊗ₘ posterior (cloudKernel ξ w) μ) houtcomp.symm
    _ = ((μ ⊗ₘ cloudKernel ξ w).map Prod.swap) := compProd_posterior_eq_map_swap

/-- The Gaussian specialization uses only positivity of the width to obtain
its Markov-kernel instance. -/
lemma gaussianCloudOutput_eq_self_iff_backwardCloudMeasure_univ_eq_one
    {ι : Type*} [Fintype ι]
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) :
    cloudOutput μ ξ (gaussianWeight ell) = ξ ↔
      ∀ᵐ q ∂ξ, backwardCloudMeasure μ ξ (gaussianWeight ell) q Set.univ = 1 := by
  let _ := isMarkovKernel_gaussianCloud ξ hell
  rw [cloudOutput_eq_self_iff_lintegral_normalizedCloudDensity μ ξ
    (measurable_gaussianWeight ell)]
  constructor
  · intro h
    filter_upwards [h] with q hq
    rw [backwardCloudMeasure_univ]
    simpa using hq
  · intro h
    filter_upwards [h] with q hq
    rw [backwardCloudMeasure_univ] at hq
    simpa using hq

/-- An attained original-RD minimizer has a genuinely normalized reverse cloud
for almost every point of its actual output law.  The start is exactly the
public finite-input-second-moment and positive-width hypothesis: no additional
finite-information, output-KL, density, or Gaussian-marginal premise is used. -/
theorem Forward.exists_original_minimizer_backwardCloud_normalized_of_secondMoment
    {ι : Type*} [Fintype ι]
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
      let _ : IsMarkovKernel (cloudKernel ξ (gaussianWeight (ell : ℝ))) :=
        isMarkovKernel_gaussianCloud ξ (by exact_mod_cast hell)
      (∀ᵐ y ∂μ, (Q : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).condKernel y =
        cloudKernel ξ (gaussianWeight (ell : ℝ)) y) ∧
      (Q : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) =
        μ ⊗ₘ cloudKernel ξ (gaussianWeight (ell : ℝ)) ∧
      cloudOutput μ ξ (gaussianWeight (ell : ℝ)) = ξ ∧
      (∀ᵐ q ∂ξ, posterior (cloudKernel ξ (gaussianWeight (ell : ℝ))) μ q =
        backwardCloudMeasure μ ξ (gaussianWeight (ell : ℝ)) q) ∧
      ∀ᵐ q ∂ξ, backwardCloudMeasure μ ξ (gaussianWeight (ell : ℝ)) q Set.univ = 1 := by
  have hellR : 0 < (ell : ℝ) := by exact_mod_cast hell
  obtain ⟨Q, hfst, hmin, hMI, hker, hjoint, hself, hopt, hall, hmgf⟩ :=
    RD.Forward.exists_original_minimizer_forwardGibbs_of_secondMoment μP hell hsecond
  let _ : IsMarkovKernel (cloudKernel
      (Q : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd
      (gaussianWeight (ell : ℝ))) :=
    isMarkovKernel_gaussianCloud _ hellR
  have hpost := posterior_cloudKernel_eq_backwardCloudMeasure_ae_of_cloudOutput_eq_self
    (μP : Measure (EuclideanSpace ℝ ι))
    (Q : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd
    (measurable_gaussianWeight (ell : ℝ)) hself
  exact ⟨Q, hfst, hmin, hMI, hker, hjoint, hself, hpost,
    (gaussianCloudOutput_eq_self_iff_backwardCloudMeasure_univ_eq_one
      (μP : Measure (EuclideanSpace ℝ ι))
      (Q : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd hellR).mp hself⟩

end
end GaussianZ.RD

#print axioms GaussianZ.RD.cloudOutput_eq_withDensity_lintegral_normalizedCloudDensity
#print axioms GaussianZ.RD.cloudOutput_eq_self_iff_lintegral_normalizedCloudDensity
#print axioms GaussianZ.RD.backwardCloudMeasure_univ_eq_one_ae_of_cloudOutput_eq_self
#print axioms GaussianZ.RD.isProbabilityMeasure_backwardCloudMeasure_of_univ_eq_one
#print axioms GaussianZ.RD.posterior_cloudKernel_eq_backwardCloudMeasure_ae_of_cloudOutput_eq_self
#print axioms GaussianZ.RD.compProd_posterior_cloudKernel_of_cloudOutput_eq_self
#print axioms GaussianZ.RD.gaussianCloudOutput_eq_self_iff_backwardCloudMeasure_univ_eq_one
#print axioms GaussianZ.RD.Forward.exists_original_minimizer_backwardCloud_normalized_of_secondMoment
