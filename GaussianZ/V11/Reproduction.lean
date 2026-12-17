import GaussianZ.V11.Mixture
import GaussianZ.V11.Posterior
import GaussianZ.V11.RelativeEntropy
import Mathlib.Probability.Kernel.Posterior
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# Gibbs reproduction for the rate–distortion auxiliary

All normalization densities and kernels here are defined from actual
probability measures. A minimizing reproduction distribution is first
characterized via the normalization functional; the first-variation
inequality implies consistency of its Gibbs reproduction kernel.
-/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal RealInnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

namespace GaussianZ.V11.Reproduction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Negative logarithm of the Gibbs normalization, averaged over the source. -/
def normalizationObjective (μ ν : Measure E) (ℓ : ℝ) : ℝ :=
  ∫ x, -Real.log (Mixture.kernel ν ℓ x) ∂μ

/-- The normalized Gibbs density relative to the reproduction distribution. -/
def gibbsRatio (ν : Measure E) (ℓ : ℝ) (x q : E) : ℝ :=
  Real.exp (-‖x-q‖^2/(2*ℓ)) / Mixture.kernel ν ℓ x

def gibbsDensity (ν : Measure E) (ℓ : ℝ) (x q : E) : ℝ≥0∞ :=
  ENNReal.ofReal (gibbsRatio ν ℓ x q)

variable {ν : Measure E} [IsProbabilityMeasure ν]

theorem gibbsRatio_measurable (ℓ : ℝ) : Measurable (Function.uncurry (gibbsRatio ν ℓ)) := by
  apply Measurable.div
  · fun_prop
  · exact (Mixture.kernel_measurable ℓ).comp measurable_fst

theorem gibbsDensity_measurable (ℓ : ℝ) : Measurable (Function.uncurry (gibbsDensity ν ℓ)) :=
  ENNReal.measurable_ofReal.comp (gibbsRatio_measurable ℓ)

theorem gibbsRatio_nonneg {ℓ : ℝ} (hℓ : 0 < ℓ) (x q : E) : 0 ≤ gibbsRatio ν ℓ x q :=
  div_nonneg (Real.exp_pos _).le (Mixture.kernel_pos hℓ x).le

theorem gibbsRatio_integrable {ℓ : ℝ} (hℓ : 0 < ℓ) (x : E) :
    Integrable (fun q => gibbsRatio ν ℓ x q) ν :=
  (Mixture.exp_integrand_integrable hℓ x).div_const _

theorem integral_gibbsRatio {ℓ : ℝ} (hℓ : 0 < ℓ) (x : E) :
    (∫ q, gibbsRatio ν ℓ x q ∂ν) = 1 := by
  unfold gibbsRatio
  rw [integral_div]
  exact div_self (Mixture.kernel_pos hℓ x).ne'

theorem lintegral_gibbsDensity {ℓ : ℝ} (hℓ : 0 < ℓ) (x : E) :
    (∫⁻ q, gibbsDensity ν ℓ x q ∂ν) = 1 := by
  unfold gibbsDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (gibbsRatio_integrable hℓ x)
    (ae_of_all _ (gibbsRatio_nonneg hℓ x)), integral_gibbsRatio hℓ x]
  simp

/-- The Gibbs transition from source sample to reproduction center. -/
def gibbsKernel (ν : Measure E) [IsProbabilityMeasure ν] (ℓ : ℝ) : Kernel E E :=
  (Kernel.const E ν).withDensity (gibbsDensity ν ℓ)

theorem gibbsKernel_apply (ℓ : ℝ) (x : E) :
    gibbsKernel ν ℓ x = ν.withDensity (gibbsDensity ν ℓ x) := by
  rw [gibbsKernel, Kernel.withDensity_apply _ (gibbsDensity_measurable ℓ), Kernel.const_apply]

/-- Every Gibbs kernel section is a probability measure, by direct normalization. -/
theorem gibbsKernel_markov {ℓ : ℝ} (hℓ : 0 < ℓ) : IsMarkovKernel (gibbsKernel ν ℓ) := by
  constructor
  intro x
  constructor
  rw [gibbsKernel_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_gibbsDensity hℓ]

/-- The actual joint probability measure of source and Gibbs reproduction. -/
def gibbsJoint (μ ν : Measure E) [IsProbabilityMeasure ν] (ℓ : ℝ) : Measure (E × E) :=
  μ.compProd (gibbsKernel ν ℓ)

variable {μ : Measure E} [IsProbabilityMeasure μ]

theorem gibbsJoint_prob {ℓ : ℝ} (hℓ : 0 < ℓ) : IsProbabilityMeasure (gibbsJoint μ ν ℓ) := by
  letI := gibbsKernel_markov (ν := ν) hℓ
  unfold gibbsJoint
  infer_instance

theorem gibbsJoint_fst {ℓ : ℝ} (hℓ : 0 < ℓ) : (gibbsJoint μ ν ℓ).fst = μ := by
  letI := gibbsKernel_markov (ν := ν) hℓ
  exact Measure.fst_compProd _ _

theorem gibbsJoint_eq_withDensity {ℓ : ℝ} (hℓ : 0 < ℓ) :
    gibbsJoint μ ν ℓ = (μ.prod ν).withDensity (Function.uncurry (gibbsDensity ν ℓ)) := by
  letI := gibbsKernel_markov (ν := ν) hℓ
  unfold gibbsJoint
  change μ.compProd ((Kernel.const E ν).withDensity (gibbsDensity ν ℓ)) = _
  letI : IsSFiniteKernel ((Kernel.const E ν).withDensity (gibbsDensity ν ℓ)) := by
    change IsSFiniteKernel (gibbsKernel ν ℓ)
    infer_instance
  rw [Measure.compProd_withDensity (gibbsDensity_measurable ℓ), Measure.compProd_const]
  rfl

/-- Every probability measure gives positive mass to some bounded ball.
This is enough for finite log normalization, without requiring a moment
assumption on the reproduction distribution itself. -/
theorem exists_closedBall_mass_pos : ∃ n : ℕ, 0 < ν (Metric.closedBall (0 : E) n) := by
  by_contra! h
  have hn : ∀ n : ℕ, ν (Metric.closedBall (0 : E) n) = 0 :=
    fun n => le_antisymm (h n) bot_le
  have hzero := measure_iUnion_null_iff.mpr hn
  rw [Metric.iUnion_closedBall_nat] at hzero
  simp at hzero

/-- Log-normalization is integrable over any source with finite second
moment, for every probability reproduction distribution, even one with
infinite moments. -/
theorem integrable_negLog_kernel {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hμ : Integrable (fun x : E => ‖x‖^2) μ) :
    Integrable (fun x => -Real.log (Mixture.kernel ν ℓ x)) μ := by
  obtain ⟨n, hn⟩ := exists_closedBall_mass_pos (ν := ν)
  let s : Set E := Metric.closedBall 0 (n : ℝ)
  have hs : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
  let m := ν.real s
  have hm : 0 < m := ENNReal.toReal_pos (ne_of_gt hn) (measure_ne_top _ _)
  have hBound (x : E) : m * Real.exp (-(‖x‖^2+(n:ℝ)^2)/ℓ) ≤ Mixture.kernel ν ℓ x := by
    calc
      _ = ∫ j in s, Real.exp (-(‖x‖^2+(n:ℝ)^2)/ℓ) ∂ν := by
        rw [setIntegral_const]; simp [m, smul_eq_mul]
      _ ≤ ∫ j in s, Real.exp (-‖x-j‖^2/(2*ℓ)) ∂ν := by
        apply setIntegral_mono_on (integrable_const _).integrableOn
          (Mixture.exp_integrand_integrable hℓ x).integrableOn hs
        intro j hj
        have hjn : ‖j‖ ≤ (n:ℝ) := by simpa [s, Metric.mem_closedBall, dist_zero_right] using hj
        have hnorm : ‖x-j‖ ≤ ‖x‖+(n:ℝ) := (norm_sub_le _ _).trans (by linarith)
        have hsq : ‖x-j‖^2 ≤ 2*‖x‖^2 + 2*(n:ℝ)^2 := by
          nlinarith [norm_nonneg (x-j), norm_nonneg x, Nat.cast_nonneg (α:=ℝ) n,
            sq_nonneg (‖x‖-(n:ℝ)), mul_nonneg (sub_nonneg.mpr hnorm)
              (show 0 ≤ ‖x‖+(n:ℝ)+‖x-j‖ by positivity)]
        apply Real.exp_le_exp.mpr
        have hh : -(‖x‖^2+(n:ℝ)^2)/ℓ = -(2*‖x‖^2+2*(n:ℝ)^2)/(2*ℓ) := by ring
        rw [hh]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := setIntegral_le_integral (Mixture.exp_integrand_integrable hℓ x)
        (ae_of_all _ fun _ => (Real.exp_pos _).le)
  apply (((hμ.add (integrable_const ((n:ℝ)^2))).div_const ℓ).sub (integrable_const (Real.log m))).mono'
  · exact (Real.measurable_log.comp (Mixture.kernel_measurable ℓ)).neg.aestronglyMeasurable
  · exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Mixture.negLog_kernel_nonneg hℓ x)]
      have hh := (Real.log_le_log_iff (mul_pos hm (Real.exp_pos _)) (Mixture.kernel_pos hℓ x)).2 (hBound x)
      rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp] at hh
      rw [neg_div] at hh
      change -Real.log (Mixture.kernel ν ℓ x) ≤ (‖x‖^2+(n:ℝ)^2)/ℓ - Real.log m
      linarith

/-- Perturb the reproducer toward one deterministic center. -/
def perturb (ν : Measure E) (ε : ℝ) (q : E) : Measure E :=
  ENNReal.ofReal (1-ε) • ν + ENNReal.ofReal ε • Measure.dirac q

theorem perturb_prob {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (q : E) :
    IsProbabilityMeasure (perturb ν ε q) := by
  constructor
  unfold perturb
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
    Measure.dirac_apply_of_mem (mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε') hε]
  simp

theorem kernel_perturb {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (x q : E) :
    Mixture.kernel (perturb ν ε q) ℓ x =
      (1-ε) * Mixture.kernel ν ℓ x + ε * Real.exp (-‖x-q‖^2/(2*ℓ)) := by
  unfold Mixture.kernel perturb
  have h := Mixture.exp_integrand_integrable (ν := ν) hℓ x
  have hd : Integrable (fun j : E => Real.exp (-‖x-j‖^2/(2*ℓ))) (Measure.dirac q) :=
    Mixture.exp_integrand_integrable (ν := Measure.dirac q) hℓ x
  rw [integral_add_measure (h.smul_measure ENNReal.ofReal_ne_top) (hd.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hε'), ENNReal.toReal_ofReal hε, smul_eq_mul]

theorem kernel_perturb_factor {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (x q : E) :
    Mixture.kernel (perturb ν ε q) ℓ x =
      Mixture.kernel ν ℓ x * (1+ε*(gibbsRatio ν ℓ x q-1)) := by
  rw [kernel_perturb hℓ hε hε']
  unfold gibbsRatio
  field_simp [ne_of_gt (Mixture.kernel_pos hℓ x)]
  ring

theorem log_perturb_factor {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) (hε' : ε < 1) (x q : E) :
    Real.log (1+ε*(gibbsRatio ν ℓ x q-1)) =
      Real.log (Mixture.kernel (perturb ν ε q) ℓ x) - Real.log (Mixture.kernel ν ℓ x) := by
  have hPos : 0 < 1+ε*(gibbsRatio ν ℓ x q-1) := by
    nlinarith [mul_nonneg hε.le (gibbsRatio_nonneg (ν:=ν) hℓ x q)]
  rw [kernel_perturb_factor hℓ hε.le hε'.le,
    Real.log_mul (Mixture.kernel_pos hℓ x).ne' hPos.ne']
  ring

/-- A global minimizer of the normalization objective satisfies the
first-variation inequality (6), with all required log integrability and
measurability proved from the finite source moment. In fact only the
perturbations toward a point mass are used. -/
theorem firstVariation_of_minimizer {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hμ : Integrable (fun x : E => ‖x‖^2) μ)
    (hmin : ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ q : E,
      normalizationObjective μ ν ℓ ≤ normalizationObjective μ (perturb ν ε q) ℓ)
    (q : E) : (∫⁻ x, gibbsDensity ν ℓ x q ∂μ) ≤ 1 := by
  let r : E → ℝ := fun x => gibbsRatio ν ℓ x q
  have hr : Measurable r := by
    unfold r gibbsRatio
    exact Measurable.div (by fun_prop) (Mixture.kernel_measurable (ν:=ν) ℓ)
  have hInt (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
      Integrable (fun x => Real.log (1+ε*(r x-1))) μ := by
    letI := perturb_prob (ν := ν) hε.le hε'.le q
    have h1 : Integrable (fun x => Real.log (Mixture.kernel (perturb ν ε q) ℓ x)) μ := by
      exact ((integrable_negLog_kernel (ν := perturb ν ε q) hℓ hμ).neg).congr (ae_of_all _ fun x => neg_neg _)
    have h2 : Integrable (fun x => Real.log (Mixture.kernel ν ℓ x)) μ := by
      exact ((integrable_negLog_kernel (ν := ν) hℓ hμ).neg).congr (ae_of_all _ fun x => neg_neg _)
    exact (h1.sub h2).congr (ae_of_all _ fun x => (log_perturb_factor (ν:=ν) hℓ hε hε' x q).symm)
  have hOpt (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
      (∫ x, Real.log (1+ε*(r x-1)) ∂μ) ≤ 0 := by
    letI := perturb_prob (ν := ν) hε.le hε'.le q
    have h1 : Integrable (fun x => Real.log (Mixture.kernel (perturb ν ε q) ℓ x)) μ := by
      exact ((integrable_negLog_kernel (ν := perturb ν ε q) hℓ hμ).neg).congr (ae_of_all _ fun x => neg_neg _)
    have h2 : Integrable (fun x => Real.log (Mixture.kernel ν ℓ x)) μ := by
      exact ((integrable_negLog_kernel (ν := ν) hℓ hμ).neg).congr (ae_of_all _ fun x => neg_neg _)
    rw [integral_congr_ae (ae_of_all _ (fun x => log_perturb_factor (ν:=ν) hℓ hε hε' x q)),
      integral_sub h1 h2]
    have hh := hmin ε hε hε' q
    unfold normalizationObjective at hh
    rw [integral_neg, integral_neg] at hh
    linarith
  exact Posterior.firstVariation μ r hr (fun x => gibbsRatio_nonneg (ν:=ν) hℓ x q) hInt hOpt

/-- The reversed, initially unnormalized transition relative to the source. -/
def reverseRaw (μ ν : Measure E) [IsProbabilityMeasure μ] (ℓ : ℝ) : Kernel E E :=
  (Kernel.const E μ).withDensity (fun q x => gibbsDensity ν ℓ x q)

theorem reverseRaw_measurable (ℓ : ℝ) :
    Measurable (Function.uncurry (fun q x => gibbsDensity ν ℓ x q)) := by
  change Measurable (fun p : E × E => ENNReal.ofReal
    (Real.exp (-‖p.2-p.1‖^2/(2*ℓ)) / Mixture.kernel ν ℓ p.2))
  apply ENNReal.measurable_ofReal.comp
  exact Measurable.div (by fun_prop) ((Mixture.kernel_measurable (ν:=ν) ℓ).comp measurable_snd)

theorem reverseRaw_apply (ℓ : ℝ) (q : E) :
    reverseRaw μ ν ℓ q = μ.withDensity (fun x => gibbsDensity ν ℓ x q) := by
  rw [reverseRaw, Kernel.withDensity_apply _ (reverseRaw_measurable ℓ), Kernel.const_apply]

theorem reverseRaw_mass_le {ℓ : ℝ}
    (hfirst : ∀ q : E, (∫⁻ x, gibbsDensity ν ℓ x q ∂μ) ≤ 1) (q : E) :
    reverseRaw μ ν ℓ q univ ≤ 1 := by
  rw [reverseRaw_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact hfirst q

theorem reverseRaw_finite {ℓ : ℝ}
    (hfirst : ∀ q : E, (∫⁻ x, gibbsDensity ν ℓ x q ∂μ) ≤ 1) :
    IsFiniteKernel (reverseRaw μ ν ℓ) := by
  exact ⟨⟨1, by simp, reverseRaw_mass_le hfirst⟩⟩

/-- Bayes's formula before normalization in the reverse direction. -/
theorem reverseRaw_compProd {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hfirst : ∀ q : E, (∫⁻ x, gibbsDensity ν ℓ x q ∂μ) ≤ 1) :
    ν.compProd (reverseRaw μ ν ℓ) = (gibbsJoint μ ν ℓ).map Prod.swap := by
  letI := reverseRaw_finite hfirst
  letI : IsSFiniteKernel ((Kernel.const E μ).withDensity (fun q x => gibbsDensity ν ℓ x q)) := by
    change IsSFiniteKernel (reverseRaw μ ν ℓ); infer_instance
  unfold reverseRaw
  rw [Measure.compProd_withDensity (reverseRaw_measurable (ν:=ν) ℓ), Measure.compProd_const,
    gibbsJoint_eq_withDensity hℓ]
  ext s hs
  rw [Measure.map_apply measurable_swap hs, withDensity_apply _ (measurable_swap hs),
    withDensity_apply _ hs, ← Measure.prod_swap (μ:=μ) (ν:=ν),
    setLIntegral_map (f:=fun p : E × E => gibbsDensity ν ℓ p.2 p.1) hs
      (reverseRaw_measurable (ν:=ν) ℓ) measurable_swap]
  rfl

/-- The first variation gives reproduction-marginal self-consistency:
all reversed masses are at most one; their average is one because the
forward Gibbs transition is normalized. -/
theorem gibbsJoint_snd_eq {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hfirst : ∀ q : E, (∫⁻ x, gibbsDensity ν ℓ x q ∂μ) ≤ 1) :
    (gibbsJoint μ ν ℓ).snd = ν := by
  letI := gibbsJoint_prob (μ:=μ) (ν:=ν) hℓ
  letI := reverseRaw_finite hfirst
  apply Measure.eq_of_le_of_isProbabilityMeasure
  rw [← Measure.fst_map_swap, ← reverseRaw_compProd hℓ hfirst]
  refine Measure.le_iff.mpr ?_
  intro s hs
  rw [Measure.fst_apply hs, show Prod.fst ⁻¹' s = s ×ˢ (univ : Set E) by ext p; simp,
    Measure.compProd_apply_prod hs MeasurableSet.univ]
  calc
    _ ≤ ∫⁻ q in s, (1 : ℝ≥0∞) ∂ν := lintegral_mono (reverseRaw_mass_le hfirst)
    _ = _ := by simp

/-- A genuine Markov posterior for the reversed Gibbs joint, with the
Bayes density holding on one full-measure set of reproduction centers.
The use of a full-measure set before choosing the MGF direction avoids
any intersection of uncountably many exceptional sets. -/
theorem exists_reverseKernel [StandardBorelSpace E]
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hfirst : ∀ q : E, (∫⁻ x, gibbsDensity ν ℓ x q ∂μ) ≤ 1) :
    ∃ κ : Kernel E E, IsMarkovKernel κ ∧
      ν.compProd κ = (gibbsJoint μ ν ℓ).map Prod.swap ∧
      (∀ᵐ q ∂ν, κ q = μ.withDensity (fun x => gibbsDensity ν ℓ x q)) := by
  letI := gibbsJoint_prob (μ:=μ) (ν:=ν) hℓ
  let P := (gibbsJoint μ ν ℓ).map Prod.swap
  letI : IsFiniteMeasure P := by unfold P; infer_instance
  let κ := P.condKernel
  letI : IsMarkovKernel κ := by unfold κ; infer_instance
  have hPfst : P.fst = ν := by
    dsimp [P]
    rw [Measure.fst_map_swap, gibbsJoint_snd_eq hℓ hfirst]
  have hDis := P.disintegrate κ
  rw [hPfst] at hDis
  have hRaw := reverseRaw_compProd hℓ hfirst
  letI := reverseRaw_finite hfirst
  have hAE := Kernel.ae_eq_of_compProd_eq (hDis.trans hRaw.symm)
  refine ⟨κ, inferInstance, hDis, ?_⟩
  filter_upwards [hAE] with q hq
  rw [hq, reverseRaw_apply]

/-- From optimality to a Markov reproduction and its genuine reversed
conditional distribution. The directional MGF bound is uniform in the
choice of direction on one common full-measure set. -/
theorem exists_subgaussian_reverseKernel [StandardBorelSpace E]
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hμ : Integrable (fun x : E => ‖x‖^2) μ)
    (hmin : ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ q : E,
      normalizationObjective μ ν ℓ ≤ normalizationObjective μ (perturb ν ε q) ℓ) :
    ∃ κ : Kernel E E, IsMarkovKernel κ ∧
      ν.compProd κ = (gibbsJoint μ ν ℓ).map Prod.swap ∧
      (∀ᵐ q ∂ν, ∀ t : E, (∫⁻ x, ENNReal.ofReal (Real.exp ⟪t,x-q⟫) ∂κ q) ≤
        ENNReal.ofReal (Real.exp (ℓ * ‖t‖^2/2))) := by
  have hfirst := firstVariation_of_minimizer hℓ hμ hmin
  obtain ⟨κ, hκ, hjoint, hAE⟩ := exists_reverseKernel hℓ hfirst
  refine ⟨κ,hκ,hjoint,?_⟩
  filter_upwards [hAE] with q hq
  intro t
  rw [hq, lintegral_withDensity_eq_lintegral_mul]
  · refine le_trans (le_of_eq ?_) (Mixture.tilted_mgf_le μ ℓ hℓ hfirst q t)
    apply lintegral_congr
    intro x
    rw [Pi.mul_apply, gibbsDensity, ← ENNReal.ofReal_mul (gibbsRatio_nonneg (ν:=ν) hℓ x q),
      mul_comm (gibbsRatio ν ℓ x q)]
    rfl
  · exact (reverseRaw_measurable (ν:=ν) ℓ).of_uncurry_left
  · fun_prop

end GaussianZ.V11.Reproduction
