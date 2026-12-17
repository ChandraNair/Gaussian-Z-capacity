import GaussianZ.V11.Model
import GaussianZ.V11.Mixture
import GaussianZ.V11.LogMixture
import GaussianZ.V11.RelativeEntropy
import GaussianZ.V11.Entropy
import GaussianZ.V11.VectorEntropy
import GaussianZ.V11.ChannelInformation
import GaussianZ.V11.ReproductionBridge
import GaussianZ.V11.Parameters
import GaussianZ.V11.ExactPosteriorParameters
import Mathlib.Tactic

/-!
# Posterior information comparisons

Measure-theoretic forms of the inequalities (7) and (8), keeping the
conditional KL divergences genuinely finite where real-valued arithmetic
is used.
-/

noncomputable section
set_option maxHeartbeats 600000
open MeasureTheory ProbabilityTheory InformationTheory
open GaussianZ.V11.RelativeEntropy
open scoped ENNReal RealInnerProductSpace

namespace GaussianZ.V11.PosteriorComparison

/-- KL chain rule for three probability measures, with the same numerator
and a change in the reference measure. Finiteness of the new KL follows from
integrability of the log-likelihood ratio of the two reference measures. -/
theorem change_reference_real {X : Type*} [MeasurableSpace X]
    (P Q M : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure M]
    (hPQ : klDiv P Q ≠ ⊤) (hQM : Q ≪ M)
    (hRatio : Integrable (llr Q M) P) :
    klDiv P M ≠ ⊤ ∧
      (klDiv P M).toReal = (klDiv P Q).toReal + ∫ y, llr Q M y ∂P := by
  obtain ⟨hAC, hInt⟩ := klDiv_ne_top_iff.mp hPQ
  have hAE := Entropy.llr_chain P Q M hAC hQM
  have hInt' : Integrable (llr P M) P := (hInt.add hRatio).congr hAE.symm
  refine ⟨klDiv_ne_top (hAC.trans hQM) hInt', ?_⟩
  rw [toReal_klDiv_of_measure_eq (hAC.trans hQM) (by simp),
    toReal_klDiv_of_measure_eq hAC (by simp), integral_congr_ae hAE]
  exact integral_add hInt hRatio

variable {n : ℕ}

/-- The log ratio of a Gaussian kernel at q to the mixture of that kernel over
reproduction centers. The Gaussian constants cancel. -/
def logRatio (ν : Measure (Block n)) (C : ℝ) (q y : Block n) : ℝ :=
  -Real.log (∫ j, Real.exp (LogMixture.exponent q C y j) ∂ν)

/-- (8) assuming the density-ratio identity for the reference kernel and its
mixture. This proves the conditional Jensen, KL-change-of-reference, and
mutual-information comparisons with actual measures. The density-ratio
identity will be discharged for Gaussian measures by their explicit density. -/
theorem information_le_mixtureBound_of_ratio
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (κ η : Kernel (Block n) (Block n)) [IsMarkovKernel κ] [IsMarkovKernel η]
    (M : Measure (Block n)) [IsProbabilityMeasure M]
    (C : ℝ) (hC : 0 < C)
    (hν1 : Integrable (fun j => j) ν)
    (hν2 : HasFiniteSecondMoment ν)
    (hMean : ∀ᵐ q ∂ν, Integrable (fun y => y) (κ q) ∧ mean (κ q) = q)
    (hCost : ∀ᵐ q ∂ν, Integrable (fun y => ‖y-q‖^2) (κ q))
    (hηM : ∀ᵐ q ∂ν, η q ≪ M)
    (hRatio : ∀ᵐ q ∂ν, llr (η q) M =ᵐ[κ q] logRatio ν C q)
    (hD2 : klDiv (ν.compProd κ) (ν.compProd η) ≠ ⊤) :
    mutualInformation (ν.compProd κ) ≠ ⊤ ∧
      (mutualInformation (ν.compProd κ)).toReal -
        (∫ q, (klDiv (κ q) (η q)).toReal ∂ν) ≤ B_w C ν := by
  have hν2' : Integrable (fun j => ‖j‖^2) ν := hν2
  let m := mean ν
  have hm1 : Integrable (fun j => j-m) ν := hν1.sub (integrable_const _)
  have hmMean : (∫ j, j-m ∂ν) = 0 := by
    rw [integral_sub hν1 (integrable_const _)]
    simp [m, mean]
  have hνsq (q : Block n) : Integrable (fun j => ‖q-j‖^2) ν := by
    apply Mixture.distortion_integrable (m := 0)
    · simpa using hν1
    · simpa using hν2'
  have hm2 : Integrable (fun j => ‖j-m‖^2) ν := by
    exact (hνsq m).congr (Filter.Eventually.of_forall fun j => by change ‖m-j‖^2 = ‖j-m‖^2; rw [norm_sub_rev])
  have hBInt := Mixture.negLog_integrable hC m hm1 hmMean hm2
  have hBNonneg : ∀ q : Block n, 0 ≤ -Real.log (Mixture.kernel ν C q) :=
    Mixture.negLog_kernel_nonneg hC
  let ηM : Kernel (Block n) (Block n) := Kernel.const _ M
  have hD2_lint : (∫⁻ q, klDiv (κ q) (η q) ∂ν) ≠ ⊤ := by
    rwa [← klDiv_compProd_same_left_eq_lintegral κ η ν]
  have hD2ae := ae_lt_top (measurable_klDiv_kernel κ η) hD2_lint
  have hPoint : ∀ᵐ q ∂ν, klDiv (κ q) M ≠ ⊤ ∧
      (klDiv (κ q) M).toReal ≤ (klDiv (κ q) (η q)).toReal -
        Real.log (Mixture.kernel ν C q) := by
    filter_upwards [hD2ae, hMean, hCost, hηM, hRatio] with q hFin hMeanq hCostq hQM hRq
    have hνq1 : Integrable (fun j => q-j) ν := (integrable_const _).sub hν1
    have hLog : Integrable (logRatio ν C q) (κ q) :=
      LogMixture.log_mixture_integrable hC q hνq1 (hνsq q) hCostq
    obtain ⟨hF, hEq⟩ := change_reference_real (κ q) (η q) M hFin.ne hQM
      (hLog.congr hRq.symm)
    have hJ := LogMixture.expected_negative_log_mixture_le
      (νE := ν) hC q hMeanq.1 hMeanq.2 hLog
    have hJ' : (∫ y, logRatio ν C q y ∂κ q) ≤
        -Real.log (Mixture.kernel ν C q) := by
      simpa [logRatio, LogMixture.exponent, Mixture.kernel] using hJ
    refine ⟨hF, ?_⟩
    rw [hEq, integral_congr_ae hRq]
    linarith
  have hPointExt : ∀ᵐ q ∂ν,
      klDiv (κ q) (ηM q) ≤
        klDiv (κ q) (η q) + ENNReal.ofReal (-Real.log (Mixture.kernel ν C q)) := by
    filter_upwards [hPoint, hD2ae] with q hq hFin
    change klDiv (κ q) M ≤ _
    have hq' : ENNReal.ofReal ((klDiv (κ q) M).toReal) ≤
        ENNReal.ofReal ((klDiv (κ q) (η q)).toReal + -Real.log (Mixture.kernel ν C q)) :=
      ENNReal.ofReal_le_ofReal (by linarith [hq.2])
    rwa [ENNReal.ofReal_toReal hq.1, ENNReal.ofReal_add ENNReal.toReal_nonneg (hBNonneg q),
      ENNReal.ofReal_toReal hFin.ne] at hq'
  have hLintBound : (∫⁻ q, klDiv (κ q) (ηM q) ∂ν) ≤
      (∫⁻ q, klDiv (κ q) (η q) ∂ν) + ENNReal.ofReal (Mixture.B ν C) := by
    calc
      _ ≤ ∫⁻ q, (klDiv (κ q) (η q) + ENNReal.ofReal (-Real.log (Mixture.kernel ν C q))) ∂ν :=
        lintegral_mono_ae hPointExt
      _ = _ := by
        rw [lintegral_add_left (measurable_klDiv_kernel κ η),
          ← ofReal_integral_eq_lintegral_ofReal hBInt (ae_of_all _ hBNonneg)]
        rfl
  have hM_lint : (∫⁻ q, klDiv (κ q) (ηM q) ∂ν) ≠ ⊤ :=
    (lt_of_le_of_lt hLintBound (ENNReal.add_lt_top.mpr ⟨hD2_lint.lt_top, ENNReal.ofReal_lt_top⟩)).ne
  have hJ := klDiv_compProd_same_left_eq_lintegral κ ηM ν
  have hMFin : klDiv (ν.compProd κ) (ν.prod M) ≠ ⊤ := by
    have hJ' := hJ
    rw [show ηM = Kernel.const _ M by rfl, Measure.compProd_const] at hJ'
    rwa [hJ']
  have hJointChain := klDiv_joint_prod_marginal (ν.compProd κ) M
  rw [Measure.fst_compProd] at hJointChain
  have hMI_le : mutualInformation (ν.compProd κ) ≤ klDiv (ν.compProd κ) (ν.prod M) := by
    rw [hJointChain]
    change klDiv (ν.compProd κ) (((ν.compProd κ).fst).prod ((ν.compProd κ).snd)) ≤ _
    rw [Measure.fst_compProd]
    exact le_self_add
  have hMIBound := ENNReal.toReal_mono hMFin hMI_le
  have hMFin' : klDiv (ν.compProd κ) (ν.compProd ηM) ≠ ⊤ := by
    rwa [hJ]
  have hMReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hD2_lint, ENNReal.ofReal_ne_top⟩) hLintBound
  rw [ENNReal.toReal_add hD2_lint ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (Mixture.B_nonneg hC)]
    at hMReal
  have hDr := klDiv_compProd_same_left_eq_integral_real κ η ν hD2
  have hMr := klDiv_compProd_same_left_eq_integral_real κ ηM ν hMFin'
  rw [← hJ, ← klDiv_compProd_same_left_eq_lintegral κ η ν, hDr] at hMReal
  have hMIBound' : (mutualInformation (ν.compProd κ)).toReal ≤
      (klDiv (ν.compProd κ) (ν.compProd ηM)).toReal := by
    simpa [ηM, Measure.compProd_const] using hMIBound
  refine ⟨ne_top_of_le_ne_top hMFin hMI_le, ?_⟩
  have hB_eq : Mixture.B ν C = B_w C ν := by
    unfold Mixture.B B_w Mixture.kernel
    rw [integral_neg]
  rw [hB_eq] at hMReal
  linarith

/-- Standard prefactor in the n-dimensional isotropic Gaussian density. -/
def densityPrefactor (n : ℕ) (C : ℝ) : ℝ :=
  Real.exp (-(n : ℝ) * Real.log (2*Real.pi*C)/2)

/-- Explicit density of the isotropic Gaussian with mean q and covariance C I. -/
def normalDensity (C : ℝ) (q y : Block n) : ℝ :=
  Real.exp (-(n : ℝ) * Real.log (2*Real.pi*C)/2 - ‖y-q‖^2/(2*C))

lemma normalDensity_eq_mul (C : ℝ) (q y : Block n) :
    normalDensity C q y = densityPrefactor n C * Real.exp (-‖y-q‖^2/(2*C)) := by
  simp only [normalDensity, densityPrefactor, ← neg_div, sub_eq_add_neg, Real.exp_add]

/-- Density of the Gaussian mixture, obtained by Tonelli, not an additional
assumption about mixtures. The explicit Gaussian density hypothesis is the
standard formula for the component reference distributions. -/
theorem normalMixture_eq_withDensity
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (η : Kernel (Block n) (Block n)) [IsMarkovKernel η]
    (C : ℝ) (hC : 0 < C)
    (hη : ∀ q, η q = volume.withDensity (fun y => ENNReal.ofReal (normalDensity C q y))) :
    ν.bind (⇑η) = volume.withDensity (fun y =>
      ENNReal.ofReal (densityPrefactor n C * Mixture.kernel ν C y)) := by
  ext s hs
  rw [Measure.bind_apply hs η.measurable.aemeasurable, withDensity_apply _ hs]
  simp_rw [hη, withDensity_apply _ hs, ← lintegral_indicator hs]
  let f : Block n → Block n → ℝ≥0∞ :=
    fun q y => s.indicator (fun t => ENNReal.ofReal (normalDensity C q t)) y
  have hMeas : Measurable (Function.uncurry f) := by
    change Measurable (fun p : Block n × Block n =>
      s.indicator (fun t => ENNReal.ofReal (normalDensity C p.1 t)) p.2)
    have heq : (fun p : Block n × Block n =>
      s.indicator (fun t => ENNReal.ofReal (normalDensity C p.1 t)) p.2) =
      (Prod.snd ⁻¹' s).indicator (fun p => ENNReal.ofReal (normalDensity C p.1 p.2)) := by
      funext p
      by_cases h : p.2 ∈ s <;> simp [Set.indicator, h]
    rw [heq]
    exact Measurable.indicator
      (by unfold normalDensity; fun_prop) (measurable_snd hs)
  change (∫⁻ q, ∫⁻ y, f q y ∂volume ∂ν) = _
  rw [lintegral_lintegral_swap hMeas.aemeasurable]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ s
  · simp only [f, Set.indicator_of_mem hy]
    simp_rw [normalDensity_eq_mul, ENNReal.ofReal_mul (show 0 ≤ densityPrefactor n C by unfold densityPrefactor; positivity)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [← ofReal_integral_eq_lintegral_ofReal (Mixture.exp_integrand_integrable hC y)
      (ae_of_all _ (fun _ => (Real.exp_pos _).le))]
    rfl
  · simp [f, Set.indicator_of_notMem hy]

/-- Completion-of-square identity used to identify the logarithm of the
mixture-density ratio. -/
lemma logRatio_eq (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (C : ℝ) (hC : 0 < C) (q y : Block n) :
    logRatio ν C q y = -‖y-q‖^2/(2*C) - Real.log (Mixture.kernel ν C y) := by
  have heq : (∫ j, Real.exp (LogMixture.exponent q C y j) ∂ν) =
      Real.exp (‖y-q‖^2/(2*C)) * Mixture.kernel ν C y := by
    calc
      _ = ∫ j, Real.exp (‖y-q‖^2/(2*C)) * Real.exp (-‖y-j‖^2/(2*C)) ∂ν := by
        apply integral_congr_ae
        filter_upwards with j
        rw [← Real.exp_add]
        congr 1
        unfold LogMixture.exponent
        have h : y-j = (y-q)+(q-j) := by abel
        rw [h, norm_add_sq_real]
        ring
      _ = _ := by rw [integral_const_mul]; rfl
  unfold logRatio
  rw [heq, Real.log_mul (Real.exp_pos _).ne' (Mixture.kernel_pos hC y).ne', Real.log_exp]
  ring

/-- The Gaussian component is absolutely continuous with respect to its
mixture, and their log-likelihood ratio is the explicit log-mixture ratio. -/
theorem normalMixture_ratio
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (η : Kernel (Block n) (Block n)) [IsMarkovKernel η]
    (C : ℝ) (hC : 0 < C)
    (hη : ∀ q, η q = volume.withDensity (fun y => ENNReal.ofReal (normalDensity C q y)))
    (q : Block n) :
    let M := ν.bind (⇑η)
    η q ≪ M ∧ llr (η q) M =ᵐ[η q] logRatio ν C q := by
  dsimp only
  let M := ν.bind (⇑η)
  have hM := normalMixture_eq_withDensity ν η C hC hη
  change M = _ at hM
  have hMMeas : Measurable (fun y : Block n =>
      ENNReal.ofReal (densityPrefactor n C * Mixture.kernel ν C y)) := by
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Mixture.kernel_measurable C))
  have hMq : volume ≪ M := by
    rw [hM]
    apply withDensity_absolutelyContinuous' hMMeas.aemeasurable
    exact ae_of_all _ (fun y => by
      apply ne_of_gt
      apply ENNReal.ofReal_pos.2
      exact mul_pos (Real.exp_pos _) (Mixture.kernel_pos hC y))
  have hηv : η q ≪ volume := by rw [hη]; exact withDensity_absolutelyContinuous _ _
  have hMv : M ≪ volume := by rw [hM]; exact withDensity_absolutelyContinuous _ _
  have hηM := hηv.trans hMq
  refine ⟨hηM, ?_⟩
  have hMprob : IsProbabilityMeasure M := by
    constructor
    change (ν.bind ⇑η) Set.univ = 1
    rw [Measure.bind_apply MeasurableSet.univ η.measurable.aemeasurable]
    simp
  have hdη : (η q).rnDeriv volume =ᵐ[volume]
      fun y => ENNReal.ofReal (normalDensity C q y) := by
    rw [hη]
    exact Measure.rnDeriv_withDensity _ (by unfold normalDensity; fun_prop)
  have hdM : M.rnDeriv volume =ᵐ[volume]
      fun y => ENNReal.ofReal (densityPrefactor n C * Mixture.kernel ν C y) := by
    rw [hM]
    exact Measure.rnDeriv_withDensity _ hMMeas
  filter_upwards [Entropy.llr_chain (η q) M volume hηM hMv,
    hηv.ae_le hdη, hηv.ae_le hdM] with y hchain h1 h2
  change llr (η q) volume y = llr (η q) M y + llr M volume y at hchain
  unfold llr at hchain
  rw [h1, h2] at hchain
  unfold normalDensity densityPrefactor at hchain
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (Mixture.kernel_pos hC y).le),
    Real.log_exp,
    Real.log_mul (Real.exp_pos _).ne' (Mixture.kernel_pos hC y).ne',
    Real.log_exp] at hchain
  change llr (η q) M y = logRatio ν C q y
  rw [logRatio_eq ν C hC]
  unfold llr
  linear_combination -hchain

/-- Measure-theoretic comparison (8) for a Gaussian reference kernel,
stated using its explicit density formula. All the relevant trial and
reproduction moments and finite joint component divergence are explicit. -/
theorem information_le_mixtureBound
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (κ η : Kernel (Block n) (Block n)) [IsMarkovKernel κ] [IsMarkovKernel η]
    (C : ℝ) (hC : 0 < C)
    (hη : ∀ q, η q = volume.withDensity (fun y => ENNReal.ofReal (normalDensity C q y)))
    (hν1 : Integrable (fun j => j) ν) (hν2 : HasFiniteSecondMoment ν)
    (hMean : ∀ᵐ q ∂ν, Integrable (fun y => y) (κ q) ∧ mean (κ q) = q)
    (hCost : ∀ᵐ q ∂ν, Integrable (fun y => ‖y-q‖^2) (κ q))
    (hD2 : klDiv (ν.compProd κ) (ν.compProd η) ≠ ⊤) :
    mutualInformation (ν.compProd κ) ≠ ⊤ ∧
      (mutualInformation (ν.compProd κ)).toReal -
        (∫ q, (klDiv (κ q) (η q)).toReal ∂ν) ≤ B_w C ν := by
  let M := ν.bind (⇑η)
  have hMprob : IsProbabilityMeasure M := by
    constructor
    change (ν.bind ⇑η) Set.univ = 1
    rw [Measure.bind_apply MeasurableSet.univ η.measurable.aemeasurable]
    simp
  have hηM : ∀ᵐ q ∂ν, η q ≪ M :=
    ae_of_all _ (fun q => (normalMixture_ratio ν η C hC hη q).1)
  have hFin := ae_lt_top (measurable_klDiv_kernel κ η)
    (show (∫⁻ q, klDiv (κ q) (η q) ∂ν) ≠ ⊤ by
      rwa [← klDiv_compProd_same_left_eq_lintegral κ η ν])
  have hRatio : ∀ᵐ q ∂ν, llr (η q) M =ᵐ[κ q] logRatio ν C q := by
    filter_upwards [hFin] with q hq
    have hAC := (klDiv_ne_top_iff.mp hq.ne).1
    exact hAC.ae_le ((normalMixture_ratio ν η C hC hη q).2)
  exact information_le_mixtureBound_of_ratio ν κ η M C hC
    hν1 hν2 hMean hCost hηM hRatio hD2

/-- Isotropic Gaussian reference kernel, constructed from the explicit
Lebesgue density. -/
def normalKernel (n : ℕ) (C : ℝ) : Kernel (Block n) (Block n) :=
  (Kernel.const (Block n) volume).withDensity (fun q y => ENNReal.ofReal (normalDensity C q y))

/-- The kernel agrees pointwise with the actual isotropic Gaussian measure. -/
theorem normalKernel_apply (C : ℝ) (hC : 0 < C) (q : Block n) :
    normalKernel n C q = isotropicGaussian q C := by
  unfold normalKernel
  rw [Kernel.withDensity_apply _ (by unfold normalDensity; fun_prop), Kernel.const_apply]
  exact (isotropicGaussian_eq_withDensity q hC).symm

/-- The Gaussian reference kernel is Markov. -/
theorem normalKernel_markov (C : ℝ) (hC : 0 < C) :
    IsMarkovKernel (normalKernel n C) :=
  ⟨fun q => by rw [normalKernel_apply C hC q]; infer_instance⟩

/-- Equation (8) for the true multivariate Gaussian reference, all
blocklengths. It also establishes that mutual information is finite from
finite expected component KL and the moment conditions. -/
theorem equation8
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (κ : Kernel (Block n) (Block n)) [IsMarkovKernel κ]
    (C : ℝ) (hC : 0 < C)
    (hν1 : Integrable (fun j => j) ν) (hν2 : HasFiniteSecondMoment ν)
    (hMean : ∀ᵐ q ∂ν, Integrable (fun y => y) (κ q) ∧ mean (κ q) = q)
    (hCost : ∀ᵐ q ∂ν, Integrable (fun y => ‖y-q‖^2) (κ q))
    (hD2 : klDiv (ν.compProd κ) (ν.compProd (normalKernel n C)) ≠ ⊤) :
    mutualInformation (ν.compProd κ) ≠ ⊤ ∧
      (mutualInformation (ν.compProd κ)).toReal -
        (∫ q, KLReal (κ q) (isotropicGaussian q C) ∂ν) ≤ B_w C ν := by
  let _ : IsMarkovKernel (normalKernel n C) := normalKernel_markov C hC
  have h := information_le_mixtureBound ν κ (normalKernel n C) C hC
    (fun q => by rw [normalKernel_apply C hC q, isotropicGaussian_eq_withDensity q hC]; rfl)
    hν1 hν2 hMean hCost hD2
  simpa only [KLReal, normalKernel_apply C hC] using h


/-- General quadratic exponent for the interpolation. The two coefficients
u and v control the linear and quadratic terms, respectively. -/
def quadExponent (ℓ u v : ℝ) (q x j : Block n) : ℝ :=
  -v * ‖q-j‖^2/(2*ℓ) - u * ⟪x-q,q-j⟫/ℓ

def expMixture (ν : Measure (Block n)) (ℓ u v : ℝ) (q x : Block n) : ℝ :=
  ∫ j, Real.exp (quadExponent ℓ u v q x j) ∂ν

def negLogMixture (ν : Measure (Block n)) (ℓ u v : ℝ) (q x : Block n) : ℝ :=
  -Real.log (expMixture ν ℓ u v q x)

lemma quadExponent_eq (ℓ u v : ℝ) (hℓ : 0 < ℓ) (hv : 0 < v)
    (q x j : Block n) :
    quadExponent ℓ u v q x j =
      LogMixture.exponent q (ℓ/v) (q + (u/v) • (x-q)) j := by
  unfold quadExponent LogMixture.exponent
  rw [add_sub_cancel_left, real_inner_smul_left]
  field_simp

lemma exp_quadExponent_integrable
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (ℓ u v : ℝ) (hℓ : 0 < ℓ) (hv : 0 < v) (q x : Block n) :
    Integrable (fun j => Real.exp (quadExponent ℓ u v q x j)) ν := by
  simpa only [quadExponent_eq ℓ u v hℓ hv] using
    (LogMixture.integrable_exp_exponent (νE := ν) (C := ℓ/v)
      (div_pos hℓ hv) q (q + (u/v) • (x-q)))

lemma expMixture_pos
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (ℓ u v : ℝ) (hℓ : 0 < ℓ) (hv : 0 < v) (q x : Block n) :
    0 < expMixture ν ℓ u v q x :=
  integral_exp_pos (exp_quadExponent_integrable ν ℓ u v hℓ hv q x)

lemma expMixture_measurable
    (ν : Measure (Block n)) [IsProbabilityMeasure ν] (ℓ u v : ℝ) (q x : Block n) :
    Measurable (fun z => expMixture ν ℓ u v q (x+z)) := by
  unfold expMixture
  have h : Continuous (fun p : Block n × Block n =>
    Real.exp (quadExponent ℓ u v q (x+p.1) p.2)) := by
    unfold quadExponent
    fun_prop
  exact h.measurable.stronglyMeasurable.integral_prod_right'.measurable

/-- Elementary logarithm tangent bound integrated against a probability
measure. It is the Jensen inequality for log in the form needed here. -/
lemma negLog_average_ge_of_integral_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Ω → ℝ) (b : ℝ)
    (hApos : ∀ x, 0 < A x) (hb : 0 < b) (hA : Integrable A P)
    (hLog : Integrable (fun x => -Real.log (A x)) P)
    (hAvg : (∫ x, A x ∂P) ≤ b) :
    -Real.log b ≤ ∫ x, -Real.log (A x) ∂P := by
  have hPoint (x : Ω) : Real.log (A x) ≤ Real.log b + A x/b - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hApos x) hb)
    rw [Real.log_div (hApos x).ne' hb.ne'] at h
    linarith
  have hInt : Integrable (fun x => Real.log b + A x/b - 1) P :=
    ((integrable_const _).add (hA.div_const _)).sub (integrable_const _)
  have hbound := integral_mono (hLog.neg.congr (ae_of_all _ (fun _ => by simp)))
    hInt hPoint
  have hs := integral_sub ((integrable_const (Real.log b)).add (hA.div_const b))
    (integrable_const (1 : ℝ))
  simp only [Pi.add_apply] at hs
  rw [hs, integral_add (integrable_const _) (hA.div_const _), integral_div] at hbound
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hbound
  rw [integral_neg]
  have h : (∫ x, A x ∂P) / b ≤ (1 : ℝ) := (div_le_iff₀ hb).2 (by simpa using hAvg)
  linarith

/-- Averaging the quadratic exponential over a directionally subgaussian
noise changes its quadratic coefficient by at most s*u²/ℓ. -/
lemma exp_quadExponent_average_le
    (P : Measure (Block n)) [IsProbabilityMeasure P]
    (s ℓ u v : ℝ) (hℓ : 0 < ℓ) (hP : DirectionalSubgaussian s P)
    (q x j : Block n) :
    Integrable (fun z => Real.exp (quadExponent ℓ u v q (x+z) j)) P ∧
      (∫ z, Real.exp (quadExponent ℓ u v q (x+z) j) ∂P) ≤
        Real.exp (quadExponent ℓ u (v-s*u^2/ℓ) q x j) := by
  let t : Block n := (-u/ℓ) • (q-j)
  obtain ⟨hint, hbound⟩ := hP t
  have hEq (z : Block n) :
      Real.exp (quadExponent ℓ u v q (x+z) j) =
        Real.exp (quadExponent ℓ u v q x j) * Real.exp ⟪t,z⟫ := by
    rw [← Real.exp_add]
    congr 1
    have hz : x+z-q = (x-q)+z := by abel
    unfold quadExponent t
    rw [hz, inner_add_left, real_inner_smul_left, real_inner_comm (q-j) z]
    ring
  refine ⟨(hint.const_mul _).congr (ae_of_all _ (fun z => (hEq z).symm)), ?_⟩
  calc
    _ = Real.exp (quadExponent ℓ u v q x j) * ∫ z, Real.exp ⟪t,z⟫ ∂P := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ hEq)
    _ ≤ Real.exp (quadExponent ℓ u v q x j) * Real.exp (s * ‖t‖^2 / 2) :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      unfold quadExponent t
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp
      ring

/-- Pointwise posterior interpolation step after averaging independent
subgaussian noise. The log expectation is assumed integrable, while the
exponential-mixture expectation is proved finite by Tonelli and the MGF bound. -/
theorem negLogMixture_average_ge
    (ν P : Measure (Block n)) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (s ℓ u v : ℝ) (hℓ : 0 < ℓ) (hv : 0 < v)
    (hδ : 0 < v-s*u^2/ℓ) (hP : DirectionalSubgaussian s P)
    (q x : Block n)
    (hLog : Integrable (fun z => negLogMixture ν ℓ u v q (x+z)) P) :
    negLogMixture ν ℓ u (v-s*u^2/ℓ) q x ≤
      ∫ z, negLogMixture ν ℓ u v q (x+z) ∂P := by
  let A : Block n → ℝ := fun z => expMixture ν ℓ u v q (x+z)
  let b := expMixture ν ℓ u (v-s*u^2/ℓ) q x
  have hApos (z : Block n) : 0 < A z := expMixture_pos ν ℓ u v hℓ hv q (x+z)
  have hb : 0 < b := expMixture_pos ν ℓ u (v-s*u^2/ℓ) hℓ hδ q x
  have hEnt : (∫⁻ z, ENNReal.ofReal (A z) ∂P) ≤ ENNReal.ofReal b := by
    have hEq (z : Block n) : ENNReal.ofReal (A z) =
        ∫⁻ j, ENNReal.ofReal (Real.exp (quadExponent ℓ u v q (x+z) j)) ∂ν :=
      ofReal_integral_eq_lintegral_ofReal
        (exp_quadExponent_integrable ν ℓ u v hℓ hv q (x+z))
        (ae_of_all _ (fun _ => (Real.exp_pos _).le))
    simp_rw [hEq]
    rw [lintegral_lintegral_swap (show AEMeasurable
      (Function.uncurry (fun z j => ENNReal.ofReal (Real.exp
        (quadExponent ℓ u v q (x+z) j)))) (P.prod ν) from by
        unfold Function.uncurry quadExponent; fun_prop)]
    calc
      _ ≤ ∫⁻ j, ENNReal.ofReal (Real.exp (quadExponent ℓ u (v-s*u^2/ℓ) q x j)) ∂ν := by
        apply lintegral_mono
        intro j
        obtain ⟨hj, hjle⟩ := exp_quadExponent_average_le P s ℓ u v hℓ hP q x j
        change (∫⁻ z, ENNReal.ofReal (Real.exp (quadExponent ℓ u v q (x+z) j)) ∂P) ≤ _
        rw [← ofReal_integral_eq_lintegral_ofReal hj
          (ae_of_all _ (fun _ => (Real.exp_pos _).le))]
        exact ENNReal.ofReal_le_ofReal hjle
      _ = _ := (ofReal_integral_eq_lintegral_ofReal
        (exp_quadExponent_integrable ν ℓ u (v-s*u^2/ℓ) hℓ hδ q x)
        (ae_of_all _ (fun _ => (Real.exp_pos _).le))).symm
  have hA : Integrable A P := (lintegral_ofReal_ne_top_iff_integrable
    (expMixture_measurable ν ℓ u v q x).aestronglyMeasurable
    (ae_of_all _ fun z => (hApos z).le)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEnt)
  rw [← ofReal_integral_eq_lintegral_ofReal hA (ae_of_all _ fun z => (hApos z).le)] at hEnt
  exact negLog_average_ge_of_integral_bound P A b hApos hb hA hLog
    ((ENNReal.ofReal_le_ofReal_iff hb.le).mp hEnt)



lemma logRatio_measurable (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (C : ℝ) (hC : 0 < C) :
    Measurable (fun p : Block n × Block n => logRatio ν C p.1 p.2) := by
  have heq : (fun p : Block n × Block n => logRatio ν C p.1 p.2) =
      fun p => -‖p.2-p.1‖^2/(2*C) - Real.log (Mixture.kernel ν C p.2) := by
    funext p
    exact logRatio_eq ν C hC p.1 p.2
  rw [heq]
  exact (by fun_prop : Measurable (fun p : Block n × Block n => -‖p.2-p.1‖^2/(2*C))).sub
    (Real.measurable_log.comp ((Mixture.kernel_measurable C).comp measurable_snd))

/-- The exponentiated test ratio integrates to one against the product of
the reproduction measure and any observation measure. -/
theorem exp_logRatio_product
    (ν S : Measure (Block n)) [IsProbabilityMeasure ν] [IsProbabilityMeasure S]
    (C : ℝ) (hC : 0 < C) :
    Integrable (fun p => Real.exp (logRatio ν C p.1 p.2)) (ν.prod S) ∧
      (∫ p, Real.exp (logRatio ν C p.1 p.2) ∂ν.prod S) = 1 := by
  have hEq (q y : Block n) : Real.exp (logRatio ν C q y) =
      Real.exp (-‖y-q‖^2/(2*C)) / Mixture.kernel ν C y := by
    rw [logRatio_eq ν C hC, Real.exp_sub, Real.exp_log (Mixture.kernel_pos hC y)]
  have hIntq (y : Block n) : Integrable (fun q => Real.exp (logRatio ν C q y)) ν :=
    ((Mixture.exp_integrand_integrable hC y).div_const _).congr
      (ae_of_all _ fun q => (hEq q y).symm)
  have hEqInt (y : Block n) : (∫ q, Real.exp (logRatio ν C q y) ∂ν) = 1 := by
    rw [integral_congr_ae (ae_of_all _ fun q => hEq q y), integral_div]
    change Mixture.kernel ν C y / Mixture.kernel ν C y = 1
    exact div_self (Mixture.kernel_pos hC y).ne'
  have hMeas : Measurable (fun p : Block n × Block n =>
      Real.exp (logRatio ν C p.1 p.2)) :=
    Real.measurable_exp.comp (logRatio_measurable ν C hC)
  have hLin : (∫⁻ p, ENNReal.ofReal (Real.exp (logRatio ν C p.1 p.2)) ∂ν.prod S) = 1 := by
    have hM : Measurable (fun p : Block n × Block n =>
        ENNReal.ofReal (Real.exp (logRatio ν C p.1 p.2))) :=
      ENNReal.measurable_ofReal.comp hMeas
    rw [lintegral_prod_symm' _ hM]
    have hLin1 (y : Block n) :
        (∫⁻ q, ENNReal.ofReal (Real.exp (logRatio ν C q y)) ∂ν) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hIntq y)
        (ae_of_all _ (fun _ => (Real.exp_pos _).le)), hEqInt y]
      norm_num
    simp_rw [hLin1]
    simp
  have hInt : Integrable (fun p => Real.exp (logRatio ν C p.1 p.2)) (ν.prod S) :=
    (lintegral_ofReal_ne_top_iff_integrable hMeas.aestronglyMeasurable
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).mp (by rw [hLin]; simp)
  refine ⟨hInt, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => (Real.exp_pos _).le)] at hLin
  have h := congrArg ENNReal.toReal hLin
  simpa [ENNReal.toReal_ofReal (integral_nonneg (fun _ => (Real.exp_pos _).le))] using h

/-- The posterior test (9): mutual information bounds the expectation of
the Gaussian-normalized reproduction test. No optimality assumption is
needed for this variational lower bound. -/
theorem mutualInformation_ge_logRatio
    (P : Measure (Block n × Block n)) [IsProbabilityMeasure P]
    (ν : Measure (Block n)) [IsProbabilityMeasure ν] (hν : P.fst = ν)
    (C : ℝ) (hC : 0 < C)
    (hFin : mutualInformation P ≠ ⊤)
    (hLog : Integrable (fun p => logRatio ν C p.1 p.2) P) :
    (∫ p, logRatio ν C p.1 p.2 ∂P) ≤ (mutualInformation P).toReal := by
  have hMI : mutualInformation P = klDiv P (ν.prod P.snd) := by
    change klDiv P (P.fst.prod P.snd) = _
    rw [hν]
  have hFin' : klDiv P (ν.prod P.snd) ≠ ⊤ := by rwa [← hMI]
  obtain ⟨hTest, hNorm⟩ := exp_logRatio_product ν P.snd C hC
  have h := klDiv_variational_lower_bound P (ν.prod P.snd)
    (fun p => logRatio ν C p.1 p.2) hFin' hLog hTest
  rwa [hNorm, Real.log_one, sub_zero, ← hMI] at h

/-- Hölder splitting for the negative log mixture in the posterior
interpolation. -/
theorem negLogMixture_interpolate
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (ℓ θ r u v α : ℝ) (hℓ : 0 < ℓ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hv : 0 < v) (hres : 0 < r-α*r^2)
    (hr : θ+(1-θ)*u = r) (hq : θ+(1-θ)*v = r-α*r^2)
    (q x : Block n) :
    θ * negLogMixture ν ℓ 1 1 q x +
      (1-θ) * negLogMixture ν ℓ u v q x ≤
        negLogMixture ν ℓ r (r-α*r^2) q x := by
  have heq (j : Block n) : θ * quadExponent ℓ 1 1 q x j +
      (1-θ) * quadExponent ℓ u v q x j =
      quadExponent ℓ r (r-α*r^2) q x j := by
    unfold quadExponent
    rw [← hq, ← hr]
    ring
  have hH := LogMixture.log_integral_exp_weighted
    (ν := ν) (quadExponent ℓ 1 1 q x) (quadExponent ℓ u v q x) θ (1-θ)
    hθ0 (sub_nonneg.mpr hθ1) (by ring)
    (exp_quadExponent_integrable ν ℓ 1 1 hℓ (by norm_num) q x)
    (exp_quadExponent_integrable ν ℓ u v hℓ hv q x)
    ((exp_quadExponent_integrable ν ℓ r (r-α*r^2) hℓ hres q x).congr
      (ae_of_all _ fun j => by
        change Real.exp (quadExponent ℓ r (r-α*r^2) q x j) =
          Real.exp (θ * quadExponent ℓ 1 1 q x j + (1-θ) * quadExponent ℓ u v q x j)
        rw [heq]))
  simp_rw [heq] at hH
  unfold negLogMixture expMixture
  linarith

lemma negLogMixture_one_eq_logRatio
    (ν : Measure (Block n)) (ℓ : ℝ) (q x : Block n) :
    negLogMixture ν ℓ 1 1 q x = logRatio ν ℓ q x := by
  unfold negLogMixture expMixture logRatio quadExponent LogMixture.exponent
  simp

lemma negLogMixture_equal_coeff_eq_logRatio
    (ν : Measure (Block n)) (ℓ r : ℝ) (hℓ : 0 < ℓ) (hr : 0 < r)
    (q x : Block n) :
    negLogMixture ν ℓ r r q x = logRatio ν (ℓ/r) q x := by
  unfold negLogMixture expMixture logRatio
  simp_rw [quadExponent_eq ℓ r r hℓ hr, div_self hr.ne', one_smul, add_sub_cancel]

lemma negLogMixture_at_center
    (ν : Measure (Block n)) (ℓ u v : ℝ) (hℓ : 0 < ℓ) (hv : 0 < v)
    (q : Block n) : negLogMixture ν ℓ u v q q = -Real.log (Mixture.kernel ν (ℓ/v) q) := by
  unfold negLogMixture expMixture Mixture.kernel
  simp_rw [quadExponent_eq ℓ u v hℓ hv, sub_self, smul_zero, add_zero,
    LogMixture.exponent, sub_self, inner_zero_left, zero_div, sub_zero]



lemma negLogMixture_eq_scaledLogRatio
    (ν : Measure (Block n)) (ℓ u v : ℝ)
    (hℓ : 0 < ℓ) (hv : 0 < v) (q x : Block n) :
    negLogMixture ν ℓ u v q x = logRatio ν (ℓ/v) q (q+(u/v) • (x-q)) := by
  unfold negLogMixture expMixture logRatio
  simp_rw [quadExponent_eq ℓ u v hℓ hv]

/-- All finite-width posterior log mixture tests have integrable absolute
value whenever the centers and observation have finite second moments. -/
theorem negLogMixture_integrable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (hν1 : Integrable (fun j => j) ν) (hν2 : HasFiniteSecondMoment ν)
    (ℓ u v : ℝ) (hℓ : 0 < ℓ) (hv : 0 < v)
    (Q Y : Ω → Block n) (hQ : MemLp Q 2 P) (hY : MemLp Y 2 P) :
    Integrable (fun x => negLogMixture ν ℓ u v (Q x) (Y x)) P := by
  let m := mean ν
  let V := ∫ j, ‖j-m‖^2 ∂ν
  let w := ℓ/v
  have hw : 0 < w := div_pos hℓ hv
  have hm1 : Integrable (fun j => j-m) ν := hν1.sub (integrable_const _)
  have hmMean : (∫ j, j-m ∂ν) = 0 := by
    rw [integral_sub hν1 (integrable_const _)]
    simp [m, mean]
  have hνsq (q : Block n) : Integrable (fun j => ‖q-j‖^2) ν := by
    apply Mixture.distortion_integrable (m := 0)
    · simpa using hν1
    · simpa [HasFiniteSecondMoment] using hν2
  have hm2 : Integrable (fun j => ‖j-m‖^2) ν := by
    exact (hνsq m).congr (Filter.Eventually.of_forall fun j => by
      change ‖m-j‖^2 = ‖j-m‖^2; rw [norm_sub_rev])
  have hDist (q : Block n) : (∫ j, ‖q-j‖^2 ∂ν) = ‖q-m‖^2 + V :=
    Mixture.integral_distortion m q hm1 hmMean hm2
  have hQm : MemLp (fun x => Q x-m) 2 P := hQ.sub (memLp_const m)
  have hYQ : MemLp (fun x => (u/v) • (Y x-Q x)) 2 P := by
    change MemLp ((u/v) • (Y-Q)) 2 P
    exact (hY.sub hQ).const_smul _
  have hDom : Integrable (fun x => (‖Q x-m‖^2 + V)/w +
      ‖(u/v) • (Y x-Q x)‖^2/(2*w)) P :=
    (((hQm.integrable_norm_pow' (p := 2)).add (integrable_const V)).div_const w).add
      ((hYQ.integrable_norm_pow' (p := 2)).div_const (2*w))
  have hMeas : AEMeasurable (fun x => negLogMixture ν ℓ u v (Q x) (Y x)) P := by
    simp_rw [negLogMixture_eq_scaledLogRatio ν ℓ u v hℓ hv]
    let Z : Ω → Block n := fun x => (u/v) • (Y x-Q x)
    have hZ : AEMeasurable Z P := hYQ.aestronglyMeasurable.aemeasurable
    have hQA : AEMeasurable Q P := hQ.aestronglyMeasurable.aemeasurable
    have hmapp : AEMeasurable (fun x : Ω => (Q x,Q x+Z x)) P :=
      hQA.prodMk (hQA.add hZ)
    change AEMeasurable ((fun p : Block n × Block n => logRatio ν w p.1 p.2) ∘
      (fun x : Ω => (Q x,Q x+Z x))) P
    exact (logRatio_measurable ν w hw).comp_aemeasurable hmapp
  apply hDom.mono' hMeas.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, negLogMixture_eq_scaledLogRatio ν ℓ u v hℓ hv]
    unfold logRatio
    rw [abs_neg]
    have h := LogMixture.abs_log_mixture_le (νE := ν) (C := w) hw
      (Q x) (Q x+(u/v) • (Y x-Q x))
      ((integrable_const _).sub hν1) (hνsq (Q x))
    rwa [hDist, add_sub_cancel_left] at h

/-- The unnormalized posterior ratio is also integrable on any observation
pair with finite second moments. -/
theorem logRatio_integrable
    (P : Measure (Block n × Block n)) [IsProbabilityMeasure P]
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (hν1 : Integrable (fun j => j) ν) (hν2 : HasFiniteSecondMoment ν)
    (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hQ : MemLp Prod.fst 2 P) (hY : MemLp Prod.snd 2 P) :
    Integrable (fun p => logRatio ν ℓ p.1 p.2) P := by
  simpa only [negLogMixture_one_eq_logRatio] using
    negLogMixture_integrable P ν hν1 hν2 ℓ 1 1 hℓ (by norm_num) Prod.fst Prod.snd hQ hY



/-- General posterior interpolation comparison (10) and hence (7).
The Gibbs identity for the original reproduction is the only optimality
input: the other hypotheses are finite moments, directional MGF bounds,
and the interpolation parameter identities. Noise is added independently
in the actual channel kernel. -/
theorem equation7_general
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (κ : Kernel (Block n) (Block n)) [IsMarkovKernel κ]
    (P_Z2 : Measure (Block n)) [IsProbabilityMeasure P_Z2]
    (ℓ N₂ θ r u v C : ℝ)
    (hℓ : 0 < ℓ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hr : 0 < r) (hres : 0 < v-u^2) (hqres : 0 < r-(N₂/ℓ)*r^2)
    (hInterp1 : θ+(1-θ)*u = r)
    (hInterp2 : θ+(1-θ)*v = r-(N₂/ℓ)*r^2)
    (hWidth : ℓ/(v-u^2) ≤ C)
    (hν1 : Integrable (fun j => j) ν) (hν2 : HasFiniteSecondMoment ν)
    (hYmom : MemLp Prod.snd 2 (ν.compProd κ))
    (hNoiseMom : MemLp id 2 P_Z2)
    (hNoise : DirectionalSubgaussian N₂ P_Z2)
    (hSG : ∀ᵐ q ∂ν, DirectionalSubgaussian ℓ ((κ q).map (fun y => y-q)))
    (hI1 : mutualInformation (ν.compProd κ) ≠ ⊤)
    (hGibbs : (mutualInformation (ν.compProd κ)).toReal =
      ∫ p, logRatio ν ℓ p.1 p.2 ∂ν.compProd κ) :
    θ * (mutualInformation (ν.compProd κ)).toReal + (1-θ) * B_w C ν ≤
      (mutualInformation (ν.compProd (addIndependent κ P_Z2))).toReal := by
  let J1 := ν.compProd κ
  let J2 := ν.compProd (addIndependent κ P_Z2)
  let f : (Block n × Block n) × Block n → Block n × Block n := fun p => (p.1.1,p.1.2+p.2)
  have hf : Measurable f := by fun_prop
  have hJ2 : J2 = (J1.prod P_Z2).map f := compProd_addIndependent ν κ P_Z2
  have hv : 0 < v := by nlinarith [sq_nonneg u]
  have hWidth0 : 0 < ℓ/(v-u^2) := div_pos hℓ hres
  have hC : 0 < C := hWidth0.trans_le hWidth
  have hI2 : mutualInformation J2 ≠ ⊤ := ne_top_of_le_ne_top hI1
    (mutualInformation_addIndependent_le ν κ P_Z2)
  have hνLp : MemLp id 2 ν := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hν2
  have hQmom : MemLp Prod.fst 2 J1 := by
    have h : MemLp id 2 (J1.map Prod.fst) := by
      rw [show J1.map Prod.fst = ν from Measure.fst_compProd ν κ]
      exact hνLp
    exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).1 h
  have hYao : ∀ᵐ q ∂ν, MemLp id 2 (κ q) := by
    have h := hYmom.integrable_norm_pow' (p := 2)
    filter_upwards [(Measure.integrable_compProd_iff h.aestronglyMeasurable).1 h |>.1] with q hq
    exact (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hq
  -- Integrability of every mixture test used by the interpolation.
  have hInt1 := negLogMixture_integrable J1 ν hν1 hν2 ℓ 1 1 hℓ (by norm_num)
    Prod.fst Prod.snd hQmom hYmom
  have hIntU := negLogMixture_integrable J1 ν hν1 hν2 ℓ u v hℓ hv
    Prod.fst Prod.snd hQmom hYmom
  have hIntMid := negLogMixture_integrable J1 ν hν1 hν2 ℓ r (r-(N₂/ℓ)*r^2)
    hℓ hqres Prod.fst Prod.snd hQmom hYmom
  have hQp : MemLp (fun p : (Block n × Block n) × Block n => p.1.1) 2 (J1.prod P_Z2) :=
    hQmom.comp_fst P_Z2
  have hYp : MemLp (fun p : (Block n × Block n) × Block n => p.1.2+p.2) 2 (J1.prod P_Z2) :=
    (hYmom.comp_fst P_Z2).add (hNoiseMom.comp_snd J1)
  have hIntNoise := negLogMixture_integrable (J1.prod P_Z2) ν hν1 hν2 ℓ r r hℓ hr
    (fun p => p.1.1) (fun p => p.1.2+p.2) hQp hYp
  have hIntNoise' : Integrable (fun p : (Block n × Block n) × Block n =>
      logRatio ν (ℓ/r) (f p).1 (f p).2) (J1.prod P_Z2) := by
    simpa only [f, negLogMixture_equal_coeff_eq_logRatio ν ℓ r hℓ hr] using hIntNoise
  have hM2 := logRatio_measurable ν (ℓ/r) (div_pos hℓ hr)
  have hIntLog2 : Integrable (fun p => logRatio ν (ℓ/r) p.1 p.2) J2 := by
    rw [hJ2]
    exact (integrable_map_measure hM2.aestronglyMeasurable hf.aemeasurable).2 hIntNoise'
  have hTest := mutualInformation_ge_logRatio J2 ν (Measure.fst_compProd ν _)
    (ℓ/r) (div_pos hℓ hr) hI2 hIntLog2
  have hExp2 : (∫ p, logRatio ν (ℓ/r) p.1 p.2 ∂J2) =
      ∫ p, ∫ z, negLogMixture ν ℓ r r p.1 (p.2+z) ∂P_Z2 ∂J1 := by
    rw [hJ2, integral_map hf.aemeasurable hM2.aestronglyMeasurable]
    change (∫ p, logRatio ν (ℓ/r) p.1.1 (p.1.2+p.2) ∂J1.prod P_Z2) = _
    simp_rw [← negLogMixture_equal_coeff_eq_logRatio ν ℓ r hℓ hr]
    exact integral_prod _ hIntNoise
  -- Average the independent noise using its MGF, and split the exponent by Hölder.
  have hNoisePoint (p : Block n × Block n) :
      negLogMixture ν ℓ r (r-(N₂/ℓ)*r^2) p.1 p.2 ≤
        ∫ z, negLogMixture ν ℓ r r p.1 (p.2+z) ∂P_Z2 := by
    have hpQ : MemLp (fun _ : Block n => p.1) 2 P_Z2 := memLp_const p.1
    have hpY : MemLp (fun z : Block n => p.2+z) 2 P_Z2 := by
      change MemLp ((fun _ : Block n => p.2) + id) 2 P_Z2
      exact (memLp_const p.2).add hNoiseMom
    have hInt := negLogMixture_integrable P_Z2 ν hν1 hν2 ℓ r r hℓ hr
      (fun _ => p.1) (fun z => p.2+z) hpQ hpY
    have hCoeff : r-N₂*r^2/ℓ = r-(N₂/ℓ)*r^2 := by ring
    have h := negLogMixture_average_ge ν P_Z2 N₂ ℓ r r hℓ hr
      (show 0 < r-N₂*r^2/ℓ by rw [hCoeff]; exact hqres)
      hNoise p.1 p.2 hInt
    rwa [hCoeff] at h
  have hNoiseAvg :
      (∫ p, negLogMixture ν ℓ r (r-(N₂/ℓ)*r^2) p.1 p.2 ∂J1) ≤
      ∫ p, ∫ z, negLogMixture ν ℓ r r p.1 (p.2+z) ∂P_Z2 ∂J1 :=
    integral_mono hIntMid hIntNoise.integral_prod_left hNoisePoint
  have hHold := integral_mono
    ((hInt1.const_mul θ).add (hIntU.const_mul (1-θ))) hIntMid
    (fun p => negLogMixture_interpolate ν ℓ θ r u v (N₂/ℓ) hℓ hθ0 hθ1 hv hqres
      hInterp1 hInterp2 p.1 p.2)
  have hHold' :
      θ * (∫ p, negLogMixture ν ℓ 1 1 p.1 p.2 ∂J1) +
      (1-θ) * (∫ p, negLogMixture ν ℓ u v p.1 p.2 ∂J1) ≤
      ∫ p, negLogMixture ν ℓ r (r-(N₂/ℓ)*r^2) p.1 p.2 ∂J1 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hInt1.const_mul θ)
      (hIntU.const_mul (1-θ))]
    exact hHold
  -- Conditional averaging of the second Hölder term, using the reproduction
  -- states' directional subgaussianity.
  have hCondPoint : ∀ᵐ q ∂ν,
      -Real.log (Mixture.kernel ν (ℓ/(v-u^2)) q) ≤
        ∫ y, negLogMixture ν ℓ u v q y ∂κ q := by
    filter_upwards [hSG, hYao] with q hS hM
    let R := (κ q).map (fun y => y-q)
    have hR : IsProbabilityMeasure R := Measure.isProbabilityMeasure_map (by fun_prop)
    have hInt := negLogMixture_integrable (κ q) ν hν1 hν2 ℓ u v hℓ hv
      (fun _ => q) id (memLp_const _) hM
    have hMse : Measurable (fun y : Block n => negLogMixture ν ℓ u v q (q+y)) := by
      simp_rw [negLogMixture_eq_scaledLogRatio ν ℓ u v hℓ hv]
      change Measurable ((fun p : Block n × Block n => logRatio ν (ℓ/v) p.1 p.2) ∘
        (fun y : Block n => (q,q+(u/v) • (q+y-q))))
      exact (logRatio_measurable ν (ℓ/v) (div_pos hℓ hv)).comp (by fun_prop)
    have hqadd (y : Block n) : q+(y-q) = y := by abel
    have hIntR : Integrable (fun z => negLogMixture ν ℓ u v q (q+z)) R := by
      apply (integrable_map_measure hMse.aestronglyMeasurable (by fun_prop)).2
      change Integrable (fun y => negLogMixture ν ℓ u v q (q+(y-q))) (κ q)
      simpa only [hqadd, id_eq] using hInt
    have hAvg := negLogMixture_average_ge ν R ℓ ℓ u v hℓ hv
      (show 0 < v-ℓ*u^2/ℓ by rw [mul_comm ℓ, mul_div_cancel_right₀ _ hℓ.ne']; exact hres)
      hS q q hIntR
    rw [show v-ℓ*u^2/ℓ = v-u^2 by field_simp,
      negLogMixture_at_center ν ℓ u (v-u^2) hℓ hres q] at hAvg
    unfold R at hAvg
    rw [integral_map (by fun_prop) hMse.aestronglyMeasurable] at hAvg
    simpa only [hqadd] using hAvg
  -- Finiteness and monotonicity of B_w, with genuine outer expectations.
  let m := mean ν
  have hm1 : Integrable (fun j => j-m) ν := hν1.sub (integrable_const _)
  have hmMean : (∫ j, j-m ∂ν) = 0 := by
    rw [integral_sub hν1 (integrable_const _)]
    simp [m, mean]
  have hm2 : Integrable (fun j => ‖j-m‖^2) ν :=
    (hνLp.sub (memLp_const m)).integrable_norm_pow' (p := 2)
  have hBWInt := Mixture.negLog_integrable hWidth0 m hm1 hmMean hm2
  have hBCInt := Mixture.negLog_integrable hC m hm1 hmMean hm2
  have hBmono := Mixture.B_antitone hWidth0 hWidth hBWInt hBCInt
  have hMeasU : StronglyMeasurable (fun p : Block n × Block n =>
      negLogMixture ν ℓ u v p.1 p.2) := by
    simp_rw [negLogMixture_eq_scaledLogRatio ν ℓ u v hℓ hv]
    change StronglyMeasurable ((fun p : Block n × Block n => logRatio ν (ℓ/v) p.1 p.2) ∘
      (fun p : Block n × Block n => (p.1,p.1+(u/v) • (p.2-p.1))))
    exact ((logRatio_measurable ν (ℓ/v) (div_pos hℓ hv)).comp (by fun_prop)).stronglyMeasurable
  have hCondInt : Integrable (fun q => ∫ y, negLogMixture ν ℓ u v q y ∂κ q) ν := by
    apply (Measure.integrable_compProd_iff hIntU.aestronglyMeasurable |>.1 hIntU |>.2).mono'
    · exact (hMeasU.integral_kernel_prod_right' (κ := κ)).aestronglyMeasurable
    · exact ae_of_all _ fun q => norm_integral_le_integral_norm _
  have hCondAvg : Mixture.B ν (ℓ/(v-u^2)) ≤ (∫ p, negLogMixture ν ℓ u v p.1 p.2 ∂J1) := by
    rw [Measure.integral_compProd hIntU]
    exact integral_mono_ae hBWInt hCondInt hCondPoint
  have hB_eq : Mixture.B ν C = B_w C ν := by
    unfold Mixture.B B_w Mixture.kernel
    rw [integral_neg]
  rw [hB_eq] at hBmono
  have hI1' : (mutualInformation J1).toReal =
      ∫ p, negLogMixture ν ℓ 1 1 p.1 p.2 ∂J1 := by
    simpa only [negLogMixture_one_eq_logRatio] using hGibbs
  rw [← hI1'] at hHold'
  rw [hExp2] at hTest
  have hB := mul_le_mul_of_nonneg_left (hBmono.trans hCondAvg)
    (sub_nonneg.mpr hθ1)
  change θ * (mutualInformation J1).toReal + (1-θ) * B_w C ν ≤
    (mutualInformation J2).toReal
  linarith



/-- Equation (7) with the specific interpolation parameters at the physical
Sato--Costa reference. The actual Gaussian noise measure supplies the MGF
bound and moments; the channel power threshold supplies the kernel width. -/
theorem equation7 (R : Reference) (Q : Reproduction n)
    (hν : HasFiniteSecondMoment Q.ν)
    (hY : HasFiniteSecondMoment (Q.ν.bind ⇑Q.κ))
    (hSub : ∀ᵐ q ∂Q.ν, DirectionalSubgaussianAbout (8*R.a) (Q.κ q) q)
    (hI : mutualInformation (Q.ν.compProd Q.κ) ≠ ⊤)
    (hGibbs : Q.IQ Q.κ =
      ∫ p, logRatio Q.ν (8*R.a) p.1 p.2 ∂Q.ν.compProd Q.κ) :
    Q.IQ Q.κ + (R.β-1)*B_w R.C Q.ν ≤ R.β * Q.IQ (Q.κT R) := by
  let ℓ : ℝ := 8 * R.a
  let θ : ℝ := 1 / R.β
  let α : ℝ := R.N₂ / ℓ
  let r : ℝ := (1+θ)/(2*(1+α*(1-θ)))
  let u : ℝ := (r-θ)/(1-θ)
  let v : ℝ := u-α*r^2/(1-θ)
  have hβ : 1 < R.β := lt_of_lt_of_le
    (by linarith [div_pos R.N₂_pos R.a_pos]) R.beta_ge_smoothing_ratio
  have hβ0 : 0 < R.β := by linarith
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity [R.a_pos]
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ1 : θ < 1 := by
    dsimp [θ]
    apply (div_lt_iff₀ hβ0).2
    simpa using hβ
  have hα0 : 0 ≤ α := by dsimp [α]; positivity [R.N₂_pos]
  obtain ⟨hres, hWidth⟩ := ExactPosterior.exact_width_of_intermediate ℓ R.C θ α r u v
    hℓ R.C_pos hθ0 hθ1 hα0 rfl rfl rfl R.intermediateCondition
  obtain ⟨hr, hqres⟩ := Parameters.posterior_exponents_positive θ α r u v
    hθ0 hθ1 hα0 rfl rfl rfl hres
  obtain ⟨hInterp1, hInterp2⟩ := Parameters.posterior_interpolation_identities θ α r u v
    hθ1 rfl rfl
  have hYmom : MemLp Prod.snd 2 (Q.ν.compProd Q.κ) := by
    have h : MemLp id 2 ((Q.ν.compProd Q.κ).map Prod.snd) := by
      rw [show (Q.ν.compProd Q.κ).map Prod.snd = Q.ν.bind ⇑Q.κ from
        Measure.snd_compProd Q.ν Q.κ]
      exact (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hY
    exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).1 h
  have hNoiseMom : MemLp id 2 (isotropicGaussian (0 : Block n) R.N₂) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2
      (isotropicGaussian_finiteSecondMoment 0 R.N₂)
  have hNoise := directionalSubgaussian_isotropicGaussian (n := n) R.N₂ R.N₂_pos.le
  have hSG : ∀ᵐ q ∂Q.ν, DirectionalSubgaussian ℓ ((Q.κ q).map (fun y => y-q)) := by
    filter_upwards [hSub] with q hq
    exact directionalSubgaussian_residual_map (Q.κ q) ℓ q hq
  have h := equation7_general Q.ν Q.κ (isotropicGaussian 0 R.N₂)
    ℓ R.N₂ θ r u v R.C hℓ hθ0 hθ1.le hr hres hqres
    hInterp1 hInterp2 hWidth (integrable_id_of_finiteMoment _ hν) hν hYmom hNoiseMom
    hNoise hSG hI hGibbs
  have hm := mul_le_mul_of_nonneg_left h hβ0.le
  change R.β * (θ * Q.IQ Q.κ + (1-θ)*B_w R.C Q.ν) ≤
    R.β * Q.IQ (Q.κT R) at hm
  have hβθ : R.β * θ = 1 := by
    dsimp [θ]
    field_simp
  have hβθ' : R.β * (1-θ) = R.β - 1 := by
    rw [mul_sub, mul_one, hβθ]
  rw [mul_add, ← mul_assoc, hβθ, one_mul, ← mul_assoc, hβθ'] at hm
  exact hm


end GaussianZ.V11.PosteriorComparison
