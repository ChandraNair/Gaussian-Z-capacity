import GaussianZ.V11.Score
import GaussianZ.V11.Dissipation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-! The input-score projection identity from the Gaussian channel, established
by multivariate integration by parts under explicit integrability conditions
on the input-score density. -/

noncomputable section
open MeasureTheory ProbabilityTheory GaussianZ.V11.Score
open scoped RealInnerProductSpace ENNReal
namespace GaussianZ.V11.Score

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Differentiate the likelihood with respect to its input rather than its
observation. -/
theorem hasFDerivAt_weight_input (v s : ℝ) (y x : E) :
    HasFDerivAt (weight v s y)
      ((s*weight v s y x/v) • innerSL ℝ (y-s • x)) x := by
  have hshift := ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul s).const_sub y
  have hsq := hshift.norm_sq
  have h := (hsq.const_mul (-(1 / (2*v)))).exp
  have hf : (fun x' : E => Real.exp (-(1/(2*v)) * ‖y-(s • id) x'‖^2)) =
      weight v s y := by
    funext x'
    unfold weight
    congr 1
    simp only [Pi.smul_apply, id_eq]
    ring
  rw [hf] at h
  convert h using 1
  ext e
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    Pi.smul_apply, id_eq, neg_smul]
  have he : Real.exp (-(1/(2*v)) * ‖y-s • x‖^2) = weight v s y x := by
    unfold weight
    congr 1
    ring
  rw [he]
  simp [inner_sub_left, real_inner_smul_left, two_smul]
  ring

/-- The derivative in the input direction and the derivative in the output
direction differ by the factor \`-s\`, as the Gaussian likelihood depends on
\`y - s x\`. -/
theorem fderiv_weight_input (v s : ℝ) (y x e : E) :
    fderiv ℝ (weight v s y) x e = -s * weightDeriv v s y x e := by
  rw [(hasFDerivAt_weight_input v s y x).fderiv]
  simp [weightDeriv]
  ring

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} [ν.IsAddHaarMeasure]

/-- Weighted score integration, before dividing by the posterior's
normalization.  This proves the derivative transfer (the first equality
between conditional score and smoothed score in (13)). -/
theorem weighted_inputScore_eq_gain_outputDeriv
    (μ : Measure E) [IsProbabilityMeasure μ]
    (p : E → ℝ) (hμ : μ = ν.withDensity (fun x => ENNReal.ofReal (p x)))
    (hp : Differentiable ℝ p) (hpos : ∀ x, 0 < p x)
    (v s : ℝ) (y e : E)
    (hIntDeriv : Integrable (fun x => weight v s y x * fderiv ℝ p x e) ν)
    (hIntWeightDeriv : Integrable (fun x => fderiv ℝ (weight v s y) x e * p x) ν)
    (hIntProduct : Integrable (fun x => weight v s y x * p x) ν) :
    (∫ x, weight v s y x * fderiv ℝ (fun a => Real.log (p a)) x e ∂μ) =
      s * (∫ x, weightDeriv v s y x e ∂μ) := by
  have hpMeas : Measurable p := hp.continuous.measurable
  have hDensInt (f : E → ℝ) :
      (∫ x, f x ∂μ) = ∫ x, p x * f x ∂ν := by
    have hmeas : Measurable (fun x => ENNReal.ofReal (p x)) := ENNReal.measurable_ofReal.comp hpMeas
    rw [hμ, integral_withDensity_eq_integral_toReal_smul hmeas
      (ae_of_all ν fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul]
  have hLeft :
      (∫ x, weight v s y x * fderiv ℝ (fun a => Real.log (p a)) x e ∂μ) =
      ∫ x, weight v s y x * fderiv ℝ p x e ∂ν := by
    rw [hDensInt]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [((hp x).hasFDerivAt.log (hpos x).ne').fderiv]
    simp only [smul_apply, smul_eq_mul]
    field_simp [(hpos x).ne']
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := weight v s y) (g := p) (v := e) hIntWeightDeriv hIntDeriv hIntProduct
    (fun x _ => (hasFDerivAt_weight_input v s y x).differentiableAt)
    (fun x _ => hp x)
  rw [hLeft, hIBP]
  have hEq (x : E) : fderiv ℝ (weight v s y) x e * p x =
      (-s) * (p x * weightDeriv v s y x e) := by
    rw [fderiv_weight_input]
    ring
  simp_rw [hEq, integral_const_mul, ← hDensInt]
  ring

/-- Conditional expectation of the original log-density score is exactly
\`s\` times the log-density score of the Gaussian observation, with the
conditional distribution given by the actual Gaussian posterior kernel. -/
theorem posterior_inputScore_eq_gain_outputScore
    (μ : Measure E) [IsProbabilityMeasure μ]
    (p : E → ℝ) (hμ : μ = ν.withDensity (fun x => ENNReal.ofReal (p x)))
    (hp : Differentiable ℝ p) (hpos : ∀ x, 0 < p x)
    (v s : ℝ) (hv : 0 < v) (y e : E)
    (hMoment : Integrable (id : E → E) μ)
    (hIntDeriv : Integrable (fun x => weight v s y x * fderiv ℝ p x e) ν)
    (hIntWeightDeriv : Integrable (fun x => fderiv ℝ (weight v s y) x e * p x) ν)
    (hIntProduct : Integrable (fun x => weight v s y x * p x) ν) :
    (∫ x, fderiv ℝ (fun a => Real.log (p a)) x e ∂posteriorKernel μ v s y) =
      s * fderiv ℝ (fun a => Real.log (partition μ v s a)) y e := by
  have hZ := partition_pos μ v s hv y
  have hd := (hasFDerivAt_partition μ v s hv hMoment y).log hZ.ne'
  rw [hd.fderiv, smul_apply, smul_eq_mul,
    ContinuousLinearMap.integral_apply (integrable_weightDeriv μ v s hv hMoment y)]
  rw [posteriorKernel_apply μ v s hv hMoment y,
    integral_withDensity_eq_integral_toReal_smul (by unfold weight; fun_prop)
      (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)]
  have hEq (x : E) : (ENNReal.ofReal (weight v s y x / partition μ v s y)).toReal •
      fderiv ℝ (fun a => Real.log (p a)) x e =
      (partition μ v s y)⁻¹ * (weight v s y x * fderiv ℝ (fun a => Real.log (p a)) x e) := by
    rw [ENNReal.toReal_ofReal (div_nonneg (weight_pos v s y x).le hZ.le), smul_eq_mul]
    ring
  simp_rw [hEq, integral_const_mul]
  rw [weighted_inputScore_eq_gain_outputDeriv μ p hμ hp hpos v s y e
    hIntDeriv hIntWeightDeriv hIntProduct]
  ring


omit [ν.IsAddHaarMeasure] in
/-- Integrability of a posterior expectation is equivalent to integrability
of the likelihood-weighted function under the input distribution. -/
theorem integrable_posterior_iff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) [IsProbabilityMeasure μ] (v s : ℝ) (hv : 0 < v) (y : E)
    (hMoment : Integrable (id : E → E) μ) (f : E → F) :
    Integrable f (posteriorKernel μ v s y) ↔
      Integrable (fun x => weight v s y x • f x) μ := by
  have hZ := partition_pos μ v s hv y
  rw [posteriorKernel_apply μ v s hv hMoment y,
    integrable_withDensity_iff_integrable_smul' (by unfold weight; fun_prop)
      (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun x => (ENNReal.ofReal (weight v s y x / partition μ v s y)).toReal • f x) =
      (fun x => (partition μ v s y)⁻¹ • (weight v s y x • f x)) := by
    funext x
    rw [ENNReal.toReal_ofReal (div_nonneg (weight_pos v s y x).le hZ.le),
      ← mul_smul, div_eq_mul_inv, mul_comm]
  rw [heq]
  exact integrable_fun_smul_iff (inv_ne_zero hZ.ne') _

/-- The smoothed relative score is \`s\` times the posterior conditional
mean of the original relative score. In this directional form no choice
of coordinates enters. The input-score transfer uses integration by parts;
the three explicit weighted-integrability conditions are its exact premises. -/
theorem posterior_relativeScore_eq
    (μ : Measure E) [IsProbabilityMeasure μ]
    (p : E → ℝ) (hμ : μ = ν.withDensity (fun x => ENNReal.ofReal (p x)))
    (hp : Differentiable ℝ p) (hpos : ∀ x, 0 < p x)
    (v s c : ℝ) (hv : 0 < v) (hsv : s^2 + v = 1) (y e : E)
    (hMoment : Integrable (id : E → E) μ)
    (hIntDeriv : Integrable (fun x => weight v s y x * fderiv ℝ p x e) ν)
    (hIntWeightDeriv : Integrable (fun x => fderiv ℝ (weight v s y) x e * p x) ν)
    (hIntProduct : Integrable (fun x => weight v s y x * p x) ν) :
    s * (∫ x, GaussianZ.V11.Dissipation.relativeScore p c e x ∂posteriorKernel μ v s y) =
      fderiv ℝ (fun a => Real.log (partition μ v s a)) y e + ⟪y,e⟫ := by
  have hRel (x : E) : GaussianZ.V11.Dissipation.relativeScore p c e x =
      fderiv ℝ (fun a => Real.log (p a)) x e + ⟪x,e⟫ := by
    rw [Dissipation.relativeScore_apply p c e x (hp x) (hpos x),
      ((hp x).hasFDerivAt.log (hpos x).ne').fderiv]
    simp [div_eq_mul_inv, mul_comm]
  have hInputW : Integrable (fun x => weight v s y x •
      fderiv ℝ (fun a => Real.log (p a)) x e) μ := by
    have hm : Measurable (fun x => ENNReal.ofReal (p x)) :=
      ENNReal.measurable_ofReal.comp hp.continuous.measurable
    rw [hμ, integrable_withDensity_iff_integrable_smul' hm
      (ae_of_all ν fun _ => ENNReal.ofReal_lt_top)]
    apply hIntDeriv.congr
    filter_upwards [] with x
    rw [ENNReal.toReal_ofReal (hpos x).le, ((hp x).hasFDerivAt.log (hpos x).ne').fderiv]
    simp only [smul_apply, smul_eq_mul]
    field_simp [(hpos x).ne']
  have hInput := (integrable_posterior_iff μ v s hv y hMoment _).2 hInputW
  have hm := (integrable_posterior_iff μ v s hv y hMoment (id : E → E)).2
    (integrable_weighted_input μ v s hv hMoment y)
  have hInner : Integrable (fun x : E => ⟪x,e⟫) (posteriorKernel μ v s y) := hm.inner_const e
  have hInnerMean :
      (∫ x, ⟪x,e⟫ ∂posteriorKernel μ v s y) = ⟪posteriorMean μ v s y,e⟫ := by
    have hh := (innerSL ℝ e).integral_comp_comm hm
    simp only [id_eq] at hh
    rw [posteriorMean_eq_integral μ v s hv hMoment y] at hh
    simpa only [innerSL_apply_apply, real_inner_comm] using hh
  simp_rw [hRel]
  rw [integral_add hInput hInner,
    posterior_inputScore_eq_gain_outputScore μ p hμ hp hpos v s hv y e hMoment
      hIntDeriv hIntWeightDeriv hIntProduct, hInnerMean]
  rw [(hasFDerivAt_log_partition μ v s hv hMoment y).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_left, real_inner_smul_left]
  have heq : s * (s * ((-1/v)*(⟪y,e⟫ - s*⟪posteriorMean μ v s y,e⟫)) +
      ⟪posteriorMean μ v s y,e⟫) =
      s^2 * ((-1/v)*(⟪y,e⟫ - s*⟪posteriorMean μ v s y,e⟫)) +
      s*⟪posteriorMean μ v s y,e⟫ := by ring
  rw [heq, show s^2 = 1-v by linarith]
  field_simp [hv.ne']
  ring

end GaussianZ.V11.Score
