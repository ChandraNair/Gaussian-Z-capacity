import GaussianZ.V11.ScoreChannel
import GaussianZ.V11.ComponentIdentity
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Tactic

/-! # Ornstein–Uhlenbeck transition measures and endpoint estimates

All quantities here are relative entropies of the actual OU distributions.
Gaussian invariance, data processing, semigroup composition, the small-z
upper bound and the zero-endpoint KL convergence are established directly at
the measure level.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Complex Filter Set
open scoped ENNReal RealInnerProductSpace Topology BoundedContinuousFunction
namespace GaussianZ.V11
namespace OUEndpoints

variable {n : ℕ}

/-- The standard Gaussian is the zero-mean isotropic Gaussian of variance 1. -/
theorem isotropicGaussian_zero_one : isotropicGaussian (0 : Block n) 1 = stdGaussian (Block n) := by
  unfold isotropicGaussian
  simp

instance ouSmoothing_probability (P : Measure (Block n)) [IsProbabilityMeasure P] (z : ℝ) :
    IsProbabilityMeasure (ouSmoothing P z) := by
  unfold ouSmoothing
  exact Measure.isProbabilityMeasure_map (by fun_prop)

/-- Scale both independent inputs first and then add them. -/
theorem ouSmoothing_eq_independentSum_maps (P : Measure (Block n)) [IsProbabilityMeasure P]
    (z : ℝ) : ouSmoothing P z = independentSum
      (P.map (fun x => Real.sqrt z • x))
      ((stdGaussian (Block n)).map (fun x => Real.sqrt (1-z) • x)) := by
  unfold ouSmoothing independentSum
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- OU is a scaled input plus an independent isotropic Gaussian. -/
theorem ouSmoothing_eq_independentSum (P : Measure (Block n)) [IsProbabilityMeasure P]
    (z : ℝ) (hz : z ≤ 1) : ouSmoothing P z = independentSum
      (P.map (fun x => Real.sqrt z • x)) (isotropicGaussian 0 (1-z)) := by
  rw [ouSmoothing_eq_independentSum_maps, Score.stdGaussian_sqrt_smul _ (sub_nonneg.mpr hz)]

/-- OU transition kernel, without any assumption of a density for the input. -/
def ouKernel (n : ℕ) (z : ℝ) : Kernel (Block n) (Block n) :=
  gaussianReferenceKernel (fun x : Block n => Real.sqrt z • x) (by fun_prop) (1-z)

instance ouKernel_markov (z : ℝ) : IsMarkovKernel (ouKernel n z) := by
  unfold ouKernel
  infer_instance

theorem ouKernel_apply (z : ℝ) (x : Block n) :
    ouKernel n z x = isotropicGaussian (Real.sqrt z • x) (1-z) :=
  gaussianReferenceKernel_apply _ _ _ _

/-- The OU conditional kernel represents the actual smoothed distribution. -/
theorem ouSmoothing_eq_bind (P : Measure (Block n)) [IsProbabilityMeasure P]
    (z : ℝ) (hz : z ≤ 1) : ouSmoothing P z = P.bind ⇑(ouKernel n z) := by
  rw [ouSmoothing_eq_independentSum P z hz]
  unfold ouKernel gaussianReferenceKernel
  rw [bind_addIndependent, Measure.deterministic_comp_eq_map]

/-- Gaussian invariance under OU, including zero and unit attenuation. -/
theorem ouSmoothing_stdGaussian (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    ouSmoothing (stdGaussian (Block n)) z = stdGaussian (Block n) := by
  rw [ouSmoothing_eq_independentSum _ z hz₁, Score.stdGaussian_sqrt_smul z hz₀,
    independentSum_isotropicGaussian _ _ hz₀ (sub_nonneg.mpr hz₁), zero_add]
  have hz : z + (1-z) = 1 := by ring
  rw [hz, isotropicGaussian_zero_one]

/-- OU cannot increase KL to its invariant Gaussian, valid even when the
original relative entropy is infinite. -/
theorem ouSmoothing_KL_le (P : Measure (Block n)) [IsProbabilityMeasure P]
    (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    KL (ouSmoothing P z) (stdGaussian (Block n)) ≤ KL P (stdGaussian (Block n)) := by
  have h := klDiv_comp_right_le P (stdGaussian (Block n)) (ouKernel n z)
  rw [← ouSmoothing_eq_bind P z hz₁, ← ouSmoothing_eq_bind (stdGaussian (Block n)) z hz₁,
    ouSmoothing_stdGaussian z hz₀ hz₁] at h
  exact h

/-- The exact characteristic function of the OU-smoothed distribution. -/
theorem charFun_ouSmoothing (P : Measure (Block n)) [IsProbabilityMeasure P]
    (z : ℝ) (hz₁ : z ≤ 1) (t : Block n) :
    charFun (ouSmoothing P z) t = charFun P (Real.sqrt z • t) *
      Complex.exp (-(Complex.ofReal ((1-z) * ‖t‖^2))/2) := by
  rw [ouSmoothing_eq_independentSum_maps]
  change charFun ((P.map (fun x => Real.sqrt z • x)).conv
    ((stdGaussian (Block n)).map (fun x => Real.sqrt (1-z) • x))) t = _
  rw [charFun_conv, charFun_map_smul, charFun_map_smul, charFun_stdGaussian]
  congr 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← Complex.ofReal_pow,
    mul_pow, Real.sq_sqrt (sub_nonneg.mpr hz₁)]

/-- The OU semigroup, written in attenuation parameters (multiplication). -/
theorem ouSmoothing_semigroup (P : Measure (Block n)) [IsProbabilityMeasure P]
    (z w : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    ouSmoothing (ouSmoothing P z) w = ouSmoothing P (z*w) := by
  apply Measure.ext_of_charFun
  funext t
  have hzw : z*w ≤ 1 := (mul_le_mul_of_nonneg_right hz₁ hw₀).trans (by simpa using hw₁)
  rw [charFun_ouSmoothing _ w hw₁, charFun_ouSmoothing _ z hz₁,
    charFun_ouSmoothing _ (z*w) hzw, smul_smul, ← Real.sqrt_mul hz₀]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hw₀]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The KL of an isotropic Gaussian with positive variance against the
standard Gaussian has its classical quadratic/logarithmic formula. -/
theorem isotropicGaussian_KL_stdGaussian (m : Block n) (v : ℝ) (hv : 0 < v) :
    KL (isotropicGaussian m v) (stdGaussian (Block n)) ≠ ⊤ ∧
    KLReal (isotropicGaussian m v) (stdGaussian (Block n)) =
      (‖m‖^2 + (n:ℝ)*(v-1-Real.log v))/2 := by
  let P := isotropicGaussian m v
  have hP : HasFiniteSecondMoment P := isotropicGaussian_finiteSecondMoment m v
  have hmean : mean P = m := by unfold P mean isotropicGaussian; simp
  have htrace : varianceTrace P = (n:ℝ)*v := by
    unfold varianceTrace
    rw [hmean]
    exact isotropicGaussian_centered_square_integral m hv.le
  have hcost : (∫ x, ‖x-(0 : Block n)‖^2 ∂P) = (n:ℝ)*v + ‖m‖^2 := by
    rw [quadratic_cost_eq_variance_add P hP 0, htrace, hmean, sub_zero]
  obtain ⟨hEnt,hEntEq⟩ := isotropicGaussian_entropy m hv
  obtain ⟨hFin,hEq⟩ := entropy_sub_isotropicGaussian P 0 (by norm_num : 0<(1:ℝ)) hEnt
    (ComponentIdentity.moment_cost_integrable P hP 0)
  rw [isotropicGaussian_zero_one] at hFin hEq
  rw [hEntEq, hcost] at hEq
  have hlog : gaussianEntropy n v - gaussianEntropy n 1 = (n:ℝ)*Real.log v/2 := by
    unfold gaussianEntropy
    rw [mul_one, Real.log_mul (by positivity : (2 * Real.pi * Real.exp 1) ≠ 0) hv.ne']
    ring
  rw [hlog] at hEq
  exact ⟨hFin, by linarith⟩

/-- The KL of a single conditional OU Gaussian against the standard
Gaussian. This identifies the pointwise integrand for the upper bound. -/
theorem ouKernel_KL_stdGaussian (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z < 1) (x : Block n) :
    KL (ouKernel n z x) (stdGaussian (Block n)) ≠ ⊤ ∧
    KLReal (ouKernel n z x) (stdGaussian (Block n)) =
      (z*‖x‖^2 + (n:ℝ)*(-z-Real.log (1-z)))/2 := by
  rw [ouKernel_apply]
  obtain ⟨hFin,hEq⟩ := isotropicGaussian_KL_stdGaussian (Real.sqrt z • x) (1-z) (sub_pos.mpr hz₁)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hz₀] at hEq
  exact ⟨hFin, by linarith⟩

/-- KL small-attenuation bound obtained by conditional Gaussian averaging
and marginal data processing. No initial density or finite initial KL is
assumed. -/
theorem ouSmoothing_KL_upper (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z < 1) :
    KL (ouSmoothing P z) (stdGaussian (Block n)) ≠ ⊤ ∧
    KLReal (ouSmoothing P z) (stdGaussian (Block n)) ≤
      (z*secondMoment P + (n:ℝ)*(-z-Real.log (1-z)))/2 := by
  let γ := stdGaussian (Block n)
  let κ := ouKernel n z
  let η := Kernel.const (Block n) γ
  have : IsProbabilityMeasure γ := by dsimp [γ]; infer_instance
  have : IsMarkovKernel κ := by dsimp [κ]; infer_instance
  have : IsMarkovKernel η := by dsimp [η]; infer_instance
  let f : Block n → ℝ := fun x => (z*‖x‖^2 + (n:ℝ)*(-z-Real.log (1-z)))/2
  have hFin : ∀ᵐ x ∂P, KL (κ x) (η x) ≠ ⊤ :=
    ae_of_all _ fun x => (ouKernel_KL_stdGaussian z hz₀ hz₁ x).1
  have hEq : (fun x => KLReal (κ x) (η x)) = f := by
    funext x
    exact (ouKernel_KL_stdGaussian z hz₀ hz₁ x).2
  have hI : Integrable (fun x => KLReal (κ x) (η x)) P := by
    rw [hEq]
    exact ((hP.const_mul z).add (integrable_const _)).div_const _
  obtain ⟨hJointFin,hJointEq⟩ := ComponentIdentity.jointKL_of_finite_components P κ η hFin hI
  rw [hEq] at hJointEq
  have hDP := klDiv_map_le (P.compProd κ) (P.compProd η) (g:=Prod.snd) measurable_snd
  change KL (P.compProd κ).snd (P.compProd η).snd ≤ KL (P.compProd κ) (P.compProd η) at hDP
  rw [Measure.snd_compProd] at hDP
  have hκ : P.bind ⇑κ = ouSmoothing P z := (ouSmoothing_eq_bind P z hz₁.le).symm
  have hη : (P.compProd η).snd = γ := by
    dsimp [η]
    rw [Measure.compProd_const]
    change (P.prod γ).map Prod.snd = γ
    simp
  rw [hκ,hη] at hDP
  have hDfin : KL (ouSmoothing P z) γ ≠ ⊤ := ne_top_of_le_ne_top hJointFin hDP
  have hD := ENNReal.toReal_mono hJointFin hDP
  change KLReal (ouSmoothing P z) γ ≤ KLReal (P.compProd κ) (P.compProd η) at hD
  rw [hJointEq] at hD
  have hAvg : (∫ x, f x ∂P) = (z*secondMoment P + (n:ℝ)*(-z-Real.log (1-z)))/2 := by
    unfold f
    rw [integral_div, integral_add (hP.const_mul z) (integrable_const _),
      integral_const_mul, integral_const]
    simp [secondMoment]
  exact ⟨hDfin, hAvg ▸ hD⟩

/-- The true OU KL tends to zero as the attenuation tends to zero. -/
theorem ouSmoothing_KL_tendsto_zero (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) :
    Tendsto (fun z : ℝ => KLReal (ouSmoothing P z) (stdGaussian (Block n)))
      (𝓝[Set.Ico (0:ℝ) 1] 0) (𝓝 0) := by
  let b : ℝ → ℝ := fun z => (z*secondMoment P+(n:ℝ)*(-z-Real.log (1-z)))/2
  have hLog : ContinuousAt (fun z : ℝ => Real.log (1-z)) 0 :=
    (Real.continuousAt_log (by norm_num : (1-(0:ℝ)) ≠ 0)).comp
      (continuousAt_const.sub continuousAt_id)
  have hb : ContinuousAt b 0 := by
    dsimp [b]
    exact ((continuousAt_id.mul continuousAt_const).add
      (continuousAt_const.mul (continuousAt_id.neg.sub hLog))).div_const 2
  have hb0 : b 0 = 0 := by simp [b]
  have hBt : Tendsto b (𝓝[Set.Ico (0:ℝ) 1] 0) (𝓝 0) := by
    have ht : Tendsto b (𝓝[Set.Ico (0:ℝ) 1] 0) (𝓝 (b 0)) := hb.continuousWithinAt
    rwa [hb0] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBt
  · exact Filter.Eventually.of_forall fun z => ENNReal.toReal_nonneg
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (ouSmoothing_KL_upper P hP z hz.1 hz.2).2

/-- The actual OU distribution as a probability measure with weak topology. -/
def ouProbability (P : Measure (Block n)) [IsProbabilityMeasure P] (z : ℝ) :
    ProbabilityMeasure (Block n) := ⟨ouSmoothing P z, inferInstance⟩

/-- At unit attenuation the actual OU measures converge weakly to their input.
This follows directly by dominated convergence for each bounded continuous test;
no density or moment assumption on the input is needed. -/
theorem ouProbability_tendsto_one (P : Measure (Block n)) [IsProbabilityMeasure P] :
    Tendsto (ouProbability P) (𝓝 (1:ℝ)) (𝓝 (⟨P, inferInstance⟩ : ProbabilityMeasure (Block n))) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let μ := P.prod (stdGaussian (Block n))
  let F : ℝ → Block n × Block n → ℝ := fun z p => f (Real.sqrt z • p.1 + Real.sqrt (1-z) • p.2)
  have hEq (z : ℝ) : (∫ x, f x ∂(ouProbability P z : Measure (Block n))) =
      ∫ p, F z p ∂μ := by
    change (∫ x, f x ∂ouSmoothing P z) = _
    unfold ouSmoothing F μ
    exact integral_map (by fun_prop) f.continuous.aestronglyMeasurable
  simp_rw [hEq]
  have htarget : (∫ x, f x ∂P) = ∫ p : Block n × Block n, f p.1 ∂μ := by
    have hmap : μ.map Prod.fst = P := by simp [μ]
    rw [← hmap, integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
  change Tendsto (fun z => ∫ p, F z p ∂μ) (𝓝 (1:ℝ)) (𝓝 (∫ x, f x ∂P))
  rw [htarget]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : Block n × Block n => ‖f‖)
  · exact Filter.Eventually.of_forall fun z =>
      (f.continuous.comp (by fun_prop)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z => ae_of_all _ fun p => f.norm_coe_le_norm _
  · exact integrable_const _
  · exact ae_of_all _ fun p => by
      have hc : Continuous (fun z : ℝ => F z p) := f.continuous.comp (by fun_prop)
      simpa [F] using (hc.continuousAt (x:=1)).tendsto

end OUEndpoints
end GaussianZ.V11
