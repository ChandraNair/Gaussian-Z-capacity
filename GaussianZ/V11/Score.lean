import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Differentiating Gaussian convolutions

We first prove the Fréchet derivative of an actual Gaussian mixture against
an arbitrary finite-dimensional probability measure. Its score is expressed
in terms of the Gaussian-posterior weighted mean. No smoothness of the input
distribution is required; the first-moment assumption suffices for the
dominated differentiation proof. The normalizing constant of the Gaussian
does not affect its log derivative.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped RealInnerProductSpace Topology ENNReal

namespace GaussianZ.V11.Score

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unnormalized Gaussian likelihood at observation `y` and input `x`.
The coefficients are `s = √z`, `v = 1-z` for OU smoothing. -/
def weight (v s : ℝ) (y x : E) : ℝ :=
  Real.exp (- ‖y - s • x‖ ^ 2 / (2 * v))

/-- The pointwise Fréchet derivative of the Gaussian likelihood with respect
to its observation. -/
def weightDeriv (v s : ℝ) (y x : E) : E →L[ℝ] ℝ :=
  (-weight v s y x / v) • innerSL ℝ (y - s • x)

lemma weight_pos (v s : ℝ) (y x : E) : 0 < weight v s y x :=
  Real.exp_pos _

lemma weight_le_one (v s : ℝ) (hv : 0 < v) (y x : E) :
    weight v s y x ≤ 1 := by
  unfold weight
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

/-- Differentiation of the likelihood itself; a pure calculus identity valid
in a real Hilbert input space. -/
theorem hasFDerivAt_weight (v s : ℝ) (y x : E) :
    HasFDerivAt (fun y' => weight v s y' x) (weightDeriv v s y x) y := by
  have hshift := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const (s • x)
  have hsq := hshift.norm_sq
  have h := (hsq.const_mul (-(1 / (2 * v)))).exp
  have hf : (fun y' : E => Real.exp (-(1 / (2 * v)) * ‖id y' - s • x‖ ^ 2)) =
      (fun y' => weight v s y' x) := by
    funext y'
    unfold weight
    congr 1
    simp only [id_eq]
    ring
  rw [hf] at h
  convert h using 1
  ext t
  simp only [weightDeriv, smul_apply, innerSL_apply_apply,
    smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq]
  have he : Real.exp (-(1 / (2 * v)) * ‖y - s • x‖ ^ 2) = weight v s y x := by
    unfold weight
    congr 1
    ring
  rw [he, two_smul]
  ring

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Gaussian convolution density, up to the positive normalization factor
depending only on `v` and the dimension. -/
def partition (μ : Measure E) (v s : ℝ) (y : E) : ℝ :=
  ∫ x, weight v s y x ∂μ

/-- Weighted mean of the input, namely the posterior mean for the Gaussian
channel with gain `s` and variance `v`. -/
def posteriorMean (μ : Measure E) (v s : ℝ) (y : E) : E :=
  (partition μ v s y)⁻¹ • ∫ x, weight v s y x • x ∂μ

omit [FiniteDimensional ℝ E] in
lemma integrable_weight (μ : Measure E) [IsFiniteMeasure μ]
    (v s : ℝ) (hv : 0 < v) (y : E) : Integrable (weight v s y) μ := by
  refine (integrable_const (1 : ℝ)).mono' ?_ ?_
  · unfold weight
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (weight_pos v s y x)]
      exact weight_le_one v s hv y x

omit [FiniteDimensional ℝ E] in
lemma partition_pos (μ : Measure E) [IsProbabilityMeasure μ]
    (v s : ℝ) (hv : 0 < v) (y : E) : 0 < partition μ v s y := by
  unfold partition weight
  apply integral_exp_pos
  exact integrable_weight μ v s hv y

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma norm_weightDeriv_le (v s : ℝ) (hv : 0 < v) (y u x : E)
    (hu : u ∈ ball y 1) :
    ‖weightDeriv v s u x‖ ≤ (1 / v) * (‖y‖ + 1 + |s| * ‖x‖) := by
  have huw : ‖u - y‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hu
  have hunorm : ‖u‖ ≤ ‖y‖ + 1 := by
    calc
      ‖u‖ = ‖(u-y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖u-y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ ‖y‖ + 1 := by linarith
  have hres : ‖u - s • x‖ ≤ ‖y‖ + 1 + |s| * ‖x‖ := by
    calc
      _ ≤ ‖u‖ + ‖s • x‖ := norm_sub_le _ _
      _ = ‖u‖ + |s| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ _ := by linarith
  rw [weightDeriv, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos (weight_pos v s u x), abs_of_pos hv]
  exact mul_le_mul (div_le_div_of_nonneg_right (weight_le_one v s hv u x) hv.le)
    hres (norm_nonneg _) (by positivity)

lemma integrable_weightDeriv (μ : Measure E) [IsFiniteMeasure μ]
    (v s : ℝ) (hv : 0 < v) (hMoment : Integrable (id : E → E) μ) (y : E) :
    Integrable (weightDeriv v s y) μ := by
  have hb : Integrable (fun x : E => (1 / v) * (‖y‖ + 1 + |s| * ‖x‖)) μ :=
    ((integrable_const (‖y‖ + 1)).add (hMoment.norm.const_mul |s|)).const_mul (1 / v)
  refine hb.mono' ?_ (ae_of_all μ fun x => norm_weightDeriv_le v s hv y y x (mem_ball_self one_pos))
  unfold weightDeriv weight
  exact Continuous.aestronglyMeasurable (by fun_prop)

/-- The Fréchet derivative of the Gaussian mixture can be passed through
the input expectation. The local integrable bound is a constant plus a
constant times the norm of the input, so only a first moment is needed. -/
theorem hasFDerivAt_partition (μ : Measure E) [IsFiniteMeasure μ]
    (v s : ℝ) (hv : 0 < v) (hMoment : Integrable (id : E → E) μ) (y : E) :
    HasFDerivAt (partition μ v s)
      (∫ x, weightDeriv v s y x ∂μ) y := by
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds y one_pos)
  · exact Eventually.of_forall fun u => (integrable_weight μ v s hv u).aestronglyMeasurable
  · exact integrable_weight μ v s hv y
  · exact (integrable_weightDeriv μ v s hv hMoment y).aestronglyMeasurable
  · exact ae_of_all μ fun x u hu => norm_weightDeriv_le v s hv y u x hu
  · exact ((integrable_const (‖y‖ + 1)).add
        (hMoment.norm.const_mul |s|)).const_mul (1 / v)
  · exact ae_of_all μ fun x u _ => hasFDerivAt_weight v s u x

omit [FiniteDimensional ℝ E] in
/-- Weighted means are integrable, since the likelihood is bounded by one. -/
lemma integrable_weighted_input (μ : Measure E) [IsFiniteMeasure μ]
    (v s : ℝ) (hv : 0 < v) (hMoment : Integrable (id : E → E) μ) (y : E) :
    Integrable (fun x => weight v s y x • x) μ := by
  have hbound : ∀ᵐ x ∂μ, ‖weight v s y x‖ ≤ 1 := by
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_pos (weight_pos v s y x)]
    exact weight_le_one v s hv y x
  exact hMoment.bdd_smul 1 (integrable_weight μ v s hv y).aestronglyMeasurable hbound

/-- Evaluate the derivative of the Gaussian mixture as one inner-product
functional. -/
theorem integral_weightDeriv (μ : Measure E) [IsFiniteMeasure μ]
    (v s : ℝ) (hv : 0 < v) (hMoment : Integrable (id : E → E) μ) (y : E) :
    (∫ x, weightDeriv v s y x ∂μ) =
      (-1 / v) • innerSL ℝ ((partition μ v s y) • y -
        s • ∫ x, weight v s y x • x ∂μ) := by
  have hwx := integrable_weighted_input μ v s hv hMoment y
  have hwy := (integrable_weight μ v s hv y).smul_const y
  have hwxs : Integrable (fun x => s • weight v s y x • x) μ := hwx.smul s
  have hpoint (x : E) : weight v s y x • (y - s • x) =
      weight v s y x • y - s • (weight v s y x • x) := by
    rw [smul_sub, smul_comm (weight v s y x) s]
  have hWint : Integrable (fun x => weight v s y x • (y - s • x)) μ := by
    exact (hwy.sub hwxs).congr (ae_of_all _ fun x => (hpoint x).symm)
  have hWval : (∫ x, weight v s y x • (y - s • x) ∂μ) =
      (partition μ v s y) • y - s • ∫ x, weight v s y x • x ∂μ := by
    simp_rw [hpoint]
    rw [integral_sub hwy hwxs, integral_smul_const, integral_smul]
    rfl
  have hderivEq : weightDeriv v s y =
      fun x => (-1 / v) • innerSL ℝ (weight v s y x • (y - s • x)) := by
    funext x
    ext t
    simp [weightDeriv]
    ring
  rw [hderivEq, integral_smul, (innerSL ℝ (E := E)).integral_comp_comm hWint, hWval]

/-- The score of the Gaussian observation density is the conditional-noise
mean divided by its variance. In this formula the posterior mean is given
by the explicit Gaussian likelihood-weighted distribution.

For a density obtained by multiplying `partition` by a positive
normalizing constant, the same derivative of the logarithm holds. -/
theorem hasFDerivAt_log_partition (μ : Measure E) [IsProbabilityMeasure μ]
    (v s : ℝ) (hv : 0 < v) (hMoment : Integrable (id : E → E) μ) (y : E) :
    HasFDerivAt (fun y' => Real.log (partition μ v s y'))
      ((-1 / v) • innerSL ℝ (y - s • posteriorMean μ v s y)) y := by
  have hZ : 0 < partition μ v s y := partition_pos μ v s hv y
  have hd := (hasFDerivAt_partition μ v s hv hMoment y).log hZ.ne'
  rw [integral_weightDeriv μ v s hv hMoment y] at hd
  have heq : (partition μ v s y)⁻¹ •
      ((-1 / v) • innerSL ℝ ((partition μ v s y) • y -
        s • ∫ x, weight v s y x • x ∂μ)) =
      (-1 / v) • innerSL ℝ (y - s • posteriorMean μ v s y) := by
    ext t
    simp [posteriorMean]
    field_simp [hZ.ne']
  rw [heq] at hd
  exact hd

/-- Smoothness of the convolution density implies measurability of the
normalization as a function of the observation. -/
lemma partition_continuous (μ : Measure E) [IsFiniteMeasure μ]
    (v s : ℝ) (hv : 0 < v) (hMoment : Integrable (id : E → E) μ) :
    Continuous (partition μ v s) := by
  have hd : Differentiable ℝ (partition μ v s) :=
    fun y => (hasFDerivAt_partition μ v s hv hMoment y).differentiableAt
  exact hd.continuous

/-- Normalized Gaussian posterior as an actual measure kernel. -/
def posteriorKernel (μ : Measure E) [IsFiniteMeasure μ] (v s : ℝ) : Kernel E E :=
  (Kernel.const E μ).withDensity (fun y x =>
    ENNReal.ofReal (weight v s y x / partition μ v s y))

lemma posteriorKernel_density_measurable (μ : Measure E) [IsFiniteMeasure μ]
    (v s : ℝ) (hv : 0 < v) (hMoment : Integrable (id : E → E) μ) :
    Measurable (Function.uncurry (fun y x : E =>
      ENNReal.ofReal (weight v s y x / partition μ v s y))) := by
  have hc := partition_continuous μ v s hv hMoment
  unfold Function.uncurry weight
  exact ENNReal.measurable_ofReal.comp (by fun_prop)

lemma posteriorKernel_apply (μ : Measure E) [IsFiniteMeasure μ]
    (v s : ℝ) (hv : 0 < v) (hMoment : Integrable (id : E → E) μ) (y : E) :
    posteriorKernel μ v s y =
      μ.withDensity (fun x => ENNReal.ofReal (weight v s y x / partition μ v s y)) := by
  rw [posteriorKernel, Kernel.withDensity_apply _
    (posteriorKernel_density_measurable μ v s hv hMoment), Kernel.const_apply]

/-- The posterior really is a probability kernel. -/
theorem isMarkovKernel_posterior (μ : Measure E) [IsProbabilityMeasure μ]
    (v s : ℝ) (hv : 0 < v) (hMoment : Integrable (id : E → E) μ) :
    IsMarkovKernel (posteriorKernel μ v s) := by
  constructor
  intro y
  constructor
  rw [posteriorKernel_apply μ v s hv hMoment y, withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  have hZ := partition_pos μ v s hv y
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_weight μ v s hv y).div_const _)
    (ae_of_all μ fun x => div_nonneg (weight_pos v s y x).le hZ.le)]
  rw [integral_div]
  change ENNReal.ofReal (partition μ v s y / partition μ v s y) = 1
  rw [div_self hZ.ne', ENNReal.ofReal_one]

/-- The weighted formula used in the score is the actual expectation under
the posterior kernel. -/
theorem posteriorMean_eq_integral (μ : Measure E) [IsProbabilityMeasure μ]
    (v s : ℝ) (hv : 0 < v) (hMoment : Integrable (id : E → E) μ) (y : E) :
    (∫ x, x ∂posteriorKernel μ v s y) = posteriorMean μ v s y := by
  have hZ := partition_pos μ v s hv y
  rw [posteriorKernel_apply μ v s hv hMoment y]
  rw [integral_withDensity_eq_integral_toReal_smul
    (by unfold weight; fun_prop) (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x, (weight v s y x / partition μ v s y) • x ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [ENNReal.toReal_ofReal (div_nonneg (weight_pos v s y x).le hZ.le)]
    _ = _ := by
      unfold posteriorMean
      have heq (x : E) : (weight v s y x / partition μ v s y) • x =
          (partition μ v s y)⁻¹ • (weight v s y x • x) := by
        rw [← mul_smul, div_eq_mul_inv, mul_comm]
      simp_rw [heq]
      rw [integral_smul]

/-- The Bayes factorization of the joint distribution weighted by a Gaussian
likelihood with prefactor `c`. The base measure `ν` can be Lebesgue measure;
this theorem applies to any s-finite base measure. -/
theorem posterior_factorization (ν μ : Measure E) [SFinite ν] [IsProbabilityMeasure μ]
    (v s c : ℝ) (hv : 0 < v) (hc : 0 ≤ c)
    (hMoment : Integrable (id : E → E) μ) :
    (ν.withDensity (fun y => ENNReal.ofReal (c * partition μ v s y))).compProd
      (posteriorKernel μ v s) =
        (ν.prod μ).withDensity (fun p => ENNReal.ofReal (c * weight v s p.1 p.2)) := by
  have : IsMarkovKernel ((Kernel.const E μ).withDensity (fun y x =>
      ENNReal.ofReal (weight v s y x / partition μ v s y))) :=
    isMarkovKernel_posterior μ v s hv hMoment
  have hπ : Measurable (partition μ v s) := (partition_continuous μ v s hv hMoment).measurable
  have h1 : Measurable (fun y => ENNReal.ofReal (c * partition μ v s y)) := by fun_prop
  have h2 := posteriorKernel_density_measurable μ v s hv hMoment
  unfold posteriorKernel
  rw [Measure.compProd_withDensity (κ := Kernel.const E μ) h2, Measure.compProd_const, prod_withDensity_left h1]
  have h1' : Measurable (fun p : E × E => ENNReal.ofReal (c * partition μ v s p.1)) :=
    h1.comp measurable_fst
  have h2' : Measurable (fun p : E × E =>
      ENNReal.ofReal (weight v s p.1 p.2 / partition μ v s p.1)) := h2
  rw [← withDensity_mul _ h1' h2']
  congr 1
  funext p
  simp only [Pi.mul_apply]
  have hZ := partition_pos μ v s hv p.1
  rw [← ENNReal.ofReal_mul (mul_nonneg hc hZ.le)]
  congr 1
  field_simp [hZ.ne']

end GaussianZ.V11.Score
