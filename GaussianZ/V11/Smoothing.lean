import GaussianZ.V11.VectorEntropy
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finiteness of differential entropy after Gaussian smoothing

The density and logarithmic estimates concern genuine measures. The sole
analytic premise of the smoothing theorem is the explicit Euclidean Gaussian
Lebesgue-density formula, which is stated separately along with the Gaussian
entropy calculations.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GaussianZ.V11
namespace Smoothing

variable {n : ℕ}

/-- Log of the normalizing constant of the positive-variance block Gaussian. -/
def gaussianLogNormalizer (n : ℕ) (v : ℝ) : ℝ :=
  -(n : ℝ) * Real.log (2 * Real.pi * v) / 2

/-- Explicit zero-mean isotropic Gaussian density. -/
def gaussianDensity (v : ℝ) (y : Block n) : ℝ :=
  Real.exp (gaussianLogNormalizer n v - ‖y‖ ^ 2 / (2 * v))

/-- A finite Gaussian mixture has the density obtained by integrating the
pointwise shifted Gaussian densities against the smoothing input. -/
def smoothedDensity (P : Measure (Block n)) (v : ℝ) (y : Block n) : ℝ :=
  ∫ x, gaussianDensity v (y-x) ∂P

/-- The explicit Gaussian density formula, isolated from the smoothing proof.
This is a hypothesis of subsequent theorems (not a declared axiom). -/
def GaussianDensityFormula (n : ℕ) : Prop :=
  ∀ v : ℝ, 0 < v → isotropicGaussian (0 : Block n) v =
    volume.withDensity (fun y => ENNReal.ofReal (gaussianDensity v y))

/-- The Gaussian density premise is proved by the vector Gaussian density theorem. -/
theorem gaussianDensityFormula (n : ℕ) : GaussianDensityFormula n := by
  intro v hv
  simpa [gaussianDensity, gaussianLogNormalizer] using
    isotropicGaussian_eq_withDensity (0 : Block n) hv

@[fun_prop] theorem gaussianDensity_measurable (v : ℝ) :
    Measurable (gaussianDensity v : Block n → ℝ) := by
  unfold gaussianDensity
  fun_prop

theorem gaussianDensity_pos (v : ℝ) (y : Block n) :
    0 < gaussianDensity v y := Real.exp_pos _

theorem gaussianDensity_le (v : ℝ) (hv : 0 < v) (y : Block n) :
    gaussianDensity v y ≤ Real.exp (gaussianLogNormalizer n v) := by
  unfold gaussianDensity
  exact Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (sq_nonneg _) (by positivity)))

theorem gaussianDensity_integrable (P : Measure (Block n)) [IsProbabilityMeasure P]
    (v : ℝ) (hv : 0 < v) (y : Block n) :
    Integrable (fun x => gaussianDensity v (y-x)) P := by
  refine (integrable_const (Real.exp (gaussianLogNormalizer n v))).mono'
    ((gaussianDensity_measurable v).comp (by fun_prop)).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (gaussianDensity_pos _ _)]
    exact gaussianDensity_le v hv _

@[fun_prop] theorem smoothedDensity_measurable (P : Measure (Block n))
    [IsProbabilityMeasure P] (v : ℝ) : Measurable (smoothedDensity P v) := by
  unfold smoothedDensity
  have hf : StronglyMeasurable (fun y x : Block n => gaussianDensity v (y-x)).uncurry := by
    exact (show Measurable (fun p : Block n × Block n => gaussianDensity v (p.1-p.2)) by fun_prop).stronglyMeasurable
  exact (hf.integral_prod_right').measurable

theorem smoothedDensity_pos (P : Measure (Block n)) [IsProbabilityMeasure P]
    (v : ℝ) (hv : 0 < v) (y : Block n) : 0 < smoothedDensity P v y := by
  unfold smoothedDensity gaussianDensity
  exact integral_exp_pos (gaussianDensity_integrable P v hv y)

theorem smoothedDensity_le (P : Measure (Block n)) [IsProbabilityMeasure P]
    (v : ℝ) (hv : 0 < v) (y : Block n) :
    smoothedDensity P v y ≤ Real.exp (gaussianLogNormalizer n v) := by
  unfold smoothedDensity
  calc
    _ ≤ ∫ _ : Block n, Real.exp (gaussianLogNormalizer n v) ∂P :=
      integral_mono (gaussianDensity_integrable P v hv y) (integrable_const _)
        (fun x => gaussianDensity_le v hv _)
    _ = _ := by simp

/-- Translation carries a density to the translated density while preserving
Lebesgue measure. No smoothness of the density is needed. -/
theorem map_add_withDensity (f : Block n → ℝ≥0∞) (hf : Measurable f) (x : Block n) :
    (volume.withDensity f).map (fun y => x+y) =
      volume.withDensity (fun y => f (y-x)) := by
  classical
  have hshift : Measurable (fun y : Block n => x+y) := by fun_prop
  ext s hs
  rw [Measure.map_apply hshift hs, withDensity_apply _ (hshift hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (hshift hs), ← lintegral_indicator hs]
  have h := lintegral_map (μ := (volume : Measure (Block n)))
      (f := s.indicator (fun y => f (y-x))) ((hf.comp (by fun_prop)).indicator hs) hshift
  rw [show (volume : Measure (Block n)).map (fun y => x+y) = volume from
    map_add_left_eq_self volume x] at h
  rw [h]
  congr 1
  funext y
  change (if x+y ∈ s then f y else 0) = (if x+y ∈ s then f (x+y-x) else 0)
  simp [add_comm x y]

/-- Convolution of an arbitrary probability measure with a finite measure
having a density is itself absolutely continuous, with explicit mixture
Radon–Nikodym density. -/
theorem independentSum_withDensity (P Q : Measure (Block n))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Block n → ℝ≥0∞) (hf : Measurable f)
    (hQ : Q = volume.withDensity f) :
    independentSum P Q = volume.withDensity (fun y => ∫⁻ x, f (y-x) ∂P) := by
  ext s hs
  have hmap : Measurable (fun p : Block n × Block n => p.1+p.2) := by fun_prop
  rw [independentSum, Measure.map_apply hmap hs, Measure.prod_apply (hmap hs)]
  calc
    _ = ∫⁻ x, (volume.withDensity (fun y => f (y-x))) s ∂P := by
      congr 1
      funext x
      rw [hQ, ← map_add_withDensity f hf x, Measure.map_apply (by fun_prop) hs]
      rfl
    _ = ∫⁻ x, ∫⁻ y in s, f (y-x) ∂volume ∂P := by simp only [withDensity_apply _ hs]
    _ = ∫⁻ y in s, ∫⁻ x, f (y-x) ∂P ∂volume := by
      exact lintegral_lintegral_swap (by fun_prop)
    _ = _ := by rw [withDensity_apply _ hs]

/-- The explicit real-valued mixture density is the Lebesgue density of the
smoothed distribution. -/
theorem independentSum_gaussian_withDensity (hDensity : GaussianDensityFormula n)
    (P : Measure (Block n)) [IsProbabilityMeasure P] (v : ℝ) (hv : 0 < v) :
    independentSum P (isotropicGaussian 0 v) =
      volume.withDensity (fun y => ENNReal.ofReal (smoothedDensity P v y)) := by
  rw [independentSum_withDensity P _ _ (by fun_prop) (hDensity v hv)]
  congr 1
  funext y
  symm
  exact ofReal_integral_eq_lintegral_ofReal (gaussianDensity_integrable P v hv y)
    (ae_of_all _ fun x => (gaussianDensity_pos _ _).le)

/-- Absolute continuity is an immediate consequence of the mixture density. -/
theorem independentSum_gaussian_ac (hDensity : GaussianDensityFormula n)
    (P : Measure (Block n)) [IsProbabilityMeasure P] (v : ℝ) (hv : 0 < v) :
    independentSum P (isotropicGaussian 0 v) ≪ volume := by
  rw [independentSum_gaussian_withDensity hDensity P v hv]
  exact withDensity_absolutelyContinuous _ _

/-- The mixture Radon–Nikodym derivative equals the positive bounded density
for Lebesgue-a.e. output. -/
theorem independentSum_gaussian_rnDeriv_ae (hDensity : GaussianDensityFormula n)
    (P : Measure (Block n)) [IsProbabilityMeasure P] (v : ℝ) (hv : 0 < v) :
    (independentSum P (isotropicGaussian 0 v)).rnDeriv volume =ᵐ[volume]
      fun y => ENNReal.ofReal (smoothedDensity P v y) := by
  rw [independentSum_gaussian_withDensity hDensity P v hv]
  exact Measure.rnDeriv_withDensity _ (by fun_prop)

/-- A pointwise quadratic estimate for translating a Euclidean vector. -/
theorem squared_norm_sub_le (y x : Block n) :
    ‖y-x‖^2 ≤ 2*‖y‖^2 + 2*‖x‖^2 := by
  have h := norm_sub_le y x
  have hs : ‖y-x‖^2 ≤ (‖y‖+‖x‖)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 h
  nlinarith [sq_nonneg (‖y‖ - ‖x‖)]

theorem squared_norm_sub_integrable (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) (y : Block n) :
    Integrable (fun x => ‖y-x‖^2) P := by
  have hdom : Integrable (fun x => 2*‖y‖^2 + 2*‖x‖^2) P :=
    (integrable_const _).add (hP.const_mul 2)
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact squared_norm_sub_le y x

theorem squared_norm_sub_integral_le (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) (y : Block n) :
    (∫ x, ‖y-x‖^2 ∂P) ≤ 2*‖y‖^2 + 2*secondMoment P := by
  have hdom : Integrable (fun x => 2*‖y‖^2 + 2*‖x‖^2) P :=
    (integrable_const _).add (hP.const_mul 2)
  calc
    _ ≤ ∫ x, (2*‖y‖^2 + 2*‖x‖^2) ∂P :=
      integral_mono (squared_norm_sub_integrable P hP y) hdom (squared_norm_sub_le y)
    _ = _ := by
      rw [integral_add (integrable_const _) (hP.const_mul 2), integral_const, integral_const_mul]
      simp [secondMoment]

/-- Jensen's inequality gives a quadratic lower bound on the log density of
any finite-second-moment Gaussian mixture. -/
theorem smoothedDensity_log_lower (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) (v : ℝ) (hv : 0 < v) (y : Block n) :
    gaussianLogNormalizer n v - (‖y‖^2 + secondMoment P) / v ≤
      Real.log (smoothedDensity P v y) := by
  let f : Block n → ℝ := fun x => gaussianLogNormalizer n v - ‖y-x‖^2/(2*v)
  have hres : Integrable (fun x => ‖y-x‖^2) P := squared_norm_sub_integrable P hP y
  have hf : Integrable f P := (integrable_const _).sub (hres.div_const _)
  have he : Integrable (Real.exp ∘ f) P := gaussianDensity_integrable P v hv y
  have hJ : Real.exp (∫ x, f x ∂P) ≤ smoothedDensity P v y :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _) hf he
  have hlo := Real.log_le_log (Real.exp_pos _) hJ
  rw [Real.log_exp] at hlo
  have heq : (∫ x, f x ∂P) =
      gaussianLogNormalizer n v - (∫ x, ‖y-x‖^2 ∂P)/(2*v) := by
    unfold f
    rw [integral_sub (integrable_const _) (hres.div_const _), integral_const, integral_div]
    simp
  rw [heq] at hlo
  have hresLe := squared_norm_sub_integral_le P hP y
  have hr : (∫ x, ‖y-x‖^2 ∂P) / (2*v) ≤ (‖y‖^2 + secondMoment P)/v := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2*v) hv).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hresLe) hv.le]
  linarith

/-- The logarithm also admits a uniform upper bound. -/
theorem smoothedDensity_log_upper (P : Measure (Block n)) [IsProbabilityMeasure P]
    (v : ℝ) (hv : 0 < v) (y : Block n) :
    Real.log (smoothedDensity P v y) ≤ gaussianLogNormalizer n v := by
  have h := Real.log_le_log (smoothedDensity_pos P v hv y) (smoothedDensity_le P v hv y)
  simpa using h

/-- Absolute log-density is controlled by an integrable quadratic. -/
theorem smoothedDensity_abs_log_le (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) (v : ℝ) (hv : 0 < v) (y : Block n) :
    |Real.log (smoothedDensity P v y)| ≤
      |gaussianLogNormalizer n v| + (‖y‖^2 + secondMoment P)/v := by
  have hlo := smoothedDensity_log_lower P hP v hv y
  have hhi := smoothedDensity_log_upper P v hv y
  have hnonneg : 0 ≤ (‖y‖^2 + secondMoment P)/v := by
    have hs : 0 ≤ secondMoment P := integral_nonneg fun _ => sq_nonneg _
    positivity
  have hA := abs_nonneg (gaussianLogNormalizer n v)
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (gaussianLogNormalizer n v)]
  · linarith [le_abs_self (gaussianLogNormalizer n v)]

/-- The mixture log-density is integrable against any finite-second-moment
probability measure, in particular the smoothed output distribution. -/
theorem smoothedDensity_log_integrable (P Q : Measure (Block n))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : HasFiniteSecondMoment P) (hQ : HasFiniteSecondMoment Q)
    (v : ℝ) (hv : 0 < v) :
    Integrable (fun y => Real.log (smoothedDensity P v y)) Q := by
  have hdom : Integrable (fun y => |gaussianLogNormalizer n v| + (‖y‖^2 + secondMoment P)/v) Q :=
    (integrable_const _).add ((hQ.add (integrable_const _)).div_const _)
  refine hdom.mono' (Real.measurable_log.comp (smoothedDensity_measurable P v)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs]
  exact smoothedDensity_abs_log_le P hP v hv y

/-- Every Gaussian-smoothed finite-second-moment trial distribution has
finite differential entropy, with no density assumption on its input. -/
theorem independentSum_gaussian_finiteEntropy (hDensity : GaussianDensityFormula n)
    (P : Measure (Block n)) [IsProbabilityMeasure P] (hP : HasFiniteSecondMoment P)
    (v : ℝ) (hv : 0 < v) :
    HasFiniteDifferentialEntropy (independentSum P (isotropicGaussian 0 v)) := by
  let Q := independentSum P (isotropicGaussian 0 v)
  have : IsProbabilityMeasure Q := by
    change IsProbabilityMeasure ((P.prod (isotropicGaussian 0 v)).map _)
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  have hQ := independentSum_finiteSecondMoment P (isotropicGaussian 0 v) hP
    (isotropicGaussian_finiteSecondMoment 0 v)
  have hac : Q ≪ volume := independentSum_gaussian_ac hDensity P v hv
  refine ⟨hac, ?_⟩
  have hrn : Q.rnDeriv volume =ᵐ[Q] fun y => ENNReal.ofReal (smoothedDensity P v y) :=
    hac.ae_le (independentSum_gaussian_rnDeriv_ae hDensity P v hv)
  have hEq : (fun y => Real.log (smoothedDensity P v y)) =ᵐ[Q]
      fun y => Real.log ((Q.rnDeriv volume y).toReal) := by
    filter_upwards [hrn] with y hy
    rw [hy, ENNReal.toReal_ofReal (smoothedDensity_pos P v hv y).le]
  exact (smoothedDensity_log_integrable P Q hP hQ v hv).congr hEq

/-- The smoothed density is jointly measurable in the auxiliary state and the
output, for a completely arbitrary Markov input kernel. -/
theorem smoothedDensity_kernel_measurable {U : Type*} [MeasurableSpace U]
    (κ : Kernel U (Block n)) [IsMarkovKernel κ] (v : ℝ) :
    Measurable (fun p : U × Block n => smoothedDensity (κ p.1) v p.2) := by
  let ξ : Kernel (U × Block n) (Block n) := κ.comap Prod.fst measurable_fst
  have hmeas : StronglyMeasurable (fun p : (U × Block n) × Block n =>
      gaussianDensity v (p.1.2-p.2)) := by
    exact (show Measurable _ by fun_prop).stronglyMeasurable
  have hh := (hmeas.integral_kernel_prod_right' (κ := ξ)).measurable
  simpa [smoothedDensity, ξ, Kernel.comap_apply] using hh

/-- Evaluate the differential entropy using the explicit mixture density.
The identity is valid as a formal Bochner identity even before integrability
has been established. -/
theorem differentialEntropy_independentSum_gaussian (P : Measure (Block n))
    [IsProbabilityMeasure P] (v : ℝ) (hv : 0 < v) :
    differentialEntropy (independentSum P (isotropicGaussian 0 v)) =
      -∫ y, Real.log (smoothedDensity P v y) ∂(independentSum P (isotropicGaussian 0 v)) := by
  let Q := independentSum P (isotropicGaussian 0 v)
  have hac : Q ≪ volume := independentSum_gaussian_ac (gaussianDensityFormula n) P v hv
  have hrn : Q.rnDeriv volume =ᵐ[Q] fun y => ENNReal.ofReal (smoothedDensity P v y) :=
    hac.ae_le (independentSum_gaussian_rnDeriv_ae (gaussianDensityFormula n) P v hv)
  unfold differentialEntropy
  congr 1
  apply integral_congr_ae
  filter_upwards [hrn] with y hy
  rw [hy, ENNReal.toReal_ofReal (smoothedDensity_pos P v hv y).le]

/-- The absolute differential entropy of the smoothed distribution is
bounded by its input and output second moments. -/
theorem abs_entropy_independentSum_gaussian_le (P : Measure (Block n))
    [IsProbabilityMeasure P] (hP : HasFiniteSecondMoment P) (v : ℝ) (hv : 0 < v) :
    |differentialEntropy (independentSum P (isotropicGaussian 0 v))| ≤
      |gaussianLogNormalizer n v| +
        (secondMoment (independentSum P (isotropicGaussian 0 v)) + secondMoment P)/v := by
  let Q := independentSum P (isotropicGaussian 0 v)
  have : IsProbabilityMeasure Q := by
    change IsProbabilityMeasure ((P.prod (isotropicGaussian 0 v)).map _)
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  have hQ : HasFiniteSecondMoment Q := independentSum_finiteSecondMoment P (isotropicGaussian 0 v)
    hP (isotropicGaussian_finiteSecondMoment 0 v)
  rw [differentialEntropy_independentSum_gaussian P v hv, abs_neg]
  have hdom : Integrable (fun y => |gaussianLogNormalizer n v| + (‖y‖^2 + secondMoment P)/v) Q :=
    (integrable_const _).add ((hQ.add (integrable_const _)).div_const _)
  change |∫ y, Real.log (smoothedDensity P v y) ∂Q| ≤ _
  calc
    _ ≤ ∫ y, ‖Real.log (smoothedDensity P v y)‖ ∂Q := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun y => Real.log (smoothedDensity P v y))
    _ ≤ ∫ y, (|gaussianLogNormalizer n v| + (‖y‖^2 + secondMoment P)/v) ∂Q := by
      apply integral_mono (smoothedDensity_log_integrable P Q hP hQ v hv).norm hdom
      intro y
      simpa only [Real.norm_eq_abs] using smoothedDensity_abs_log_le P hP v hv y
    _ = _ := by
      have hsum : Integrable (fun y : Block n => ‖y‖^2 + secondMoment P) Q :=
        hQ.add (integrable_const _)
      have hdiv : Integrable (fun y : Block n => (‖y‖^2 + secondMoment P)/v) Q := hsum.div_const _
      have hQ' : Integrable (fun y : Block n => ‖y‖^2) Q := hQ
      rw [integral_add (integrable_const _) hdiv,
        integral_const, integral_div, integral_add hQ' (integrable_const _), integral_const]
      simp [secondMoment, Q]

/-- The conditional second moments of a kernel are integrable over the
auxiliary whenever its marginal distribution has finite second moments. -/
theorem integrable_conditionalSecondMoment {U : Type*} [MeasurableSpace U]
    (μ : Measure U) [IsProbabilityMeasure μ]
    (κ : Kernel U (Block n)) [IsMarkovKernel κ]
    (hκ : HasFiniteSecondMoment (μ.bind ⇑κ)) :
    Integrable (fun u => secondMoment (κ u)) μ := by
  have hh := Measure.integrable_integral_norm_of_integrable_comp hκ
  convert hh using 1
  funext u
  unfold secondMoment
  apply integral_congr_ae
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖y‖))]

/-- Finite conditional differential entropy of a Gaussian-smoothed input
kernel follows from one finite second moment of its marginal distribution.
Both the measurability and integrability of conditional entropy are proved. -/
theorem finiteConditionalEntropy_addIndependent_gaussian {U : Type*} [MeasurableSpace U]
    (μ : Measure U) [IsProbabilityMeasure μ]
    (κ : Kernel U (Block n)) [IsMarkovKernel κ]
    (hκ : HasFiniteSecondMoment (μ.bind ⇑κ)) (v : ℝ) (hv : 0 < v) :
    HasFiniteConditionalDifferentialEntropy μ (addIndependent κ (isotropicGaussian 0 v)) := by
  let ξ := addIndependent κ (isotropicGaussian 0 v)
  have : IsMarkovKernel ξ := by dsimp [ξ]; infer_instance
  have hκ_ae : ∀ᵐ u ∂μ, HasFiniteSecondMoment (κ u) :=
    Measure.ae_integrable_of_integrable_comp hκ
  have hξ : HasFiniteSecondMoment (μ.bind ⇑ξ) := by
    dsimp [ξ]
    rw [bind_addIndependent]
    exact independentSum_finiteSecondMoment (μ.bind ⇑κ) (isotropicGaussian 0 v)
      hκ (isotropicGaussian_finiteSecondMoment 0 v)
  change HasFiniteConditionalDifferentialEntropy μ ξ
  refine ⟨?_, ?_⟩
  · filter_upwards [hκ_ae] with u hu
    dsimp [ξ]
    rw [addIndependent_apply]
    exact independentSum_gaussian_finiteEntropy (gaussianDensityFormula n) (κ u) hu v hv
  · have hmeas : StronglyMeasurable (fun p : U × Block n =>
        Real.log (smoothedDensity (κ p.1) v p.2)) :=
      (Real.measurable_log.comp (smoothedDensity_kernel_measurable κ v)).stronglyMeasurable
    have hmeasEnt : AEStronglyMeasurable (fun u => differentialEntropy (ξ u)) μ := by
      have hh := (hmeas.integral_kernel_prod_right' (κ := ξ)).neg
      have heq : (fun u => differentialEntropy (ξ u)) =
          fun u => -∫ y, Real.log (smoothedDensity (κ u) v y) ∂ξ u := by
        funext u
        dsimp [ξ]
        rw [addIndependent_apply, differentialEntropy_independentSum_gaussian (κ u) v hv]
      rw [heq]
      exact hh.aestronglyMeasurable
    have hdom : Integrable (fun u => |gaussianLogNormalizer n v| +
        (secondMoment (ξ u) + secondMoment (κ u))/v) μ :=
      (integrable_const _).add (((integrable_conditionalSecondMoment μ ξ hξ).add
        (integrable_conditionalSecondMoment μ κ hκ)).div_const _)
    refine hdom.mono' hmeasEnt ?_
    filter_upwards [hκ_ae] with u hu
    rw [Real.norm_eq_abs]
    change |differentialEntropy (addIndependent κ (isotropicGaussian 0 v) u)| ≤ _
    dsimp [ξ]
    rw [addIndependent_apply]
    exact abs_entropy_independentSum_gaussian_le (κ u) hu v hv

/-- Reordering the independent noise and second-user input does not change the
conditional output. -/
theorem addIndependent_swap {U : Type*} [MeasurableSpace U]
    (κ : Kernel U (Block n)) [IsMarkovKernel κ]
    (P Q : Measure (Block n)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    addIndependent (addIndependent κ P) Q = addIndependent (addIndependent κ Q) P := by
  ext1 u
  simp only [addIndependent_apply]
  change ((κ u).conv P).conv Q = ((κ u).conv Q).conv P
  rw [Measure.conv_assoc, Measure.conv_assoc, Measure.conv_comm P Q]

/-- All four differential entropies appearing in any admissible Gaussian-Z
trial are finite for a positive second noise variance. -/
theorem trial_outputsFinite {U : Type*} [MeasurableSpace U]
    (trial : Trial n U) (N₂ : ℝ) (hN₂ : 0 < N₂) : trial.OutputsFinite N₂ := by
  let ξ := addIndependent trial.P_Y1_given_U trial.P_X2
  have : IsMarkovKernel ξ := by dsimp [ξ]; infer_instance
  have hξ : HasFiniteSecondMoment (trial.P_U.bind ⇑ξ) := by
    dsimp [ξ]
    rw [bind_addIndependent]
    exact independentSum_finiteSecondMoment trial.P_Y1 trial.P_X2
      trial.finiteMoment_Y1 trial.finitePower_X2
  have hY2 : trial.P_Y2_given_U N₂ = addIndependent ξ (isotropicGaussian 0 N₂) := by
    unfold Trial.P_Y2_given_U Trial.P_T_given_U
    exact addIndependent_swap trial.P_Y1_given_U _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Trial.P_Y2
    rw [hY2, bind_addIndependent]
    exact independentSum_gaussian_finiteEntropy (gaussianDensityFormula n)
      (trial.P_U.bind ⇑ξ) hξ N₂ hN₂
  · rw [hY2]
    exact finiteConditionalEntropy_addIndependent_gaussian trial.P_U ξ hξ N₂ hN₂
  · exact finiteConditionalEntropy_addIndependent_gaussian trial.P_U trial.P_X1_given_U
      trial.finitePower_X1 1 (by norm_num)
  · exact finiteConditionalEntropy_addIndependent_gaussian trial.P_U trial.P_Y1_given_U
      trial.finiteMoment_Y1 N₂ hN₂

end Smoothing
end GaussianZ.V11
