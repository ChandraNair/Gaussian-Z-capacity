import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Log-integrals of exponentials: posterior Jensen and Hölder interpolation

The weighted inequality for arbitrary exponent functions is the measure-level
interpolation step of (7). The convexity of the logarithm of an exponential
affine mixture gives the conditional Jensen step of (8).
-/
noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace GaussianZ.V11.LogMixture
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- Log-sum-exp Hölder inequality, for a general probability distribution.
All expectations here have their genuine finite-real interpretation. -/
theorem log_integral_exp_weighted (f g : Ω → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hf : Integrable (fun x => Real.exp (f x)) ν)
    (hg : Integrable (fun x => Real.exp (g x)) ν)
    (hfg : Integrable (fun x => Real.exp (a*f x+b*g x)) ν) :
    Real.log (∫ x, Real.exp (a*f x+b*g x) ∂ν) ≤
      a*Real.log (∫ x, Real.exp (f x) ∂ν) +
      b*Real.log (∫ x, Real.exp (g x) ∂ν) := by
  have hH := ENNReal.lintegral_mul_norm_pow_le
    (f := fun x => ENNReal.ofReal (Real.exp (f x)))
    (g := fun x => ENNReal.ofReal (Real.exp (g x)))
    (ENNReal.measurable_ofReal.comp_aemeasurable hf.1.aemeasurable)
    (ENNReal.measurable_ofReal.comp_aemeasurable hg.1.aemeasurable) ha hb hab
  have hpoint (x : Ω) : ENNReal.ofReal (Real.exp (a*f x+b*g x)) =
      (ENNReal.ofReal (Real.exp (f x)))^a * (ENNReal.ofReal (Real.exp (g x)))^b := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
      Real.exp_add, mul_comm a, mul_comm b, Real.exp_mul, Real.exp_mul]
  rw [← lintegral_congr hpoint] at hH
  have hFpos : 0 < ∫ x, Real.exp (f x) ∂ν := integral_exp_pos hf
  have hGpos : 0 < ∫ x, Real.exp (g x) ∂ν := integral_exp_pos hg
  have hFGpos : 0 < ∫ x, Real.exp (a*f x+b*g x) ∂ν := integral_exp_pos hfg
  rw [← ofReal_integral_eq_lintegral_ofReal hfg (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)),
      ← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)),
      ← ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)),
      ENNReal.ofReal_rpow_of_pos hFpos,
      ENNReal.ofReal_rpow_of_pos hGpos,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hFpos.le _)] at hH
  have hprodpos : 0 < (∫ x, Real.exp (f x) ∂ν)^a * (∫ x, Real.exp (g x) ∂ν)^b :=
    mul_pos (Real.rpow_pos_of_pos hFpos _) (Real.rpow_pos_of_pos hGpos _)
  have hReal := (ENNReal.ofReal_le_ofReal_iff hprodpos.le).1 hH
  have hLog := (Real.log_le_log_iff hFGpos hprodpos).2 hReal
  rw [Real.log_mul (Real.rpow_pos_of_pos hFpos _).ne' (Real.rpow_pos_of_pos hGpos _).ne',
    Real.log_rpow hFpos, Real.log_rpow hGpos] at hLog
  exact hLog

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The exponent in the Gaussian mixture density ratio of (8). -/
def exponent (q : E) (C : ℝ) (y j : E) : ℝ :=
  -‖q-j‖^2 / (2*C) - ⟪y-q,q-j⟫ / C

variable {νE : Measure E} [IsProbabilityMeasure νE]

/-- The exponent is bounded above, by completing the square. -/
theorem exponent_le {C : ℝ} (hC : 0 < C) (q y j : E) :
    exponent q C y j ≤ ‖y-q‖^2 / (2*C) := by
  have heq : exponent q C y j = -‖(q-j)+(y-q)‖^2 / (2*C) + ‖y-q‖^2 / (2*C) := by
    unfold exponent
    rw [norm_add_sq_real, real_inner_comm (q-j) (y-q)]
    ring
  rw [heq]
  have h := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ‖(q-j)+(y-q)‖))
    (by positivity : 0 ≤ 2*C)
  linarith

theorem integrable_exp_exponent {C : ℝ} (hC : 0 < C) (q y : E) :
    Integrable (fun j => Real.exp (exponent q C y j)) νE := by
  apply (integrable_const (Real.exp (‖y-q‖^2 / (2*C)))).mono'
  · unfold exponent
    exact (by fun_prop : Continuous (fun j : E => Real.exp (-‖q-j‖^2/(2*C)-⟪y-q,q-j⟫/C))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun j => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (exponent_le hC q y j)

/-- Affine combination of the observation arguments leaves the exponent affine
when the combination coefficients sum to one. -/
theorem exponent_affine (q y z j : E) (C a b : ℝ) (hab : a+b=1) :
    exponent q C (a • y + b • z) j =
      a * exponent q C y j + b * exponent q C z j := by
  unfold exponent
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left,
    inner_sub_left]
  linear_combination (-(‖q-j‖^2 / (2*C)) + ⟪q,q-j⟫/C) * (-hab)

/-- The logarithm of the exponential affine mixture is convex on the
whole observation space. -/
theorem convex_log_mixture {C : ℝ} (hC : 0 < C) (q : E) :
    ConvexOn ℝ univ (fun y => Real.log (∫ j, Real.exp (exponent q C y j) ∂νE)) := by
  refine ⟨convex_univ, ?_⟩
  intro y _ z _ a b ha hb hab
  simp only [smul_eq_mul]
  have hfg : Integrable (fun j => Real.exp (a*exponent q C y j + b*exponent q C z j)) νE := by
    convert integrable_exp_exponent (νE := νE) hC q (a • y + b • z) using 1
    ext j
    rw [exponent_affine q y z j C a b hab]
  have h := log_integral_exp_weighted (ν := νE) (exponent q C y) (exponent q C z) a b ha hb hab
    (integrable_exp_exponent hC q y) (integrable_exp_exponent hC q z) hfg
  simpa only [exponent_affine q y z _ C a b hab] using h

/-- Lower quadratic bound, complementing `exponent_le`. -/
theorem lower_le_exponent {C : ℝ} (hC : 0 < C) (q y j : E) :
    -‖q-j‖^2 / C - ‖y-q‖^2 / (2*C) ≤ exponent q C y j := by
  unfold exponent
  have hsq : 0 ≤ ‖(y-q)-(q-j)‖^2 := sq_nonneg _
  rw [norm_sub_sq_real] at hsq
  have h : 0 ≤ (‖y-q‖^2 + ‖q-j‖^2 - 2*⟪y-q,q-j⟫) / (2*C) :=
    div_nonneg (by linarith) (by positivity)
  ring_nf at h ⊢
  linarith

/-- A finite quadratic moment in the mixture centers and a finite first
moment for the shifted center suffice for the two-sided logarithm bound. -/
theorem abs_log_mixture_le {C : ℝ} (hC : 0 < C) (q y : E)
    (hν1 : Integrable (fun j => q-j) νE)
    (hν2 : Integrable (fun j => ‖q-j‖^2) νE) :
    |Real.log (∫ j, Real.exp (exponent q C y j) ∂νE)| ≤
      (∫ j, ‖q-j‖^2 ∂νE) / C + ‖y-q‖^2 / (2*C) := by
  have hExp := integrable_exp_exponent (νE := νE) hC q y
  have hExpPos : 0 < ∫ j, Real.exp (exponent q C y j) ∂νE := integral_exp_pos hExp
  have hEx : Integrable (fun j => exponent q C y j) νE :=
    (hν2.neg.div_const _).sub ((hν1.const_inner (y-q)).div_const _)
  have hup : (∫ j, Real.exp (exponent q C y j) ∂νE) ≤ Real.exp (‖y-q‖^2 / (2*C)) := by
    calc
      _ ≤ ∫ j : E, Real.exp (‖y-q‖^2 / (2*C)) ∂νE :=
        integral_mono hExp (integrable_const _) (fun j => Real.exp_le_exp.mpr (exponent_le hC q y j))
      _ = _ := by simp
  have hlogUpper := (Real.log_le_log_iff hExpPos (Real.exp_pos _)).2 hup
  rw [Real.log_exp] at hlogUpper
  have hJ := ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun j : E => Set.mem_univ (exponent q C y j))) hEx hExp
  have hlogLower := (Real.log_le_log_iff (Real.exp_pos _) hExpPos).2 hJ
  rw [Real.log_exp] at hlogLower
  have hlower : -(∫ j, ‖q-j‖^2 ∂νE) / C - ‖y-q‖^2 / (2*C) ≤
      ∫ j, exponent q C y j ∂νE := by
    calc
      _ = ∫ j : E, -‖q-j‖^2 / C - ‖y-q‖^2 / (2*C) ∂νE := by
        have hsub := integral_sub (hν2.neg.div_const C) (integrable_const (‖y-q‖^2 / (2*C)))
        simp only [Pi.neg_apply] at hsub
        rw [hsub, integral_div, integral_neg]
        simp
      _ ≤ _ := integral_mono ((hν2.neg.div_const _).sub (integrable_const _)) hEx
        (lower_le_exponent hC q y)
  have hνnonneg : 0 ≤ (∫ j, ‖q-j‖^2 ∂νE) / C :=
    div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) hC.le
  rw [neg_div] at hlower
  apply abs_le.mpr
  constructor <;> linarith [hlogLower, hlower, hlogUpper]

/-- The log-mixture ratio has an integrable absolute value under finite
quadratic moments of the conditional observation and mixture centers. -/
theorem log_mixture_integrable [FiniteDimensional ℝ E]
    {C : ℝ} (hC : 0 < C) (q : E) {P : Measure E} [IsProbabilityMeasure P]
    (hν1 : Integrable (fun j => q-j) νE)
    (hν2 : Integrable (fun j => ‖q-j‖^2) νE)
    (hY2 : Integrable (fun y => ‖y-q‖^2) P) :
    Integrable (fun y => -Real.log (∫ j, Real.exp (exponent q C y j) ∂νE)) P := by
  have hConv := convex_log_mixture (νE := νE) hC q
  have hCont := continuousOn_univ.mp (hConv.continuousOn isOpen_univ)
  apply ((integrable_const ((∫ j, ‖q-j‖^2 ∂νE) / C)).add (hY2.div_const _)).mono'
  · exact hCont.neg.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun y => by
      rw [Real.norm_eq_abs, abs_neg]
      exact abs_log_mixture_le hC q y hν1 hν2)

/-- Conditional Jensen step of (8): if the conditional observation has
mean q, the expected logarithmic ratio is at most its value at q.
The conversion of the actual mutual information into this ratio remains a
separate conditional-KL identity. -/
theorem expected_negative_log_mixture_le [FiniteDimensional ℝ E]
    {C : ℝ} (hC : 0 < C) (q : E) {P : Measure E} [IsProbabilityMeasure P]
    (hY : Integrable (fun y : E => y) P)
    (hMean : (∫ y, y ∂P) = q)
    (hLog : Integrable (fun y => -Real.log (∫ j, Real.exp (exponent q C y j) ∂νE)) P) :
    (∫ y, -Real.log (∫ j, Real.exp (exponent q C y j) ∂νE) ∂P) ≤
      -Real.log (∫ j, Real.exp (exponent q C q j) ∂νE) := by
  let F : E → ℝ := fun y => Real.log (∫ j, Real.exp (exponent q C y j) ∂νE)
  have hConv : ConvexOn ℝ univ F := convex_log_mixture hC q
  have hCont : ContinuousOn F univ := hConv.continuousOn isOpen_univ
  have hConc : ConcaveOn ℝ univ (-F) := hConv.neg
  have h := hConc.le_map_integral hCont.neg isClosed_univ
    (Filter.Eventually.of_forall fun y : E => Set.mem_univ y) hY hLog
  simpa [F, Pi.neg_apply, hMean] using h

end GaussianZ.V11.LogMixture
