import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp

/-!
# The posterior-normalization functional

For a probability distribution ν on a real Hilbert space, define
`B_w(ν) = -∫ log (∫ exp (-‖q-j‖²/(2*w)) dν(j)) dν(q)`.
These results establish its bounds and monotonicity using the actual
Bochner integrals. In particular, no finite-valuedness is obtained by
silently assigning a value to a nonintegrable expectation.
-/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace GaussianZ.V11.Mixture

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Gaussian-shaped normalization, without the density prefactor. -/
def kernel (ν : Measure E) (w : ℝ) (q : E) : ℝ :=
  ∫ j, Real.exp (-‖q - j‖ ^ 2 / (2 * w)) ∂ν

/-- Log-normalization penalty averaged over reproduction centers. -/
def B (ν : Measure E) (w : ℝ) : ℝ :=
  ∫ q, -Real.log (kernel ν w q) ∂ν

variable {ν : Measure E} [IsProbabilityMeasure ν]

/-- The Gaussian-shaped integrand is bounded by one when the width is positive. -/
theorem exp_integrand_le_one {w : ℝ} (hw : 0 < w) (q j : E) :
    Real.exp (-‖q - j‖ ^ 2 / (2 * w)) ≤ 1 := by
  apply (Real.exp_le_one_iff).2
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

theorem exp_integrand_integrable {w : ℝ} (hw : 0 < w) (q : E) :
    Integrable (fun j => Real.exp (-‖q - j‖ ^ 2 / (2 * w))) ν := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact (by fun_prop : Continuous (fun j : E => Real.exp (-‖q - j‖ ^ 2 / (2 * w)))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun j => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact exp_integrand_le_one hw q j

theorem kernel_pos {w : ℝ} (hw : 0 < w) (q : E) : 0 < kernel ν w q := by
  exact integral_exp_pos (exp_integrand_integrable hw q)

theorem kernel_le_one {w : ℝ} (hw : 0 < w) (q : E) : kernel ν w q ≤ 1 := by
  unfold kernel
  calc
    _ ≤ ∫ j : E, (1 : ℝ) ∂ν := integral_mono (exp_integrand_integrable hw q)
      (integrable_const _) (exp_integrand_le_one hw q)
    _ = 1 := by simp

theorem kernel_measurable (w : ℝ) : Measurable (kernel ν w) := by
  unfold kernel
  have h : Continuous (fun x : E × E => Real.exp (-‖x.1 - x.2‖ ^ 2 / (2 * w))) := by fun_prop
  exact h.measurable.stronglyMeasurable.integral_prod_right'.measurable

/-- At every center, Jensen's inequality for the exponential gives the
quadratic upper bound on the logarithmic penalty. -/
theorem negLog_kernel_le {w : ℝ} (hw : 0 < w) (q : E)
    (hInt : Integrable (fun j : E => ‖q - j‖ ^ 2) ν) :
    -Real.log (kernel ν w q) ≤ (∫ j : E, ‖q - j‖ ^ 2 ∂ν) / (2 * w) := by
  let f : E → ℝ := fun j => -‖q - j‖ ^ 2 / (2 * w)
  have hf : Integrable f ν := hInt.neg.div_const _
  have h := ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun j : E => Set.mem_univ (f j)) hf
    (exp_integrand_integrable hw q)
  change Real.exp (∫ j, f j ∂ν) ≤ kernel ν w q at h
  have hlog := Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr (Real.exp_pos _))
    (Set.mem_Ioi.mpr (kernel_pos hw q)) h
  rw [Real.log_exp] at hlog
  dsimp [f] at hlog
  rw [integral_div, integral_neg, neg_div] at hlog
  linarith

theorem negLog_kernel_nonneg {w : ℝ} (hw : 0 < w) (q : E) :
    0 ≤ -Real.log (kernel ν w q) :=
  neg_nonneg.mpr (Real.log_nonpos (kernel_pos hw q).le (kernel_le_one hw q))

theorem B_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ B ν w := by
  unfold B
  exact integral_nonneg (negLog_kernel_nonneg hw)

/-- Monotonicity of the normalization itself. -/
theorem kernel_mono {w v : ℝ} (hw : 0 < w) (hwv : w ≤ v) (q : E) :
    kernel ν w q ≤ kernel ν v q := by
  have hv := lt_of_lt_of_le hw hwv
  apply integral_mono (exp_integrand_integrable hw q) (exp_integrand_integrable hv q)
  intro j
  apply Real.exp_le_exp.mpr
  have h := div_le_div_of_nonneg_left (sq_nonneg ‖q-j‖) (by positivity : 0 < 2*w)
    (by linarith : 2*w ≤ 2*v)
  rw [neg_div, neg_div]
  linarith

/-- Monotonicity of the normalization penalty under the stated finite-real
expectation conditions. The integrability hypotheses are proved below from
a finite quadratic moment around a center. -/
theorem B_antitone {w v : ℝ} (hw : 0 < w) (hwv : w ≤ v)
    (hIw : Integrable (fun q => -Real.log (kernel ν w q)) ν)
    (hIv : Integrable (fun q => -Real.log (kernel ν v q)) ν) : B ν v ≤ B ν w := by
  unfold B
  apply integral_mono hIv hIw
  intro q
  apply neg_le_neg
  exact Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr (kernel_pos hw q))
    (Set.mem_Ioi.mpr (kernel_pos (lt_of_lt_of_le hw hwv) q)) (kernel_mono hw hwv q)

/-- The shifted square decomposes around an arbitrary center. -/
theorem shifted_norm_sq (q j m : E) :
    ‖q - j‖ ^ 2 = ‖q - m‖ ^ 2 - 2 * ⟪q - m, j - m⟫ + ‖j - m‖ ^ 2 := by
  rw [← norm_sub_sq_real]
  congr 2; abel

/-- Each distance-squared integrand is integrable if the centered first and
second moments are finite. -/
theorem distortion_integrable (m q : E)
    (hm : Integrable (fun j => j - m) ν)
    (hVar : Integrable (fun j => ‖j - m‖ ^ 2) ν) :
    Integrable (fun j => ‖q - j‖ ^ 2) ν := by
  have h := ((integrable_const (‖q - m‖ ^ 2)).sub ((hm.const_inner (q-m)).const_mul 2)).add hVar
  exact h.congr (Filter.Eventually.of_forall fun j => (shifted_norm_sq q j m).symm)

/-- Expected distance from `q` to an independent draw from a distribution
whose mean is `m`. This avoids assuming zero mean in the definition of B. -/
theorem integral_distortion (m q : E)
    (hm : Integrable (fun j => j - m) ν)
    (hMean : (∫ j, j - m ∂ν) = 0)
    (hVar : Integrable (fun j => ‖j - m‖ ^ 2) ν) :
    (∫ j, ‖q - j‖ ^ 2 ∂ν) = ‖q - m‖ ^ 2 + ∫ j, ‖j - m‖ ^ 2 ∂ν := by
  have hinner := (hm.const_inner (q-m)).const_mul (2 : ℝ)
  rw [integral_congr_ae (Filter.Eventually.of_forall (fun j => shifted_norm_sq q j m))]
  have hadd := integral_add ((integrable_const (‖q - m‖ ^ 2)).sub hinner) hVar
  simp only [Pi.sub_apply] at hadd
  rw [hadd, integral_sub (integrable_const _) hinner,
      integral_const_mul, integral_inner hm, hMean]
  simp

/-- Integrability of the log-normalization penalty and its pointwise
quadratic upper bound follow from finite second moment and the mean identity. -/
theorem negLog_integrable {w : ℝ} (hw : 0 < w) (m : E)
    (hm : Integrable (fun j => j - m) ν)
    (hMean : (∫ j, j - m ∂ν) = 0)
    (hVar : Integrable (fun j => ‖j - m‖ ^ 2) ν) :
    Integrable (fun q => -Real.log (kernel ν w q)) ν := by
  apply ((hVar.add (integrable_const (∫ j, ‖j - m‖ ^ 2 ∂ν))).div_const (2*w)).mono'
  · exact (Real.measurable_log.comp (kernel_measurable w)).neg.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (negLog_kernel_nonneg hw q)]
      have h := negLog_kernel_le hw q (distortion_integrable m q hm hVar)
      rwa [integral_distortion m q hm hMean hVar] at h

/-- `B_w(ν) ≤ Var(ν)/w`, where the variance is the trace of the covariance
around the mean `m` (and the two integrability conditions are explicit). -/
theorem B_le_variance {w : ℝ} (hw : 0 < w) (m : E)
    (hm : Integrable (fun j => j - m) ν)
    (hMean : (∫ j, j - m ∂ν) = 0)
    (hVar : Integrable (fun j => ‖j - m‖ ^ 2) ν) :
    B ν w ≤ (∫ j, ‖j - m‖ ^ 2 ∂ν) / w := by
  unfold B
  calc
    _ ≤ ∫ q, (‖q-m‖^2 + ∫ j, ‖j-m‖^2 ∂ν) / (2*w) ∂ν :=
      integral_mono (negLog_integrable hw m hm hMean hVar)
        ((hVar.add (integrable_const _)).div_const _) (fun q => by
          have h := negLog_kernel_le hw q (distortion_integrable m q hm hVar)
          rwa [integral_distortion m q hm hMean hVar] at h)
    _ = _ := by
      rw [integral_div, integral_add hVar (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul]
      ring

/-- Completion of the square in the exponent of the posterior kernel. -/
theorem shifted_exponent (x q t : E) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    -‖x - (q + ℓ • t)‖ ^ 2 / (2*ℓ) =
      -‖x-q‖ ^ 2 / (2*ℓ) + ⟪t,x-q⟫ - ℓ * ‖t‖ ^ 2 / 2 := by
  have h : x - (q+ℓ • t) = (x-q)-ℓ • t := by abel
  rw [h, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x-q) t, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hℓ.le]
  field_simp
  ring

/-- The first-variation inequality (6) implies the subgaussian bound for the
unnormalized posterior tilted at `q`: substituting `q+ℓt` into (6) and
completing the square gives (4)'s MGF inequality. To identify this integral
with the ordinary conditional expectation requires the Bayes formula (5),
which is deliberately a separate obligation. -/
theorem tilted_mgf_le (μ : Measure E) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hVariation : ∀ j : E,
      (∫⁻ x, ENNReal.ofReal (Real.exp (-‖x - j‖ ^ 2 / (2 * ℓ)) /
          kernel ν ℓ x) ∂μ) ≤ 1) (q t : E) :
    (∫⁻ x, ENNReal.ofReal (Real.exp ⟪t,x-q⟫ *
      (Real.exp (-‖x-q‖ ^ 2 / (2*ℓ)) / kernel ν ℓ x)) ∂μ) ≤
      ENNReal.ofReal (Real.exp (ℓ * ‖t‖ ^ 2 / 2)) := by
  let c := Real.exp (ℓ * ‖t‖ ^ 2 / 2)
  let f : E → ℝ≥0∞ := fun x => ENNReal.ofReal
    (Real.exp (-‖x - (q + ℓ • t)‖ ^ 2 / (2 * ℓ)) / kernel ν ℓ x)
  have hf : ∀ x : E, ENNReal.ofReal (Real.exp ⟪t,x-q⟫ *
      (Real.exp (-‖x-q‖ ^ 2 / (2*ℓ)) / kernel ν ℓ x)) = ENNReal.ofReal c * f x := by
    intro x
    dsimp [f,c]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [shifted_exponent x q t ℓ hℓ, Real.exp_sub, Real.exp_add]
    field_simp [ne_of_gt (kernel_pos hℓ x), Real.exp_ne_zero]
  calc
    _ = ∫⁻ x, ENNReal.ofReal c * f x ∂μ := lintegral_congr hf
    _ = ENNReal.ofReal c * ∫⁻ x, f x ∂μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal c * 1 := mul_le_mul_of_nonneg_left (hVariation (q + ℓ • t)) bot_le
    _ = _ := mul_one _

end GaussianZ.V11.Mixture
