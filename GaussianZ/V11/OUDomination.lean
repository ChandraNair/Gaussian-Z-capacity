import GaussianZ.V11.OUKernelTime
import GaussianZ.V11.OUKernelSpace
import GaussianZ.V11.Smoothing
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Local domination of derivatives in the OU Gaussian mixture

On every positive-time neighborhood with variance bounded below by δ>0,
kernel derivatives have a uniform quadratic-polynomial factor times the
Gaussian-shaped weight. This both justifies differentiation through the
input expectation for arbitrary finite-second-moment inputs, and provides
the weighted estimates needed for domination in the output variable.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace Topology ENNReal
namespace GaussianZ.V11.OUDomination

open OUKernelTime Score Dissipation

variable {n : ℕ}

/-- The common polynomial factor used in all Gaussian derivative bounds. -/
def poly (x y : Block n) : ℝ := 1 + ‖x‖^2 + ‖y‖^2

lemma poly_ge_one (x y : Block n) : 1 ≤ poly x y := by unfold poly; nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]

lemma poly_nonneg (x y : Block n) : 0 ≤ poly x y := by unfold poly; positivity

lemma res_sq_le (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) (y x : Block n) :
    ‖y - s • x‖^2 ≤ 2 * poly x y := by
  have hx : ‖s • x‖ ≤ ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    exact mul_le_of_le_one_left (norm_nonneg x) hs'
  have hsq := pow_le_pow_left₀ (norm_nonneg (s • x)) hx 2
  have h := Smoothing.squared_norm_sub_le y (s • x)
  unfold poly
  linarith

lemma res_mul_x_le (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) (y x : Block n) :
    ‖y - s • x‖ * ‖x‖ ≤ 2 * poly x y := by
  have h := res_sq_le s hs hs' y x
  unfold poly at h ⊢
  nlinarith [sq_nonneg (‖y-s • x‖ - ‖x‖), sq_nonneg ‖x‖, sq_nonneg ‖y‖]

lemma res_mul_y_le (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) (y x : Block n) :
    ‖y - s • x‖ * ‖y‖ ≤ 2 * poly x y := by
  have h := res_sq_le s hs hs' y x
  unfold poly at h ⊢
  nlinarith [sq_nonneg (‖y-s • x‖ - ‖y‖), sq_nonneg ‖x‖, sq_nonneg ‖y‖]

lemma res_norm_le (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) (y x : Block n) :
    ‖y - s • x‖ ≤ 2 * poly x y := by
  have h := res_sq_le s hs hs' y x
  nlinarith [sq_nonneg (‖y-s • x‖ - 1), poly_ge_one x y]

lemma y_norm_le (y x : Block n) : ‖y‖ ≤ poly x y := by
  unfold poly
  nlinarith [sq_nonneg (‖y‖-1), sq_nonneg ‖x‖]

lemma normalizer_le (n : ℕ) {δ v : ℝ} (hδ : 0 < δ) (hv : δ ≤ v) :
    gaussianNormFactor n v ≤ gaussianNormFactor n δ := by
  have hlog : Real.log (2 * Real.pi * δ) ≤ Real.log (2 * Real.pi * v) :=
    Real.log_le_log (by positivity) (by gcongr)
  unfold gaussianNormFactor
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n)]

/-- Absolute bound on the time-log-derivative coefficient before multiplying
by the likelihood. -/
def timeCoeffBound (δ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) / δ + 2 / δ + 2 / δ^2

lemma timeCoeffBound_nonneg (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    0 ≤ timeCoeffBound δ n := by unfold timeCoeffBound; positivity

theorem time_coefficient_le (δ v s : ℝ) (hδ : 0 < δ) (hv : δ ≤ v)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (y x : Block n) :
    ‖-(n : ℝ) * s^2 / v - s / v * ⟪y-s • x,x⟫ +
      s^2 * ‖y-s • x‖^2 / v^2‖ ≤ timeCoeffBound δ n * poly x y := by
  have hv₀ : 0 < v := lt_of_lt_of_le hδ hv
  have hs₂ : s^2 ≤ 1 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs')]
  have hp := poly_nonneg x y
  have h1 : ‖-(n : ℝ) * s^2 / v‖ ≤ (n : ℝ) / δ * poly x y := by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (sq_nonneg s), abs_of_pos hv₀]
    calc
      _ ≤ (n : ℝ) / δ := by
        calc
          _ ≤ (n : ℝ) * 1 / v := by gcongr
          _ ≤ _ := by rw [mul_one]; gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (poly_ge_one x y)
  have hin : ‖⟪y-s • x,x⟫‖ ≤ 2 * poly x y :=
    (norm_inner_le_norm _ _).trans (res_mul_x_le s hs hs' y x)
  have h2 : ‖s / v * ⟪y-s • x,x⟫‖ ≤ (2 / δ) * poly x y := by
    rw [norm_mul, Real.norm_eq_abs (s/v), abs_div, abs_of_nonneg hs, abs_of_pos hv₀]
    calc
      _ ≤ (1 / δ) * (2 * poly x y) := by gcongr
      _ = _ := by ring
  have h3 : ‖s^2 * ‖y-s • x‖^2 / v^2‖ ≤ 2 / δ^2 * poly x y := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ 1 * (2 * poly x y) / δ^2 := by
        have hres := res_sq_le s hs hs' y x
        gcongr
      _ = _ := by ring
  calc
    _ ≤ ‖-(n:ℝ)*s^2/v - s/v*⟪y-s • x,x⟫‖ + ‖s^2*‖y-s • x‖^2/v^2‖ := norm_add_le _ _
    _ ≤ ‖-(n:ℝ)*s^2/v‖ + ‖s/v*⟪y-s • x,x⟫‖ + ‖s^2*‖y-s • x‖^2/v^2‖ :=
      add_le_add_left (norm_sub_le _ _) _
    _ ≤ (n:ℝ)/δ*poly x y + 2/δ*poly x y + 2/δ^2*poly x y :=
      add_le_add (add_le_add h1 h2) h3
    _ = _ := by unfold timeCoeffBound; ring

lemma variance_mono : Monotone variance := by
  intro t r htr
  have h : gain r ≤ gain t := Real.exp_le_exp.mpr (by linarith)
  have hs := pow_le_pow_left₀ (gain_pos r).le h 2
  unfold variance
  linarith

lemma variance_le_one (t : ℝ) : variance t ≤ 1 := by unfold variance; linarith [sq_nonneg (gain t)]

/-- Uniform time-kernel derivative bound retaining the Gaussian weight. -/
theorem time_kernel_derivative_weighted (δ t : ℝ) (hδ : 0 < δ) (ht : 0 < t)
    (hv : δ ≤ variance t) (y x : Block n) :
    ‖kernelDensity t y x * timeDerivativeCoeff t y x‖ ≤
      (gaussianNormFactor n δ * timeCoeffBound δ n) * poly x y *
        weight (variance t) (gain t) y x := by
  have hCoeff := time_coefficient_le δ (variance t) (gain t) hδ hv
    (gain_pos t).le (gain_lt_one ht).le y x
  have hnorm := normalizer_le n hδ hv
  rw [norm_mul, kernelDensity, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (gaussianNormFactor_pos n _).le (weight_pos _ _ _ _).le)]
  calc
    _ ≤ (gaussianNormFactor n δ * weight (variance t) (gain t) y x) *
        (timeCoeffBound δ n * poly x y) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right hnorm (weight_pos _ _ _ _).le
      · exact hCoeff
      · exact norm_nonneg _
      · exact mul_nonneg (gaussianNormFactor_pos n _).le (weight_pos _ _ _ _).le
    _ = _ := by ring

theorem time_kernel_derivative_le (δ t : ℝ) (hδ : 0 < δ) (ht : 0 < t)
    (hv : δ ≤ variance t) (y x : Block n) :
    ‖kernelDensity t y x * timeDerivativeCoeff t y x‖ ≤
      (gaussianNormFactor n δ * timeCoeffBound δ n) * poly x y := by
  apply (time_kernel_derivative_weighted δ t hδ ht hv y x).trans
  exact mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (gaussianNormFactor_pos n δ).le (timeCoeffBound_nonneg δ hδ n))
      (poly_nonneg x y)) (weight_le_one _ _ (variance_pos ht) _ _)

lemma kernelDensity_continuous_input (t : ℝ) (y : Block n) :
    Continuous (kernelDensity t y) := by
  unfold kernelDensity weight
  fun_prop

lemma timeKernelDerivative_continuous_input (t : ℝ) (y : Block n) :
    Continuous (fun x => kernelDensity t y x * timeDerivativeCoeff t y x) := by
  apply (kernelDensity_continuous_input t y).mul
  unfold timeDerivativeCoeff
  fun_prop

lemma integrable_kernelDensity (P : Measure (Block n)) [IsFiniteMeasure P]
    (t : ℝ) (ht : 0 < t) (y : Block n) :
    Integrable (kernelDensity t y) P := by
  unfold kernelDensity
  exact (integrable_weight P (variance t) (gain t) (variance_pos ht) y).const_mul _

lemma integrable_poly (P : Measure (Block n)) [IsFiniteMeasure P]
    (hP : Integrable (fun x : Block n => ‖x‖^2) P) (y : Block n) :
    Integrable (fun x => poly x y) P := by
  unfold poly
  exact ((integrable_const (1 : ℝ)).add hP).add (integrable_const (‖y‖^2))

/-- The actual time-parametrized OU mixture density. -/
def timeDensity (P : Measure (Block n)) (t : ℝ) (y : Block n) : ℝ :=
  ∫ x, kernelDensity t y x ∂P

/-- The proposed time derivative, obtained by integrating the differentiated
Gaussian kernel. -/
def timeDensityDeriv (P : Measure (Block n)) (t : ℝ) (y : Block n) : ℝ :=
  ∫ x, kernelDensity t y x * timeDerivativeCoeff t y x ∂P

theorem timeDensity_eq_ouDensity (P : Measure (Block n)) (t : ℝ) (y : Block n) :
    timeDensity P t y = ouDensity P ((gain t)^2) y := by
  unfold timeDensity ouDensity kernelDensity partition variance
  rw [Real.sqrt_sq (gain_pos t).le, integral_const_mul]

/-- Actual time differentiation of the Gaussian-smoothed density. The
neighborhood is t/2 < r, so δ=variance(t/2)>0 bounds every denominator. -/
theorem hasDerivAt_timeDensity (P : Measure (Block n)) [IsFiniteMeasure P]
    (hP : Integrable (fun x : Block n => ‖x‖^2) P) (t : ℝ) (ht : 0 < t)
    (y : Block n) :
    Integrable (fun x => kernelDensity t y x * timeDerivativeCoeff t y x) P ∧
      HasDerivAt (fun r => timeDensity P r y) (timeDensityDeriv P t y) t := by
  let δ := variance (t/2)
  have hδ : 0 < δ := variance_pos (by linarith)
  have hJ : Ioi (t/2) ∈ 𝓝 t := Ioi_mem_nhds (by linarith)
  let bound : Block n → ℝ := fun x => (gaussianNormFactor n δ * timeCoeffBound δ n) * poly x y
  have hDom : ∀ᵐ x ∂P, ∀ r ∈ Ioi (t/2),
      ‖kernelDensity r y x * timeDerivativeCoeff r y x‖ ≤ bound x := by
    refine ae_of_all _ fun x r hr => ?_
    have hr' : t/2 < r := hr
    exact time_kernel_derivative_le δ r hδ (by linarith) (variance_mono hr'.le) y x
  have hb : Integrable bound P := (integrable_poly P hP y).const_mul _
  unfold timeDensity timeDensityDeriv
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le hJ
    (Eventually.of_forall fun r => (kernelDensity_continuous_input r y).aestronglyMeasurable)
    (integrable_kernelDensity P t ht y)
    (timeKernelDerivative_continuous_input t y).aestronglyMeasurable hDom hb
    (ae_of_all _ fun x r hr => hasDerivAt_kernelDensity r (lt_trans (by linarith) hr) y x)

/-- A bound for the logarithmic factor in one direction of the OU flux. -/
lemma flux_factor_le (v : ℝ) (hv : 0 < v) (s : ℝ) (e y x : Block n) :
    ‖⟪y,e⟫ - ⟪y-s • x,e⟫ / v‖ ≤
      ‖y‖ * ‖e‖ + ‖y-s • x‖ * ‖e‖ / v := by
  calc
    _ ≤ ‖⟪y,e⟫‖ + ‖⟪y-s • x,e⟫ / v‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_div, Real.norm_eq_abs v, abs_of_pos hv]
      exact add_le_add (norm_inner_le_norm _ _)
        (div_le_div_of_nonneg_right (norm_inner_le_norm _ _) hv.le)

lemma flux_factor_poly (δ v s : ℝ) (hδ : 0 < δ) (hv : δ ≤ v)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (e y x : Block n) :
    ‖⟪y,e⟫ - ⟪y-s • x,e⟫ / v‖ ≤ ‖e‖ * (1+2/δ) * poly x y := by
  have hv₀ := lt_of_lt_of_le hδ hv
  calc
    _ ≤ ‖y‖ * ‖e‖ + ‖y-s • x‖ * ‖e‖ / v := flux_factor_le v hv₀ s e y x
    _ ≤ poly x y * ‖e‖ + (2 * poly x y) * ‖e‖ / δ := by
      have h₁ := y_norm_le y x
      have h₂ := res_norm_le s hs hs' y x
      have hp := poly_nonneg x y
      gcongr
    _ = _ := by ring

/-- Uniform bound on the kernel flux with its Gaussian weight retained. -/
theorem transition_flux_weighted (δ v s c : ℝ) (hδ : 0 < δ) (hv : δ ≤ v)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (e y x : Block n) :
    ‖flux (fun y' => transitionDensity v s y' x) c e y‖ ≤
      (gaussianNormFactor n δ * ‖e‖ * (1+2/δ)) * poly x y * weight v s y x := by
  rw [transition_flux, norm_mul, Real.norm_eq_abs (transitionDensity v s y x),
    abs_of_pos (transitionDensity_pos v s y x)]
  have hfac := flux_factor_poly δ v s hδ hv hs hs' e y x
  calc
    _ ≤ transitionDensity v s y x * (‖e‖ * (1+2/δ) * poly x y) :=
      mul_le_mul_of_nonneg_left hfac (transitionDensity_pos _ _ _ _).le
    _ ≤ (gaussianNormFactor n δ * weight v s y x) * (‖e‖ * (1+2/δ) * poly x y) := by
      apply mul_le_mul_of_nonneg_right _ (by have := poly_nonneg x y; positivity)
      unfold transitionDensity
      exact mul_le_mul_of_nonneg_right (normalizer_le n hδ hv) (weight_pos _ _ _ _).le
    _ = _ := by ring

/-- Cross term in the spatial flux derivative: this sharper product estimate
keeps the polynomial degree at two rather than multiplying two quadratics. -/
lemma flux_factor_mul_res (δ v s : ℝ) (hδ : 0 < δ) (hv : δ ≤ v)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (e y x : Block n) :
    ‖⟪y,e⟫ - ⟪y-s • x,e⟫ / v‖ * ‖y-s • x‖ ≤
      ‖e‖ * (2 * poly x y + 2 * poly x y / δ) := by
  have hv₀ := lt_of_lt_of_le hδ hv
  calc
    _ ≤ (‖y‖ * ‖e‖ + ‖y-s • x‖ * ‖e‖ / v) * ‖y-s • x‖ :=
      mul_le_mul_of_nonneg_right (flux_factor_le v hv₀ s e y x) (norm_nonneg _)
    _ = ‖e‖ * (‖y-s • x‖ * ‖y‖ + ‖y-s • x‖^2 / v) := by ring
    _ ≤ _ := by
      have h₁ := res_mul_y_le s hs hs' y x
      have h₂ := res_sq_le s hs hs' y x
      have hp := poly_nonneg x y
      gcongr

/-- Uniform coefficient for the entire Fréchet derivative of the flux. -/
def fluxDerivBound (δ : ℝ) : ℝ := 1 + 3/δ + 2/δ^2

lemma fluxDerivBound_nonneg (δ : ℝ) (hδ : 0 < δ) : 0 ≤ fluxDerivBound δ := by
  unfold fluxDerivBound; positivity

theorem transitionFluxDeriv_weighted (δ v s : ℝ) (hδ : 0 < δ) (hv : δ ≤ v)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (e y x : Block n) :
    ‖transitionFluxDeriv v s e y x‖ ≤
      (gaussianNormFactor n δ * ‖e‖ * fluxDerivBound δ) * poly x y * weight v s y x := by
  have hv₀ := lt_of_lt_of_le hδ hv
  let q := transitionDensity v s y x
  have hq : 0 < q := transitionDensity_pos _ _ _ _
  let L := innerSL ℝ (y-s • x)
  let M := innerSL ℝ e
  let g := ⟪y,e⟫ - ⟪y-s • x,e⟫ / v
  have hM : ‖M‖ = ‖e‖ := innerSL_apply_norm ℝ _
  have hL : ‖L‖ = ‖y-s • x‖ := innerSL_apply_norm ℝ _
  have hfirst : ‖q • (M - (1/v : ℝ) • M)‖ ≤ q * ‖e‖ * (1+1/δ) * poly x y := by
    rw [norm_smul, Real.norm_eq_abs q, abs_of_pos hq]
    have hh : ‖M - (1/v : ℝ) • M‖ ≤ ‖e‖ * (1+1/δ) := by
      calc
        _ ≤ ‖M‖ + ‖(1/v : ℝ) • M‖ := norm_sub_le _ _
        _ = ‖e‖ + (1/v) * ‖e‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hM]
        _ ≤ ‖e‖ + (1/δ) * ‖e‖ := by gcongr
        _ = _ := by ring
    calc
      _ ≤ q * (‖e‖ * (1+1/δ)) := mul_le_mul_of_nonneg_left hh hq.le
      _ = q * ‖e‖ * (1+1/δ) := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (poly_ge_one x y)
  have hsecond : ‖g • (-q/v : ℝ) • L‖ ≤ q * ‖e‖ * (2/δ + 2/δ^2) * poly x y := by
    rw [norm_smul, norm_smul, hL, Real.norm_eq_abs (-q/v), abs_div, abs_neg, abs_of_pos hq,
      abs_of_pos hv₀]
    calc
      _ = q/v * (‖g‖ * ‖y-s • x‖) := by ring
      _ ≤ q/δ * (‖e‖ * (2 * poly x y + 2 * poly x y / δ)) := by
        have hprod := flux_factor_mul_res δ v s hδ hv hs hs' e y x
        gcongr
      _ = _ := by ring
  change ‖q • (M - (1/v : ℝ) • M) + g • (-q/v : ℝ) • L‖ ≤ _
  calc
    _ ≤ ‖q • (M - (1/v : ℝ) • M)‖ + ‖g • (-q/v : ℝ) • L‖ := norm_add_le _ _
    _ ≤ q * ‖e‖ * (1+1/δ) * poly x y + q * ‖e‖ * (2/δ+2/δ^2) * poly x y :=
      add_le_add hfirst hsecond
    _ = q * (‖e‖ * fluxDerivBound δ * poly x y) := by unfold fluxDerivBound; ring
    _ ≤ (gaussianNormFactor n δ * weight v s y x) * (‖e‖ * fluxDerivBound δ * poly x y) := by
      apply mul_le_mul_of_nonneg_right _ (by
        exact mul_nonneg (mul_nonneg (norm_nonneg _) (fluxDerivBound_nonneg δ hδ))
          (poly_nonneg x y))
      unfold q transitionDensity
      exact mul_le_mul_of_nonneg_right (normalizer_le n hδ hv) (weight_pos _ _ _ _).le
    _ = _ := by ring

theorem transitionFluxDeriv_poly (δ v s : ℝ) (hδ : 0 < δ) (hv : δ ≤ v)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (e y x : Block n) :
    ‖transitionFluxDeriv v s e y x‖ ≤
      (gaussianNormFactor n δ * ‖e‖ * fluxDerivBound δ) * poly x y := by
  apply (transitionFluxDeriv_weighted δ v s hδ hv hs hs' e y x).trans
  apply mul_le_of_le_one_right
  · exact mul_nonneg
      (mul_nonneg (mul_nonneg (gaussianNormFactor_pos n δ).le (norm_nonneg e))
        (fluxDerivBound_nonneg δ hδ)) (poly_nonneg x y)
  · exact weight_le_one _ _ (lt_of_lt_of_le hδ hv) _ _

theorem poly_nearby_le (x y u : Block n) (hu : u ∈ ball y 1) :
    poly x u ≤ 3 * poly x y := by
  have hdist : ‖u-y‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hu
  have hnorm : ‖u‖ ≤ ‖y‖+1 := by
    calc
      ‖u‖ = ‖(u-y)+y‖ := by rw [sub_add_cancel]
      _ ≤ ‖u-y‖+‖y‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg u) hnorm 2
  unfold poly
  nlinarith [sq_nonneg (‖y‖-1), sq_nonneg ‖x‖, sq_nonneg ‖y‖]

/-- Integrable local bound in the input variable for differentiating the
mixed OU flux in the output variable. -/
theorem transitionFluxDeriv_nearby_le (v s : ℝ) (hv : 0 < v)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (e y u x : Block n) (hu : u ∈ ball y 1) :
    ‖transitionFluxDeriv v s e u x‖ ≤
      (gaussianNormFactor n v * ‖e‖ * fluxDerivBound v * 3) * poly x y := by
  calc
    _ ≤ (gaussianNormFactor n v * ‖e‖ * fluxDerivBound v) * poly x u :=
      transitionFluxDeriv_poly v v s hv le_rfl hs hs' e u x
    _ ≤ (gaussianNormFactor n v * ‖e‖ * fluxDerivBound v) * (3 * poly x y) := by
      apply mul_le_mul_of_nonneg_left (poly_nearby_le x y u hu)
      exact mul_nonneg (mul_nonneg (gaussianNormFactor_pos n _).le (norm_nonneg _))
        (fluxDerivBound_nonneg v hv)
    _ = _ := by ring

end GaussianZ.V11.OUDomination
