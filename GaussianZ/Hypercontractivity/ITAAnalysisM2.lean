/-
# Differential entropy and the maximum-entropy bound (analytic item (A) of the attainment proof)

This file formalises the entropy half of the attainment argument for Theorem 2 of C. Nair, *An
extremal inequality related to hypercontractivity of Gaussian random variables* (ITA 2014).  Item
(A) of the task list asks for a definition of the differential entropy `h` of a law with a density
and for the maximum-entropy bound `h(mu) <= (1/2) log ((2 pi e)^d det Sigma)` when
`Cov mu = Sigma > 0`.  The paper only ever needs `d = 1` (for `h(X)`, `h(Y)`) and `d = 2` (for
`h(X,Y)` with `det Sigma = Sigma_11 Sigma_22 - Sigma_12^2`), and both are proved here.

## What is proved (all sorry-free, axioms `[propext, Classical.choice, Quot.sound]`)

| item | name | statement |
|------|------|-----------|
| A | `dentropyMeasure` | `h(mu) = -∫ log f d mu` for `mu = nu.withDensity f` (density given as data) |
| A | `dentropyMeasure_eq_neg_integral` | `h(mu) = -∫ f log f d nu`, the usual formula |
| A | `integral_mul_log_le_self` | Gibbs: probability densities `f`, `g` with `g > 0` satisfy `∫ f log g ≤ ∫ f log f` (relative entropy `≥ 0`), from `log x ≤ x - 1` at `x = g/f` |
| A | `dentropyMeasure_le_neg_integral_log` | dimension-free maximum entropy: `h(mu) ≤ -∫ log g d mu` for every strictly positive probability density `g` |
| A | `dentropyMeasure_le_gaussian` | `d = 1`: `∫ f = 1`, `∫ x^2 f = v > 0` ⟹ `h(f) ≤ (1/2) log (2 pi e v)` |
| A | `integral_sq_gaussDens`, `dentropyMeasure_gaussDens` | the bound is attained: `h(gaussDens v) = (1/2) log (2 pi e v)` |
| A | `integral_gaussDens_mul_shear` | normalisation of the triangular (conditional) form of a 2-d Gaussian density: `∫ g_a(x) g_b'(y - c x) = 1` |
| A | `integral_gaussDens2` | the density `gaussDens2 a b r` has integral `1` |
| A | `dentropyMeasure_le_gaussian2` | `d = 2`, general covariance: a density on `ℝ × ℝ` with `∫ f = 1`, `∫ x^2 f = a`, `∫ y^2 f = b`, `∫ x y f = r` and `a b - r^2 > 0` satisfies `h(f) ≤ (1/2) log ((2 pi e)^2 (a b - r^2))` |

## What is assumed

* Laws are given by a density with respect to Lebesgue measure (as data, `f`), and every theorem
  carries the finiteness it needs: integrability of `f log f` (and of `f`, `x^2 f`, `x y f`,
  `y^2 f` in the two-dimensional case).  There is no separate "`-∞` entropy" case: a law without a
  density, or with `∫ |f log f| = ∞`, is outside the scope of these statements.  In the paper this
  is exactly the case in which the priced functional is `-∞` or not finite, and the analytic
  semicontinuity argument handles it by monotone approximation; see the next section.
* `h` is a real number, `dentropyMeasure nu f = -∫ log f d m`.  Because Mathlib's `integral` is
  junk (zero) for non-integrable functions, `dentropyMeasure` is the true entropy precisely on the
  class where `f log f` is integrable, and that hypothesis is explicit in every theorem.

## What is left (honest gaps, with the exact Mathlib obstruction)

* **Item (B), weak upper semicontinuity of `h`.**  Not formalised.  The paper's route is
  `h(mu) = inf_{t > 0} h(mu * N(0, t I))`: entropies of the Gaussian mollifications increase in `t`
  down to `h(mu)`, the mollified densities are bounded by `(2 pi t)^{-d/2}`, they converge pointwise
  under weak convergence, and dominated convergence (with `|x log x|` bounded on `[0, M]`) gives
  `h(mu_n * gamma_t) → h(mu * gamma_t)` for each `t`.  What is missing in Mathlib is
  (i) `h(mu * gamma_t) ≥ h(mu)` for a law with a density — this is "conditioning reduces entropy",
  i.e. a differential/conditional-entropy API.  Mathlib has none: `InformationTheory` contains the
  Kullback-Leibler divergence and coding theory (`Hamming`, `Coding/`), and there is no `condEntropy`
  or conditional-information definition anywhere in the library;
  (ii) the density of a convolution of a *measure* with a Gaussian.  `MeasureTheory.Measure.conv`
  exists (`Mathlib/MeasureTheory/Group/Convolution.lean`) but that file has no
  `withDensity`/`rnDeriv` statement, in particular no
  `d(mu * gamma_t)/d x = ∫ phi_t (x - y) d mu y`;
  (iii) the dominated-convergence step for `h` along a converging sequence of bounded densities.
  With (ii) and (iii), item (B) would be a short argument; (i) is the genuinely missing piece.
* **Item (C), weak lower semicontinuity of `I`.**  Not formalised here; it is not part of item (A).
  Via the identity `I = h(X) + h(Y) - h(X,Y)` it needs (B) twice (and a joint law with a density).
* **The `d`-dimensional bound for `d ≥ 3` and general `Sigma`.**  The reduction to
  `h(mu) ≤ -∫ log g_Sigma d mu` is already proved for every `d` above (it is
  `dentropyMeasure_le_neg_integral_log`, which is dimension-free).  What is not formalised is the
  normalisation `∫ (2 pi)^{-d/2} (det Sigma)^{-1/2} exp(-x^T Sigma^{-1} x / 2) d x = 1` for general
  positive definite `Sigma` in dimension `> 2`.  Mathlib has no density for
  `ProbabilityTheory.multivariateGaussian` with respect to Lebesgue measure, and no
  `∫ exp(-x^T A x / 2) d x = (2 pi)^{d/2} (det A)^{-1/2}`; the available general linear
  change-of-variables lemma `Real.map_matrix_volume_pi_eq_smul_volume_pi` would still need the
  square-root/Cholesky bookkeeping for `Sigma^{-1/2}`.  For dimension two the triangular form
  `g_a(x) g_{a b - r^2 over a}(y - (r/a) x)` replaces exactly that computation, which is why the
  paper's needs are met.
-/
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

namespace GaussianZ.ITAAnalysisM2

/-! ### 1. Differential entropy of a law with a density -/

/-- Differential entropy of the law with density `f` with respect to the reference measure
`ν`, i.e. of `ν.withDensity f`: the number `-∫ log f dμ`. -/
noncomputable def dentropyMeasure {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (f : α → ℝ) : ℝ :=
  -∫ a, Real.log (f a) ∂(ν.withDensity fun a => ENNReal.ofReal (f a))

/-- The entropy of the law with density `f` is `-∫ f log f dν`, the usual formula. -/
theorem dentropyMeasure_eq_neg_integral {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {f : α → ℝ} (hfm : Measurable f) (hfn : ∀ a, 0 ≤ f a) :
    dentropyMeasure ν f = -∫ a, f a * Real.log (f a) ∂ν := by
  have hmeas : Measurable fun a => ENNReal.ofReal (f a) := hfm.ennreal_ofReal
  have hfin : ∀ᵐ a ∂ν, ENNReal.ofReal (f a) < ∞ := ae_of_all _ fun a => ENNReal.ofReal_lt_top
  rw [dentropyMeasure, integral_withDensity_eq_integral_toReal_smul hmeas hfin]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun a => by
    simp only [ENNReal.toReal_ofReal (hfn a), smul_eq_mul])

/-! ### 2. Gibbs' inequality in density form -/

/-- **Gibbs' inequality**, density form: if `f` and `g` are probability densities for the
same reference measure `ν` and `g` is strictly positive, then `∫ f log g ≤ ∫ f log f`,
i.e. the relative entropy `∫ f log (f/g)` is nonnegative. -/
theorem integral_mul_log_le_self {α : Type*} [MeasurableSpace α] (ν : Measure α) {f g : α → ℝ}
    (hfn : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 < g a) (hf1 : ∫ a, f a ∂ν = 1)
    (hg1 : ∫ a, g a ∂ν = 1) (hfind : Integrable f ν) (hgind : Integrable g ν)
    (hflogf : Integrable (fun a => f a * Real.log (f a)) ν)
    (hflogg : Integrable (fun a => f a * Real.log (g a)) ν) :
    ∫ a, f a * Real.log (g a) ∂ν ≤ ∫ a, f a * Real.log (f a) ∂ν := by
  have hpt : ∀ a, f a - g a ≤ f a * Real.log (f a) - f a * Real.log (g a) := by
    intro a
    rcases eq_or_lt_of_le (hfn a) with h0 | hpos
    · rw [← h0]
      have hga : 0 < g a := hg a
      simp only [zero_mul, sub_zero, zero_sub]
      linarith
    · have hfne : f a ≠ 0 := hpos.ne'
      have hgne : g a ≠ 0 := (hg a).ne'
      have hlog : Real.log (f a / g a) = Real.log (f a) - Real.log (g a) :=
        Real.log_div hfne hgne
      have hlog' : Real.log (f a / g a) = -Real.log (g a / f a) := by
        rw [hlog, Real.log_div hgne hfne]; ring
      have hlog2 : Real.log (g a / f a) ≤ g a / f a - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (hg a) hpos)
      have hstep : (1 : ℝ) - g a / f a ≤ Real.log (f a / g a) := by
        rw [hlog']; linarith
      have hmul : f a * (1 - g a / f a) ≤ f a * Real.log (f a / g a) :=
        mul_le_mul_of_nonneg_left hstep hpos.le
      have hcalc : f a * (1 - g a / f a) = f a - g a := by
        field_simp
      calc f a - g a = f a * (1 - g a / f a) := hcalc.symm
        _ ≤ f a * Real.log (f a / g a) := hmul
        _ = f a * Real.log (f a) - f a * Real.log (g a) := by rw [hlog, mul_sub]
  have hmono : ∫ a, (f a - g a) ∂ν ≤ ∫ a, (f a * Real.log (f a) - f a * Real.log (g a)) ∂ν :=
    integral_mono (hfind.sub hgind) (hflogf.sub hflogg) hpt
  rw [integral_sub hfind hgind, integral_sub hflogf hflogg, hf1, hg1] at hmono
  linarith

/-- **Maximum entropy, dimension-free form**: for any strictly positive probability density
`g`, the entropy of a law with probability density `f` is at most `-∫ log g dμ`. -/
theorem dentropyMeasure_le_neg_integral_log {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {f g : α → ℝ} (hf : Measurable f) (hfn : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 < g a)
    (hf1 : ∫ a, f a ∂ν = 1) (hg1 : ∫ a, g a ∂ν = 1) (hfind : Integrable f ν)
    (hgind : Integrable g ν) (hflogf : Integrable (fun a => f a * Real.log (f a)) ν)
    (hflogg : Integrable (fun a => f a * Real.log (g a)) ν) :
    dentropyMeasure ν f ≤ -∫ a, f a * Real.log (g a) ∂ν := by
  rw [dentropyMeasure_eq_neg_integral ν hf hfn]
  linarith [integral_mul_log_le_self ν hfn hg hf1 hg1 hfind hgind hflogf hflogg]

/-! ### 3. The one-dimensional Gaussian: `h ≤ (1/2) log (2 pi e v)` -/

/-- The centred Gaussian density with variance `v` (a probability density for `v > 0`). -/
noncomputable def gaussDens (v : ℝ) (x : ℝ) : ℝ :=
  (√(2 * π * v))⁻¹ * Real.exp (-x ^ 2 / (2 * v))

/-- The variance parameter as an `ℝ≥0`, named so that rewriting is stable. -/
noncomputable def nnVar (v : ℝ) (hv : 0 < v) : ℝ≥0 := ⟨v, hv.le⟩

@[simp]
theorem nnVar_coe (v : ℝ) (hv : 0 < v) : (nnVar v hv : ℝ) = v := rfl

theorem nnVar_ne_zero (v : ℝ) (hv : 0 < v) : nnVar v hv ≠ 0 := by
  intro h
  have h' : (nnVar v hv : ℝ) = 0 := by rw [h]; simp
  rw [nnVar_coe] at h'
  exact hv.ne' h'

theorem gaussDens_eq_gaussianPDFReal (v : ℝ) (hv : 0 < v) (x : ℝ) :
    gaussDens v x = gaussianPDFReal 0 (nnVar v hv) x := by
  simp only [gaussDens, gaussianPDFReal, sub_zero]
  rfl

theorem gaussDens_pos (v : ℝ) (hv : 0 < v) (x : ℝ) : 0 < gaussDens v x := by
  have : (0 : ℝ) < √(2 * π * v) := Real.sqrt_pos.mpr (by positivity)
  simp only [gaussDens]
  positivity

theorem integrable_gaussDens (v : ℝ) (hv : 0 < v) : Integrable (gaussDens v) := by
  refine (integrable_gaussianPDFReal 0 (v := nnVar v hv)).congr ?_
  exact Filter.Eventually.of_forall fun x => (gaussDens_eq_gaussianPDFReal v hv x).symm

theorem integral_gaussDens (v : ℝ) (hv : 0 < v) : ∫ x, gaussDens v x = 1 := by
  have hv0 : nnVar v hv ≠ 0 := nnVar_ne_zero v hv
  simp_rw [gaussDens_eq_gaussianPDFReal v hv]
  exact integral_gaussianPDFReal_eq_one 0 hv0

/-- The constant `-(1/2) log (2 pi v)` in the logarithm of a Gaussian density. -/
noncomputable def gaussLogConst (v : ℝ) : ℝ := -(1 / 2) * Real.log (2 * π * v)

theorem continuous_gaussDens (v : ℝ) : Continuous (gaussDens v) := by
  unfold gaussDens
  fun_prop

@[fun_prop]
theorem measurable_gaussDens (v : ℝ) : Measurable (gaussDens v) :=
  (continuous_gaussDens v).measurable

/-- The logarithm of the centred Gaussian density: `-(1/2) log (2 pi v) - x^2/(2v)`. -/
theorem log_gaussDens (v : ℝ) (hv : 0 < v) (x : ℝ) :
    Real.log (gaussDens v x) = -(1 / 2) * Real.log (2 * π * v) - x ^ 2 / (2 * v) := by
  have harg : (0 : ℝ) < 2 * π * v := by positivity
  have hsqrt : (0 : ℝ) < √(2 * π * v) := Real.sqrt_pos.mpr harg
  simp only [gaussDens]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp,
    Real.log_sqrt harg.le]
  ring_nf

/-- **Maximum-entropy bound in dimension one.**  If `f` is a probability density on `ℝ`
with mean `0` and second moment `v > 0`, then its differential entropy is at most
`(1/2) log (2 pi e v)`, the entropy of the centred Gaussian with variance `v`. -/
theorem dentropyMeasure_le_gaussian (f : ℝ → ℝ) (v : ℝ) (hv : 0 < v) (hfm : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x = 1) (hfind : Integrable f)
    (hx2ind : Integrable fun x => x ^ 2 * f x) (hx2 : ∫ x, x ^ 2 * f x = v)
    (hflogf : Integrable fun x => f x * Real.log (f x)) :
    dentropyMeasure (volume : Measure ℝ) f ≤ (1 / 2) * Real.log (2 * π * v * Real.exp 1) := by
  set C : ℝ := -(1 / 2) * Real.log (2 * π * v) with hC
  have hpt : ∀ x, f x * Real.log (gaussDens v x) = C * f x - (2 * v)⁻¹ * (x ^ 2 * f x) := by
    intro x
    rw [log_gaussDens v hv, hC]
    field_simp
  have hInt : Integrable fun x => f x * Real.log (gaussDens v x) :=
    ((hfind.const_mul C).sub (hx2ind.const_mul (2 * v)⁻¹)).congr
      (Filter.Eventually.of_forall fun x => (hpt x).symm)
  have hval : ∫ x, f x * Real.log (gaussDens v x) = C - (2 * v)⁻¹ * v := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_sub (hfind.const_mul C) (hx2ind.const_mul (2 * v)⁻¹),
      integral_const_mul, integral_const_mul, hf1, hx2, mul_one]
  have hbound := dentropyMeasure_le_neg_integral_log (volume : Measure ℝ) hfm hfn
    (fun x => gaussDens_pos v hv x) hf1 (integral_gaussDens v hv) hfind
    (integrable_gaussDens v hv) hflogf hInt
  rw [hval] at hbound
  have hconst : -(C - (2 * v)⁻¹ * v) = (1 / 2) * Real.log (2 * π * v * Real.exp 1) := by
    rw [hC, Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    field_simp
    ring
  linarith [hbound, hconst.le, hconst.ge]

/-! ### 3b. The bound is attained by the Gaussian -/

/-- Second moment of the centred Gaussian density: `∫ x^2 gaussDens v = v`. -/
theorem integral_sq_gaussDens (v : ℝ) (hv : 0 < v) : ∫ x, x ^ 2 * gaussDens v x = v := by
  have hv0 : nnVar v hv ≠ 0 := nnVar_ne_zero v hv
  have hvar : ∫ x, x ^ 2 ∂(gaussianReal 0 (nnVar v hv)) = v := by
    have h1 : ∫ x, x ^ 2 ∂(gaussianReal 0 (nnVar v hv))
        = Var[fun x => x; gaussianReal 0 (nnVar v hv)] := by
      rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal]
      simp
    rw [h1, variance_fun_id_gaussianReal]
    simp
  have step1 : ∫ x, x ^ 2 * gaussDens v x
      = ∫ x, x ^ 2 ∂(volume.withDensity (gaussianPDF 0 (nnVar v hv))) := by
    rw [gaussianPDF_def]
    rw [integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDFReal 0 (nnVar v hv)).ennreal_ofReal
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 _ x), smul_eq_mul,
      gaussDens_eq_gaussianPDFReal v hv x]
    ring
  rw [step1, ← gaussianReal_of_var_ne_zero 0 hv0]
  exact hvar

/-- The entropy of the centred Gaussian density is exactly the maximum-entropy bound: the bound of
`dentropyMeasure_le_gaussian` is attained. -/
theorem dentropyMeasure_gaussDens (v : ℝ) (hv : 0 < v) :
    dentropyMeasure (volume : Measure ℝ) (gaussDens v)
      = (1 / 2) * Real.log (2 * π * v * Real.exp 1) := by
  rw [dentropyMeasure_eq_neg_integral (volume : Measure ℝ) (measurable_gaussDens v)
    (fun x => (gaussDens_pos v hv x).le)]
  have hsq : ∫ x, x ^ 2 * gaussDens v x = v := integral_sq_gaussDens v hv
  have hi2 : Integrable fun x => x ^ 2 * gaussDens v x := by
    by_contra h
    rw [integral_undef h] at hsq
    exact hv.ne' hsq.symm
  have hpt : ∀ x, gaussDens v x * Real.log (gaussDens v x)
      = gaussLogConst v * gaussDens v x - (2 * v)⁻¹ * (x ^ 2 * gaussDens v x) := by
    intro x
    rw [log_gaussDens v hv, gaussLogConst]
    ring
  have hInt : Integrable fun x => gaussDens v x * Real.log (gaussDens v x) :=
    ((integrable_gaussDens v hv).const_mul (gaussLogConst v)).sub
      (hi2.const_mul (2 * v)⁻¹) |>.congr (Filter.Eventually.of_forall fun x => (hpt x).symm)
  have hval : ∫ x, gaussDens v x * Real.log (gaussDens v x) = gaussLogConst v - 1 / 2 := by
    have e1 : ∫ x, (gaussLogConst v * gaussDens v x - (2 * v)⁻¹ * (x ^ 2 * gaussDens v x))
        = (∫ x, gaussLogConst v * gaussDens v x)
          - ∫ x, (2 * v)⁻¹ * (x ^ 2 * gaussDens v x) :=
      integral_sub ((integrable_gaussDens v hv).const_mul _) (hi2.const_mul _)
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), e1, integral_const_mul,
      integral_const_mul, integral_gaussDens v hv, hsq]
    field_simp
  rw [hval]
  simp only [gaussLogConst]
  rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-! ### 4. The two-dimensional Gaussian with a general covariance -/

set_option maxHeartbeats 1000000 in
/-- A Gaussian factor shifted by `c * x` in the second coordinate integrates to one: this is the
normalisation of the conditional (triangular) form of the two-dimensional Gaussian density. -/
theorem integral_gaussDens_mul_shear (a b' c : ℝ) (ha : 0 < a) (hb' : 0 < b') :
    ∫ p : ℝ × ℝ, gaussDens a p.1 * gaussDens b' (p.2 - c * p.1) = 1 := by
  have hFm : AEStronglyMeasurable
      (fun p : ℝ × ℝ => gaussDens a p.1 * gaussDens b' (p.2 - c * p.1)) volume := by
    fun_prop
  have hinner : ∀ x : ℝ,
      ∫⁻ y, ENNReal.ofReal (gaussDens a x * gaussDens b' (y - c * x)) = ENNReal.ofReal (gaussDens a x) := by
    intro x
    have h1 : ∫⁻ y, ENNReal.ofReal (gaussDens b' (y - c * x)) = 1 := by
      have hint : Integrable (fun y => gaussDens b' (y - c * x)) :=
        (integrable_gaussDens b' hb').comp_sub_right (c * x)
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun y => (gaussDens_pos b' hb' (y - c * x)).le)]
      rw [integral_sub_right_eq_self (fun y => gaussDens b' y) (c * x), integral_gaussDens b' hb']
      simp
    simp_rw [ENNReal.ofReal_mul (gaussDens_pos a ha x).le]
    rw [lintegral_const_mul _ (by fun_prop), h1, mul_one]
  have hlin : ∫⁻ p : ℝ × ℝ,
      ENNReal.ofReal (gaussDens a p.1 * gaussDens b' (p.2 - c * p.1)) = 1 := by
    have hton : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (gaussDens a p.1 * gaussDens b' (p.2 - c * p.1))
        = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (gaussDens a x * gaussDens b' (y - c * x)) :=
      (lintegral_lintegral (f := fun x y =>
        ENNReal.ofReal (gaussDens a x * gaussDens b' (y - c * x))) (by fun_prop)).symm
    rw [hton]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussDens a ha)
      (ae_of_all _ fun x => (gaussDens_pos a ha x).le), integral_gaussDens a ha]
    simp
  have key : ∫ p : ℝ × ℝ, gaussDens a p.1 * gaussDens b' (p.2 - c * p.1)
      = (∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal (gaussDens a p.1 * gaussDens b' (p.2 - c * p.1))).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (f := fun p : ℝ × ℝ => gaussDens a p.1 * gaussDens b' (p.2 - c * p.1))
      (ae_of_all _ fun p => mul_nonneg (gaussDens_pos a ha p.1).le (gaussDens_pos b' hb' _).le) hFm
  rw [key, hlin, ENNReal.toReal_one]

/-- The two-dimensional centred Gaussian density with covariance `[[a, r], [r, b]]`, written in
triangular (conditional) form. -/
noncomputable def gaussDens2 (a b r : ℝ) (p : ℝ × ℝ) : ℝ :=
  gaussDens a p.1 * gaussDens ((a * b - r ^ 2) / a) (p.2 - (r / a) * p.1)

theorem gaussDens2_pos (a b r : ℝ) (ha : 0 < a) (hd : 0 < a * b - r ^ 2) (p : ℝ × ℝ) :
    0 < gaussDens2 a b r p := by
  have hb' : 0 < (a * b - r ^ 2) / a := div_pos hd ha
  exact mul_pos (gaussDens_pos a ha p.1) (gaussDens_pos _ hb' (p.2 - (r / a) * p.1))

theorem integral_gaussDens2 (a b r : ℝ) (ha : 0 < a) (hd : 0 < a * b - r ^ 2) :
    ∫ p : ℝ × ℝ, gaussDens2 a b r p = 1 := by
  have hb' : 0 < (a * b - r ^ 2) / a := div_pos hd ha
  exact integral_gaussDens_mul_shear a ((a * b - r ^ 2) / a) (r / a) ha hb'

/-! ### 5. The maximum-entropy bound in dimension two, general covariance -/

theorem gaussLogConst_add_log (v : ℝ) (hv : 0 < v) (x : ℝ) :
    Real.log (gaussDens v x) = gaussLogConst v - x ^ 2 / (2 * v) := by
  rw [log_gaussDens v hv]; rfl

/-- The logarithm of the triangular form of the two-dimensional Gaussian density. -/
theorem log_gaussDens2 (a b r : ℝ) (ha : 0 < a) (hd : 0 < a * b - r ^ 2) (p : ℝ × ℝ) :
    Real.log (gaussDens2 a b r p)
      = gaussLogConst a + gaussLogConst ((a * b - r ^ 2) / a)
        - p.1 ^ 2 / (2 * a) - (p.2 - (r / a) * p.1) ^ 2 / (2 * ((a * b - r ^ 2) / a)) := by
  have hb' : 0 < (a * b - r ^ 2) / a := div_pos hd ha
  simp only [gaussDens2]
  rw [Real.log_mul (gaussDens_pos a ha p.1).ne' (gaussDens_pos _ hb' _).ne',
    gaussLogConst_add_log a ha p.1, gaussLogConst_add_log _ hb' (p.2 - (r / a) * p.1)]
  ring

/-- The expansion of the squared deviation in the second coordinate. -/
theorem sq_sub_mul (a r : ℝ) (ha : a ≠ 0) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (p.2 - (r / a) * p.1) ^ 2 * f p
      = p.2 ^ 2 * f p - (2 * (r / a)) * (p.1 * p.2 * f p) + (r / a) ^ 2 * (p.1 ^ 2 * f p) := by
  field_simp
  ring

set_option maxHeartbeats 1000000 in
/-- **Maximum-entropy bound in dimension two** (general covariance).  If `f` is a probability
density on `ℝ × ℝ` with covariance `[[a, r], [r, b]]`, i.e. `∫ x^2 f = a`, `∫ y^2 f = b`,
`∫ x y f = r`, and `a b - r^2 > 0`, then
`h(f) ≤ (1/2) log ((2 pi e)^2 (a b - r^2))`, the entropy of `N(0, [[a,r],[r,b]])`. -/
theorem dentropyMeasure_le_gaussian2 (f : ℝ × ℝ → ℝ) (a b r : ℝ) (ha : 0 < a)
    (hd : 0 < a * b - r ^ 2) (hfm : Measurable f) (hfn : ∀ p, 0 ≤ f p)
    (hf1 : ∫ p, f p = 1) (hfind : Integrable f)
    (h2a : ∫ p, p.1 ^ 2 * f p = a) (h2b : ∫ p, p.2 ^ 2 * f p = b)
    (h2r : ∫ p, p.1 * p.2 * f p = r) (hi2a : Integrable fun p => p.1 ^ 2 * f p)
    (hi2b : Integrable fun p => p.2 ^ 2 * f p) (hi2r : Integrable fun p => p.1 * p.2 * f p)
    (hflogf : Integrable fun p => f p * Real.log (f p)) :
    dentropyMeasure (volume : Measure (ℝ × ℝ)) f
      ≤ (1 / 2) * Real.log ((2 * π * Real.exp 1) ^ 2 * (a * b - r ^ 2)) := by
  have hb' : 0 < (a * b - r ^ 2) / a := div_pos hd ha
  -- integrability of the sheared square
  have hi3 : Integrable fun p : ℝ × ℝ => (p.2 - (r / a) * p.1) ^ 2 * f p := by
    refine ((hi2b.sub (hi2r.const_mul (2 * (r / a)))).add
      (hi2a.const_mul ((r / a) ^ 2))).congr (Filter.Eventually.of_forall fun p => ?_)
    exact (sq_sub_mul a r ha.ne' f p).symm
  -- the pointwise identity
  have hpt : ∀ p : ℝ × ℝ, f p * Real.log (gaussDens2 a b r p)
      = (gaussLogConst a + gaussLogConst ((a * b - r ^ 2) / a)) * f p
        - (2 * a)⁻¹ * (p.1 ^ 2 * f p)
        - (2 * ((a * b - r ^ 2) / a))⁻¹ * ((p.2 - (r / a) * p.1) ^ 2 * f p) := by
    intro p
    rw [log_gaussDens2 a b r ha hd p]
    ring
  have hInt : Integrable fun p : ℝ × ℝ => f p * Real.log (gaussDens2 a b r p) :=
    ((hfind.const_mul (gaussLogConst a + gaussLogConst ((a * b - r ^ 2) / a))).sub
      (hi2a.const_mul (2 * a)⁻¹)).sub (hi3.const_mul (2 * ((a * b - r ^ 2) / a))⁻¹) |>.congr
      (Filter.Eventually.of_forall fun p => (hpt p).symm)
  -- the second-moment computation in the sheared coordinate
  have hI1 : ∫ p : ℝ × ℝ, (p.2 - (r / a) * p.1) ^ 2 * f p
      = b - (2 * (r / a)) * r + (r / a) ^ 2 * a := by
    have hexp : ∀ p : ℝ × ℝ, (p.2 - (r / a) * p.1) ^ 2 * f p
        = (p.2 ^ 2 * f p - (2 * (r / a)) * (p.1 * p.2 * f p))
          + (r / a) ^ 2 * (p.1 ^ 2 * f p) := by
      intro p
      rw [sq_sub_mul a r ha.ne' f p]
    have e1 : ∫ p : ℝ × ℝ, ((p.2 ^ 2 * f p - (2 * (r / a)) * (p.1 * p.2 * f p))
          + (r / a) ^ 2 * (p.1 ^ 2 * f p))
        = (∫ p : ℝ × ℝ, (p.2 ^ 2 * f p - (2 * (r / a)) * (p.1 * p.2 * f p)))
          + ∫ p : ℝ × ℝ, (r / a) ^ 2 * (p.1 ^ 2 * f p) :=
      integral_add (hi2b.sub (hi2r.const_mul (2 * (r / a)))) (hi2a.const_mul ((r / a) ^ 2))
    have e2 : ∫ p : ℝ × ℝ, (p.2 ^ 2 * f p - (2 * (r / a)) * (p.1 * p.2 * f p))
        = (∫ p : ℝ × ℝ, p.2 ^ 2 * f p)
          - ∫ p : ℝ × ℝ, (2 * (r / a)) * (p.1 * p.2 * f p) :=
      integral_sub hi2b (hi2r.const_mul (2 * (r / a)))
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp), e1, e2, integral_const_mul,
      integral_const_mul, h2b, h2r, h2a]
  -- the value of the reference log-density integrated against `f`
  have hval : ∫ p : ℝ × ℝ, f p * Real.log (gaussDens2 a b r p)
      = (gaussLogConst a + gaussLogConst ((a * b - r ^ 2) / a))
        - (2 * a)⁻¹ * a
        - (2 * ((a * b - r ^ 2) / a))⁻¹ * (b - (2 * (r / a)) * r + (r / a) ^ 2 * a) := by
    have e1 : ∫ p : ℝ × ℝ,
        ((gaussLogConst a + gaussLogConst ((a * b - r ^ 2) / a)) * f p
          - (2 * a)⁻¹ * (p.1 ^ 2 * f p)
          - (2 * ((a * b - r ^ 2) / a))⁻¹ * ((p.2 - (r / a) * p.1) ^ 2 * f p))
        = (∫ p : ℝ × ℝ, ((gaussLogConst a + gaussLogConst ((a * b - r ^ 2) / a)) * f p
            - (2 * a)⁻¹ * (p.1 ^ 2 * f p)))
          - ∫ p : ℝ × ℝ, (2 * ((a * b - r ^ 2) / a))⁻¹ * ((p.2 - (r / a) * p.1) ^ 2 * f p) :=
      integral_sub ((hfind.const_mul _).sub (hi2a.const_mul (2 * a)⁻¹))
        (hi3.const_mul (2 * ((a * b - r ^ 2) / a))⁻¹)
    have e2 : ∫ p : ℝ × ℝ, ((gaussLogConst a + gaussLogConst ((a * b - r ^ 2) / a)) * f p
          - (2 * a)⁻¹ * (p.1 ^ 2 * f p))
        = (∫ p : ℝ × ℝ, (gaussLogConst a + gaussLogConst ((a * b - r ^ 2) / a)) * f p)
          - ∫ p : ℝ × ℝ, (2 * a)⁻¹ * (p.1 ^ 2 * f p) :=
      integral_sub (hfind.const_mul _) (hi2a.const_mul (2 * a)⁻¹)
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), e1, e2, integral_const_mul,
      integral_const_mul, integral_const_mul, hf1, h2a, hI1, mul_one]
  -- normalisation of the reference density
  have hg1 : ∫ p : ℝ × ℝ, gaussDens2 a b r p = 1 := integral_gaussDens2 a b r ha hd
  have hgind : Integrable (gaussDens2 a b r) := by
    by_contra h
    rw [integral_undef h] at hg1
    exact zero_ne_one hg1
  -- Gibbs' inequality
  have hbound := dentropyMeasure_le_neg_integral_log (volume : Measure (ℝ × ℝ)) hfm hfn
    (fun p => gaussDens2_pos a b r ha hd p) hf1 hg1 hfind hgind hflogf hInt
  rw [hval] at hbound
  -- the algebra of the constants
  have hb'val : b - (2 * (r / a)) * r + (r / a) ^ 2 * a = (a * b - r ^ 2) / a := by
    field_simp
    ring
  have hone1 : (2 * a)⁻¹ * a = 1 / 2 := by
    field_simp
  have hone2 : (2 * ((a * b - r ^ 2) / a))⁻¹ * ((a * b - r ^ 2) / a) = 1 / 2 := by
    field_simp
  rw [hb'val, hone1, hone2] at hbound
  have hlogR : (1 / 2) * Real.log ((2 * π * Real.exp 1) ^ 2 * (a * b - r ^ 2))
      = Real.log (2 * π) + 1 + (1 / 2) * Real.log (a * b - r ^ 2) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    push_cast
    ring
  have hlogL : -(gaussLogConst a + gaussLogConst ((a * b - r ^ 2) / a)) + 1 / 2 + 1 / 2
      = Real.log (2 * π) + 1 + (1 / 2) * Real.log (a * b - r ^ 2) := by
    have hdiv : Real.log ((a * b - r ^ 2) / a) = Real.log (a * b - r ^ 2) - Real.log a :=
      Real.log_div hd.ne' ha.ne'
    have hA : Real.log (2 * π * a) = Real.log (2 * π) + Real.log a :=
      Real.log_mul (by positivity) ha.ne'
    have hB : Real.log (2 * π * ((a * b - r ^ 2) / a))
        = Real.log (2 * π) + Real.log ((a * b - r ^ 2) / a) :=
      Real.log_mul (by positivity) (by positivity)
    simp only [gaussLogConst]
    rw [hA, hB, hdiv]
    ring
  rw [hlogR]
  linarith [hbound, hlogL]

end GaussianZ.ITAAnalysisM2
