/-
# Concentration of the Gaussian kernel: the mollification of a continuous bounded density

This file proves the first case of the concentration lemma needed for the Gavalakis–Kontoyiannis
entropy-continuity theorem (`ITADEntropy.lean` records that theorem and the reduction to it):

  if `f : R -> R` is continuous and bounded, then the Gaussian mollification
  `mollify f t x = ∫ z, phi z * f (x + sqrt(t) * z)` converges to `f x` as `t ↓ 0`.

The mollification is written in the *substituted* form, against the standard Gaussian density
`phi`, which is the form in which the kernel is a probability density with no rescaling:
`∫ phi = 1` is `integral_gaussKernel` below.  (The equality with the convolution form
`∫ y, (2 pi t)^{-1/2} exp (-(x-y)^2/(2t)) * f y dy` is the change of variables `y = x + sqrt(t) z`,
which is `integral_comp_mul_right` and translation invariance of Lebesgue measure; it is not
needed for the limit and is not formalised here.)

The proof is the standard epsilon argument, but it needs no splitting by hand: with
`mollify f t x - f x = ∫ z, phi z * (f (x + sqrt(t) z) - f x)`,
the integrands are dominated by `2 M * phi` and converge to `0` pointwise, so the dominated
convergence theorem for filters does the whole job.  What is genuinely used is continuity of `f`
at the point `x` and boundedness for the domination.

The general case (densities that are merely integrable, where the limit holds at every Lebesgue
point) is not in this file: it needs the Lebesgue differentiation theorem, and `f` must then be
handled through its truncations.  That is the next target.
-/
import Mathlib
import GaussianZ.Hypercontractivity.ITADEntropy

namespace GaussianZ.ITAConcentration

open Real MeasureTheory Filter

/-- The standard Gaussian density on `R`, in the square-root normalisation (which is the same
function as `(2 pi)^{-1/2} exp (-z^2/2)`). -/
noncomputable def gaussKernel (z : ℝ) : ℝ := (Real.sqrt (2 * π))⁻¹ * Real.exp (-(z ^ 2) / 2)

/-- The Gaussian kernel integrates to one. -/
theorem integral_gaussKernel : ∫ z : ℝ, gaussKernel z = 1 := by
  have h : ∫ z : ℝ, Real.exp (-(1/2) * z ^ 2) = Real.sqrt (2 * π) := by
    rw [integral_gaussian]
    rw [show π / (1/2) = 2 * π by ring]
  rw [show (fun z : ℝ => gaussKernel z)
      = fun z => (Real.sqrt (2 * π))⁻¹ * Real.exp (-(1/2) * z ^ 2) by
    funext z; rw [gaussKernel]; ring_nf]
  rw [integral_const_mul, h, inv_mul_cancel₀ (by positivity)]

/-- The Gaussian kernel is integrable. -/
theorem integrable_gaussKernel : Integrable gaussKernel := by
  have hb : (0:ℝ) < 1/2 := by norm_num
  refine (integrable_exp_neg_mul_sq hb).const_mul ((Real.sqrt (2 * π))⁻¹) |>.congr ?_
  filter_upwards with z
  rw [gaussKernel]; ring_nf

/-- Continuity of the Gaussian kernel. -/
theorem continuous_gaussKernel : Continuous gaussKernel := by
  have h : Continuous fun z : ℝ => -(z ^ 2) / 2 := by fun_prop
  exact continuous_const.mul (Real.continuous_exp.comp h)


/-- The Gaussian mollification of `f` at scale `t`, against the standard kernel. -/
noncomputable def mollify (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ z : ℝ, gaussKernel z * f (x + Real.sqrt t * z)

/-- **Concentration at a point, for continuous bounded densities.**

If `f` is continuous on `R` and `|f| <= M`, then for every `x` the Gaussian mollification
converges to `f x` as the scale `t` decreases to `0`. -/
theorem tendsto_mollify_of_continuous {f : ℝ → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (hf : Continuous f) (x : ℝ) :
    Tendsto (fun t : ℝ => mollify f t x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (f x)) := by
  have hcont : Tendsto (fun t : ℝ => Real.sqrt t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := Real.continuous_sqrt.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)
    simpa [ContinuousWithinAt, Real.sqrt_zero] using h
  -- the limit of the integrals, by dominated convergence
  have hlim : Tendsto (fun t : ℝ => ∫ z : ℝ, gaussKernel z * f (x + Real.sqrt t * z))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ z : ℝ, gaussKernel z * f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => gaussKernel z * M) ?_ ?_ ?_ ?_
    · -- measurability of the integrands
      filter_upwards with t
      exact (continuous_gaussKernel.mul
        (hf.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · -- domination
      filter_upwards with t
      filter_upwards with z
      have hgk : 0 ≤ gaussKernel z := by rw [gaussKernel]; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hgk]
      exact mul_le_mul_of_nonneg_left (hM _) hgk
    · -- the dominating function is integrable
      exact integrable_gaussKernel.mul_const M
    · -- pointwise convergence
      filter_upwards with z
      have h1 : Tendsto (fun t : ℝ => x + Real.sqrt t * z) (nhdsWithin 0 (Set.Ioi 0)) (nhds (x + 0 * z)) :=
        tendsto_const_nhds.add (hcont.mul tendsto_const_nhds)
      have h2 : Tendsto (fun t : ℝ => f (x + Real.sqrt t * z)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (f x)) := by
        simpa only [Function.comp_def, zero_mul, add_zero] using (hf.continuousAt.tendsto.comp h1)
      have h3 := h2.const_mul (gaussKernel z)
      simpa [mul_comm] using h3
  -- the limiting integral is `f x`
  have hfin : (∫ z : ℝ, gaussKernel z * f x) = f x := by
    rw [integral_mul_const, integral_gaussKernel, one_mul]
  simpa [mollify, hfin] using hlim


/-! ### Basic properties of the mollification -/

/-- The mollification of a nonnegative density is nonnegative. -/
theorem mollify_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (t x : ℝ) : 0 ≤ mollify f t x := by
  rw [mollify]
  exact integral_nonneg (fun z => mul_nonneg (by rw [gaussKernel]; positivity) (hf _))

/-- The mollification of a bounded density is bounded by the same constant. -/
theorem abs_mollify_le {f : ℝ → ℝ} {M : ℝ} (hf : Continuous f) (hM : ∀ x, |f x| ≤ M)
    (_hM0 : 0 ≤ M) (t x : ℝ) : |mollify f t x| ≤ M := by
  have hgk : ∀ z : ℝ, 0 ≤ gaussKernel z := by
    intro z; rw [gaussKernel]; positivity
  have hmeas : AEStronglyMeasurable (fun z : ℝ => |f (x + Real.sqrt t * z)|) :=
    (continuous_abs.comp <| hf.comp <|
      continuous_const.add (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hint : Integrable (fun z : ℝ => gaussKernel z * |f (x + Real.sqrt t * z)|) := by
    refine integrable_gaussKernel.mul_bdd (c := M) hmeas ?_
    filter_upwards with z
    simpa using hM (x + Real.sqrt t * z)
  calc |mollify f t x| = |∫ z, gaussKernel z * f (x + Real.sqrt t * z)| := rfl
    _ ≤ ∫ z, |gaussKernel z * f (x + Real.sqrt t * z)| := abs_integral_le_integral_abs
    _ = ∫ z, gaussKernel z * |f (x + Real.sqrt t * z)| := by
        congr with z; rw [abs_mul, abs_of_nonneg (hgk z)]
    _ ≤ ∫ z, gaussKernel z * M :=
        integral_mono hint (integrable_gaussKernel.mul_const M)
          (fun z => mul_le_mul_of_nonneg_left (hM _) (hgk z))
    _ = M := by rw [integral_mul_const, integral_gaussKernel, one_mul]

/-- The mollification of a bounded continuous density is continuous in the space variable. -/
theorem continuous_mollify {f : ℝ → ℝ} {M : ℝ} (hf : Continuous f) (hM : ∀ x, |f x| ≤ M)
    (_hM0 : 0 ≤ M) (t : ℝ) : Continuous fun x => mollify f t x := by
  have hgk : ∀ z : ℝ, 0 ≤ gaussKernel z := by
    intro z; rw [gaussKernel]; positivity
  rw [continuous_iff_continuousAt]
  intro x
  have hlim : Tendsto (fun y : ℝ => ∫ z, gaussKernel z * f (y + Real.sqrt t * z)) (nhds x)
      (nhds (∫ z, gaussKernel z * f (x + Real.sqrt t * z))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => gaussKernel z * M) ?_ ?_ ?_ ?_
    · filter_upwards with y
      have hc : Continuous fun z : ℝ => gaussKernel z * f (y + Real.sqrt t * z) :=
        continuous_gaussKernel.mul (hf.comp (continuous_const.add (continuous_const.mul continuous_id)))
      exact hc.aestronglyMeasurable
    · filter_upwards with y
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgk z)]
      exact mul_le_mul_of_nonneg_left (hM _) (hgk z)
    · exact integrable_gaussKernel.mul_const M
    · filter_upwards with z
      have hmap : Tendsto (fun y : ℝ => y + Real.sqrt t * z) (nhds x)
          (nhds (x + Real.sqrt t * z)) :=
        ((continuous_id.add continuous_const : Continuous fun y : ℝ => y + Real.sqrt t * z)).tendsto x
      have h2 := hf.continuousAt.tendsto.comp hmap
      have h3 := h2.const_mul (gaussKernel z)
      simpa [mul_comm, Function.comp_def] using h3
  simpa [ContinuousAt, mollify] using hlim


/-
### The truncation step (Gavalakis–Kontoyiannis, Lemma 2.3): statement and what is missing

Their Lemma 2.3 reads: for `X` with finite differential entropy, `Z` standard Gaussian independent
of `X` and `t0 > 0` with `h(X + sqrt(t0) Z) < ∞`, the entropies of the conditional laws given the
events `{‖X‖^2 ≤ n}` converge to the entropy of `X + sqrt(t0) Z`.  (The display in the arXiv text
is broken by the PDF's line-breaking; the reading above is the one used in their proof, where the
truncation is what makes the densities integrable so that Lemmas 2.4–2.5 apply.)  The analytic
content, at the level of densities on `R`, is two statements:

1. **tail vanishing**: for integrable `f`, `∫_{x : f x > M} f x dx → 0` as `M → ∞`;
2. **entropy is continuous under truncation**: with `f_M := min (f x) M`, one has
   `∫ f_M log f_M → ∫ f log f`, and only then `f_M / ∫ f_M` (the normalised truncation).

An attempt to formalise 1 here did not go through in the time available, and the obstacle is worth
recording precisely, because it recurs:

* the natural domination for statement 2 is `|min (f x) M * log (min (f x) M)| ≤ |f x * log (f x)| + 1/e`,
  and the constant `1/e` is *not* integrable on `(R, volume)`.  The refined version splits over
  `{f ≤ M}` and `{f > M}` and uses that `M log M ≤ f log f` on `{f > M}` (for `M ≥ 1`), which makes
  `f log f` itself the dominating function there; the split is where the formal work lies;
* statement 1 is a dominated-convergence statement with the moving set `{x | M < f x}`; the
  routineLean obstruction encountered was variable shadowing in `{x | M < f x}` together with the
  deprecated `Set.mem_setOf_eq` (now `Set.mem_ofPred_eq`) and `Set.indicator_of_not_mem` (now
  `Set.indicator_of_notMem`), and `measurableSet_lt_const` not existing under that name.

**Mathlib gaps for the law-level statement.**  Beyond the two density-level facts above, GK's
Lemma 2.3 needs: differential entropy of a law on `R^d` (absent); conditioning on an event and the
entropy of the conditional law (absent; `ProbabilityTheory.cond` exists but there is no entropy);
and the identification `h(ν) = -∫ f log f` for `ν = f · volume` (absent).  None of these is deep,
but each has to be built.  The plan that avoids the last two is to work entirely at density level:
prove 1 and 2, then the normalised-truncation version, and only then translate the conclusion to
the entropy of a law.
-/end GaussianZ.ITAConcentration
