/-
# Differential entropy: the analytic lemmas behind weak upper semicontinuity

This file starts the Lean development of item (B) of the attainment/transport programme: the weak
*upper* semicontinuity of differential entropy,

  mu_n => mu  (weakly)  implies  h(mu) >= limsup h(mu_n),

which is what makes the priced functional `(1-λp)h(Y) - λh(X) + λp I(X;Y)` weakly lower
semicontinuous, and hence (with compactness of the second-moment ball, already formalised in
`ITAAnalysisM1.lean`) attain its infimum.

Mathlib has no differential-entropy API, so the plan is carried out in pieces.  The paper proof
(`research/nair-hypercontractivity/attainment.md`, and `ITAAnalysisM2.lean` for the definition and
the maximum-entropy bound) uses

  h(mu) = inf_{t > 0} h(mu * N(0, t I)),

together with two facts about the mollified laws: their densities are bounded by `(2 pi t)^{-d/2}`,
and they converge pointwise along weak convergence.  Given those, the continuity of `t |-> h(mu_n * gamma_t)`
at fixed `t` is exactly a dominated-convergence statement for `t log t` on a bounded range, which
is what this file proves:

* `abs_mul_log_le` : on `[0, M]` the function `t log t` is bounded by `max 1 (M |log M|)`;
* `tendsto_integral_mul_log` : if the densities `f n` converge pointwise, are uniformly bounded by
  `M`, and live on a finite measure space, then the entropies `-∫ f n log f n` converge to
  `-∫ g log g`.

What remains for the full semicontinuity lemma, and is NOT in this file:

1. the density bound: for any probability measure `mu` on `R^d` and `t > 0`, the density of
   `mu * N(0, tI)` is at most `(2 pi t)^{-d/2}` (no hypothesis on `mu`);
2. pointwise convergence of the mollified densities along weak convergence (continuity of
   convolution against bounded continuous functions);
3. **entropy continuity**, the only genuinely analytic one: `h(mu * gamma_t) -> h(mu)` as
   `t -> 0`.  This needs a mild regularity condition on `mu`, namely `h(mu) > -infty` together with
   the existence of an independent `Y` with finite differential entropy and `h(mu + Y) < inf`.
   That is exactly the hypothesis of

     L. Gavalakis and I. Kontoyiannis, *Conditions for equality and stability in Shannon's and
     Tao's entropy power inequalities*, IEEE Trans. Inform. Theory (to appear), 2026 - their
     Theorem 3, the one-dimensional case;

   extended to all dimensions `d >= 1` by

     N. El Fartass, L. Gavalakis and I. Kontoyiannis, *L^1 stability of the entropy power
     inequality in R^d without moment assumptions*, arXiv:2611.27790 (2026) - their Theorem 1.1:

       if `-inf < h(X) < +inf` and there is an independent `Y` with finite entropy and
       `h(X + Y) < +inf`, then `lim_{t down 0} h(X + sqrt(t) Z) = h(X)` for `Z ~ N(0, I)`
       independent of `X`.

   Two remarks that matter for the application, both from that paper: their Lemma 2.1 gives
   `h(X + Z) < +inf` for *any* independent `Z` with finite second moment once the hypothesis holds,
   so for a law with finite second moments the hypothesis is automatic (take `Y ~ N(0, I)`:
   `h(mu * gamma_1) <= (1/2) log (2 pi e (tr K + d)) < inf`); and if `h(mu) = -infty` the mollified
   entropies decrease to `-infty`, so the semicontinuity statement remains valid with no extra
   hypothesis on the admissible class beyond finite second moments.
-/
import Mathlib

namespace GaussianZ.ITADEntropy

open Real MeasureTheory Filter

/-! ### 1. `t log t` is bounded on a bounded interval -/

/-- On `[0, M]` the function `t ↦ t log t` is bounded in absolute value by `max 1 (M |log M|)`.
This is the domination needed to pass entropies of uniformly bounded densities to the limit. -/
theorem abs_mul_log_le {M t : ℝ} (ht : 0 ≤ t) (htM : t ≤ M) :
    |t * Real.log t| ≤ max 1 (M * |Real.log M|) := by
  rcases lt_or_ge t 1 with h1 | h1
  · -- `t < 1`: `|t log t| = -t log t = t log(1/t) ≤ t (1/t) = 1`
    have hlog : Real.log t ≤ 0 := Real.log_nonpos ht h1.le
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht hlog)]
    have hle1 : -(t * Real.log t) ≤ 1 := by
      rcases eq_or_lt_of_le ht with h0 | h0
      · rw [← h0]; simp
      · have hlog' : Real.log (1 / t) = -Real.log t := by rw [one_div, Real.log_inv]
        have hle : Real.log (1 / t) ≤ 1 / t := by
          have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr h0)
          have h1t : (1:ℝ) ≤ 1 / t := by
            rw [le_div_iff₀ h0]; linarith
          linarith
        have heq : -(t * Real.log t) = t * Real.log (1 / t) := by rw [hlog']; ring
        rw [heq]
        calc t * Real.log (1 / t) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left hle ht
          _ = 1 := by rw [mul_one_div, div_self h0.ne']
    exact le_trans hle1 (le_max_left _ _)
  · -- `1 ≤ t`: `t log t` is nondecreasing on `[1, M]`
    have hlog : 0 ≤ Real.log t := Real.log_nonneg h1
    have h1M : (1:ℝ) ≤ M := le_trans h1 htM
    have hlogM : 0 ≤ Real.log M := Real.log_nonneg h1M
    rw [abs_of_nonneg (mul_nonneg (by linarith) hlog)]
    have htlog : t * Real.log t ≤ M * Real.log M := by
      have hmono : Real.log t ≤ Real.log M := Real.log_le_log (by linarith) htM
      have h1' : t * Real.log t ≤ t * Real.log M := mul_le_mul_of_nonneg_left hmono ht
      have h2' : t * Real.log M ≤ M * Real.log M := mul_le_mul_of_nonneg_right htM hlogM
      linarith
    calc t * Real.log t ≤ M * Real.log M := htlog
      _ = M * |Real.log M| := by rw [abs_of_nonneg hlogM]
      _ ≤ max 1 (M * |Real.log M|) := le_max_right _ _

/-! ### 2. Dominated convergence for entropies of uniformly bounded densities -/

/-- If probability-type densities `f n` are uniformly bounded by `M` and converge pointwise to `g`,
then `∫ f n log f n → ∫ g log g`.  On a finite measure space this is dominated convergence: the
integrands are uniformly bounded by `max 1 (M |log M|)`, and `t ↦ t log t` is continuous on `[0,∞)`
in Mathlib's convention `log 0 = 0`. -/
theorem tendsto_integral_mul_log {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ℕ → α → ℝ} {g : α → ℝ} {M : ℝ}
    (_hM : 0 ≤ M) (hbound : ∀ n x, 0 ≤ f n x ∧ f n x ≤ M)
    (hmeas : ∀ n, AEMeasurable (f n) μ)
    (hconv : ∀ x, Tendsto (fun n => f n x) atTop (nhds (g x))) :
    Tendsto (fun n => ∫ x, f n x * Real.log (f n x) ∂μ) atTop
      (nhds (∫ x, g x * Real.log (g x) ∂μ)) := by
  have hC : (0:ℝ) ≤ max 1 (M * |Real.log M|) := le_trans zero_le_one (le_max_left _ _)
  refine tendsto_integral_of_dominated_convergence
    (fun _ => max 1 (M * |Real.log M|)) ?_ (integrable_const _) ?_ ?_
  · exact fun n => Real.continuous_mul_log.comp_aestronglyMeasurable
      (hmeas n).aestronglyMeasurable
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact abs_mul_log_le (hbound n x).1 (hbound n x).2
  · filter_upwards with x
    exact Real.continuous_mul_log.continuousAt.tendsto.comp (hconv x)

/-! ### 3. The filter form: the shape in which entropy continuity is used -/

/-- **Entropy continuity from pointwise convergence.**  If a family of densities `f t` is uniformly
bounded by `M` and converges pointwise to `g` along a filter `l` (for the Gaussian mollification,
`l = nhdsWithin 0 (Ioi 0)`), then the entropies converge:

`∫ f t log f t → ∫ g log g` along `l`.

This is the analytic form of the second half of the entropy-continuity lemma
(Gavalakis–Kontoyiannis, *Conditions for equality and stability in Shannon's and Tao's entropy power
inequalities*, IEEE Trans. Inform. Theory 2026, Theorem 3 for `d = 1`; El Fartass–Gavalakis–
Kontoyiannis, arXiv:2611.27790, Theorem 1.1, for `d >= 1`).  What is *not* proved here, and is the
remaining content, is that the Gaussian mollification of a density with finite entropy converges to it
pointwise -- the concentration of the kernel -- together with the truncation step that handles the
tails (their Lemma 2.3). -/
theorem tendsto_integral_mul_log_of_filter {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {l : Filter ι} [l.IsCountablyGenerated] {f : ι → α → ℝ} {g : α → ℝ}
    {M : ℝ}
    (hbound : ∀ t x, 0 ≤ f t x ∧ f t x ≤ M)
    (hmeas : ∀ t, AEMeasurable (f t) μ)
    (hconv : ∀ x, Tendsto (fun t => f t x) l (nhds (g x))) :
    Tendsto (fun t => ∫ x, f t x * Real.log (f t x) ∂μ) l
      (nhds (∫ x, g x * Real.log (g x) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => max 1 (M * |Real.log M|)) ?_ ?_ (integrable_const (max 1 (M * |Real.log M|) : ℝ))
    ?_
  · filter_upwards with t
    exact Real.continuous_mul_log.comp_aestronglyMeasurable (hmeas t).aestronglyMeasurable
  · filter_upwards with t
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact abs_mul_log_le (hbound t x).1 (hbound t x).2
  · filter_upwards with x
    exact Real.continuous_mul_log.continuousAt.tendsto.comp (hconv x)

/-- Specialisation to `t ↓ 0`, the form used for the Gaussian mollification. -/
theorem tendsto_integral_mul_log_nhdsGT_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ℝ → α → ℝ} {g : α → ℝ} {M : ℝ}
    (hbound : ∀ t x, 0 ≤ f t x ∧ f t x ≤ M)
    (hmeas : ∀ t, AEMeasurable (f t) μ)
    (hconv : ∀ x, Tendsto (fun t => f t x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (g x))) :
    Tendsto (fun t => ∫ x, f t x * Real.log (f t x) ∂μ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x, g x * Real.log (g x) ∂μ)) :=
  tendsto_integral_mul_log_of_filter hbound hmeas hconv

/-- **Entropy continuity with a general integral bound.**  If the density family `f t` has
`f t log f t` dominated by a fixed integrable function and converges pointwise, the entropies
converge.  This is the form needed on `R` itself, where a constant domination is unavailable. -/
theorem tendsto_integral_mul_log_of_dominated {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} [l.IsCountablyGenerated] {f : ι → α → ℝ} {g : α → ℝ} {bound : α → ℝ}
    (hmeas : ∀ t, AEMeasurable (f t) μ)
    (hbound : ∀ t, ∀ᵐ x ∂μ, ‖f t x * Real.log (f t x)‖ ≤ bound x)
    (hint : Integrable bound μ)
    (hconv : ∀ x, Tendsto (fun t => f t x) l (nhds (g x))) :
    Tendsto (fun t => ∫ x, f t x * Real.log (f t x) ∂μ) l
      (nhds (∫ x, g x * Real.log (g x) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hint ?_
  · filter_upwards with t
    exact Real.continuous_mul_log.comp_aestronglyMeasurable (hmeas t).aestronglyMeasurable
  · filter_upwards with t
    exact hbound t
  · filter_upwards with x
    exact Real.continuous_mul_log.continuousAt.tendsto.comp (hconv x)

end GaussianZ.ITADEntropy
