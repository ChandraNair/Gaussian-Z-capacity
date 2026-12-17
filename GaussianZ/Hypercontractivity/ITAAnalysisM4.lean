/-
# ITA14 Theorem 2, analytic half: differential entropy and the maximum-entropy bound

Status table for this file:

| item | status |
| ---- | ------ |
| (A) `diffEntropy`, differential entropy of a law on `ℝ` with a density, `-∫ log(dμ/dx) dμ` | PROVED (definition; every proof in this file is complete) |
| (A) identity `∫ log(dμ/dγ) dμ = (1/2) log (2 π e v) - h(μ)` for the matching Gaussian `γ = N(m,v)` (`integral_llr_gaussianReal`) | PROVED |
| (A) maximum-entropy bound, dimension 1: `h(μ) ≤ (1/2) log (2 π e v)` from `Cov μ = Var = v` (`diffEntropy_le_log`, `diffEntropy_le_log_of_variance`) | PROVED |
| (A) same from the covariance *constraint* `Var ≤ v` (`diffEntropy_le_log_of_moment_le`) | PROVED |
| (A) sharpness: `h(N(m,v)) = (1/2) log (2 π e v)` (`diffEntropy_gaussianReal`) | PROVED |
| (A) the entropy deficit is the KL divergence, `h(μ) = h(γ) - D(μ‖γ)` (`diffEntropy_eq_sub_klDiv`), and equality in the bound forces `μ = γ` (`eq_gaussianReal_of_diffEntropy_eq`) | PROVED |
| (D) the lower bound `-(λp-1)/2 log(2πe K22) - λ/2 log(2πe K11) ≤ φ` for the priced functional | PROVED (`priced_entropy_lower_bound`, arithmetic given the entropy bounds of (A)) |
| dimension `d ≥ 2` | NOT DONE here; Mathlib has no Gaussian density on `EuclideanSpace`, see "What is missing" |
| (B), (C), (E), (F), (G) | NOT DONE here (other directions) |

## Relation to other files in this repository

`GaussianZ/Legacy/GaussianMaxEntropy.lean` proves the same one-dimensional bound
(`differentialEntropy_le_gaussian`) by a different route: it computes the log-likelihood ratio
from the Radon-Nikodym chain rule `rnDeriv_mul_rnDeriv`.  This file is self-contained and uses
the exponential-tilt route instead (`llr_tilted_right`), so the two are independent
derivations of the same statement and can be compared.  `GaussianZ/Hypercontractivity/`
also contains a hand-built two-dimensional correlated Gaussian density (in `ITAAnalysisM2.lean`)
which reaches dimension two without Mathlib's missing density; nothing here depends on it.
What is added here on top of the one-dimensional bound is the KL-deficit identity, uniqueness
of the maximiser, and the arithmetic lower bound of (D).

## What the hypotheses of (A) are, and what they are not

`diffEntropy μ = -∫ log (dμ/dx) dμ` is a plain Bochner integral of `llr μ volume`
(`llr μ ν = log (dμ/dν)`), so it is `0` rather than `-∞` when the log-density is not
integrable, and it is only meaningful for `μ ≪ volume`.  Accordingly each theorem takes
`μ ≪ volume` and `Integrable (llr μ volume) μ` as explicit hypotheses, plus the second moment
(`Var`) as an equality or an upper bound.  The extended-real convention `h(μ) = -∞` for
singular `μ` is not represented.  None of the hypotheses mentions `diffEntropy` itself, so no
statement is circular.

## Why dimension one is what (D) actually needs

Because `φ = (1-λp) h(Y) - λ h(X) + λp I(X;Y)` with `I ≥ 0` and `1-λp < 0`, `λ > 0`, the
lower bound only ever uses *upper* bounds on the two marginal entropies `h(X)`, `h(Y)`; the
joint entropy enters only through `I ≥ 0` and cancels.  So the one-dimensional case of (A)
proved here is exactly the entropy input of (D); the missing `d = 2` case would be needed for
the *sharpness* of the extremal Gaussian and for statements about `I`, not for the bound.

## Method

Gibbs' inequality (`MeasureTheory.integral_llr_add_sub_measure_univ_nonneg`) with the
*matched* Gaussian as reference: for `γ = N(m,v)` with `v = Var μ`,
`llr μ γ = (x-m)^2/(2v) + log √(2πv) + llr μ volume`, hence
`0 ≤ ∫ llr μ γ dμ = (1/2) log (2 π e v) - h(μ)`.  The log-likelihood identity is
`MeasureTheory.llr_tilted_right`, using that `N(m,v)` is the exponential tilt of Lebesgue
measure by its log-density (`gaussianReal_eq_tilted`); the interplay with moments is
`∫ (x-m)^2 dγ = v` (`integral_sq_sub_gaussianReal`).
-/
import Mathlib

namespace GaussianZ.ITAAnalysisM4

open MeasureTheory Real ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Differential entropy -/

/-- Differential entropy of `μ` relative to a reference measure `ν`, `-∫ log (dμ/dν) dμ`.
The value is only meaningful when the log-likelihood ratio is integrable; every theorem below
carries that as the explicit hypothesis `Integrable (llr μ ν) μ`. -/
noncomputable def entropyRel (μ ν : Measure ℝ) : ℝ := -∫ x, llr μ ν x ∂μ

/-- Differential entropy with respect to Lebesgue measure on `ℝ`, `h(μ) = -∫ log (dμ/dx) dμ`. -/
noncomputable def diffEntropy (μ : Measure ℝ) : ℝ := entropyRel μ volume

lemma diffEntropy_def (μ : Measure ℝ) : diffEntropy μ = -∫ x, llr μ volume x ∂μ := rfl

/-! ### The Gaussian as an exponential tilt of Lebesgue measure -/

/-- Logarithm of the one-dimensional Gaussian density with mean `m` and variance `v ≠ 0`. -/
noncomputable def gaussLog (m : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  -(x - m) ^ 2 / (2 * (v : ℝ)) - log (√(2 * π * (v : ℝ)))

lemma exp_gaussLog {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    exp (gaussLog m v x) = gaussianPDFReal m v x := by
  have hv0 : (0 : ℝ) < (v : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hpos : (0 : ℝ) < √(2 * π * (v : ℝ)) := by positivity
  rw [gaussLog, gaussianPDFReal_def, exp_sub, exp_log hpos, div_eq_inv_mul]

lemma log_gaussianPDFReal {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    log (gaussianPDFReal m v x) = gaussLog m v x := by
  rw [← exp_gaussLog hv, log_exp]

lemma integral_exp_gaussLog {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, exp (gaussLog m v x) = 1 := by
  rw [show (fun x => exp (gaussLog m v x)) = gaussianPDFReal m v from funext (exp_gaussLog hv)]
  exact integral_gaussianPDFReal_eq_one m hv

/-- The one-dimensional Gaussian `N(m,v)` is the exponential tilt of Lebesgue measure by its
log-density. -/
theorem gaussianReal_eq_tilted {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m v = volume.tilted (gaussLog m v) := by
  have hdens : (fun x => ENNReal.ofReal (exp (gaussLog m v x) / ∫ y, exp (gaussLog m v y)))
      = gaussianPDF m v := by
    funext x
    rw [integral_exp_gaussLog hv, div_one, gaussianPDF, exp_gaussLog hv]
  rw [gaussianReal_of_var_ne_zero m hv, Measure.tilted, hdens]

/-- The second central moment of `N(m,v)`. -/
lemma integral_sq_sub_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ x, (x - m) ^ 2 ∂(gaussianReal m v) = v := by
  have hmeas : AEMeasurable (fun x : ℝ => x) (gaussianReal m v) := by fun_prop
  have hmean : ∫ x, id x ∂(gaussianReal m v) = m := by simp
  calc ∫ x, (x - m) ^ 2 ∂(gaussianReal m v)
      = ∫ x, (x - (gaussianReal m v)[id]) ^ 2 ∂(gaussianReal m v) := by rw [hmean]
    _ = Var[id; gaussianReal m v] := (variance_eq_integral hmeas).symm
    _ = v := variance_fun_id_gaussianReal

/-- The log-likelihood ratio of `N(m,v)` against Lebesgue measure is the Gaussian log-density. -/
lemma llr_gaussianReal {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    llr (gaussianReal m v) volume =ᵐ[volume] gaussLog m v := by
  filter_upwards [rnDeriv_gaussianReal m v] with x hx
  simp only [llr_def]
  rw [hx, toReal_gaussianPDF, log_gaussianPDFReal hv]

/-! ### Integrability of the Gaussian log-density -/

lemma integrable_gaussLog {μ : Measure ℝ} [IsFiniteMeasure μ] {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (h : Integrable (fun x => (x - m) ^ 2) μ) : Integrable (gaussLog m v) μ := by
  have hv0 : (0 : ℝ) < (v : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 hv
  have h1 : Integrable (fun x : ℝ => -(x - m) ^ 2 / (2 * (v : ℝ))) μ :=
    (h.neg).div_const (2 * (v : ℝ))
  have h2 : Integrable (fun x : ℝ => log (√(2 * π * (v : ℝ)))) μ := integrable_const _
  exact h1.sub h2

/-! ### The maximum-entropy bound in dimension one -/

/-- The identity behind the maximum-entropy bound: for the matching Gaussian `γ = N(m,v)`,
`∫ log (dμ/dγ) dμ = (1/2) log (2 π e v) - h(μ)`. -/
theorem integral_llr_gaussianReal {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hμ : μ ≪ volume) (hmom : ∫ x, (x - m) ^ 2 ∂μ = (v : ℝ))
    (hH : Integrable (llr μ volume) μ) :
    ∫ x, llr μ (gaussianReal m v) x ∂μ
      = (1 / 2) * log (2 * π * exp 1 * (v : ℝ)) - diffEntropy μ := by
  have hv0 : (0 : ℝ) < (v : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hquad : Integrable (fun x : ℝ => (x - m) ^ 2) μ := by
    by_contra h
    rw [integral_undef h] at hmom
    exact hv (by exact_mod_cast hmom.symm)
  have hfμ : Integrable (gaussLog m v) μ := integrable_gaussLog hv hquad
  have hfν : Integrable (fun x => exp (gaussLog m v x)) volume := by
    rw [show (fun x => exp (gaussLog m v x)) = gaussianPDFReal m v from funext (exp_gaussLog hv)]
    exact integrable_gaussianPDFReal m v
  have hglog : ∫ x, gaussLog m v x ∂μ = -(1 / 2) * log (2 * π * (v : ℝ)) - 1 / 2 := by
    have h1 : Integrable (fun x : ℝ => -(x - m) ^ 2 / (2 * (v : ℝ))) μ :=
      (hquad.neg).div_const (2 * (v : ℝ))
    have h2 : Integrable (fun x : ℝ => log (√(2 * π * (v : ℝ)))) μ := integrable_const _
    have hstep : ∫ x, gaussLog m v x ∂μ
        = ∫ x, (-(x - m) ^ 2 / (2 * (v : ℝ))) ∂μ
          - ∫ x, log (√(2 * π * (v : ℝ))) ∂μ := by
      simp only [gaussLog]
      exact integral_sub h1 h2
    rw [hstep, integral_div, integral_neg, hmom, integral_const, probReal_univ, one_smul,
      log_sqrt (by positivity)]
    field_simp
    ring
  rw [gaussianReal_eq_tilted hv]
  rw [integral_llr_tilted_right (ν := volume) (f := gaussLog m v) hμ hfμ hfν hH,
    integral_exp_gaussLog hv, log_one, hglog]
  have hlog2 : log (2 * π * exp 1 * (v : ℝ)) = log (2 * π * (v : ℝ)) + 1 := by
    rw [show (2 : ℝ) * π * exp 1 * (v : ℝ) = 2 * π * (v : ℝ) * exp 1 by ring,
      log_mul (by positivity) (exp_pos 1).ne', log_exp]
  rw [hlog2, diffEntropy_def]
  ring

/-- **Maximum-entropy bound**, dimension one: a probability measure on `ℝ` with a density,
finite second moment and `Var = v > 0` has differential entropy at most that of `N(m,v)`,
`h(μ) ≤ (1/2) log (2 π e v)`. -/
theorem diffEntropy_le_log {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hμ : μ ≪ volume) (hmom : ∫ x, (x - m) ^ 2 ∂μ = (v : ℝ))
    (hH : Integrable (llr μ volume) μ) :
    diffEntropy μ ≤ (1 / 2) * log (2 * π * exp 1 * (v : ℝ)) := by
  have hfν : Integrable (fun x => exp (gaussLog m v x)) volume := by
    rw [show (fun x => exp (gaussLog m v x)) = gaussianPDFReal m v from funext (exp_gaussLog hv)]
    exact integrable_gaussianPDFReal m v
  have hνprob : IsProbabilityMeasure (volume.tilted (gaussLog m v)) := isProbabilityMeasure_tilted hfν
  have hquad : Integrable (fun x : ℝ => (x - m) ^ 2) μ := by
    by_contra h
    rw [integral_undef h] at hmom
    exact hv (by exact_mod_cast hmom.symm)
  have hfμ : Integrable (gaussLog m v) μ := integrable_gaussLog hv hquad
  have hac : μ ≪ volume.tilted (gaussLog m v) := hμ.trans (absolutelyContinuous_tilted hfν)
  have hInt : Integrable (llr μ (volume.tilted (gaussLog m v))) μ :=
    integrable_llr_tilted_right hμ hfμ hH hfν
  have hgibbs := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hac hInt
  have hνreal : (gaussianReal m v).real Set.univ = 1 := by
    rw [gaussianReal_eq_tilted hv, measureReal_def, hνprob.measure_univ]
    simp
  have hμreal : μ.real Set.univ = 1 := by
    rw [measureReal_def, measure_univ]
    simp
  rw [← gaussianReal_eq_tilted hv] at hgibbs
  rw [integral_llr_gaussianReal hv hμ hmom hH, hνreal, hμreal] at hgibbs
  linarith

/-- The second central moment of a probability measure with a density and finite second moment
is positive. -/
lemma integral_sq_sub_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] (m : ℝ) (hμ : μ ≪ volume)
    (hint : Integrable (fun x : ℝ => (x - m) ^ 2) μ) :
    0 < ∫ x, (x - m) ^ 2 ∂μ := by
  have hnonneg : 0 ≤ ∫ x, (x - m) ^ 2 ∂μ :=
    integral_nonneg (f := fun x : ℝ => (x - m) ^ 2) (fun x => sq_nonneg (x - m))
  rcases lt_or_eq_of_le hnonneg with h | h
  · exact h
  exfalso
  have hae : (fun x : ℝ => (x - m) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (x - m)) hint).mp h.symm
  have hae' : ∀ᵐ x ∂μ, x = m := by
    filter_upwards [hae] with x hx
    have hx' : x - m = 0 := by
      simpa [pow_two, mul_self_eq_zero] using hx
    linarith
  have hcompl : μ {x : ℝ | x ≠ m} = 0 := MeasureTheory.ae_iff.mp hae'
  have hset : ({x : ℝ | x ≠ m} : Set ℝ) = {m}ᶜ := by ext x; simp
  have hone : μ ({m} : Set ℝ) = 1 := by
    have hc := measure_compl (μ := μ) (s := {m}) (measurableSet_singleton m) (measure_ne_top μ _)
    rw [← hset, hcompl] at hc
    have hle : μ ({m} : Set ℝ) ≤ 1 := by
      have h1 : μ ({m} : Set ℝ) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      rwa [measure_univ] at h1
    have hge : 1 ≤ μ ({m} : Set ℝ) := by
      have h1 : μ Set.univ ≤ μ ({m} : Set ℝ) := tsub_eq_zero_iff_le.mp hc.symm
      rwa [measure_univ] at h1
    exact le_antisymm hle hge
  have hzero : μ ({m} : Set ℝ) = 0 := hμ (by simp)
  rw [hone] at hzero
  exact one_ne_zero hzero

/-- **Maximum-entropy bound** in the form needed for a covariance constraint: if the second
central moment is at most `v` then `h(μ) ≤ (1/2) log (2 π e v)`. -/
theorem diffEntropy_le_log_of_moment_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℝ}
    {v : ℝ≥0} (hμ : μ ≪ volume)
    (hint : Integrable (fun x : ℝ => (x - m) ^ 2) μ)
    (hmom : ∫ x, (x - m) ^ 2 ∂μ ≤ (v : ℝ))
    (hH : Integrable (llr μ volume) μ) :
    diffEntropy μ ≤ (1 / 2) * log (2 * π * exp 1 * (v : ℝ)) := by
  have hpos : 0 < ∫ x, (x - m) ^ 2 ∂μ := integral_sq_sub_pos m hμ hint
  obtain ⟨w, hw⟩ : ∃ w : ℝ≥0, (w : ℝ) = ∫ x, (x - m) ^ 2 ∂μ := ⟨⟨_, hpos.le⟩, rfl⟩
  have hwne : w ≠ 0 := by
    intro h
    rw [h] at hw
    simp at hw
    linarith [hpos]
  have hmain := diffEntropy_le_log (μ := μ) (m := m) (v := w) hwne hμ hw.symm hH
  refine hmain.trans ?_
  have hle : (w : ℝ) ≤ (v : ℝ) := by rw [hw]; exact hmom
  have h2 : (0 : ℝ) < 2 * π * exp 1 * (w : ℝ) := by
    have : (0:ℝ) < (w:ℝ) := by rw [hw]; exact hpos
    positivity
  have hlog : log (2 * π * exp 1 * (w : ℝ)) ≤ log (2 * π * exp 1 * (v : ℝ)) :=
    log_le_log h2 (by nlinarith [hle])
  nlinarith [hlog]

/-! ### Sharpness: the Gaussian attains the bound -/

theorem diffEntropy_gaussianReal (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    diffEntropy (gaussianReal m v) = (1 / 2) * log (2 * π * exp 1 * (v : ℝ)) := by
  have hv0 : (0 : ℝ) < (v : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hμ : gaussianReal m v ≪ volume := by
    rw [gaussianReal_eq_tilted hv]
    exact tilted_absolutelyContinuous volume (gaussLog m v)
  have hmom : ∫ x, (x - m) ^ 2 ∂(gaussianReal m v) = (v : ℝ) := integral_sq_sub_gaussianReal m v
  have hquad : Integrable (fun x : ℝ => (x - m) ^ 2) (gaussianReal m v) := by
    by_contra h
    rw [integral_undef h] at hmom
    exact hv (by exact_mod_cast hmom.symm)
  have hH : Integrable (llr (gaussianReal m v) volume) (gaussianReal m v) := by
    rw [integrable_congr (hμ.ae_le (llr_gaussianReal hv))]
    exact integrable_gaussLog hv hquad
  have hzero : ∫ x, llr (gaussianReal m v) (gaussianReal m v) x ∂(gaussianReal m v) = 0 := by
    rw [integral_congr_ae (llr_self _)]
    simp
  have h := integral_llr_gaussianReal hv hμ hmom hH
  rw [hzero] at h
  linarith

/-! ### Interface: the entropy as `h(γ) - D(μ ‖ γ)`, and uniqueness of the maximiser -/

/-- The second central moment in terms of the mean and `Var`. -/
lemma integral_sq_sub_eq_variance {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℝ} {v : ℝ≥0}
    (hmean : ∫ x, x ∂μ = m) (hvar : Var[id; μ] = (v : ℝ)) :
    ∫ x, (x - m) ^ 2 ∂μ = (v : ℝ) := by
  have hmeas : AEMeasurable (fun x : ℝ => x) μ := by fun_prop
  rw [← hvar]
  change ∫ x, (x - m) ^ 2 ∂μ = Var[(fun x : ℝ => x); μ]
  rw [variance_eq_integral hmeas]
  congr 1
  ext x
  rw [show μ[(fun x : ℝ => x)] = m from hmean]

/-- Item (A) in the paper's notation: for a law with density, mean `m` and `Cov = Var = v`,
`h(μ) ≤ (1/2) log (2 π e v)`. -/
theorem diffEntropy_le_log_of_variance {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hμ : μ ≪ volume) (hmean : ∫ x, x ∂μ = m)
    (hvar : Var[id; μ] = (v : ℝ)) (hH : Integrable (llr μ volume) μ) :
    diffEntropy μ ≤ (1 / 2) * log (2 * π * exp 1 * (v : ℝ)) :=
  diffEntropy_le_log hv hμ (integral_sq_sub_eq_variance hmean hvar) hH

/-- The maximum-entropy statement in the form `h(μ) = h(γ) - D(μ ‖ γ)`, with `γ = N(m,v)`:
the entropy deficit is exactly the Kullback-Leibler divergence. -/
theorem diffEntropy_eq_sub_klDiv {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hμ : μ ≪ volume) (hmom : ∫ x, (x - m) ^ 2 ∂μ = (v : ℝ))
    (hH : Integrable (llr μ volume) μ) :
    diffEntropy μ = (1 / 2) * log (2 * π * exp 1 * (v : ℝ))
      - (InformationTheory.klDiv μ (gaussianReal m v)).toReal := by
  have hfν : Integrable (fun x => exp (gaussLog m v x)) volume := by
    rw [show (fun x => exp (gaussLog m v x)) = gaussianPDFReal m v from funext (exp_gaussLog hv)]
    exact integrable_gaussianPDFReal m v
  have hquad : Integrable (fun x : ℝ => (x - m) ^ 2) μ := by
    by_contra h
    rw [integral_undef h] at hmom
    exact hv (by exact_mod_cast hmom.symm)
  have hfμ : Integrable (gaussLog m v) μ := integrable_gaussLog hv hquad
  have hac : μ ≪ gaussianReal m v := by
    rw [gaussianReal_eq_tilted hv]
    exact hμ.trans (absolutelyContinuous_tilted hfν)
  have hInt : Integrable (llr μ (gaussianReal m v)) μ := by
    rw [gaussianReal_eq_tilted hv]
    exact integrable_llr_tilted_right hμ hfμ hH hfν
  have hγreal : (gaussianReal m v).real Set.univ = 1 := by
    have hνprob : IsProbabilityMeasure (volume.tilted (gaussLog m v)) :=
      isProbabilityMeasure_tilted hfν
    rw [gaussianReal_eq_tilted hv, measureReal_def, hνprob.measure_univ]
    simp
  have hμreal : μ.real Set.univ = 1 := by
    rw [measureReal_def]
    simp
  rw [InformationTheory.toReal_klDiv hac hInt, integral_llr_gaussianReal hv hμ hmom hH,
    hγreal, hμreal]
  ring

/-- **Uniqueness of the maximiser**: equality in the maximum-entropy bound forces `μ = N(m,v)`. -/
theorem eq_gaussianReal_of_diffEntropy_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hμ : μ ≪ volume) (hmom : ∫ x, (x - m) ^ 2 ∂μ = (v : ℝ))
    (hH : Integrable (llr μ volume) μ)
    (heq : diffEntropy μ = (1 / 2) * log (2 * π * exp 1 * (v : ℝ))) :
    μ = gaussianReal m v := by
  have hid := diffEntropy_eq_sub_klDiv hv hμ hmom hH
  have hfν : Integrable (fun x => exp (gaussLog m v x)) volume := by
    rw [show (fun x => exp (gaussLog m v x)) = gaussianPDFReal m v from funext (exp_gaussLog hv)]
    exact integrable_gaussianPDFReal m v
  have hquad : Integrable (fun x : ℝ => (x - m) ^ 2) μ := by
    by_contra h
    rw [integral_undef h] at hmom
    exact hv (by exact_mod_cast hmom.symm)
  have hfμ : Integrable (gaussLog m v) μ := integrable_gaussLog hv hquad
  have hac : μ ≪ gaussianReal m v := by
    rw [gaussianReal_eq_tilted hv]
    exact hμ.trans (absolutelyContinuous_tilted hfν)
  have hInt : Integrable (llr μ (gaussianReal m v)) μ := by
    rw [gaussianReal_eq_tilted hv]
    exact integrable_llr_tilted_right hμ hfμ hH hfν
  have hne : InformationTheory.klDiv μ (gaussianReal m v) ≠ ∞ :=
    InformationTheory.klDiv_ne_top hac hInt
  have hzero : (InformationTheory.klDiv μ (gaussianReal m v)).toReal = 0 := by linarith
  have hkl : InformationTheory.klDiv μ (gaussianReal m v) = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).mp hzero with h | h
    · exact h
    · exact absurd h hne
  exact InformationTheory.klDiv_eq_zero_iff.mp hkl

/-! ### (D): the lower bound for the priced functional -/

/-- With `φ = h(Y) - λp h(X,Y) + λ(p-1) h(X) = (1-λp) h(Y) - λ h(X) + λp I(X;Y)` and the two
one-dimensional maximum-entropy bounds for the marginals, `φ` is bounded below by the Gaussian
value at the covariance bound. -/
theorem priced_entropy_lower_bound (p lam hX hY hXY I KX KY : ℝ)
    (hp : 1 < p) (hlp : 1 < lam * p) (hlam : 0 < lam) (hI : 0 ≤ I)
    (hXYeq : hXY = hX + hY - I)
    (hXK : hX ≤ (1 / 2) * log (2 * π * exp 1 * KX))
    (hYK : hY ≤ (1 / 2) * log (2 * π * exp 1 * KY)) :
    -((lam * p - 1) * ((1 / 2) * log (2 * π * exp 1 * KY)))
        - lam * ((1 / 2) * log (2 * π * exp 1 * KX))
      ≤ hY - lam * p * hXY + lam * (p - 1) * hX := by
  have hc : 1 - lam * p < 0 := by linarith
  have h1 : (1 - lam * p) * hY ≥ (1 - lam * p) * ((1 / 2) * log (2 * π * exp 1 * KY)) := by
    nlinarith [hYK]
  have h2 : -lam * hX ≥ -lam * ((1 / 2) * log (2 * π * exp 1 * KX)) := by nlinarith [hXK]
  have h3 : 0 ≤ lam * p * I := by
    have : 0 < lam * p := by linarith
    positivity
  rw [hXYeq]
  nlinarith [h1, h2, h3]

/-! ### What is missing

* Dimension `d ≥ 2`.  Mathlib has `ProbabilityTheory.multivariateGaussian` on `EuclideanSpace`
  but no Radon-Nikodym derivative of it with respect to Lebesgue measure, so the density
  `(2π)^{-d/2} (det Σ)^{-1/2} exp (-⟪x-μ, Σ^{-1}(x-μ)⟫/2)` and its normalisation are not
  available.  Everything above is the `d = 1` case of item (A); the `d = 2` case needed for the
  joint entropy `h(X,Y)` would require that density together with the linear change of variables
  formula.
* Items (B), (C), (E), (F), (G) are not touched here: they are the semicontinuity, the compactness
  of the constraint set and the purification, and belong to other directions.
-/

end GaussianZ.ITAAnalysisM4
