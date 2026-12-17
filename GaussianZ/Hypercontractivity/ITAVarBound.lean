/-
# Item 1 of the component plan: the directional variational bound (`lem:var-bound`)

Statement of the manuscript's Lemma `lem:var-bound`: for probability laws `P, R` on `R^d` with
`m = ∫ x dP(x)` and `κ > 0`, if `log ∫ e^{<s,x>} R(dx) ≤ κ ‖s‖^2 / 2` for every `s` (the law `R`
is directionally `κ`-subgaussian), then

    D(P ‖ R) ≥ ‖m‖² / (2 κ).

This file proves it, both in its one-dimensional form (`varBound_one`) and on a finite-dimensional
real inner product space (`varBound_vec`), which covers `R^d` as `EuclideanSpace ℝ (Fin d)`.

## The proof

Put `M(s) = ∫ y, exp (s y) ∂R` and `R^s = R.withDensity (fun x => ofReal (exp (s x) / M(s)))`.

1. `R^s` is a probability measure: `integral_tiltDens` and `withDensity_apply`
   (`tilt_isProbability`).
2. The Radon--Nikodym derivative of `P` against `R^s` is, `R`-a.e.,
   `rnDeriv P (tilt R s) = ofReal (exp (-(s x)) * M(s)) * rnDeriv P R x`: this is `rnDeriv_tilt`,
   proved from Mathlib's `MeasureTheory.rnDeriv_tilted_right` after identifying `tilt R s` with
   `Measure.tilted R (fun y => s * y)` (`tilt_eq_tilted`; the library lemma
   `Measure.rnDeriv_withDensity_right` behind it is exactly the `withDensity_apply` computation).
   The real-valued form is `toReal_rnDeriv_tilt`.
3. The exponential-tilt / Gibbs identity: by Mathlib's `integral_llr_tilted_right` (the integrated
   form of the rnDeriv identity), `klDiv_tilt` gives
   `(klDiv P (tilt R s)).toReal = (klDiv P R).toReal - ∫ x, s x ∂P + log (tiltM R s)`,
   i.e. `D(P‖R) = D(P‖R^s) + s m - log M(s)`.
4. `D(P‖R^s) ≥ 0` (so its `toReal` is nonnegative) gives `D(P‖R) ≥ s m - log M(s) ≥
   s m - κ s²/2`; optimising at `s = m/κ` (`scalar_opt`, `scalar_opt_eq`) gives `m²/(2κ)`.

The vector form is identical with `s * x` replaced by `⟪s, x⟫_ℝ` and `scalar_opt` replaced by
`scalar_opt_vec`.

## Hypotheses

All hypotheses are the manuscript's, made explicit: `P ≪ R` and `Integrable (llr P R) P` are
obtained from `klDiv P R ≠ ∞` by `klDiv_ne_top_iff`; `Integrable (fun y => exp (s y)) R` is the
finiteness of the exponential moment that the log-bound on `tiltM R s` presupposes (with
Mathlib's convention `∫` of a non-integrable function is `0`, the real-valued log bound alone
would be vacuous); and `Integrable (fun x => x) P` is the finiteness of the mean `m` that the
statement uses.
-/
import Mathlib

namespace GaussianZ.ITAVarBound

open Real MeasureTheory InformationTheory
open scoped ENNReal InnerProductSpace

/-- **The scalar optimisation in the directional variational bound.**  For `κ > 0`, the quadratic
`s ↦ s m − κ s²/2` is bounded by `m²/(2κ)`, with equality at `s = m/κ`. -/
theorem scalar_opt {m κ : ℝ} (hκ : 0 < κ) (s : ℝ) :
    s * m - κ * s ^ 2 / 2 ≤ m ^ 2 / (2 * κ) := by
  have hκ2 : 0 < 2 * κ := by positivity
  rw [le_div_iff₀ hκ2]
  nlinarith [sq_nonneg (m - κ * s)]

/-- Equality in the scalar optimisation is attained at `s = m / κ`. -/
theorem scalar_opt_eq {m κ : ℝ} (hκ : 0 < κ) :
    (m / κ) * m - κ * (m / κ) ^ 2 / 2 = m ^ 2 / (2 * κ) := by
  field_simp
  ring


/-- The normalising constant of the exponential tilt. -/
noncomputable def tiltM (R : Measure ℝ) (s : ℝ) : ℝ := ∫ y, Real.exp (s * y) ∂R

/-- The exponential tilt density. -/
noncomputable def tiltDens (R : Measure ℝ) (s : ℝ) (x : ℝ) : ℝ :=
  Real.exp (s * x) / tiltM R s

/-- The exponential tilt of a law by `s`. -/
noncomputable def tilt (R : Measure ℝ) (s : ℝ) : Measure ℝ :=
  R.withDensity (fun x => ENNReal.ofReal (tiltDens R s x))

theorem tilt_eq_tilted (R : Measure ℝ) (s : ℝ) :
    tilt R s = R.tilted (fun y => s * y) := rfl

variable {R : Measure ℝ} [IsProbabilityMeasure R]

/-- The normalising constant is positive (given a finite exponential moment). -/
theorem tiltM_pos {s : ℝ} (hint : Integrable (fun y : ℝ => Real.exp (s * y)) R) : 0 < tiltM R s :=
  integral_exp_pos hint

/-- The tilt density integrates to one. -/
theorem integral_tiltDens {s : ℝ} (hint : Integrable (fun y : ℝ => Real.exp (s * y)) R) :
    ∫ x, tiltDens R s x ∂R = 1 := by
  have hM : 0 < tiltM R s := tiltM_pos hint
  have h : (fun x : ℝ => tiltDens R s x) = fun x => (tiltM R s)⁻¹ * Real.exp (s * x) := by
    funext x; rw [tiltDens, div_eq_inv_mul]
  rw [h, integral_const_mul]
  simp only [tiltM]
  exact inv_mul_cancel₀ hM.ne'

/-- The tilt is a probability measure. -/
theorem tilt_isProbability {s : ℝ} (hint : Integrable (fun y : ℝ => Real.exp (s * y)) R) :
    IsProbabilityMeasure (tilt R s) := by
  refine ⟨?_⟩
  have hM : 0 < tiltM R s := tiltM_pos hint
  have hdens_int : Integrable (fun x : ℝ => tiltDens R s x) R := by
    have h : (fun x : ℝ => tiltDens R s x) = fun x => (tiltM R s)⁻¹ * Real.exp (s * x) := by
      funext x; rw [tiltDens, div_eq_inv_mul]
    rw [h]
    exact hint.const_mul _
  have hdens_nonneg : ∀ᵐ x ∂R, 0 ≤ tiltDens R s x := by
    filter_upwards with x
    rw [tiltDens]
    exact div_nonneg (Real.exp_pos _).le hM.le
  rw [tilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hdens_int hdens_nonneg]
  rw [integral_tiltDens hint, ENNReal.ofReal_one]

section ScalarTilt

variable {P R : Measure ℝ} [SigmaFinite P] [SigmaFinite R] {s : ℝ}

/-- The Radon--Nikodym derivative of `P` against the exponential tilt, in the form
`rnDeriv P (tilt R s) =ᵐ[R] (rnDeriv P R) * exp (-s x) * M(s)`. -/
theorem rnDeriv_tilt (hint : Integrable (fun y : ℝ => Real.exp (s * y)) R) :
    P.rnDeriv (tilt R s)
      =ᵐ[R] fun x => ENNReal.ofReal (Real.exp (-(s * x)) * tiltM R s) * P.rnDeriv R x := by
  rw [tilt_eq_tilted]
  exact MeasureTheory.rnDeriv_tilted_right P R hint

/-- The same identity in the division form `rnDeriv P R x * M(s) / exp (s x)`. -/
theorem rnDeriv_tilt_div (hint : Integrable (fun y : ℝ => Real.exp (s * y)) R) :
    P.rnDeriv (tilt R s)
      =ᵐ[R] fun x => P.rnDeriv R x * ENNReal.ofReal (tiltM R s / Real.exp (s * x)) := by
  filter_upwards [rnDeriv_tilt (P := P) (R := R) hint] with x hx
  rw [hx, mul_comm (ENNReal.ofReal _) (P.rnDeriv R x)]
  congr 1
  rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm]

/-- The real-valued form of `rnDeriv_tilt`. -/
theorem toReal_rnDeriv_tilt (hint : Integrable (fun y : ℝ => Real.exp (s * y)) R) :
    (fun x => (P.rnDeriv (tilt R s) x).toReal)
      =ᵐ[R] fun x => Real.exp (-(s * x)) * tiltM R s * (P.rnDeriv R x).toReal := by
  rw [tilt_eq_tilted]
  exact MeasureTheory.toReal_rnDeriv_tilted_right P R hint

/-- The identity can equivalently be read `tilt R s`-a.e. -/
theorem rnDeriv_tilt_ae_tilt (hint : Integrable (fun y : ℝ => Real.exp (s * y)) R) :
    P.rnDeriv (tilt R s)
      =ᵐ[tilt R s] fun x => ENNReal.ofReal (Real.exp (-(s * x)) * tiltM R s) * P.rnDeriv R x := by
  have hR : tilt R s ≪ R := by
    rw [tilt_eq_tilted]
    exact tilted_absolutelyContinuous R (fun y => s * y)
  exact hR.ae_le (rnDeriv_tilt (P := P) (R := R) hint)

variable [IsProbabilityMeasure P] [IsProbabilityMeasure R]

omit [SigmaFinite P] in
/-- **The exponential-tilt / Gibbs identity** for the Kullback--Leibler divergence:
`D(P‖R^s) = D(P‖R) - ∫ s x dP + log M(s)`. -/
theorem klDiv_tilt (hPR : P ≪ R) (hint : Integrable (fun y : ℝ => Real.exp (s * y)) R)
    (hx : Integrable (fun x : ℝ => s * x) P) (hllr : Integrable (llr P R) P) :
    (klDiv P (tilt R s)).toReal = (klDiv P R).toReal - ∫ x, s * x ∂P + Real.log (tiltM R s) := by
  have : IsProbabilityMeasure (tilt R s) := tilt_isProbability hint
  have hPtilt : P ≪ tilt R s :=
    hPR.trans (by rw [tilt_eq_tilted]; exact absolutelyContinuous_tilted hint)
  have huniv : P Set.univ = (tilt R s) Set.univ := by rw [measure_univ, measure_univ]
  have hunivR : P Set.univ = R Set.univ := by rw [measure_univ, measure_univ]
  rw [toReal_klDiv_of_measure_eq hPtilt huniv, toReal_klDiv_of_measure_eq hPR hunivR]
  rw [tilt_eq_tilted]
  have := integral_llr_tilted_right (μ := P) (ν := R) (f := fun y => s * y) hPR hx hint hllr
  simpa [tiltM] using this

omit [SigmaFinite P] in
/-- **The directional variational bound (`lem:var-bound`), one-dimensional form.**  If `P`, `R`
are probability laws on `ℝ` with `D(P‖R) < ∞`, `P` has a finite mean `m`, and `R` is
directionally `κ`-subgaussian, then `m² / (2 κ) ≤ D(P‖R)`. -/
theorem varBound_one (hκ : 0 < κ) (hD : klDiv P R ≠ ∞)
    (hsub : ∀ s : ℝ, Real.log (tiltM R s) ≤ κ * s ^ 2 / 2)
    (hint : ∀ s : ℝ, Integrable (fun y : ℝ => Real.exp (s * y)) R)
    (hx : Integrable (fun x : ℝ => x) P) :
    (∫ x, x ∂P) ^ 2 / (2 * κ) ≤ (klDiv P R).toReal := by
  obtain ⟨hPR, hllr⟩ := klDiv_ne_top_iff.mp hD
  set m : ℝ := ∫ x, x ∂P with hm
  have key : ∀ s : ℝ, s * m - κ * s ^ 2 / 2 ≤ (klDiv P R).toReal := by
    intro s
    have hks : Integrable (fun x : ℝ => s * x) P := hx.const_mul s
    have hid := klDiv_tilt (P := P) (R := R) (s := s) hPR (hint s) hks hllr
    have hintP : ∫ x, s * x ∂P = s * m := by
      rw [hm, integral_const_mul]
    have hnonneg : 0 ≤ (klDiv P (tilt R s)).toReal := ENNReal.toReal_nonneg
    have hs := hsub s
    linarith
  have h := key (m / κ)
  rwa [scalar_opt_eq hκ] at h

end ScalarTilt

/-! ### The vector-valued form on a finite-dimensional inner product space -/

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The normalising constant of the exponential tilt on an inner product space. -/
noncomputable def tiltMv (R : Measure E) (s : E) : ℝ := ∫ y, Real.exp ⟪s, y⟫_ℝ ∂R

/-- The exponential tilt on an inner product space. -/
noncomputable def tiltv (R : Measure E) (s : E) : Measure E :=
  R.withDensity (fun x => ENNReal.ofReal (Real.exp ⟪s, x⟫_ℝ / tiltMv R s))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem tiltv_eq_tilted (R : Measure E) (s : E) :
    tiltv R s = R.tilted (fun y => ⟪s, y⟫_ℝ) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The vector form of the scalar optimisation: `⟪s, m⟫ - κ ‖s‖² / 2 ≤ ‖m‖² / (2 κ)`. -/
theorem scalar_opt_vec {m : E} {κ : ℝ} (hκ : 0 < κ) (s : E) :
    ⟪s, m⟫_ℝ - κ * ‖s‖ ^ 2 / 2 ≤ ‖m‖ ^ 2 / (2 * κ) := by
  have hκ2 : 0 < 2 * κ := by positivity
  rw [le_div_iff₀ hκ2]
  have h : 0 ≤ ‖m - κ • s‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs] at h
  rw [abs_of_pos hκ, mul_pow, ← real_inner_comm m s] at h
  nlinarith [h, hκ]

variable {P R : Measure E} [SigmaFinite P] [SigmaFinite R] {s : E}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem rnDeriv_tiltv (hint : Integrable (fun y : E => Real.exp ⟪s, y⟫_ℝ) R) :
    P.rnDeriv (tiltv R s)
      =ᵐ[R] fun x => ENNReal.ofReal (Real.exp (-⟪s, x⟫_ℝ) * tiltMv R s) * P.rnDeriv R x := by
  rw [tiltv_eq_tilted]
  exact MeasureTheory.rnDeriv_tilted_right P R hint

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem toReal_rnDeriv_tiltv (hint : Integrable (fun y : E => Real.exp ⟪s, y⟫_ℝ) R) :
    (fun x => (P.rnDeriv (tiltv R s) x).toReal)
      =ᵐ[R] fun x => Real.exp (-⟪s, x⟫_ℝ) * tiltMv R s * (P.rnDeriv R x).toReal := by
  rw [tiltv_eq_tilted]
  exact MeasureTheory.toReal_rnDeriv_tilted_right P R hint

variable [IsProbabilityMeasure P] [IsProbabilityMeasure R]

omit [SigmaFinite P] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem klDiv_tiltv (hPR : P ≪ R) (hint : Integrable (fun y : E => Real.exp ⟪s, y⟫_ℝ) R)
    (hx : Integrable (fun x : E => ⟪s, x⟫_ℝ) P) (hllr : Integrable (llr P R) P) :
    (klDiv P (tiltv R s)).toReal
      = (klDiv P R).toReal - ∫ x, ⟪s, x⟫_ℝ ∂P + Real.log (tiltMv R s) := by
  have : IsProbabilityMeasure (tiltv R s) := by
    rw [tiltv_eq_tilted]; exact isProbabilityMeasure_tilted hint
  have hPtilt : P ≪ tiltv R s :=
    hPR.trans (by rw [tiltv_eq_tilted]; exact absolutelyContinuous_tilted hint)
  have huniv : P Set.univ = (tiltv R s) Set.univ := by rw [measure_univ, measure_univ]
  have hunivR : P Set.univ = R Set.univ := by rw [measure_univ, measure_univ]
  rw [toReal_klDiv_of_measure_eq hPtilt huniv, toReal_klDiv_of_measure_eq hPR hunivR]
  rw [tiltv_eq_tilted]
  have := integral_llr_tilted_right (μ := P) (ν := R) (f := fun y => ⟪s, y⟫_ℝ) hPR hx hint hllr
  simpa [tiltMv] using this

omit [SigmaFinite P] [BorelSpace E] in
/-- **The directional variational bound (`lem:var-bound`) on a finite-dimensional inner product
space**, in particular on `R^d = EuclideanSpace ℝ (Fin d)`. -/
theorem varBound_vec (hκ : 0 < κ) (hD : klDiv P R ≠ ∞)
    (hsub : ∀ s : E, Real.log (tiltMv R s) ≤ κ * ‖s‖ ^ 2 / 2)
    (hint : ∀ s : E, Integrable (fun y : E => Real.exp ⟪s, y⟫_ℝ) R)
    (hx : Integrable (fun x : E => x) P) :
    ‖∫ x, x ∂P‖ ^ 2 / (2 * κ) ≤ (klDiv P R).toReal := by
  obtain ⟨hPR, hllr⟩ := klDiv_ne_top_iff.mp hD
  set m : E := ∫ x, x ∂P with hm
  have key : ∀ s : E, ⟪s, m⟫_ℝ - κ * ‖s‖ ^ 2 / 2 ≤ (klDiv P R).toReal := by
    intro s
    have hks : Integrable (fun x : E => ⟪s, x⟫_ℝ) P := (innerSL ℝ s).integrable_comp hx
    have hid := klDiv_tiltv (P := P) (R := R) (s := s) hPR (hint s) hks hllr
    have hintP : ∫ x, ⟪s, x⟫_ℝ ∂P = ⟪s, m⟫_ℝ := by
      rw [hm, integral_inner hx s]
    have hnonneg : 0 ≤ (klDiv P (tiltv R s)).toReal := ENNReal.toReal_nonneg
    have hs := hsub s
    linarith
  have hval : ⟪(κ⁻¹ : ℝ) • m, m⟫_ℝ - κ * ‖(κ⁻¹ : ℝ) • m‖ ^ 2 / 2 = ‖m‖ ^ 2 / (2 * κ) := by
    rw [inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs]
    simp only [mul_pow, abs_of_pos (inv_pos.mpr hκ), inv_pow, starRingEnd_apply, star_trivial]
    field_simp
    ring
  rw [← hval]
  exact key ((κ⁻¹ : ℝ) • m)

end Euclidean

end GaussianZ.ITAVarBound
