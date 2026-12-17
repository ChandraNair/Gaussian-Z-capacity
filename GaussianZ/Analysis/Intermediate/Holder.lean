import Mathlib

/-!
# The fixed-reference-measure Hölder step

This module supplies the real-Bochner-integral form of the pointwise-in-`ν`
Hölder step in `lem:rho7`.  The measure `ν` is arbitrary: in particular it need
not be a probability measure and no product measure is formed.  Integrability
of the two unmixed factors makes the right side finite.  No integrability
assumption on the mixed integrand is needed.
-/

namespace GaussianZ.Analysis.Intermediate

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

variable {J : Type*} [MeasurableSpace J]

/-- Fixed-measure Hölder in `ENNReal`, with exponents summing to one. -/
theorem lintegral_rpow_mul_le (ν : Measure J) (A B : J → ℝ≥0∞)
    (hA : AEMeasurable A ν) (hB : AEMeasurable B ν) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∫⁻ j, A j ^ θ * B j ^ (1 - θ) ∂ν ≤
      (∫⁻ j, A j ∂ν) ^ θ * (∫⁻ j, B j ∂ν) ^ (1 - θ) := by
  exact ENNReal.lintegral_mul_norm_pow_le hA hB hθ0
    (sub_nonneg.mpr hθ1) (by ring)

/-- Real Bochner-integral Hölder at one fixed reference measure.

The left side is interpreted with Lean's usual totalized Bochner integral.
The theorem remains valid if the mixed integrand is not integrable: in that
case both its nonnegative integral and its `ENNReal`-to-real representation
vanish by the library conventions.  The right side is finite by `hAint` and
`hBint`, so this convention does not weaken the useful finite case. -/
theorem integral_rpow_mul_le
    (ν : Measure J) {A B : J → ℝ}
    (hA0 : ∀ j, 0 ≤ A j) (hB0 : ∀ j, 0 ≤ B j)
    (hAint : Integrable A ν) (hBint : Integrable B ν) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∫ j, A j ^ θ * B j ^ (1 - θ) ∂ν ≤
      (∫ j, A j ∂ν) ^ θ * (∫ j, B j ∂ν) ^ (1 - θ) := by
  let q : ℝ := 1 - θ
  have hq0 : 0 ≤ q := sub_nonneg.mpr hθ1
  have hAm : AEMeasurable A ν := hAint.aestronglyMeasurable.aemeasurable
  have hBm : AEMeasurable B ν := hBint.aestronglyMeasurable.aemeasurable
  have hApow : AEMeasurable (fun j => A j ^ θ) ν :=
    (Real.continuous_rpow_const hθ0).measurable.comp_aemeasurable hAm
  have hBpow : AEMeasurable (fun j => B j ^ q) ν :=
    (Real.continuous_rpow_const hq0).measurable.comp_aemeasurable hBm
  have hprod0 : 0 ≤ᵐ[ν] (fun j => A j ^ θ * B j ^ q) :=
    Filter.Eventually.of_forall fun j =>
      mul_nonneg (Real.rpow_nonneg (hA0 j) θ) (Real.rpow_nonneg (hB0 j) q)
  have hprodm : AEStronglyMeasurable (fun j => A j ^ θ * B j ^ q) ν :=
    (hApow.mul hBpow).aestronglyMeasurable
  have hA0ae : 0 ≤ᵐ[ν] A := Filter.Eventually.of_forall hA0
  have hB0ae : 0 ≤ᵐ[ν] B := Filter.Eventually.of_forall hB0
  have hXtop : (∫⁻ j, ENNReal.ofReal (A j) ∂ν) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hAint hA0ae]
    exact ENNReal.ofReal_ne_top
  have hYtop : (∫⁻ j, ENNReal.ofReal (B j) ∂ν) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hBint hB0ae]
    exact ENNReal.ofReal_ne_top
  have hrighttop :
      (∫⁻ j, ENNReal.ofReal (A j) ∂ν) ^ θ *
        (∫⁻ j, ENNReal.ofReal (B j) ∂ν) ^ q ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hθ0 hXtop)
      (ENNReal.rpow_ne_top_of_nonneg hq0 hYtop)
  have h := ENNReal.toReal_mono hrighttop
    (lintegral_rpow_mul_le ν (fun j => ENNReal.ofReal (A j))
      (fun j => ENNReal.ofReal (B j)) hAm.ennreal_ofReal hBm.ennreal_ofReal
      hθ0 hθ1)
  have hpoint :
      (fun j => ENNReal.ofReal (A j) ^ θ * ENNReal.ofReal (B j) ^ q) =
        (fun j => ENNReal.ofReal (A j ^ θ * B j ^ q)) := by
    funext j
    rw [ENNReal.ofReal_rpow_of_nonneg (hA0 j) hθ0,
      ENNReal.ofReal_rpow_of_nonneg (hB0 j) hq0,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hA0 j) θ)]
  change (∫⁻ j, ENNReal.ofReal (A j) ^ θ * ENNReal.ofReal (B j) ^ q ∂ν).toReal ≤
    ((∫⁻ j, ENNReal.ofReal (A j) ∂ν) ^ θ *
      (∫⁻ j, ENNReal.ofReal (B j) ∂ν) ^ q).toReal at h
  rw [hpoint, ← integral_eq_lintegral_of_nonneg_ae hprod0 hprodm,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← integral_eq_lintegral_of_nonneg_ae hA0ae hAint.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae hB0ae hBint.aestronglyMeasurable] at h
  exact h

/-- Negative logarithms are taken after fixed-`ν` Hölder, before any outer
expectation.  `x`, `y`, and `z` are the three real integrals at a fixed fiber. -/
theorem neg_log_of_holder {θ x y z : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : z ≤ x ^ θ * y ^ (1 - θ)) :
    -θ * Real.log x - (1 - θ) * Real.log y ≤ -Real.log z := by
  have hlog := Real.log_le_log hz h
  rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hx θ))
      (ne_of_gt (Real.rpow_pos_of_pos hy (1 - θ))),
    Real.log_rpow hx, Real.log_rpow hy] at hlog
  linarith

/-- The fiberwise real negative-log comparison, directly in integral form.
This is the order of operations in the frozen proof: fixed-`ν` Hölder first,
logarithms second, and only afterwards an outer joint expectation. -/
theorem neg_log_integral_of_pointwise_holder
    (ν : Measure J) {A B : J → ℝ}
    (hA0 : ∀ j, 0 ≤ A j) (hB0 : ∀ j, 0 ≤ B j)
    (hAint : Integrable A ν) (hBint : Integrable B ν) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hApos : 0 < ∫ j, A j ∂ν) (hBpos : 0 < ∫ j, B j ∂ν)
    (hmixpos : 0 < ∫ j, A j ^ θ * B j ^ (1 - θ) ∂ν) :
    -θ * Real.log (∫ j, A j ∂ν) -
        (1 - θ) * Real.log (∫ j, B j ∂ν) ≤
      -Real.log (∫ j, A j ^ θ * B j ^ (1 - θ) ∂ν) := by
  exact neg_log_of_holder hθ0 hθ1 hApos hBpos hmixpos
    (integral_rpow_mul_le ν hA0 hB0 hAint hBint hθ0 hθ1)

#print axioms GaussianZ.Analysis.Intermediate.lintegral_rpow_mul_le
#print axioms GaussianZ.Analysis.Intermediate.integral_rpow_mul_le
#print axioms GaussianZ.Analysis.Intermediate.neg_log_of_holder
#print axioms GaussianZ.Analysis.Intermediate.neg_log_integral_of_pointwise_holder

end
end GaussianZ.Analysis.Intermediate
