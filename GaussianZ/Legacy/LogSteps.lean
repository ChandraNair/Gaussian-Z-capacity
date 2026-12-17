import Mathlib

/-!
# Logarithmic steps for the intermediate comparison

The Jensen argument is proved on an arbitrary probability space. Integrability
of both the integrand and its logarithm is explicit; there is no attempt to
apply a closed-domain Jensen theorem to the open positive half-line.
-/

namespace GaussianZIntermediate

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators

/-- The tangent-line form of concavity of `log`, valid without a positive
lower bound on `x`. -/
lemma log_le_tangent {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    Real.log x ≤ Real.log m + (x - m) / m := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hm)
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt hm)] at h
  have hid : (x - m) / m = x / m - 1 := by field_simp
  rw [hid]
  linarith

/-- Jensen for the logarithm, with exactly the two integrability assumptions
used in the frozen logarithmic-integrability proposition. -/
theorem integral_log_le_log_integral
    {J : Type*} [MeasurableSpace J] (ν : Measure J) [IsProbabilityMeasure ν]
    (f : J → ℝ) (hfpos : ∀ j, 0 < f j)
    (hfi : Integrable f ν) (hlogi : Integrable (fun j ↦ Real.log (f j)) ν)
    (hm : 0 < ∫ j, f j ∂ν) :
    (∫ j, Real.log (f j) ∂ν) ≤ Real.log (∫ j, f j ∂ν) := by
  let m : ℝ := ∫ j, f j ∂ν
  have hlin : Integrable (fun j ↦ (f j - m) / m) ν :=
    (hfi.sub (integrable_const m)).div_const m
  have hmajor : Integrable (fun j ↦ Real.log m + (f j - m) / m) ν :=
    (integrable_const (Real.log m)).add hlin
  have hle := integral_mono hlogi hmajor
    (fun j ↦ log_le_tangent (hfpos j) hm)
  rw [integral_add (integrable_const (Real.log m)) hlin, integral_div,
    integral_sub hfi (integrable_const m)] at hle
  simpa [m] using hle

/-- The `E[-log] ≥ -log E` direction used conditionally in `lem:rho7`. -/
theorem neg_log_integral_le_integral_neg_log
    {J : Type*} [MeasurableSpace J] (ν : Measure J) [IsProbabilityMeasure ν]
    (f : J → ℝ) (hfpos : ∀ j, 0 < f j)
    (hfi : Integrable f ν) (hlogi : Integrable (fun j ↦ Real.log (f j)) ν)
    (hm : 0 < ∫ j, f j ∂ν) :
    -Real.log (∫ j, f j ∂ν) ≤ ∫ j, -Real.log (f j) ∂ν := by
  have h := neg_le_neg (integral_log_le_log_integral ν f hfpos hfi hlogi hm)
  simpa only [integral_neg, neg_neg] using h

/-- The elementary upper bound for mixed integrals used for the other side of
Proposition `prop:logintegrability`. -/
theorem neg_log_majorant_le_neg_log_integral
    {J : Type*} [MeasurableSpace J] (ν : Measure J) [IsProbabilityMeasure ν]
    (f : J → ℝ) {M : ℝ}
    (hfi : Integrable f ν) (hfM : ∀ j, f j ≤ M)
    (hm : 0 < ∫ j, f j ∂ν) :
    -Real.log M ≤ -Real.log (∫ j, f j ∂ν) := by
  have hInt : (∫ j, f j ∂ν) ≤ M := by
    have h := integral_mono hfi (integrable_const M) hfM
    simpa using h
  exact neg_le_neg (Real.log_le_log hm hInt)

/-- Taking negative logarithms immediately after fixed-`ν` Holder, before any
expectation over the actual joint law. -/
lemma neg_log_of_holder {θ x y z : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : z ≤ x ^ θ * y ^ (1 - θ)) :
    -θ * Real.log x - (1 - θ) * Real.log y ≤ -Real.log z := by
  have hlog := Real.log_le_log hz h
  rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hx θ))
      (ne_of_gt (Real.rpow_pos_of_pos hy (1 - θ))),
    Real.log_rpow hx, Real.log_rpow hy] at hlog
  linarith

#print axioms GaussianZIntermediate.log_le_tangent
#print axioms GaussianZIntermediate.integral_log_le_log_integral
#print axioms GaussianZIntermediate.neg_log_integral_le_integral_neg_log
#print axioms GaussianZIntermediate.neg_log_majorant_le_neg_log_integral
#print axioms GaussianZIntermediate.neg_log_of_holder

end
end GaussianZIntermediate
