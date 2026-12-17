import GaussianZ.V11.CrossEntropy
import GaussianZ.V11.Moments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Change of the mean of a Gaussian reference
The quadratic cost and KL changes are proved for arbitrary vector distributions
of finite second moment, using the actual Gaussian cross-entropy identities.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace GaussianZ.V11

/-- The integrated squared displacement about any reference point is the
covariance trace plus squared displacement of the mean. -/
theorem quadratic_cost_eq_variance_add {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (hP : HasFiniteSecondMoment P) (m : Block n) :
    (∫ x, ‖x - m‖ ^ 2 ∂P) = varianceTrace P + ‖mean P - m‖ ^ 2 := by
  calc
    (∫ x, ‖x - m‖ ^ 2 ∂P) = secondMoment (translate P (-m)) := by
      unfold secondMoment translate
      rw [integral_map (by fun_prop) (by fun_prop)]
      congr 1
      funext x
      congr 2
      abel
    _ = secondMoment P + 2 * ⟪-m, mean P⟫ + ‖-m‖ ^ 2 :=
      secondMoment_translate P hP (-m)
    _ = varianceTrace P + ‖mean P - m‖ ^ 2 := by
      rw [varianceTrace_eq_secondMoment_sub P hP, norm_sub_sq_real, norm_neg,
        inner_neg_left, real_inner_comm (mean P) m]
      ring

/-- Shifting the Gaussian reference mean from the trial mean q to m adds
exactly ||q-m||²/(2v) to KL, with both relative entropies finite. -/
theorem gaussian_reference_mean_shift {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (m q : Block n) {v : ℝ} (hv : 0 < v)
    (hP : HasFiniteSecondMoment P) (hEntropy : HasFiniteDifferentialEntropy P)
    (hMean : mean P = q) :
    KL P (isotropicGaussian m v) ≠ ∞ ∧ KL P (isotropicGaussian q v) ≠ ∞ ∧
    KLReal P (isotropicGaussian m v) =
      KLReal P (isotropicGaussian q v) + ‖q - m‖ ^ 2 / (2 * v) := by
  obtain ⟨hFinm,hEqm⟩ := entropy_sub_isotropicGaussian P m hv hEntropy
    (varianceTrace_integrable_cost P hP m)
  obtain ⟨hFinq,hEqq⟩ := entropy_sub_isotropicGaussian P q hv hEntropy
    (varianceTrace_integrable_cost P hP q)
  rw [quadratic_cost_eq_variance_add P hP m, hMean] at hEqm
  rw [quadratic_cost_eq_variance_add P hP q, hMean, sub_self, norm_zero, zero_pow
    (by norm_num), add_zero] at hEqq
  refine ⟨hFinm,hFinq,?_⟩
  have hSplit : (varianceTrace P + ‖q - m‖^2 - (n:ℝ)*v)/(2*v) =
      (varianceTrace P-(n:ℝ)*v)/(2*v) + ‖q-m‖^2/(2*v) := by ring
  rw [hSplit] at hEqm
  linarith

end GaussianZ.V11
