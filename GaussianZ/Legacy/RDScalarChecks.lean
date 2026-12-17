import Mathlib

/-!
# Scalar checks used by the frozen RD appendix

These are elementary supporting calculations only.  The actual measure/KL
chain rules are in `RDChainRules.lean`; nothing here is presented as proof of
probability attainment or of an information comparison.
-/

namespace GaussianZ.RDAudit

noncomputable section

open Real
open scoped InnerProductSpace

/-- The standard logarithm lower bound used in the one-sided atomic
variation. -/
theorem div_one_add_le_log_one_add {u : ℝ} (hu : -1 < u) :
    u / (1 + u) ≤ log (1 + u) := by
  have hpos : 0 < 1 + u := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have hid : 1 - (1 + u)⁻¹ = u / (1 + u) := by
    field_simp
    ring
  rwa [hid] at h

/-- The lower bound for the one-sided atom perturbation, with the exact
`ε ≤ 1/2` domain in the manuscript. -/
theorem neg_two_le_atom_log_ratio {a ε : ℝ}
    (ha : -1 ≤ a) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    -2 ≤ log (1 + ε * a) / ε := by
  have hεa : -ε ≤ ε * a := by
    have h := mul_le_mul_of_nonneg_left ha hε.le
    nlinarith
  have hd : 0 < 1 + ε * a := by nlinarith
  have hlog : (ε * a) / (1 + ε * a) ≤ log (1 + ε * a) :=
    div_one_add_le_log_one_add (by nlinarith)
  have hratio : -2 ≤ a / (1 + ε * a) := by
    apply (le_div_iff₀ hd).2
    have hprod : 0 ≤ (1 + 2 * ε) * (a + 1) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hratio hε.le
  apply (le_div_iff₀ hε).2
  calc
    -2 * ε ≤ (a / (1 + ε * a)) * ε := hmul
    _ = (ε * a) / (1 + ε * a) := by field_simp
    _ ≤ log (1 + ε * a) := hlog

/-- The uniform reproduction second-moment bound following from a distortion
budget.  `E` is a real inner-product space, so this is a vector statement,
not a one-dimensional scalar specialization. -/
theorem reproduction_norm_sq_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Y Q : E) {ℓ K₀ : ℝ} (hℓ : 0 < ℓ)
    (hcost : ‖Y - Q‖ ^ 2 / (2 * ℓ) ≤ K₀) :
    ‖Q‖ ^ 2 ≤ 2 * ‖Y‖ ^ 2 + 4 * ℓ * K₀ := by
  have htri : ‖Q‖ ≤ ‖Y‖ + ‖Y - Q‖ := by
    calc
      ‖Q‖ = ‖Y - (Y - Q)‖ := by congr 1; abel
      _ ≤ ‖Y‖ + ‖Y - Q‖ := norm_sub_le _ _
  have hsq : ‖Q‖ ^ 2 ≤ 2 * ‖Y‖ ^ 2 + 2 * ‖Y - Q‖ ^ 2 := by
    have hpow := (sq_le_sq₀ (norm_nonneg Q)
      (add_nonneg (norm_nonneg Y) (norm_nonneg (Y - Q)))).2 htri
    nlinarith [sq_nonneg (‖Y‖ - ‖Y - Q‖)]
  have hd : ‖Y - Q‖ ^ 2 ≤ 2 * ℓ * K₀ := by
    have h := (div_le_iff₀ (mul_pos (by norm_num) hℓ)).mp hcost
    nlinarith
  nlinarith

/-- Exact exponent in the normalized Gaussian ratio used by the backward
RD kernel. -/
theorem gaussian_shift_exponent {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y q t : E) {ell : ℝ} (hell : 0 < ell) :
    -‖y - q - ell • t‖ ^ 2 / (2 * ell) + ‖y - q‖ ^ 2 / (2 * ell) =
      ⟪t, y - q⟫_ℝ - ell * ‖t‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos hell]
  simp only [real_inner_comm]
  field_simp
  ring

/-- Completion of square for the general cloud logarithm in
`prop:logintegrability`. -/
theorem cloud_exponent_complete_square {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q j z : E) (c d₀ ell : ℝ) (hc : c ≠ 0) :
    -c * ‖q - j‖ ^ 2 / (2 * ell) - d₀ * ⟪z, q - j⟫_ℝ / ell =
      -c * ‖q - j + (d₀ / c) • z‖ ^ 2 / (2 * ell) +
        d₀ ^ 2 * ‖z‖ ^ 2 / (2 * c * ell) := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs]
  have habs : |d₀ / c| ^ 2 = (d₀ / c) ^ 2 := sq_abs _
  rw [mul_pow, habs, real_inner_comm z (q - j)]
  field_simp
  ring

#print axioms GaussianZ.RDAudit.div_one_add_le_log_one_add
#print axioms GaussianZ.RDAudit.neg_two_le_atom_log_ratio
#print axioms GaussianZ.RDAudit.reproduction_norm_sq_le
#print axioms GaussianZ.RDAudit.gaussian_shift_exponent
#print axioms GaussianZ.RDAudit.cloud_exponent_complete_square

end
end GaussianZ.RDAudit
