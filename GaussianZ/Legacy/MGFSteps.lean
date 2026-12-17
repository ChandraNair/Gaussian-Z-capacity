import Mathlib

/-!
# MGF calculations in frozen `lem:rho7`

The probability hypotheses are exactly the centered Gaussian MGF formula and
the directional conditional sub-Gaussian bound supplied by `lem:rd`. No
independent posterior or tensorization assumption is used.
-/

namespace GaussianZIntermediate

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The completed-square identity in the manuscript, written without the
nonzero Gaussian normalization (which cancels in the ratio). -/
lemma completed_square_exponent {ℓ v u : ℝ} (hℓ : ℓ ≠ 0) (z d : E) :
    -v * ‖d‖^2 / (2 * ℓ) - u * ⟪z, d⟫_ℝ / ℓ =
      -(v - u^2) * ‖d‖^2 / (2 * ℓ) +
        ((-‖z + u • d‖^2 / (2 * ℓ)) - (-‖z‖^2 / (2 * ℓ))) := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

/-- The same exponent as a constant plus the centered MGF exponent. -/
lemma centered_exponent_eq (ℓ v u : ℝ) (z d : E) :
    -v * ‖d‖^2 / (2 * ℓ) - u * ⟪z, d⟫_ℝ / ℓ =
      (-(v - u^2) * ‖d‖^2 / (2 * ℓ) - ℓ * ‖(-u / ℓ) • d‖^2 / 2) +
        ⟪(-u / ℓ) • d, z⟫_ℝ := by
  rw [real_inner_smul_left, real_inner_comm d z, norm_smul]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  by_cases hℓ : ℓ = 0
  · subst ℓ
    simp
  · field_simp
    ring

/-- Conditional-MGF step: average the completed-square integrand under the
same probability law for which the directional MGF bound is assumed. -/
theorem integral_centered_mgf_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → E) {ℓ v u : ℝ} (hℓ : ℓ ≠ 0) (d : E)
    (hMGF : ∀ t : E, ∫ ω, Real.exp ⟪t, Z ω⟫_ℝ ∂μ ≤
      Real.exp (ℓ * ‖t‖^2 / 2)) :
    ∫ ω, Real.exp (-v * ‖d‖^2 / (2 * ℓ) - u * ⟪Z ω, d⟫_ℝ / ℓ) ∂μ ≤
      Real.exp (-(v - u^2) * ‖d‖^2 / (2 * ℓ)) := by
  let t : E := (-u / ℓ) • d
  let C : ℝ := -(v - u^2) * ‖d‖^2 / (2 * ℓ) - ℓ * ‖t‖^2 / 2
  calc
    ∫ ω, Real.exp (-v * ‖d‖^2 / (2 * ℓ) - u * ⟪Z ω, d⟫_ℝ / ℓ) ∂μ =
        ∫ ω, Real.exp C * Real.exp ⟪t, Z ω⟫_ℝ ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [← Real.exp_add]
      congr 1
      exact centered_exponent_eq ℓ v u (Z ω) d
    _ = Real.exp C * ∫ ω, Real.exp ⟪t, Z ω⟫_ℝ ∂μ := integral_const_mul _ _
    _ ≤ Real.exp C * Real.exp (ℓ * ‖t‖^2 / 2) :=
      mul_le_mul_of_nonneg_left (hMGF t) (Real.exp_pos _).le
    _ = Real.exp (-(v - u^2) * ‖d‖^2 / (2 * ℓ)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [C]
      ring

/-- Exact independent-noise Gaussian-MGF step. `N` is the noise variance in
 each coordinate and `α = N / ℓ` in the manuscript. -/
theorem integral_gaussian_noise_mgf
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Ω → E) {ℓ N r : ℝ} (hℓ : ℓ ≠ 0) (z d : E)
    (hMGF : ∀ t : E, ∫ ω, Real.exp ⟪t, G ω⟫_ℝ ∂μ =
      Real.exp (N * ‖t‖^2 / 2)) :
    ∫ ω, Real.exp (-r * ‖d‖^2 / (2 * ℓ) -
        r * ⟪z + G ω, d⟫_ℝ / ℓ) ∂μ =
      Real.exp (-(r - (N / ℓ) * r^2) * ‖d‖^2 / (2 * ℓ) -
        r * ⟪z, d⟫_ℝ / ℓ) := by
  let t : E := (-r / ℓ) • d
  let C : ℝ := -r * ‖d‖^2 / (2 * ℓ) - r * ⟪z, d⟫_ℝ / ℓ
  calc
    ∫ ω, Real.exp (-r * ‖d‖^2 / (2 * ℓ) - r * ⟪z + G ω, d⟫_ℝ / ℓ) ∂μ =
        ∫ ω, Real.exp C * Real.exp ⟪t, G ω⟫_ℝ ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [← Real.exp_add]
      congr 1
      dsimp [C, t]
      rw [inner_add_left, real_inner_smul_left]
      simp only [real_inner_comm d (G ω)]
      field_simp
      ring
    _ = Real.exp C * ∫ ω, Real.exp ⟪t, G ω⟫_ℝ ∂μ := integral_const_mul _ _
    _ = Real.exp C * Real.exp (N * ‖t‖^2 / 2) := by rw [hMGF t]
    _ = Real.exp (-(r - (N / ℓ) * r^2) * ‖d‖^2 / (2 * ℓ) -
        r * ⟪z, d⟫_ℝ / ℓ) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [C, t]
      rw [norm_smul]
      simp only [Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp
      ring

#print axioms GaussianZIntermediate.completed_square_exponent
#print axioms GaussianZIntermediate.centered_exponent_eq
#print axioms GaussianZIntermediate.integral_centered_mgf_bound
#print axioms GaussianZIntermediate.integral_gaussian_noise_mgf

end
end GaussianZIntermediate
