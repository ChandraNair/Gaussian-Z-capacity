import Mathlib

/-!
# Independent checks for frozen `lem:rho7`

This file does not import either Gaussian-Z Lean interface. It isolates the
actual scalar parameters, the fixed-measure Holder step, and the Gaussian /
conditional-MGF calculations used by the intermediate comparison.
-/

namespace GaussianZIntermediate

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators InnerProductSpace

/-- The frozen exponent parameter `r`. -/
def rStar (θ α : ℝ) : ℝ :=
  (1 + θ) / (2 * (1 + α * (1 - θ)))

/-- The frozen coefficient `u₀`. -/
def uZero (θ α : ℝ) : ℝ :=
  (rStar θ α - θ) / (1 - θ)

/-- The frozen coefficient `v`. -/
def vCoeff (θ α : ℝ) : ℝ :=
  uZero θ α - α * (rStar θ α)^2 / (1 - θ)

lemma rStar_eq (θ α : ℝ) (hθ : θ ≠ 1) :
    rStar θ α = θ + (1 - θ) * uZero θ α := by
  rw [uZero]
  field_simp
  ring

lemma quadratic_eq (θ α : ℝ) (hθ : θ ≠ 1) :
    rStar θ α - α * (rStar θ α)^2 = θ + (1 - θ) * vCoeff θ α := by
  rw [vCoeff, uZero]
  field_simp
  ring

lemma rStar_ne_zero {θ α : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hα : 0 ≤ α) : rStar θ α ≠ 0 := by
  have hD : 0 < 1 + α * (1 - θ) := by positivity
  rw [rStar]
  positivity

lemma v_sub_uZero_sq {θ α : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hα : 0 ≤ α) :
    vCoeff θ α - (uZero θ α)^2 =
      (1 - θ - 4 * α * θ) / (4 * (1 - θ) * (1 + α * (1 - θ))) := by
  have hθ : 1 - θ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hθ1)
  have hD : 1 + α * (1 - θ) ≠ 0 := by positivity
  rw [vCoeff, uZero, rStar]
  field_simp
  ring

/-- The source hypothesis is exactly the inequality `w₀ ≤ w`. -/
lemma source_hypothesis_iff {θ α ℓ w : ℝ} :
    4 * α * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ) ↔
      4 * ℓ * (1 - θ) * (1 + α * (1 - θ)) ≤
        w * (1 - θ - 4 * α * θ) := by
  constructor <;> intro h <;> nlinarith

/-- Without the physical hypothesis `w>0`, the scalar source inequality by
itself does not force the later denominator to be positive. -/
theorem source_hypothesis_needs_w_positive :
    ∃ θ α ℓ w : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ α ∧ 0 < ℓ ∧
      4 * α * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ) ∧
      1 - θ - 4 * α * θ < 0 := by
  refine ⟨(1 : ℝ) / 2, 10, 1, -100, ?_⟩
  norm_num

lemma denominator_pos_of_source_hypothesis {θ α ℓ w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 ≤ α) (hℓ : 0 < ℓ) (hw : 0 < w)
    (h : 4 * α * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ)) :
    0 < 1 - θ - 4 * α * θ := by
  have hsource := (source_hypothesis_iff).mp h
  have hleft : 0 < 4 * ℓ * (1 - θ) * (1 + α * (1 - θ)) := by positivity
  by_contra hn
  have : w * (1 - θ - 4 * α * θ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hw.le (le_of_not_gt hn)
  linarith

/-- The width produced by the conditional-Jensen estimate. -/
def wZero (θ α ℓ : ℝ) : ℝ := ℓ / (vCoeff θ α - (uZero θ α)^2)

lemma v_pos_of_source_hypothesis {θ α ℓ w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 ≤ α) (hℓ : 0 < ℓ) (hw : 0 < w)
    (h : 4 * α * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ)) :
    0 < vCoeff θ α := by
  have hden := denominator_pos_of_source_hypothesis hθ0 hθ1 hα hℓ hw h
  have hD : 0 < 1 + α * (1 - θ) := by positivity
  have hv := v_sub_uZero_sq hθ0 hθ1 hα
  have hdiff : 0 < vCoeff θ α - (uZero θ α)^2 := by
    rw [hv]
    positivity
  nlinarith [sq_nonneg (uZero θ α)]

lemma r_sub_alpha_r_sq_pos_of_source_hypothesis {θ α ℓ w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 ≤ α) (hℓ : 0 < ℓ) (hw : 0 < w)
    (h : 4 * α * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ)) :
    0 < rStar θ α - α * (rStar θ α)^2 := by
  have hθ : θ ≠ 1 := ne_of_lt hθ1
  rw [quadratic_eq θ α hθ]
  have hv := v_pos_of_source_hypothesis hθ0 hθ1 hα hℓ hw h
  positivity

lemma wZero_eq {θ α ℓ w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 ≤ α) (hℓ : 0 < ℓ) (hw : 0 < w)
    (h : 4 * α * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ)) :
    wZero θ α ℓ = 4 * ℓ * (1 - θ) * (1 + α * (1 - θ)) /
      (1 - θ - 4 * α * θ) := by
  have hden := denominator_pos_of_source_hypothesis hθ0 hθ1 hα hℓ hw h
  have hD : 0 < 1 + α * (1 - θ) := by positivity
  rw [wZero, v_sub_uZero_sq hθ0 hθ1 hα]
  field_simp

lemma wZero_le_w {θ α ℓ w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 ≤ α) (hℓ : 0 < ℓ) (hw : 0 < w)
    (h : 4 * α * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ)) :
    wZero θ α ℓ ≤ w := by
  have hden := denominator_pos_of_source_hypothesis hθ0 hθ1 hα hℓ hw h
  rw [wZero_eq hθ0 hθ1 hα hℓ hw h]
  exact (div_le_iff₀ hden).mpr ((source_hypothesis_iff).mp h)

/-- The final multiplication by `β`, preserving the complete kernel term. -/
lemma beta_reassembly {β Ihat IY B : ℝ} (hβ : 1 < β)
    (h : Ihat ≥ IY / β + (1 - 1 / β) * B) :
    β * Ihat ≥ IY + (β - 1) * B := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  calc
    β * Ihat ≥ β * (IY / β + (1 - 1 / β) * B) :=
      mul_le_mul_of_nonneg_left h hβ0.le
    _ = IY + (β - 1) * B := by field_simp

/-- Exact fixed-`ν` Holder inequality. There is no product measure in this
statement, and infinite integrals are handled by `ENNReal`. -/
theorem pointwise_nu_holder {J : Type*} [MeasurableSpace J]
    (ν : Measure J) (A B : J → ℝ≥0∞)
    (hA : AEMeasurable A ν) (hB : AEMeasurable B ν) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∫⁻ j, A j ^ θ * B j ^ (1 - θ) ∂ν ≤
      (∫⁻ j, A j ∂ν) ^ θ * (∫⁻ j, B j ∂ν) ^ (1 - θ) := by
  exact ENNReal.lintegral_mul_norm_pow_le hA hB (by exact hθ0)
    (sub_nonneg.mpr hθ1) (by ring)

#print axioms GaussianZIntermediate.rStar_eq
#print axioms GaussianZIntermediate.quadratic_eq
#print axioms GaussianZIntermediate.rStar_ne_zero
#print axioms GaussianZIntermediate.v_sub_uZero_sq
#print axioms GaussianZIntermediate.source_hypothesis_iff
#print axioms GaussianZIntermediate.source_hypothesis_needs_w_positive
#print axioms GaussianZIntermediate.denominator_pos_of_source_hypothesis
#print axioms GaussianZIntermediate.v_pos_of_source_hypothesis
#print axioms GaussianZIntermediate.r_sub_alpha_r_sq_pos_of_source_hypothesis
#print axioms GaussianZIntermediate.wZero_eq
#print axioms GaussianZIntermediate.wZero_le_w
#print axioms GaussianZIntermediate.beta_reassembly
#print axioms GaussianZIntermediate.pointwise_nu_holder

end
end GaussianZIntermediate
