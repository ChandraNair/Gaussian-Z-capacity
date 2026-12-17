import GaussianZ.RD.NormalizedCloud

/-!
# Atomic perturbations of normalized clouds

The measure perturbation is the actual `(1-ε)ξ + εδ_j`.  Its cloud normalizer
is affine, and the real logarithm has the source's uniform `-2` lower bound on
`0 < ε ≤ 1/2`.  No optimality inequality is asserted here.
-/

namespace GaussianZ.RD

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

variable {Y Q : Type*} [MeasurableSpace Y] [MeasurableSpace Q]

/-- Real cloud ratio `r_j(y)=w(y,j)/cloud(y)`. -/
def atomRatio (ξ : Measure Q) (w : Y → Q → ℝ≥0∞) (y : Y) (j : Q) : ℝ :=
  (w y j).toReal / (cloudMass ξ w y).toReal

lemma atomRatio_nonneg (ξ : Measure Q) (w : Y → Q → ℝ≥0∞) (y : Y) (j : Q) :
    0 ≤ atomRatio ξ w y j := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- The real cloud of the actual atom mixture, in factored form. -/
lemma atomMixture_cloudMass_toReal (ξ : Measure Q) {w : Y → Q → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (j : Q) (y : Y) (hcloud_zero : cloudMass ξ w y ≠ 0)
    (hcloud_top : cloudMass ξ w y ≠ ∞) (hw_top : w y j ≠ ∞) :
    (cloudMass (atomMixture ξ ε j) w y).toReal =
      (cloudMass ξ w y).toReal * (1 + ε * (atomRatio ξ w y j - 1)) := by
  have hA : ENNReal.ofReal (1 - ε) * cloudMass ξ w y ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcloud_top
  have hB : ENNReal.ofReal ε * w y j ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw_top
  have hc : (cloudMass ξ w y).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hcloud_zero, hcloud_top⟩
  rw [cloudMass_atomMixture ξ hw, ENNReal.toReal_add hA hB,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hε1), ENNReal.toReal_ofReal hε]
  dsimp only [atomRatio]
  field_simp
  ring

/-- The exact logarithmic difference quotient for the atomic cloud. -/
lemma atomMixture_log_div (ξ : Measure Q) {w : Y → Q → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (j : Q) (y : Y) (hcloud_zero : cloudMass ξ w y ≠ 0)
    (hcloud_top : cloudMass ξ w y ≠ ∞) (hw_top : w y j ≠ ∞) :
    Real.log ((cloudMass (atomMixture ξ ε j) w y).toReal /
        (cloudMass ξ w y).toReal) / ε =
      Real.log (1 + ε * (atomRatio ξ w y j - 1)) / ε := by
  rw [atomMixture_cloudMass_toReal ξ hw hε.le hε1 j y hcloud_zero hcloud_top hw_top]
  have hc : (cloudMass ξ w y).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hcloud_zero, hcloud_top⟩
  have hcancel : (cloudMass ξ w y).toReal *
      (1 + ε * (atomRatio ξ w y j - 1)) / (cloudMass ξ w y).toReal =
        1 + ε * (atomRatio ξ w y j - 1) := by field_simp
  rw [hcancel]

/-- The one-sided logarithm lower bound in its exact manuscript domain. -/
theorem div_one_add_le_log_one_add {u : ℝ} (hu : -1 < u) :
    u / (1 + u) ≤ Real.log (1 + u) := by
  have hpos : 0 < 1 + u := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have hid : 1 - (1 + u)⁻¹ = u / (1 + u) := by
    field_simp
    ring
  rwa [hid] at h

/-- The uniform lower bound for the one-sided atom comparison. -/
theorem neg_two_le_atom_log_ratio {a ε : ℝ}
    (ha : -1 ≤ a) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    -2 ≤ Real.log (1 + ε * a) / ε := by
  have hεa : -ε ≤ ε * a := by
    have h := mul_le_mul_of_nonneg_left ha hε.le
    nlinarith
  have hd : 0 < 1 + ε * a := by nlinarith
  have hlog : (ε * a) / (1 + ε * a) ≤ Real.log (1 + ε * a) :=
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
    _ ≤ Real.log (1 + ε * a) := hlog

lemma neg_one_le_atomRatio_sub_one (ξ : Measure Q) (w : Y → Q → ℝ≥0∞)
    (y : Y) (j : Q) : -1 ≤ atomRatio ξ w y j - 1 := by
  have := atomRatio_nonneg ξ w y j
  linarith

/-- Combined pointwise lower bound for the actual atomic cloud logarithm. -/
theorem neg_two_le_atomMixture_log_div (ξ : Measure Q) {w : Y → Q → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) {ε : ℝ} (hε : 0 < ε)
    (hεhalf : ε ≤ 1 / 2) (j : Q) (y : Y)
    (hcloud_zero : cloudMass ξ w y ≠ 0) (hcloud_top : cloudMass ξ w y ≠ ∞)
    (hw_top : w y j ≠ ∞) :
    -2 ≤ Real.log ((cloudMass (atomMixture ξ ε j) w y).toReal /
      (cloudMass ξ w y).toReal) / ε := by
  rw [atomMixture_log_div ξ hw hε (hεhalf.trans (by norm_num)) j y
    hcloud_zero hcloud_top hw_top]
  exact neg_two_le_atom_log_ratio (neg_one_le_atomRatio_sub_one ξ w y j) hε hεhalf

end
end GaussianZ.RD
