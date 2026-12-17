import GaussianZ.Coding.RademacherTwoPositive

/-! # A decoding obstruction for the Gaussian-support construction

The public finite-code assembly controls full pair decoding at receiver 2.
The frozen Gaussian-superposition scheme instead decodes only sender 1's
cloud layer there.  This file proves the exact rate calculation showing why
these are not interchangeable for full-power independent Gaussian inputs.
It does not assert `GaussianSupportAchievable`. -/

namespace GaussianZ.PositiveRateBase

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ.FiniteCode
open GaussianZ.OperationalGeometry

/-- Every frozen Gaussian support point has positive second rate. -/
lemma gaussianR₂_pos_of_nonneg_privatePower
    (p : GaussianZ.Region.Params) {v : ℝ} (hv : 0 ≤ v) :
    0 < GaussianZ.Region.gaussianR₂ p v := by
  have ha : 0 ≤ p.a ^ 2 * v := mul_nonneg (sq_nonneg p.a) hv
  have hD : 0 < 1 + p.a ^ 2 * v := by linarith
  have hfrac : 1 < (1 + p.P₂ + p.a ^ 2 * v) / (1 + p.a ^ 2 * v) :=
    (one_lt_div hD).2 (by linarith [p.hP₂])
  exact mul_pos (by norm_num) (Real.log_pos hfrac)

/-- The existing first-axis Rademacher point is not any Gaussian support point. -/
theorem rademacherFirstRate_ne_gaussianPoint
    (p : GaussianZ.Region.Params) {v : ℝ} (hv : 0 ≤ v) :
    gaussianZRademacherRate (toFiniteParams p) ≠ GaussianZ.Region.gaussianPoint p v := by
  intro h
  have hsecond := congrArg Prod.snd h
  have hpos := gaussianR₂_pos_of_nonneg_privatePower p hv
  simp [gaussianZRademacherRate, GaussianZ.Region.gaussianPoint] at hsecond
  linarith

/-- The first support rate is strictly positive throughout the private-power interval. -/
lemma gaussianR₁_pos_of_privatePower_mem
    (p : GaussianZ.Region.Params) {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ p.P₁) :
    0 < GaussianZ.Region.gaussianR₁ p v := by
  have ha : 0 < p.a ^ 2 := sq_pos_of_pos p.ha
  have hT : 0 < 1 + p.P₂ + p.a ^ 2 * p.P₁ := by
    nlinarith [mul_pos ha p.hP₁, p.hP₂]
  have hB : 0 < 1 + p.P₂ + p.a ^ 2 * v := by
    nlinarith [mul_nonneg ha.le hv₀, p.hP₂]
  have hdiff : 0 < (1 + v) * (1 + p.P₂ + p.a ^ 2 * p.P₁) -
      (1 + p.P₂ + p.a ^ 2 * v) := by
    have hsplit : 0 < p.a ^ 2 * (p.P₁ - v) + v *
        (1 + p.P₂ + p.a ^ 2 * p.P₁) := by
      by_cases htop : v = p.P₁
      · subst v
        simpa using mul_pos p.hP₁ hT
      · have hprivate : 0 < p.a ^ 2 * (p.P₁ - v) :=
          mul_pos ha (sub_pos.mpr (lt_of_le_of_ne hv₁ htop))
        nlinarith [mul_nonneg hv₀ hT.le]
    nlinarith
  have hfrac : 1 < ((1 + v) * (1 + p.P₂ + p.a ^ 2 * p.P₁)) /
      (1 + p.P₂ + p.a ^ 2 * v) := (one_lt_div hB).2 (by linarith)
  exact mul_pos (by norm_num) (Real.log_pos hfrac)

/-- The existing second-axis Rademacher point is not any Gaussian support point. -/
theorem rademacherSecondRate_ne_gaussianPoint
    (p : GaussianZ.Region.Params) {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ p.P₁) :
    gaussianZSecondRademacherRate (toFiniteParams p) ≠
      GaussianZ.Region.gaussianPoint p v := by
  intro h
  have hfirst := congrArg Prod.fst h
  have hpos := gaussianR₁_pos_of_privatePower_mem p hv₀ hv₁
  simp [gaussianZSecondRademacherRate, GaussianZ.Region.gaussianPoint] at hfirst
  linarith

/-- Sum of the two frozen support rates after cancelling the intermediate
cloud-output term. -/
theorem gaussian_support_sum_rates
    (p : GaussianZ.Region.Params) {v : ℝ} (hv : 0 ≤ v) :
    GaussianZ.Region.gaussianR₁ p v + GaussianZ.Region.gaussianR₂ p v =
      (1 / 2 : ℝ) * Real.log
        (((1 + v) * (1 + p.P₂ + p.a ^ 2 * p.P₁)) / (1 + p.a ^ 2 * v)) := by
  have ha : 0 < p.a ^ 2 := sq_pos_of_pos p.ha
  have hA : 0 < 1 + v := by linarith
  have hT : 0 < 1 + p.P₂ + p.a ^ 2 * p.P₁ := by
    nlinarith [mul_pos ha p.hP₁, p.hP₂]
  have hB : 0 < 1 + p.P₂ + p.a ^ 2 * v := by
    nlinarith [mul_nonneg ha.le hv, p.hP₂]
  have hD : 0 < 1 + p.a ^ 2 * v := by
    nlinarith [mul_nonneg ha.le hv]
  unfold GaussianZ.Region.gaussianR₁ GaussianZ.Region.gaussianR₂
  rw [Real.log_div (mul_ne_zero hA.ne' hT.ne') hB.ne',
    Real.log_div hB.ne' hD.ne',
    Real.log_div (mul_ne_zero hA.ne' hT.ne') hD.ne', Real.log_mul hA.ne' hT.ne']
  ring

/-- At positive private power, the support sum rate strictly exceeds the
full-power independent-Gaussian joint-decoding capacity at receiver 2.
This is the algebraic reason that the cloud, not all of sender 1's message,
must be decoded there. -/
theorem gaussianCapacity_lt_gaussian_support_sum_rates
    (p : GaussianZ.Region.Params) {v : ℝ} (hv : 0 < v) :
    (1 / 2 : ℝ) * Real.log (1 + p.P₂ + p.a ^ 2 * p.P₁) <
      GaussianZ.Region.gaussianR₁ p v + GaussianZ.Region.gaussianR₂ p v := by
  have ha : 0 < p.a ^ 2 := sq_pos_of_pos p.ha
  have ha1 : p.a ^ 2 < 1 := by nlinarith [p.ha, p.ha_one]
  have hT : 0 < 1 + p.P₂ + p.a ^ 2 * p.P₁ := by
    nlinarith [mul_pos ha p.hP₁, p.hP₂]
  have hD : 0 < 1 + p.a ^ 2 * v := by positivity
  have hratio : 1 + p.P₂ + p.a ^ 2 * p.P₁ <
      ((1 + v) * (1 + p.P₂ + p.a ^ 2 * p.P₁)) / (1 + p.a ^ 2 * v) := by
    apply (lt_div_iff₀ hD).2
    nlinarith [mul_pos hT (mul_pos hv (sub_pos.mpr ha1))]
  rw [gaussian_support_sum_rates p hv.le]
  exact mul_lt_mul_of_pos_left (Real.log_lt_log hT hratio) (by norm_num)

/-- The actual full pair error majorized by the public `jointPairwiseBound`. -/
noncomputable def fullJointSecondError {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂]
    (a : ℝ) (c₁ : Fin M₁ → Block n) (c₂ : Fin M₂ → Block n) : ℝ :=
  averageError (superposedCodeword a c₁ c₂)
    (nearestDecoder (superposedCodeword a c₁ c₂))

lemma fullJointSecondError_nonneg {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂]
    (a : ℝ) (c₁ : Fin M₁ → Block n) (c₂ : Fin M₂ → Block n) :
    0 ≤ fullJointSecondError a c₁ c₂ := measureReal_nonneg

lemma fullJointSecondError_le_jointPairwiseBound
    {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂]
    (a : ℝ) (c₁ : Fin M₁ → Block n) (c₂ : Fin M₂ → Block n) :
    fullJointSecondError a c₁ c₂ ≤ jointPairwiseBound a c₁ c₂ := by
  simpa only [fullJointSecondError, jointPairwiseBound, Nat.cast_mul] using
    averageError_nearestDecoder_le (superposedCodeword a c₁ c₂)

/-- Vanishing of the assembly's second pairwise majorant forces error for the
whole pair `(message₁,message₂)` to vanish, not just sender 2's own error. -/
theorem tendsto_fullJointSecondError_of_jointPairwiseBound
    (p : GaussianZParameters) (M₁ M₂ : ℕ → ℕ)
    [∀ n, NeZero (M₁ n)] [∀ n, NeZero (M₂ n)]
    (c₁ : ∀ n, Fin (M₁ n) → Block n) (c₂ : ∀ n, Fin (M₂ n) → Block n)
    (hbound : Tendsto (fun n ↦ jointPairwiseBound p.a (c₁ n) (c₂ n)) atTop (nhds 0)) :
    Tendsto (fun n ↦ fullJointSecondError p.a (c₁ n) (c₂ n)) atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
  · exact Eventually.of_forall fun n ↦ fullJointSecondError_nonneg p.a (c₁ n) (c₂ n)
  · exact Eventually.of_forall fun n ↦
      fullJointSecondError_le_jointPairwiseBound p.a (c₁ n) (c₂ n)

end
end GaussianZ.PositiveRateBase

#print axioms GaussianZ.PositiveRateBase.rademacherFirstRate_ne_gaussianPoint
#print axioms GaussianZ.PositiveRateBase.rademacherSecondRate_ne_gaussianPoint
#print axioms GaussianZ.PositiveRateBase.gaussian_support_sum_rates
#print axioms GaussianZ.PositiveRateBase.gaussianCapacity_lt_gaussian_support_sum_rates
#print axioms GaussianZ.PositiveRateBase.tendsto_fullJointSecondError_of_jointPairwiseBound
#print axioms GaussianZ.PositiveRateBase.gaussianR₂_pos_of_nonneg_privatePower
#print axioms GaussianZ.PositiveRateBase.gaussianR₁_pos_of_privatePower_mem
#print axioms GaussianZ.PositiveRateBase.fullJointSecondError_nonneg
#print axioms GaussianZ.PositiveRateBase.fullJointSecondError_le_jointPairwiseBound
