import Mathlib

/-!
# Strict enlargement: an exact separating channel point

This file certifies separating witnesses for the claim that the proposed
condition (4') is strictly weaker than the original complete condition (4).
The general old-to-new inclusion is proved separately.  One witness comes
from the actual channel parameters `a = 1/2`, `P₁ = 1`, `P₂ = 18`; in the
manuscript's scalar coordinates it is `(A,N,Q) = (2,3,72)`.

Only scalar real arithmetic is proved here.  No capacity or information
inequality is assumed.
-/

noncomputable section

namespace GaussianZ.Improvement.StrictEnlargement

/-- The contact coefficient in the manuscript. -/
def theta (A N Q : ℝ) : ℝ := A * Q / ((A + N) * (Q + N))

/-- The complementary contact coefficient. -/
def delta (A N Q : ℝ) : ℝ := 1 - theta A N Q

/-- The original complete power condition (4), with `w = A+N+Q` expanded. -/
def oldCompleteCondition (A N Q : ℝ) : Prop :=
  A ≤ Q ∧ 8 * Real.sqrt (A * Q) ≤ A + N + Q - 4 * N * delta A N Q

/-- The proposed enlarged power condition (4'). -/
def enlargedPowerCondition (A N Q : ℝ) : Prop :=
  Q ≥ min (28 * A + 5 * N) (54 * A + 3 * N)

/-- Channel-coordinate conversion `A = 1+P₁`. -/
def channelA (P₁ : ℝ) : ℝ := 1 + P₁

/-- Channel-coordinate conversion `N = a⁻²-1`, written using `a²`. -/
def channelN (a : ℝ) : ℝ := (a ^ 2)⁻¹ - 1

/-- Channel-coordinate conversion `Q = P₂/a²`. -/
def channelQ (a P₂ : ℝ) : ℝ := P₂ / a ^ 2

/-- The original convenient sufficient power line (41)/(6). -/
def oldPowerLine (a P₁ P₂ : ℝ) : Prop :=
  6 + 56 * a ^ 2 + 62 * a ^ 2 * P₁ ≤ P₂

/-- The proposed convenient sufficient power line (6'). -/
def enlargedPowerLine (a P₁ P₂ : ℝ) : Prop :=
  P₂ ≥ min (5 + 23 * a ^ 2 + 28 * a ^ 2 * P₁)
    (3 + 51 * a ^ 2 + 54 * a ^ 2 * P₁)

/-- At `(A,N,Q)=(2,3,72)`, the radical in the old condition is exact. -/
lemma sqrt_two_mul_seventyTwo : Real.sqrt ((2 : ℝ) * 72) = 12 := by
  rw [show (2 : ℝ) * 72 = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The new condition holds at the scalar witness. -/
theorem enlargedCondition_witness : enlargedPowerCondition 2 3 72 := by
  norm_num [enlargedPowerCondition]

/-- The old complete condition fails at the scalar witness. -/
theorem not_oldCompleteCondition_witness : ¬ oldCompleteCondition 2 3 72 := by
  intro h
  rcases h with ⟨-, hmargin⟩
  rw [sqrt_two_mul_seventyTwo] at hmargin
  norm_num [delta, theta] at hmargin

/-- The scalar regimes are separated by an explicit point. -/
theorem exists_enlarged_not_old :
    ∃ A N Q : ℝ, 0 < A ∧ 0 < N ∧ 0 < Q ∧
      enlargedPowerCondition A N Q ∧ ¬ oldCompleteCondition A N Q := by
  refine ⟨2, 3, 72, by norm_num, by norm_num, by norm_num,
    enlargedCondition_witness, not_oldCompleteCondition_witness⟩

/-- The proposed sufficient line (6') holds at `a=1/2`, `P₁=1`, `P₂=18`.
Its exact threshold is `71/4`. -/
theorem enlargedPowerLine_witness : enlargedPowerLine (1 / 2 : ℝ) 1 18 := by
  norm_num [enlargedPowerLine]

/-- The old simple sufficient line (41) does not hold at the same point;
its threshold is `71/2`. -/
theorem not_oldPowerLine_witness : ¬ oldPowerLine (1 / 2 : ℝ) 1 18 := by
  norm_num [oldPowerLine]

/-- The exact channel-coordinate conversions at the separating point. -/
theorem channel_coordinates_witness :
    channelA 1 = (2 : ℝ) ∧ channelN (1 / 2 : ℝ) = 3 ∧
      channelQ (1 / 2 : ℝ) 18 = 72 := by
  norm_num [channelA, channelN, channelQ]

/-- A valid channel point satisfies the enlarged condition but not the old
complete condition. -/
theorem channel_strict_enlargement_witness :
    let a : ℝ := 1 / 2
    let P₁ : ℝ := 1
    let P₂ : ℝ := 18
    0 < a ∧ a < 1 ∧ 0 < P₁ ∧ 0 < P₂ ∧
      enlargedPowerCondition (channelA P₁) (channelN a) (channelQ a P₂) ∧
      ¬ oldCompleteCondition (channelA P₁) (channelN a) (channelQ a P₂) := by
  dsimp
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · norm_num [channelA, channelN, channelQ]
    exact enlargedCondition_witness
  · norm_num [channelA, channelN, channelQ]
    exact not_oldCompleteCondition_witness

/-- A coarse but exact radical lower bound used for the manuscript's example. -/
lemma eleven_lt_sqrt_two_mul_sixtyTwo : (11 : ℝ) < Real.sqrt (2 * 62) := by
  apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 * 62)]
  norm_num

/-- The manuscript's Subsection 3.3 example, in scalar coordinates:
`a²=1/2`, `P₁=1`, `P₂=31` gives `(A,N,Q)=(2,1,62)`. -/
theorem enlargedCondition_manuscript_witness : enlargedPowerCondition 2 1 62 := by
  norm_num [enlargedPowerCondition]

/-- The same manuscript point violates the old complete condition. -/
theorem not_oldCompleteCondition_manuscript_witness :
    ¬ oldCompleteCondition 2 1 62 := by
  intro h
  rcases h with ⟨-, hmargin⟩
  have hs := eleven_lt_sqrt_two_mul_sixtyTwo
  norm_num [delta, theta] at hmargin
  norm_num at hs
  nlinarith

/-- A direct channel-coordinate certification of the manuscript's example.
Taking `a = √(1/2)` gives `0<a<1` and `a²=1/2`. -/
theorem manuscript_channel_strict_enlargement_witness :
    let a : ℝ := Real.sqrt (1 / 2)
    let P₁ : ℝ := 1
    let P₂ : ℝ := 31
    0 < a ∧ a < 1 ∧ 0 < P₁ ∧ 0 < P₂ ∧
      enlargedPowerCondition (channelA P₁) (channelN a) (channelQ a P₂) ∧
      ¬ oldCompleteCondition (channelA P₁) (channelN a) (channelQ a P₂) := by
  dsimp
  have ha_sq : (Real.sqrt (1 / 2 : ℝ)) ^ 2 = 1 / 2 :=
    Real.sq_sqrt (by norm_num)
  have ha_pos : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have ha_lt : Real.sqrt (1 / 2 : ℝ) < 1 := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using h
  have hN : channelN (Real.sqrt (1 / 2 : ℝ)) = 1 := by
    unfold channelN
    rw [ha_sq]
    norm_num
  have hQ : channelQ (Real.sqrt (1 / 2 : ℝ)) 31 = 62 := by
    unfold channelQ
    rw [ha_sq]
    norm_num
  have hA : channelA (1 : ℝ) = 2 := by norm_num [channelA]
  refine ⟨ha_pos, ha_lt, by norm_num, by norm_num, ?_, ?_⟩
  · rw [hA, hN, hQ]
    exact enlargedCondition_manuscript_witness
  · rw [hA, hN, hQ]
    exact not_oldCompleteCondition_manuscript_witness

#print axioms exists_enlarged_not_old
#print axioms channel_strict_enlargement_witness
#print axioms manuscript_channel_strict_enlargement_witness

end GaussianZ.Improvement.StrictEnlargement
