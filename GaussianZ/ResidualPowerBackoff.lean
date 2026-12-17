import GaussianZ.SuperpositionAudit
import GaussianZ.SemanticNonvacuity
import GaussianZ.Diagonal

/-!
# Strict-interior power backoff for the Gaussian-superposition codes

The three selected-book energy budgets already sum to the full sender-one
power at every positive backoff stage.  The reduced private variance creates
strict receiver-two residual interference slack.  The original cloud rate is
strictly below receiver one's cloud ceiling, so no cloud-power overshoot is
needed.
-/

namespace GaussianZ.LayeredAchievability.ResidualPowerBackoff

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open GaussianZ.LayeredAchievability GaussianZ.PositiveRateBase
open GaussianZ.OperationalRatePowerAudit

/-- Backoff unit, eventually arbitrarily small and strictly positive. -/
noncomputable def unit (κ : ℝ) (j : ℕ) : ℝ := κ / ((j + 1 : ℕ) : ℝ)

lemma unit_pos {κ : ℝ} (hκ : 0 < κ) (j : ℕ) : 0 < unit κ j := by
  unfold unit
  positivity

lemma tendsto_unit (κ : ℝ) : Tendsto (unit κ) atTop (nhds 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat κ).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun j : ℕ ↦ κ / ((j + 1 : ℕ) : ℝ)) atTop (nhds 0)
  simpa only [Function.comp_def] using h

/-- Cloud generation and its budget: fixed at the nominal cloud power, with
strict headroom supplied by the private backoff. -/
noncomputable def cloudGen (P v : ℝ) : ℝ := P - v
noncomputable def cloudBudget (P v κ : ℝ) (j : ℕ) : ℝ := P - v + unit κ j

/-- Private generation loses twice the backoff unit; its budget loses only
one unit. -/
noncomputable def privateGen (v κ : ℝ) (j : ℕ) : ℝ := v - 2 * unit κ j
noncomputable def privateBudget (v κ : ℝ) (j : ℕ) : ℝ := v - unit κ j

/-- Sender two has an exact full-power budget and strictly smaller generation. -/
noncomputable def twoGen (P₂ κ : ℝ) (j : ℕ) : ℝ := P₂ - unit κ j

lemma cloudBudget_sub_cloudGen (P v κ : ℝ) (j : ℕ) :
    cloudBudget P v κ j - cloudGen P v = unit κ j := by
  unfold cloudBudget cloudGen
  ring

lemma privateBudget_sub_privateGen (v κ : ℝ) (j : ℕ) :
    privateBudget v κ j - privateGen v κ j = unit κ j := by
  unfold privateBudget privateGen
  ring

lemma senderTwoBudget_sub_twoGen (P₂ κ : ℝ) (j : ℕ) :
    P₂ - twoGen P₂ κ j = unit κ j := by
  unfold twoGen
  ring

lemma cloudBudget_add_privateBudget (P v κ : ℝ) (j : ℕ) :
    cloudBudget P v κ j + privateBudget v κ j = P := by
  unfold cloudBudget privateBudget
  ring

lemma tendsto_cloudBudget (P v κ : ℝ) :
    Tendsto (cloudBudget P v κ) atTop (nhds (P - v)) := by
  change Tendsto (fun j ↦ P - v + unit κ j) atTop (nhds (P - v))
  simpa only [add_zero] using tendsto_const_nhds.add (tendsto_unit κ)

lemma tendsto_privateGen (v κ : ℝ) :
    Tendsto (privateGen v κ) atTop (nhds v) := by
  have h := (tendsto_unit κ).const_mul (2 : ℝ)
  change Tendsto (fun j ↦ v - 2 * unit κ j) atTop (nhds v)
  simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub h

lemma tendsto_privateBudget (v κ : ℝ) :
    Tendsto (privateBudget v κ) atTop (nhds v) := by
  change Tendsto (fun j ↦ v - unit κ j) atTop (nhds v)
  simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_unit κ)

lemma tendsto_twoGen (P₂ κ : ℝ) :
    Tendsto (twoGen P₂ κ) atTop (nhds P₂) := by
  change Tendsto (fun j ↦ P₂ - unit κ j) atTop (nhds P₂)
  simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_unit κ)

lemma continuousAt_capacity_of_pos {x : ℝ} (hx : 0 < 1 + x) :
    ContinuousAt GaussianZ.Support.gaussianCapacity x := by
  unfold GaussianZ.Support.gaussianCapacity
  apply ContinuousAt.const_mul
  apply ContinuousAt.comp (Real.continuousAt_log (by linarith : 1 + x ≠ 0))
  exact continuousAt_const.add continuousAt_id

lemma tendsto_capacity_of_tendsto {x : ℝ} (hx : 0 ≤ x) {f : ℕ → ℝ}
    (hf : Tendsto f atTop (nhds x)) :
    Tendsto (fun j ↦ GaussianZ.Support.gaussianCapacity (f j)) atTop
      (nhds (GaussianZ.Support.gaussianCapacity x)) :=
  (continuousAt_capacity_of_pos (by linarith)).tendsto.comp hf

/-- The four unquantized Gaussian residual informations at a backoff stage. -/
noncomputable def receiverOneInfo (p : GaussianZ.Region.Params) (v κ : ℝ) (j : ℕ) :=
  GaussianZ.Support.gaussianCapacity
    (cloudGen p.P₁ v / (1 + privateGen v κ j))

noncomputable def privateInfo (v κ : ℝ) (j : ℕ) :=
  GaussianZ.Support.gaussianCapacity (privateGen v κ j)

noncomputable def receiverTwoCloudInfo (p : GaussianZ.Region.Params) (v κ : ℝ) (j : ℕ) :=
  GaussianZ.Support.gaussianCapacity
    (p.a ^ 2 * cloudGen p.P₁ v /
      (1 + twoGen p.P₂ κ j + p.a ^ 2 * privateGen v κ j))

noncomputable def senderTwoInfo (p : GaussianZ.Region.Params) (v κ : ℝ) (j : ℕ) :=
  GaussianZ.Support.gaussianCapacity
    (twoGen p.P₂ κ j / (1 + p.a ^ 2 * privateGen v κ j))

lemma tendsto_receiverOneInfo (p : GaussianZ.Region.Params) {v : ℝ}
    (hv₀ : 0 ≤ v) (hv₁ : v < p.P₁) (κ : ℝ) :
    Tendsto (receiverOneInfo p v κ) atTop
      (nhds (GaussianZ.Support.gaussianCapacity ((p.P₁ - v) / (1 + v)))) := by
  apply tendsto_capacity_of_tendsto (div_nonneg (sub_nonneg.mpr hv₁.le) (by positivity))
  exact tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_privateGen v κ)) (by positivity)

lemma tendsto_privateInfo {v : ℝ} (hv₀ : 0 ≤ v) (κ : ℝ) :
    Tendsto (privateInfo v κ) atTop
      (nhds (GaussianZ.Support.gaussianCapacity v)) := by
  exact tendsto_capacity_of_tendsto hv₀ (tendsto_privateGen v κ)

lemma tendsto_receiverTwoCloudInfo (p : GaussianZ.Region.Params) {v : ℝ}
    (hv₀ : 0 ≤ v) (hv₁ : v < p.P₁) (κ : ℝ) :
    Tendsto (receiverTwoCloudInfo p v κ) atTop
      (nhds (GaussianZ.Support.gaussianCapacity
        (p.a ^ 2 * (p.P₁ - v) / (1 + p.P₂ + p.a ^ 2 * v)))) := by
  apply tendsto_capacity_of_tendsto
  · have ha : 0 ≤ p.a ^ 2 * (p.P₁ - v) := mul_nonneg (sq_nonneg p.a) (sub_nonneg.mpr hv₁.le)
    have hd : 0 < 1 + p.P₂ + p.a ^ 2 * v := by
      nlinarith [mul_nonneg (sq_nonneg p.a) hv₀, p.hP₂]
    exact div_nonneg ha hd.le
  · exact (tendsto_const_nhds.mul tendsto_const_nhds).div
      ((tendsto_const_nhds.add (tendsto_twoGen p.P₂ κ)).add
        (tendsto_const_nhds.mul (tendsto_privateGen v κ))) (by
        nlinarith [mul_nonneg (sq_nonneg p.a) hv₀, p.hP₂])

lemma tendsto_senderTwoInfo (p : GaussianZ.Region.Params) {v : ℝ}
    (hv₀ : 0 ≤ v) (κ : ℝ) :
    Tendsto (senderTwoInfo p v κ) atTop
      (nhds (GaussianZ.Support.gaussianCapacity (p.P₂ / (1 + p.a ^ 2 * v)))) := by
  apply tendsto_capacity_of_tendsto (div_nonneg p.hP₂.le (by
    nlinarith [mul_nonneg (sq_nonneg p.a) hv₀, p.hP₂]))
  exact (tendsto_twoGen p.P₂ κ).div
    (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_privateGen v κ))) (by
      nlinarith [mul_nonneg (sq_nonneg p.a) hv₀])

/-- At every arbitrarily small rate backoff, all four effective informations
are eventually strictly above their required rates.  The first stage uses the
strict receiver-one ceiling; the other three limits are respectively the
private, receiver-two-cloud, and sender-two target rates. -/
lemma eventually_four_information_gaps (p : GaussianZ.Region.Params) {v : ℝ}
    (hv₀ : 0 ≤ v) (hv₁ : v < p.P₁) (κ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop,
      (gaussianCloudRate p v - δ < receiverOneInfo p v κ j) ∧
      (gaussianPrivateRate v - δ < privateInfo v κ j) ∧
      (gaussianCloudRate p v - δ < receiverTwoCloudInfo p v κ j) ∧
      (GaussianZ.Region.gaussianR₂ p v - δ < senderTwoInfo p v κ j) := by
  have h₁ := (tendsto_receiverOneInfo p hv₀ hv₁ κ).eventually
    (Ioi_mem_nhds (show gaussianCloudRate p v - δ <
      GaussianZ.Support.gaussianCapacity ((p.P₁ - v) / (1 + v)) by
        rw [← receiverOneCloudRate_eq_capacity_div p hv₀]
        have h := gaussianCloudRate_lt_receiverOneCloudCeiling p hv₀ hv₁
        change gaussianCloudRate p v < receiverOneCloudRate p v at h
        linarith))
  have h₂ := (tendsto_privateInfo hv₀ κ).eventually
    (Ioi_mem_nhds (show gaussianPrivateRate v - δ <
      GaussianZ.Support.gaussianCapacity v by
        simp only [gaussianPrivateRate_eq_capacity]
        linarith))
  have h₃ := (tendsto_receiverTwoCloudInfo p hv₀ hv₁ κ).eventually
    (Ioi_mem_nhds (show gaussianCloudRate p v - δ <
      GaussianZ.Support.gaussianCapacity
        (p.a ^ 2 * (p.P₁ - v) / (1 + p.P₂ + p.a ^ 2 * v)) by
        rw [← gaussianCloudRate_eq_capacity_div p hv₀]
        linarith))
  have h₄ := (tendsto_senderTwoInfo p hv₀ κ).eventually
    (Ioi_mem_nhds (show GaussianZ.Region.gaussianR₂ p v - δ <
      GaussianZ.Support.gaussianCapacity (p.P₂ / (1 + p.a ^ 2 * v)) by
        rw [← gaussianR₂_eq_capacity_div p hv₀]
        linarith))
  filter_upwards [h₁, h₂, h₃, h₄] with j hj₁ hj₂ hj₃ hj₄
  exact ⟨hj₁, hj₂, hj₃, hj₄⟩

/-- All physical powers and strict energy gaps are valid eventually, with no
sender-one power backoff in the budgets themselves. -/
lemma eventually_power_parameters (p : GaussianZ.Region.Params) {v κ : ℝ}
    (hv₀ : 0 < v) (hv₁ : v < p.P₁) (hκ : 0 < κ) :
    ∀ᶠ j in atTop,
      0 < cloudGen p.P₁ v ∧ 0 < privateGen v κ j ∧ 0 < twoGen p.P₂ κ j ∧
      0 < privateBudget v κ j ∧
      cloudBudget p.P₁ v κ j - cloudGen p.P₁ v = unit κ j ∧
      privateBudget v κ j - privateGen v κ j = unit κ j ∧
      p.P₂ - twoGen p.P₂ κ j = unit κ j ∧
      cloudBudget p.P₁ v κ j + privateBudget v κ j = p.P₁ ∧ 0 < unit κ j := by
  have hp : ∀ᶠ j in atTop, 0 < privateGen v κ j :=
    (tendsto_privateGen v κ).eventually (Ioi_mem_nhds hv₀)
  have ht : ∀ᶠ j in atTop, 0 < twoGen p.P₂ κ j :=
    (tendsto_twoGen p.P₂ κ).eventually (Ioi_mem_nhds p.hP₂)
  have hb : ∀ᶠ j in atTop, 0 < privateBudget v κ j :=
    (tendsto_privateBudget v κ).eventually (Ioi_mem_nhds hv₀)
  filter_upwards [hp, ht, hb] with j hj₁ hj₂ hj₃
  exact ⟨sub_pos.mpr hv₁, hj₁, hj₂, hj₃,
    cloudBudget_sub_cloudGen _ _ _ _, privateBudget_sub_privateGen _ _ _,
    senderTwoBudget_sub_twoGen _ _ _, cloudBudget_add_privateBudget _ _ _ _, unit_pos hκ j⟩

end
end GaussianZ.LayeredAchievability.ResidualPowerBackoff

#print axioms GaussianZ.LayeredAchievability.ResidualPowerBackoff.eventually_four_information_gaps
#print axioms GaussianZ.LayeredAchievability.ResidualPowerBackoff.eventually_power_parameters
