import GaussianZ.FinalIntegrationAudit
import GaussianZ.SuperpositionAudit
import GaussianZ.GaussianEnsemble
import GaussianZ.OperationalRatePowerAudit

/-!
# Four-stage semantic nonvacuity and the Gaussian pairwise-rate obstruction

This file makes no codebook-existence or achievability assertion.  At the
strict numerical contact already used by `FinalIntegrationAudit`, it computes
all four effective channel rates and checks the strict receiver-one cloud
slack.  It also proves that the existing nearest-codeword pairwise sufficient
condition fails at the actual private capacity rate; another coding argument
is therefore necessary.
-/

namespace GaussianZ.LayeredAchievability.SemanticAudit

noncomputable section

open scoped NNReal
open GaussianZ.LayeredAchievability
open GaussianZ.OperationalGeometry.FinalAudit
open GaussianZ.OperationalRatePowerAudit
open GaussianZ.GaussianEnsemble

/-- Receiver two's cloud rate at the strict numerical contact. -/
theorem audit_cloudRate_half :
    gaussianCloudRate auditParams (1 / 2 : ℝ) = Real.log (298 / 297 : ℝ) / 2 := by
  norm_num [gaussianCloudRate, auditParams]
  ring

/-- Receiver one's private residual-channel rate at the same contact. -/
theorem audit_privateRate_half :
    gaussianPrivateRate (1 / 2 : ℝ) = Real.log (3 / 2 : ℝ) / 2 := by
  norm_num [gaussianPrivateRate]
  ring

/-- Receiver one's cloud ceiling while treating the private layer as noise. -/
theorem audit_receiverOneCloudCeiling_half :
    receiverOneCloudCeiling auditParams (1 / 2 : ℝ) = Real.log (4 / 3 : ℝ) / 2 := by
  norm_num [receiverOneCloudCeiling, auditParams]
  ring

/-- Sender two's residual-channel rate after correct cloud subtraction. -/
theorem audit_senderTwoResidualRate_half :
    GaussianZ.Region.gaussianR₂ auditParams (1 / 2 : ℝ) = Real.log 33 / 2 := by
  rw [gaussianR₂_eq_second_stage _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num [auditParams]
  ring

/-- The numerical target uses the effective SNRs `1/297`, `1/3`, `1/2`,
and `32`, in receiver-two-cloud, receiver-one-cloud, private, and sender-two
order.  This catches a stage-label or denominator substitution in later work. -/
theorem audit_effective_snr_identities :
    gaussianCloudRate auditParams (1 / 2 : ℝ) =
        GaussianZ.Support.gaussianCapacity (1 / 297 : ℝ) ∧
    receiverOneCloudRate auditParams (1 / 2 : ℝ) =
        GaussianZ.Support.gaussianCapacity (1 / 3 : ℝ) ∧
    gaussianPrivateRate (1 / 2 : ℝ) =
        GaussianZ.Support.gaussianCapacity (1 / 2 : ℝ) ∧
    GaussianZ.Region.gaussianR₂ auditParams (1 / 2 : ℝ) =
        GaussianZ.Support.gaussianCapacity 32 := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · rw [gaussianCloudRate_eq_capacity_div _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [auditParams]
  · rw [receiverOneCloudRate_eq_capacity_div _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [auditParams]
  · rw [gaussianR₂_eq_capacity_div _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [auditParams]

/-- The receiver-two cloud bottleneck has positive rate below the all-private
endpoint. -/
theorem gaussianCloudRate_pos_of_lt_privatePower
    (p : GaussianZ.Region.Params) {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v < p.P₁) :
    0 < gaussianCloudRate p v := by
  have ha : 0 < p.a ^ 2 := sq_pos_of_pos p.ha
  have hden : 0 < 1 + p.P₂ + p.a ^ 2 * v := by
    nlinarith [mul_nonneg ha.le hv₀, p.hP₂]
  unfold gaussianCloudRate
  apply mul_pos (by norm_num)
  apply Real.log_pos
  apply (one_lt_div hden).2
  nlinarith [mul_pos ha (sub_pos.mpr hv₁)]

/-- Positive private power gives a positive private residual-channel rate. -/
theorem gaussianPrivateRate_pos {v : ℝ} (hv : 0 < v) :
    0 < gaussianPrivateRate v := by
  unfold gaussianPrivateRate
  exact mul_pos (by norm_num) (Real.log_pos (by linarith))

/-- Sender two's residual-channel rate is positive on the whole nonnegative
power range. -/
theorem gaussianSenderTwoResidualRate_pos
    (p : GaussianZ.Region.Params) {v : ℝ} (hv : 0 ≤ v) :
    0 < GaussianZ.Region.gaussianR₂ p v := by
  rw [gaussianR₂_eq_second_stage p hv]
  have hden : 0 < 1 + p.a ^ 2 * v := by
    nlinarith [mul_nonneg (sq_nonneg p.a) hv]
  apply mul_pos (by norm_num)
  apply Real.log_pos
  have : 0 < p.P₂ / (1 + p.a ^ 2 * v) := div_pos p.hP₂ hden
  linarith

/-- At every strict interior private power, all three positive target rates
leave a genuine scalar coding target, and the common cloud rate is strictly
below receiver one's cloud ceiling.  No finite-block error bound is asserted. -/
theorem interior_four_stage_rate_slack
    (p : GaussianZ.Region.Params) {v : ℝ} (hv₀ : 0 < v) (hv₁ : v < p.P₁) :
    0 < gaussianCloudRate p v ∧
    gaussianCloudRate p v < receiverOneCloudCeiling p v ∧
    0 < gaussianPrivateRate v ∧ 0 < GaussianZ.Region.gaussianR₂ p v :=
  ⟨gaussianCloudRate_pos_of_lt_privatePower p hv₀.le hv₁,
    gaussianCloudRate_lt_receiverOneCloudCeiling p hv₀.le hv₁,
    gaussianPrivateRate_pos hv₀, gaussianSenderTwoResidualRate_pos p hv₀.le⟩

/-- The four target rates are positive and receiver one's cloud constraint has
strict slack.  These are scalar rate checks, not four error-probability bounds. -/
theorem audit_four_stage_rate_slack :
    0 < gaussianCloudRate auditParams (1 / 2 : ℝ) ∧
    gaussianCloudRate auditParams (1 / 2 : ℝ) <
        receiverOneCloudCeiling auditParams (1 / 2 : ℝ) ∧
    0 < gaussianPrivateRate (1 / 2 : ℝ) ∧
    0 < GaussianZ.Region.gaussianR₂ auditParams (1 / 2 : ℝ) := by
  have hcloud : gaussianCloudRate auditParams (1 / 2 : ℝ) <
      receiverOneCloudCeiling auditParams (1 / 2 : ℝ) :=
    gaussianCloudRate_lt_receiverOneCloudCeiling auditParams
      (by norm_num) (by norm_num [auditParams])
  have hcpos : 0 < gaussianCloudRate auditParams (1 / 2 : ℝ) := by
    rw [audit_cloudRate_half]
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hppos : 0 < gaussianPrivateRate (1 / 2 : ℝ) := by
    rw [audit_privateRate_half]
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have h₂pos : 0 < GaussianZ.Region.gaussianR₂ auditParams (1 / 2 : ℝ) := by
    rw [audit_senderTwoResidualRate_half]
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  exact ⟨hcpos, hcloud, hppos, h₂pos⟩

/-- At positive variance the logarithmic decay budget of the existing Gaussian
pairwise bound is strictly smaller than private capacity.  This is only a
mismatch with that sufficient bound, not a converse for nearest decoding. -/
theorem log_pairwiseFactor_add_privateCapacity_pos {v : ℝ≥0} (hv : 0 < v) :
    0 < gaussianPrivateRate v + Real.log (gaussianPairwiseFactor v) := by
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hlog : Real.log (1 + (v : ℝ) / 2) < Real.log (1 + (v : ℝ)) :=
    Real.log_lt_log (by linarith) (by linarith)
  rw [log_gaussianPairwiseFactor]
  unfold gaussianPrivateRate
  linarith

/-- Substituting the advertised private-capacity rate into
`tendsto_selectedGaussianCodebook_averageError_zero` violates its strict
negative-exponent hypothesis: the displayed exponent is positive. -/
theorem privateCapacity_pairwise_decay_test_fails {v : ℝ≥0} (hv : 0 < v) :
    0 < (gaussianPrivateRate v / Real.log 2) * Real.log 2 +
      Real.log (gaussianPairwiseFactor v) := by
  rw [div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))]
  exact log_pairwiseFactor_add_privateCapacity_pos hv

end
end GaussianZ.LayeredAchievability.SemanticAudit

#print axioms GaussianZ.LayeredAchievability.SemanticAudit.audit_cloudRate_half
#print axioms GaussianZ.LayeredAchievability.SemanticAudit.audit_privateRate_half
#print axioms GaussianZ.LayeredAchievability.SemanticAudit.audit_receiverOneCloudCeiling_half
#print axioms GaussianZ.LayeredAchievability.SemanticAudit.audit_senderTwoResidualRate_half
#print axioms GaussianZ.LayeredAchievability.SemanticAudit.audit_effective_snr_identities
#print axioms GaussianZ.LayeredAchievability.SemanticAudit.audit_four_stage_rate_slack
#print axioms GaussianZ.LayeredAchievability.SemanticAudit.gaussianCloudRate_pos_of_lt_privatePower
#print axioms GaussianZ.LayeredAchievability.SemanticAudit.gaussianPrivateRate_pos
#print axioms GaussianZ.LayeredAchievability.SemanticAudit.gaussianSenderTwoResidualRate_pos
#print axioms GaussianZ.LayeredAchievability.SemanticAudit.interior_four_stage_rate_slack
#print axioms GaussianZ.LayeredAchievability.SemanticAudit.log_pairwiseFactor_add_privateCapacity_pos
#print axioms GaussianZ.LayeredAchievability.SemanticAudit.privateCapacity_pairwise_decay_test_fails
