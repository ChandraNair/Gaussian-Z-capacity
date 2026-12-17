import GaussianZ.PhysicalEnvelope

/-!
# Auxiliary-variable obstruction for the raw Gaussian contact trial

`PhysicalEnvelope.IsGaussianContactTrial` uses the constant-auxiliary value
`I(X₁;Y₁) + β I(X₂';Y₂')`.  The physical Gaussian trial in frozen
`eq:Hdef`--`eq:WG` instead uses the nonconstant cloud `U`.

This file is deliberately only a scalar consistency audit of those two
expressions.  It does not define a measure-theoretic trial, prove a block dual,
or assert that no `RawTrial` can satisfy the displayed power/value equations.
It shows why the usual physical Gaussian superposition trial cannot simply be
inserted into the constant-auxiliary contact-value slot away from the Sato
endpoint.
-/

namespace GaussianZ.PhysicalEnvelope.ContactTrialAudit

noncomputable section

open Real

/-- The public raw value is exactly the project's actual constant-auxiliary
ENN-information expression.  This identity is about the genuine code law and
scaled physical output; no Gaussian law or finiteness assumption is added. -/
theorem rawValue_eq_constantAuxiliaryENN_toReal
    (p : Params) (v : ℝ) {n : ℕ} (t : RawTrial p n) (u : Unit) :
    rawValue p v t =
      (GaussianZ.WeightedInformation.constantAuxWeightedInformationENN
        t.1.law u t.1.X₁ t.1.Y₁
        (fun ω ↦ p.a⁻¹ • t.1.X₂ ω) (fun ω ↦ p.a⁻¹ • t.1.Y₂ ω)
        (GaussianZ.Region.contactBeta p v)).toReal := by
  unfold rawValue GaussianZ.WeightedInformation.weightedInformation
  rw [GaussianZ.WeightedInformation.constantAuxWeightedInformationENN_eq]
  exact (measurable_const_smul _).comp t.1.Y₂_measurable

/-- Arithmetic value of the two marginal Gaussian mutual informations at full
input powers.  The first term is `½ log(1+P₁)` and the second is the normalized
AWGN value with interference of total variance `P₁+a⁻²`.  This is a scalar
bookkeeping expression, not a code or measure-law constructor. -/
def constantAuxiliaryContactValue (a P₁ P₂ v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + P₁) +
    GaussianZ.Contact.weight a P₂ v *
      ((1 / 2 : ℝ) * Real.log
        ((P₁ + 1 / a ^ 2 + GaussianZ.Contact.normalizedPower a P₂) /
          (P₁ + 1 / a ^ 2)))

/-- The constant-auxiliary value is the Sato endpoint's rate pair, weighted
by the contact slope at `v`.  This is the geometric source of the mismatch:
changing the slope does not insert the required nonconstant cloud. -/
theorem constantAuxiliaryContactValue_eq_satoWeighted
    {a P₁ P₂ : ℝ} (ha : 0 < a) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (v : ℝ) :
    constantAuxiliaryContactValue a P₁ P₂ v =
      GaussianZ.Contact.rate1 a P₁ P₂ P₁ +
        GaussianZ.Contact.weight a P₂ v *
          GaussianZ.Contact.rate2 a P₂ P₁ := by
  have hT : P₁ + 1 / a ^ 2 + GaussianZ.Contact.normalizedPower a P₂ ≠ 0 := by
    have hc : 0 < 1 / a ^ 2 := one_div_pos.mpr (sq_pos_of_pos ha)
    have hq := GaussianZ.Contact.normalizedPower_pos ha hP₂
    positivity
  have hS : P₁ + 1 / a ^ 2 ≠ 0 := by
    have hc : 0 < 1 / a ^ 2 := one_div_pos.mpr (sq_pos_of_pos ha)
    positivity
  have ha₂ : 0 < a ^ 2 := sq_pos_of_pos ha
  have hq : 0 < GaussianZ.Contact.normalizedPower a P₂ :=
    GaussianZ.Contact.normalizedPower_pos ha hP₂
  have hr₁ := GaussianZ.Contact.rate1_eq_normalized (v := P₁)
    ha.ne' hP₂.ne' (by positivity : 1 + P₁ ≠ 0) hT hT
  have hratio : ((1 + P₁) *
      (P₁ + 1 / a ^ 2 + GaussianZ.Contact.normalizedPower a P₂)) /
        (P₁ + 1 / a ^ 2 + GaussianZ.Contact.normalizedPower a P₂) = 1 + P₁ := by
    field_simp [hT]
  rw [hratio] at hr₁
  have hr₂ := GaussianZ.Contact.rate2_eq_normalized (a := a) (v := P₁)
    ha.ne' hP₂.ne' hT hS
  unfold constantAuxiliaryContactValue
  rw [hr₁, hr₂]

/-- At the Sato endpoint the cloud is degenerate, and the constant-auxiliary
arithmetic agrees exactly with the frozen Gaussian support value. -/
theorem constantAuxiliaryContactValue_at_privatePower
    {a P₁ P₂ : ℝ} (ha : 0 < a) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    constantAuxiliaryContactValue a P₁ P₂ P₁ =
      GaussianZ.Contact.gaussianSupport a P₁ P₂ P₁ := by
  rw [constantAuxiliaryContactValue_eq_satoWeighted ha hP₁ hP₂,
    GaussianZ.Contact.weighted_rate_eq_gaussianSupport ha hP₁ hP₂ hP₁.le]

/-- The explicit parameters below satisfy the frozen traditional threshold. -/
theorem witness_threshold :
    GaussianZ.Contact.traditionalThreshold (1 / 4 : ℝ) 1 15 := by
  norm_num [GaussianZ.Contact.traditionalThreshold]

/-- At an interior contact, the constant-auxiliary Gaussian value is strictly
below the frozen cloud-auxiliary support value.  The chosen parameters satisfy
`P₂ = 15 ≥ 7 + 56/16 + 63/16`. -/
theorem witness_gap :
    GaussianZ.Contact.gaussianSupport (1 / 4 : ℝ) 1 15 0 -
      constantAuxiliaryContactValue (1 / 4 : ℝ) 1 15 0 =
    (59 / 2 : ℝ) * Real.log 2 - 8 * Real.log 257 +
      (17 / 2 : ℝ) * Real.log 17 := by
  unfold constantAuxiliaryContactValue GaussianZ.Contact.gaussianSupport
  norm_num [GaussianZ.Contact.weight, GaussianZ.Contact.normalizedPower]
  rw [Real.log_div (by norm_num : (257 : ℝ) ≠ 0) (by norm_num : (17 : ℝ) ≠ 0)]
  have h256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  rw [h256, h16]
  ring

/-- Consequently the physical Gaussian contact value at this interior contact
is not the constant-auxiliary value required by `IsGaussianContactTrial`.
The proof uses an exact integer power inequality, not numerical log bounds. -/
theorem witness_constantAuxiliary_ne_gaussianSupport :
    constantAuxiliaryContactValue (1 / 4 : ℝ) 1 15 0 ≠
      GaussianZ.Contact.gaussianSupport (1 / 4 : ℝ) 1 15 0 := by
  have hpow : (257 : ℝ) ^ 16 < 2 ^ 59 * 17 ^ 17 := by norm_num
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < 257 ^ 16) hpow
  rw [Real.log_pow, Real.log_mul (by positivity : (2 : ℝ) ^ 59 ≠ 0)
    (by positivity : (17 : ℝ) ^ 17 ≠ 0), Real.log_pow, Real.log_pow] at hlog
  have hgap : 0 < GaussianZ.Contact.gaussianSupport (1 / 4 : ℝ) 1 15 0 -
      constantAuxiliaryContactValue (1 / 4 : ℝ) 1 15 0 := by
    rw [witness_gap]
    norm_num at hlog ⊢
    linarith
  exact ne_of_lt (sub_pos.mp hgap)

/-- The same numbers as an actual public physical parameter record. -/
def witnessParams : GaussianZ.Region.Params where
  a := 1 / 4
  P₁ := 1
  P₂ := 15
  ha := by norm_num
  ha_one := by norm_num
  hP₁ := by norm_num
  hP₂ := by norm_num

/-- Code-level form of the mismatch.  Any genuine raw trial whose actual
`rawValue` has been computed to be the constant-auxiliary Gaussian arithmetic
above fails the public Gaussian-contact predicate at the Costa contact.  The
hypothesis `hraw` is deliberately the exact missing law computation; it is not
replaced by a code assertion or a hidden existential. -/
theorem not_isGaussianContactTrial_of_witness_rawValue
    (t : RawTrial witnessParams 1)
    (hraw : rawValue witnessParams 0 t =
      constantAuxiliaryContactValue (1 / 4 : ℝ) 1 15 0) :
    ¬ IsGaussianContactTrial witnessParams 0 t := by
  intro ht
  have htval : rawValue witnessParams 0 t =
      GaussianZ.Contact.gaussianSupport (1 / 4 : ℝ) 1 15 0 := by
    simpa [witnessParams] using ht.2.2
  exact witness_constantAuxiliary_ne_gaussianSupport (hraw.symm.trans htval)

end

end GaussianZ.PhysicalEnvelope.ContactTrialAudit

#print axioms GaussianZ.PhysicalEnvelope.ContactTrialAudit.rawValue_eq_constantAuxiliaryENN_toReal
#print axioms GaussianZ.PhysicalEnvelope.ContactTrialAudit.constantAuxiliaryContactValue_eq_satoWeighted
#print axioms GaussianZ.PhysicalEnvelope.ContactTrialAudit.constantAuxiliaryContactValue_at_privatePower
#print axioms GaussianZ.PhysicalEnvelope.ContactTrialAudit.witness_threshold
#print axioms GaussianZ.PhysicalEnvelope.ContactTrialAudit.witness_gap
#print axioms GaussianZ.PhysicalEnvelope.ContactTrialAudit.witness_constantAuxiliary_ne_gaussianSupport
#print axioms GaussianZ.PhysicalEnvelope.ContactTrialAudit.not_isGaussianContactTrial_of_witness_rawValue
