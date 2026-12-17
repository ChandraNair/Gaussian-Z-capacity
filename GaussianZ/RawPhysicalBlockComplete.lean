import GaussianZ.GeneralReferenceOptimality
import GaussianZ.RawPhysicalBlock

/-!
# Completed enlarged block analysis applied to raw physical codes

The arbitrary-trial input in `RawPhysicalBlock` is discharged here by
`GeneralReference.trialUpper`.  Thus each individual enlarged physical contact
has an unconditional raw priced code bound.  The existing all-private-power
raw interface additionally requires enlarged feasibility at every contact,
which remains an explicit geometric hypothesis rather than an old threshold.
-/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace GaussianZ.RawV11Bridge

open GaussianZ GaussianZ.V11 GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.OperationalGeometry

/-- The completed direction-A theorem has exactly the universal centered-trial
shape used by the raw bridge. -/
theorem universalCenteredTrialUpper : UniversalCenteredTrialUpper := by
  intro G n U _ trial hc
  exact G.centered_trialUpper trial hc

/-- Raw priced bound for every actual finite physical Gaussian-Z code at one
enlarged-feasible contact.  There is no premise on the selected codebook law. -/
theorem rawPriced_general_contact_le {n : ℕ}
    (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : EnlargedContact p v)
    (C : FiniteCode.FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a) :
    GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
        (fun ω ↦ p.a⁻¹ • C.X₂ ω) (fun ω ↦ p.a⁻¹ • C.Y₂ ω)
        (GaussianZ.Region.contactBeta p v) -
      contactLambda₁ p * C.power₁ - contactLambda₂ p v *
        GaussianZ.WeightedInformation.blockPower C.law (fun ω ↦ p.a⁻¹ • C.X₂ ω) ≤
      (n : ℝ) * (GaussianZ.Region.weightedValue
          (GaussianZ.Region.contactBeta p v) (GaussianZ.Region.gaussianPoint p v) -
        contactLambda₁ p * p.P₁ - contactLambda₂ p v * equivalentPower p) := by
  exact rawPriced_general_contact_le_of_trialUpper p hv hContact C P
    ((contactGeneralReference p hv hContact).trialUpper (codeTrial p.a C))

/-- Unpriced expected-total-power bound at one enlarged-feasible contact. -/
theorem rawContact_general_contact_le {n : ℕ}
    (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : EnlargedContact p v)
    (C : FiniteCode.FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a)
    (hpower : C.PowerConstrained p.P₁ p.P₂) :
    GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
        (fun ω ↦ p.a⁻¹ • C.X₂ ω) (fun ω ↦ p.a⁻¹ • C.Y₂ ω)
        (GaussianZ.Region.contactBeta p v) ≤
      (n : ℝ) * GaussianZ.Region.weightedValue
        (GaussianZ.Region.contactBeta p v) (GaussianZ.Region.gaussianPoint p v) := by
  exact rawContact_general_contact_le_of_centeredTrialUpper
    p hv hContact C P hpower (universalCenteredTrialUpper _ n)

/-- Full existing raw priced interface when every private-power contact passes
the enlarged test.  No legacy exact or simple threshold is assumed. -/
theorem rawPricedContactDual_of_allPhysicalContactsEnlarged
    (p : GaussianZ.Region.Params) (hContacts : AllPhysicalContactsEnlarged p) :
    GaussianZ.OperationalGeometry.RawPricedContactDual p := by
  intro v hv n C P _hn
  exact rawPriced_general_contact_le p hv (hContacts v hv) C P

/-- Full expected-power block dual under the same explicit contact-domain
hypothesis. -/
theorem rawContactBlockDual_of_allPhysicalContactsEnlarged
    (p : GaussianZ.Region.Params) (hContacts : AllPhysicalContactsEnlarged p) :
    GaussianZ.OperationalGeometry.RawContactBlockDual p := by
  intro v hv n C P _hn hpower
  exact rawContact_general_contact_le p hv (hContacts v hv) C P hpower

/-- Exact finite-code Fano consequence, including the independent sender-two
message information after Costa rescaling. -/
theorem weightedRate_sub_fanoRemainder_le_of_allPhysicalContactsEnlarged
    (p : GaussianZ.Region.Params) (hContacts : AllPhysicalContactsEnlarged p)
    {v : ℝ} (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    {n : ℕ} (C : FiniteCode.FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a) (hn : 0 < n)
    (hpower : C.PowerConstrained p.P₁ p.P₂) :
    weightedRate (GaussianZ.Region.contactBeta p v) C.ratePair -
      C.fanoRemainder (GaussianZ.Region.contactBeta p v) ≤
    GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p v)
      (GaussianZ.Region.gaussianPoint p v) := by
  exact GaussianZ.OperationalGeometry.WeightedSupportReduction.weightedRate_sub_fanoRemainder_le_of_priced p
      (rawPricedContactDual_of_allPhysicalContactsEnlarged p hContacts)
      hv C P hn hpower

/-- Exact finite-code Fano consequence at one enlarged contact.  In particular,
this theorem does not require enlarged feasibility at any other private power. -/
theorem weightedRate_sub_fanoRemainder_le_general_contact {n : ℕ}
    (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : EnlargedContact p v)
    (C : FiniteCode.FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a) (hn : 0 < n)
    (hpower : C.PowerConstrained p.P₁ p.P₂) :
    weightedRate (GaussianZ.Region.contactBeta p v) C.ratePair -
      C.fanoRemainder (GaussianZ.Region.contactBeta p v) ≤
    GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p v)
      (GaussianZ.Region.gaussianPoint p v) := by
  have hβ : 0 ≤ GaussianZ.Region.contactBeta p v :=
    (one_le_contactBeta p hv.1).trans' zero_le_one
  have h := rawContact_general_contact_le p hv hContact C P hpower
  rw [GaussianZ.WeightedInformation.weightedInformation_inv_smul
    C.law C.X₁ C.Y₁ C.X₂ C.Y₂ C.X₂_measurable C.Y₂_measurable
    (GaussianZ.Region.contactBeta p v) p.ha.ne'] at h
  rw [physical_weightedInformation_eq_code_sum C P hβ] at h
  have hnℝ : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  apply (mul_le_mul_iff_of_pos_left hnℝ).mp
  exact (physical_weighted_fano C P hβ hn).trans h

/-- Operational weighted cut at one enlarged contact.  It applies to an
arbitrary achievable sequence of actual independent-sender codes and uses no
Gaussian achievability premise. -/
theorem operational_weightedRate_le_of_enlargedContact
    (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : EnlargedContact p v)
    {r : GaussianZ.Region.RatePair} (hr : r ∈ OperationalRegion p) :
    GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p v) r ≤
      GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p v)
        (GaussianZ.Region.gaussianPoint p v) := by
  change Nonempty (AchievableGaussianZSequence (toFiniteParams p) r) at hr
  obtain ⟨S⟩ := hr
  have hβ : 0 ≤ GaussianZ.Region.contactBeta p v :=
    (one_le_contactBeta p hv.1).trans' zero_le_one
  apply physical_weightedRate_le_of_blockDual S hβ
  intro n hn
  have h := rawContact_general_contact_le p hv hContact
    (S.codes.code n) (S.physical n) (S.codes.power n)
  rw [GaussianZ.WeightedInformation.weightedInformation_inv_smul
    (S.codes.code n).law (S.codes.code n).X₁ (S.codes.code n).Y₁
    (S.codes.code n).X₂ (S.codes.code n).Y₂
    (S.codes.code n).X₂_measurable (S.codes.code n).Y₂_measurable
    (GaussianZ.Region.contactBeta p v) p.ha.ne'] at h
  rw [physical_weightedInformation_eq_code_sum (S.codes.code n) (S.physical n) hβ] at h
  exact h

/-- The contact Gaussian maximizes its own weighted Gaussian objective among
all private powers.  This is the enlarged-contact replacement for the old
`gs_support_le_of_exact_contact`: it uses the proved arbitrary-trial bound on
an actual one-block Gaussian trial and no threshold comparison. -/
theorem gaussianPoint_weighted_le_of_enlargedContact
    (p : GaussianZ.Region.Params) {v k : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : EnlargedContact p v)
    (hk : k ∈ GaussianZ.Region.privatePowerInterval p) :
    GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p v)
        (GaussianZ.Region.gaussianPoint p k) ≤
      GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p v)
        (GaussianZ.Region.gaussianPoint p v) := by
  let G := contactGeneralReference p hv hContact
  let t := V11.gaussianTrial 1 G.P₁ G.P₂ k
  have hkfeas : V11.GaussianFeasible G.P₁ G.P₂ k :=
    ⟨G.P₁_pos.le, G.P₂_pos.le, hk.1, hk.2⟩
  have hUp : G.trialF t ≤ G.FG 1 := G.trialUpper t
  have hEval : G.trialF t = V11.F_G 1 G.β G.N₂ G.lambda₁ G.lambda₂ G.P₁ G.P₂ k := by
    exact V11.gaussianTrial_F_of_entropyFormula (V11.gaussianEntropyFormula 1)
      G.β G.N₂ G.lambda₁ G.lambda₂ G.P₁ G.P₂ k hkfeas G.N₂_pos
  rw [hEval] at hUp
  have hcand := V11.ExactBoundaryEnvelope.gaussian_obj_eq_support 1
    G.P₁ G.N₂ G.P₂ k G.β G.lambda₁ G.lambda₂
    G.P₁_pos.le G.N₂_pos.le G.P₂_pos.le hk.1
  have href := V11.ExactBoundaryEnvelope.gaussian_obj_eq_support 1
    G.P₁ G.N₂ G.P₂ v G.β G.lambda₁ G.lambda₂
    G.P₁_pos.le G.N₂_pos.le G.P₂_pos.le hv.1
  norm_num only [Nat.cast_one, one_mul] at hcand href
  unfold V11.GeneralReference.FG at hUp
  have hprivate : G.P₁P_star = v := rfl
  rw [hprivate] at hUp
  have hsupport : V11.ExactBoundaryEnvelope.GS_support G.P₁ G.N₂ G.P₂ k G.β ≤
      V11.ExactBoundaryEnvelope.GS_support G.P₁ G.N₂ G.P₂ v G.β := by
    linarith
  change V11.ExactBoundaryEnvelope.GS_support p.P₁
    (GaussianZ.V11.ExactBoundaryPhysical.N p.a)
    (GaussianZ.V11.ExactBoundaryPhysical.Q p.a p.P₂) k G.β ≤
    V11.ExactBoundaryEnvelope.GS_support p.P₁
    (GaussianZ.V11.ExactBoundaryPhysical.N p.a)
    (GaussianZ.V11.ExactBoundaryPhysical.Q p.a p.P₂) v G.β at hsupport
  have hβ : G.β = GaussianZ.Region.contactBeta p v :=
    contactGeneralReference_beta p hv hContact
  unfold V11.ExactBoundaryEnvelope.GS_support
    V11.ExactBoundaryEnvelope.weightedRate at hsupport
  rw [gs_point_eq_public p hk.1, gs_point_eq_public p hv.1] at hsupport
  unfold GaussianZ.Region.weightedValue
  rw [← hβ]
  exact hsupport

end GaussianZ.RawV11Bridge

#print axioms GaussianZ.RawV11Bridge.universalCenteredTrialUpper
#print axioms GaussianZ.RawV11Bridge.rawPriced_general_contact_le
#print axioms GaussianZ.RawV11Bridge.rawContact_general_contact_le
#print axioms GaussianZ.RawV11Bridge.rawPricedContactDual_of_allPhysicalContactsEnlarged
#print axioms GaussianZ.RawV11Bridge.rawContactBlockDual_of_allPhysicalContactsEnlarged
#print axioms GaussianZ.RawV11Bridge.weightedRate_sub_fanoRemainder_le_of_allPhysicalContactsEnlarged
#print axioms GaussianZ.RawV11Bridge.weightedRate_sub_fanoRemainder_le_general_contact
#print axioms GaussianZ.RawV11Bridge.operational_weightedRate_le_of_enlargedContact
#print axioms GaussianZ.RawV11Bridge.gaussianPoint_weighted_le_of_enlargedContact
