import GaussianZ.RefinedRawPhysical

/-!
# Raw physical-code bounds at primed contacts

This file converts centered-trial optimality into priced and unpriced bounds
for actual finite physical codes.  It uses no old `GeneralReference`, old
contact certificate, receiver width, or margin.  `UniversalRefinedCenteredTrialUpper`
is discharged separately by the actual statewise replica comparison.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace GaussianZ.RawV11Bridge

open GaussianZ GaussianZ.V11 GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.OperationalGeometry
open GaussianZ.PhysicalEnvelope

/-- Centered-trial bound for one refined reference and blocklength. -/
def RefinedCenteredTrialUpper (G : V11.RefinedGeneralReference) (n : ℕ) : Prop :=
  ∀ {U : Type} [MeasurableSpace U] (trial : V11.Trial n U),
    V11.Centered trial → G.trialF trial ≤ G.FG n

/-- The universal analytic input for all physical primed contacts. -/
def UniversalRefinedCenteredTrialUpper : Prop :=
  ∀ (G : V11.RefinedGeneralReference) (n : ℕ), RefinedCenteredTrialUpper G n

/-- Primed feasibility at every private-power contact. -/
def AllPhysicalContactsPrimed (p : GaussianZ.Region.Params) : Prop :=
  ∀ v ∈ GaussianZ.Region.privatePowerInterval p, PrimedContact p v

lemma refined_trialF_le_centeredTrial {n : ℕ} {U : Type} [MeasurableSpace U]
    (G : V11.RefinedGeneralReference) (trial : V11.Trial n U) :
    G.trialF trial ≤ G.trialF trial.centeredTrial := by
  exact trial.F_le_centeredTrial G.β G.N₂ G.lambda₁ G.lambda₂
    G.lambda₁_pos.le G.lambda₂_pos.le
    (V11.Smoothing.trial_outputsFinite trial G.N₂ G.N₂_pos)

theorem refined_trialUpper_of_centeredTrialUpper {n : ℕ}
    (G : V11.RefinedGeneralReference) (hUpper : RefinedCenteredTrialUpper G n)
    {U : Type} [MeasurableSpace U] (trial : V11.Trial n U) :
    G.trialF trial ≤ G.FG n := by
  exact (refined_trialF_le_centeredTrial G trial).trans
    (hUpper trial.centeredTrial trial.centeredTrial_centered)

/-- Raw priced bound for every actual finite physical code at one primed
contact.  There is no premise on the selected codebook law. -/
theorem rawPriced_primed_contact_le_of_centeredTrialUpper {n : ℕ}
    (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : PrimedContact p v)
    (C : FiniteCode.FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a)
    (hUpper : RefinedCenteredTrialUpper (contactRefinedGeneralReference p hv hContact) n) :
    GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
        (fun ω ↦ p.a⁻¹ • C.X₂ ω) (fun ω ↦ p.a⁻¹ • C.Y₂ ω)
        (GaussianZ.Region.contactBeta p v) -
      contactLambda₁ p * C.power₁ - contactLambda₂ p v *
        GaussianZ.WeightedInformation.blockPower C.law (fun ω ↦ p.a⁻¹ • C.X₂ ω) ≤
      (n : ℝ) * (GaussianZ.Region.weightedValue
          (GaussianZ.Region.contactBeta p v) (GaussianZ.Region.gaussianPoint p v) -
        contactLambda₁ p * p.P₁ - contactLambda₂ p v * equivalentPower p) := by
  apply rawPriced_refined_contact_le_of_trialUpper p hv hContact C P
  exact refined_trialUpper_of_centeredTrialUpper _ hUpper (codeTrial p.a C)

/-- Expected-total-power unpriced consequence at one primed contact. -/
theorem rawContact_primed_contact_le_of_centeredTrialUpper {n : ℕ}
    (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : PrimedContact p v)
    (C : FiniteCode.FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a)
    (hpower : C.PowerConstrained p.P₁ p.P₂)
    (hUpper : RefinedCenteredTrialUpper (contactRefinedGeneralReference p hv hContact) n) :
    GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
        (fun ω ↦ p.a⁻¹ • C.X₂ ω) (fun ω ↦ p.a⁻¹ • C.Y₂ ω)
        (GaussianZ.Region.contactBeta p v) ≤
      (n : ℝ) * GaussianZ.Region.weightedValue
        (GaussianZ.Region.contactBeta p v) (GaussianZ.Region.gaussianPoint p v) := by
  have h := rawPriced_primed_contact_le_of_centeredTrialUpper
    p hv hContact C P hUpper
  have h₁ : contactLambda₁ p * C.power₁ ≤ contactLambda₁ p * ((n : ℝ) * p.P₁) :=
    mul_le_mul_of_nonneg_left hpower.1 (contactLambda₁_pos p).le
  have hB₂ : GaussianZ.WeightedInformation.blockPower C.law
      (fun ω ↦ p.a⁻¹ • C.X₂ ω) ≤ (n : ℝ) * equivalentPower p :=
    physical_rescaled_power₂_le C P hpower.2
  have h₂ : contactLambda₂ p v * GaussianZ.WeightedInformation.blockPower C.law
      (fun ω ↦ p.a⁻¹ • C.X₂ ω) ≤
        contactLambda₂ p v * ((n : ℝ) * equivalentPower p) :=
    mul_le_mul_of_nonneg_left hB₂ (contactLambda₂_pos p hv.1).le
  nlinarith

/-- Sato feasibility supplies primed feasibility at every smaller private
power, exactly the propagation required by the full raw interface. -/
theorem allPhysicalContactsPrimed_of_sato (p : GaussianZ.Region.Params)
    (hSato : PrimedContact p p.P₁) : AllPhysicalContactsPrimed p := by
  intro v hv
  exact primedContact_of_sato_feasible p hv hSato

/-- Full raw priced dual from all primed contacts and centered optimality. -/
theorem rawPricedContactDual_of_primedContacts
    (p : GaussianZ.Region.Params) (hContacts : AllPhysicalContactsPrimed p)
    (hUpper : UniversalRefinedCenteredTrialUpper) :
    GaussianZ.OperationalGeometry.RawPricedContactDual p := by
  intro v hv n C P _hn
  exact rawPriced_primed_contact_le_of_centeredTrialUpper
    p hv (hContacts v hv) C P (hUpper _ n)

/-- Full expected-power raw block dual from the same two inputs. -/
theorem rawContactBlockDual_of_primedContacts
    (p : GaussianZ.Region.Params) (hContacts : AllPhysicalContactsPrimed p)
    (hUpper : UniversalRefinedCenteredTrialUpper) :
    GaussianZ.OperationalGeometry.RawContactBlockDual p := by
  intro v hv n C P _hn hpower
  exact rawContact_primed_contact_le_of_centeredTrialUpper
    p hv (hContacts v hv) C P hpower (hUpper _ n)

/-- Sato propagation and centered optimality suffice for the raw priced dual. -/
theorem rawPricedContactDual_of_satoPrimed
    (p : GaussianZ.Region.Params) (hSato : PrimedContact p p.P₁)
    (hUpper : UniversalRefinedCenteredTrialUpper) :
    GaussianZ.OperationalGeometry.RawPricedContactDual p :=
  rawPricedContactDual_of_primedContacts p (allPhysicalContactsPrimed_of_sato p hSato) hUpper

/-- Sato propagation and centered optimality likewise suffice for the
expected-power raw block dual. -/
theorem rawContactBlockDual_of_satoPrimed
    (p : GaussianZ.Region.Params) (hSato : PrimedContact p p.P₁)
    (hUpper : UniversalRefinedCenteredTrialUpper) :
    GaussianZ.OperationalGeometry.RawContactBlockDual p :=
  rawContactBlockDual_of_primedContacts p (allPhysicalContactsPrimed_of_sato p hSato) hUpper

/-- Exact finite-code Fano consequence at one primed contact. -/
theorem weightedRate_sub_fanoRemainder_le_primed_contact {n : ℕ}
    (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : PrimedContact p v)
    (C : FiniteCode.FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a) (hn : 0 < n)
    (hpower : C.PowerConstrained p.P₁ p.P₂)
    (hUpper : RefinedCenteredTrialUpper (contactRefinedGeneralReference p hv hContact) n) :
    weightedRate (GaussianZ.Region.contactBeta p v) C.ratePair -
      C.fanoRemainder (GaussianZ.Region.contactBeta p v) ≤
    GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p v)
      (GaussianZ.Region.gaussianPoint p v) := by
  have hβ : 0 ≤ GaussianZ.Region.contactBeta p v :=
    (one_le_contactBeta p hv.1).trans' zero_le_one
  have h := rawContact_primed_contact_le_of_centeredTrialUpper
    p hv hContact C P hpower hUpper
  rw [GaussianZ.WeightedInformation.weightedInformation_inv_smul
    C.law C.X₁ C.Y₁ C.X₂ C.Y₂ C.X₂_measurable C.Y₂_measurable
    (GaussianZ.Region.contactBeta p v) p.ha.ne'] at h
  rw [physical_weightedInformation_eq_code_sum C P hβ] at h
  have hnℝ : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  apply (mul_le_mul_iff_of_pos_left hnℝ).mp
  exact (physical_weighted_fano C P hβ hn).trans h

/-- Fano form under the full primed-contact domain. -/
theorem weightedRate_sub_fanoRemainder_le_of_primedContacts
    (p : GaussianZ.Region.Params) (hContacts : AllPhysicalContactsPrimed p)
    (hUpper : UniversalRefinedCenteredTrialUpper)
    {v : ℝ} (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    {n : ℕ} (C : FiniteCode.FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a) (hn : 0 < n)
    (hpower : C.PowerConstrained p.P₁ p.P₂) :
    weightedRate (GaussianZ.Region.contactBeta p v) C.ratePair -
      C.fanoRemainder (GaussianZ.Region.contactBeta p v) ≤
    GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p v)
      (GaussianZ.Region.gaussianPoint p v) := by
  exact GaussianZ.OperationalGeometry.WeightedSupportReduction.weightedRate_sub_fanoRemainder_le_of_priced
    p (rawPricedContactDual_of_primedContacts p hContacts hUpper)
    hv C P hn hpower

/-- Fano consequence requiring only Sato primed feasibility, with propagation
to the selected private power handled internally. -/
theorem weightedRate_sub_fanoRemainder_le_of_satoPrimed
    (p : GaussianZ.Region.Params) (hSato : PrimedContact p p.P₁)
    (hUpper : UniversalRefinedCenteredTrialUpper)
    {v : ℝ} (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    {n : ℕ} (C : FiniteCode.FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a) (hn : 0 < n)
    (hpower : C.PowerConstrained p.P₁ p.P₂) :
    weightedRate (GaussianZ.Region.contactBeta p v) C.ratePair -
      C.fanoRemainder (GaussianZ.Region.contactBeta p v) ≤
    GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p v)
      (GaussianZ.Region.gaussianPoint p v) :=
  weightedRate_sub_fanoRemainder_le_of_primedContacts p
    (allPhysicalContactsPrimed_of_sato p hSato) hUpper hv C P hn hpower

/-- At a primed contact, the contact Gaussian point maximizes its own weighted
Gaussian objective among all private powers.  Only the selected contact needs
to be feasible; the competing private power `k` need not satisfy the primed
condition. -/
theorem gaussianPoint_weighted_le_of_primedContact
    (p : GaussianZ.Region.Params) {v k : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : PrimedContact p v)
    (hk : k ∈ GaussianZ.Region.privatePowerInterval p)
    (hUpper : UniversalRefinedCenteredTrialUpper) :
    GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p v)
        (GaussianZ.Region.gaussianPoint p k) ≤
      GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p v)
        (GaussianZ.Region.gaussianPoint p v) := by
  let G := contactRefinedGeneralReference p hv hContact
  let t := V11.gaussianTrial 1 G.P₁ G.P₂ k
  have hkfeas : V11.GaussianFeasible G.P₁ G.P₂ k :=
    ⟨G.P₁_pos.le, G.P₂_pos.le, hk.1, hk.2⟩
  have hUp : G.trialF t ≤ G.FG 1 :=
    refined_trialUpper_of_centeredTrialUpper G (hUpper G 1) t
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
  unfold V11.RefinedGeneralReference.FG at hUp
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
    contactRefinedGeneralReference_beta p hv hContact
  unfold V11.ExactBoundaryEnvelope.GS_support
    V11.ExactBoundaryEnvelope.weightedRate at hsupport
  rw [gs_point_eq_public p hk.1, gs_point_eq_public p hv.1] at hsupport
  unfold GaussianZ.Region.weightedValue
  rw [← hβ]
  exact hsupport

end GaussianZ.RawV11Bridge

#print axioms GaussianZ.RawV11Bridge.refined_trialUpper_of_centeredTrialUpper
#print axioms GaussianZ.RawV11Bridge.rawPriced_primed_contact_le_of_centeredTrialUpper
#print axioms GaussianZ.RawV11Bridge.rawContact_primed_contact_le_of_centeredTrialUpper
#print axioms GaussianZ.RawV11Bridge.allPhysicalContactsPrimed_of_sato
#print axioms GaussianZ.RawV11Bridge.rawPricedContactDual_of_primedContacts
#print axioms GaussianZ.RawV11Bridge.rawContactBlockDual_of_primedContacts
#print axioms GaussianZ.RawV11Bridge.rawPricedContactDual_of_satoPrimed
#print axioms GaussianZ.RawV11Bridge.weightedRate_sub_fanoRemainder_le_primed_contact
#print axioms GaussianZ.RawV11Bridge.weightedRate_sub_fanoRemainder_le_of_primedContacts
#print axioms GaussianZ.RawV11Bridge.gaussianPoint_weighted_le_of_primedContact
#print axioms GaussianZ.RawV11Bridge.rawContactBlockDual_of_satoPrimed
#print axioms GaussianZ.RawV11Bridge.weightedRate_sub_fanoRemainder_le_of_satoPrimed
#print axioms GaussianZ.RawV11Bridge.refined_trialF_le_centeredTrial
