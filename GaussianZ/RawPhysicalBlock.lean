import GaussianZ.GeneralReferencePhysical
import GaussianZ.V11.Part1
import GaussianZ.WeightedSupportReduction

/-!
# Raw physical block bounds from enlarged centered-trial optimality

This module is an explicit conditional integration layer.  Its analytic input
is exactly the arbitrary-standard-Borel centered-trial upper bound for every
`GeneralReference` and block length.  Its geometric input is the enlarged
contact test at each physical private power.  No old exact threshold, Gaussian
law on a codebook, receiver-two decoding condition, or achievability premise is
introduced.
-/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace GaussianZ.RawV11Bridge

open GaussianZ GaussianZ.V11 GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.OperationalGeometry
open GaussianZ.PhysicalEnvelope

/-- The precise output of the enlarged block-analysis phase at one reference
and one block length.  The auxiliary type is arbitrary; `Trial` itself carries
its standard-Borel and finite-moment fields. -/
def CenteredTrialUpper (G : V11.GeneralReference) (n : ℕ) : Prop :=
  ∀ {U : Type} [MeasurableSpace U] (trial : V11.Trial n U),
    V11.Centered trial → G.trialF trial ≤ G.FG n

/-- The universal centered-trial input needed at all physical contacts. -/
def UniversalCenteredTrialUpper : Prop :=
  ∀ (G : V11.GeneralReference) (n : ℕ), CenteredTrialUpper G n

/-- Enlarged feasibility at every contact used by the existing raw priced
interface.  This is deliberately stronger than feasibility at one contact. -/
def AllPhysicalContactsEnlarged (p : GaussianZ.Region.Params) : Prop :=
  ∀ v ∈ GaussianZ.Region.privatePowerInterval p, EnlargedContact p v

/-- General trial centering, with the two exact nonnegative physical prices.
This uses the actual output-finiteness theorem; no entropy or KL guard is an
additional premise. -/
lemma general_trialF_le_centeredTrial {n : ℕ} {U : Type} [MeasurableSpace U]
    (G : V11.GeneralReference) (trial : V11.Trial n U) :
    G.trialF trial ≤ G.trialF trial.centeredTrial := by
  exact trial.F_le_centeredTrial G.β G.N₂ G.lambda₁ G.lambda₂
    G.lambda₁_pos.le G.lambda₂_pos.le
    (V11.Smoothing.trial_outputsFinite trial G.N₂ G.N₂_pos)

/-- A centered-trial bound at fixed `G` and `n` covers every admissible trial,
not merely the constant-auxiliary code trials. -/
theorem general_trialUpper_of_centeredTrialUpper {n : ℕ}
    (G : V11.GeneralReference) (hUpper : CenteredTrialUpper G n)
    {U : Type} [MeasurableSpace U] (trial : V11.Trial n U) :
    G.trialF trial ≤ G.FG n := by
  exact (general_trialF_le_centeredTrial G trial).trans
    (hUpper trial.centeredTrial trial.centeredTrial_centered)


/-- Per-code priced bound at one enlarged physical contact.  The only analytic
argument is the centered-trial bound for the corresponding generalized
reference; the code itself need not be centered. -/
lemma rawPriced_general_contact_le_of_centeredTrialUpper {n : ℕ}
    (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : EnlargedContact p v)
    (C : FiniteCode.FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a)
    (hUpper : CenteredTrialUpper (contactGeneralReference p hv hContact) n) :
    GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
        (fun ω ↦ p.a⁻¹ • C.X₂ ω) (fun ω ↦ p.a⁻¹ • C.Y₂ ω)
        (GaussianZ.Region.contactBeta p v) -
      contactLambda₁ p * C.power₁ - contactLambda₂ p v *
        GaussianZ.WeightedInformation.blockPower C.law (fun ω ↦ p.a⁻¹ • C.X₂ ω) ≤
      (n : ℝ) * (GaussianZ.Region.weightedValue
          (GaussianZ.Region.contactBeta p v) (GaussianZ.Region.gaussianPoint p v) -
        contactLambda₁ p * p.P₁ - contactLambda₂ p v * equivalentPower p) := by
  apply rawPriced_general_contact_le_of_trialUpper p hv hContact C P
  exact general_trialUpper_of_centeredTrialUpper _
    hUpper (codeTrial p.a C)

/-- Expected-power unpriced consequence at one feasible contact.  The two
power budgets are expected total block powers of the actual independent-sender
code; the second one is Costa-rescaled only in the information expression. -/
lemma rawContact_general_contact_le_of_centeredTrialUpper {n : ℕ}
    (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : EnlargedContact p v)
    (C : FiniteCode.FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a)
    (hpower : C.PowerConstrained p.P₁ p.P₂)
    (hUpper : CenteredTrialUpper (contactGeneralReference p hv hContact) n) :
    GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
        (fun ω ↦ p.a⁻¹ • C.X₂ ω) (fun ω ↦ p.a⁻¹ • C.Y₂ ω)
        (GaussianZ.Region.contactBeta p v) ≤
      (n : ℝ) * GaussianZ.Region.weightedValue
        (GaussianZ.Region.contactBeta p v) (GaussianZ.Region.gaussianPoint p v) := by
  have h := rawPriced_general_contact_le_of_centeredTrialUpper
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

/-- If enlarged feasibility is available at every private power, the centered
block bound supplies the existing raw priced dual on all actual finite codes.
The `0 < n` argument required by that interface is not analytically used. -/
theorem rawPricedContactDual_of_centeredTrialUpper
    (p : GaussianZ.Region.Params)
    (hContacts : AllPhysicalContactsEnlarged p)
    (hUpper : UniversalCenteredTrialUpper) :
    GaussianZ.OperationalGeometry.RawPricedContactDual p := by
  intro v hv n C P _hn
  exact rawPriced_general_contact_le_of_centeredTrialUpper
    p hv (hContacts v hv) C P (hUpper _ n)

/-- The corresponding expected-total-power block dual, before any Fano or
operational limiting step. -/
theorem rawContactBlockDual_of_centeredTrialUpper
    (p : GaussianZ.Region.Params)
    (hContacts : AllPhysicalContactsEnlarged p)
    (hUpper : UniversalCenteredTrialUpper) :
    GaussianZ.OperationalGeometry.RawContactBlockDual p := by
  intro v hv n C P _hn hpower
  exact rawContact_general_contact_le_of_centeredTrialUpper
    p hv (hContacts v hv) C P hpower (hUpper _ n)

/-- Fano form of the same raw-code consequence, with the already verified
cloud-plus-sender-two weighted information and exact finite-code remainder. -/
theorem weightedRate_sub_fanoRemainder_le_of_centeredTrialUpper
    (p : GaussianZ.Region.Params)
    (hContacts : AllPhysicalContactsEnlarged p)
    (hUpper : UniversalCenteredTrialUpper)
    {v : ℝ} (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    {n : ℕ} (C : FiniteCode.FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a) (hn : 0 < n)
    (hpower : C.PowerConstrained p.P₁ p.P₂) :
    weightedRate
        (GaussianZ.Region.contactBeta p v) C.ratePair -
      C.fanoRemainder (GaussianZ.Region.contactBeta p v) ≤
    GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p v)
      (GaussianZ.Region.gaussianPoint p v) := by
  exact GaussianZ.OperationalGeometry.WeightedSupportReduction.weightedRate_sub_fanoRemainder_le_of_priced
    p (rawPricedContactDual_of_centeredTrialUpper p hContacts hUpper)
    hv C P hn hpower

end GaussianZ.RawV11Bridge

#print axioms GaussianZ.RawV11Bridge.general_trialF_le_centeredTrial
#print axioms GaussianZ.RawV11Bridge.general_trialUpper_of_centeredTrialUpper
#print axioms GaussianZ.RawV11Bridge.rawPriced_general_contact_le_of_centeredTrialUpper
#print axioms GaussianZ.RawV11Bridge.rawContact_general_contact_le_of_centeredTrialUpper
#print axioms GaussianZ.RawV11Bridge.rawPricedContactDual_of_centeredTrialUpper
#print axioms GaussianZ.RawV11Bridge.rawContactBlockDual_of_centeredTrialUpper
#print axioms GaussianZ.RawV11Bridge.weightedRate_sub_fanoRemainder_le_of_centeredTrialUpper
