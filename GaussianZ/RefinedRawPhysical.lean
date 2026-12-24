import GaussianZ.RefinedGeneralReferencePhysical
import GaussianZ.RawPhysicalBlock

/-! # Raw physical-code conversion at a primed contact

Only the conditional conversion is in this module.  The arbitrary-trial upper
bound is supplied later by the refined optimality theorem.
-/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace GaussianZ.RawV11Bridge

open GaussianZ GaussianZ.V11 GaussianZ.FiniteCode
open GaussianZ.V11.ExactBoundaryPhysical
open GaussianZ.OperationalGeometry

lemma rawPriced_eq_refinedTrialF_sub_noise {n : ℕ} (G : V11.RefinedGeneralReference)
    (C : FiniteCode.FiniteTwoUserBlockCode n)
    {a : ℝ} (P : GaussianZPhysicalCode C a) (ha : a ≠ 0)
    (hN : 1 + G.N₂ = (a⁻¹) ^ 2) (hβ : 0 ≤ G.β) :
    GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
        (fun ω ↦ a⁻¹ • C.X₂ ω) (fun ω ↦ a⁻¹ • C.Y₂ ω) G.β -
      G.lambda₁ * C.power₁ - G.lambda₂ *
        GaussianZ.WeightedInformation.blockPower C.law
          (fun ω ↦ a⁻¹ • C.X₂ ω) =
    G.trialF (codeTrial a C) - V11.gaussianEntropy n 1 := by
  have hfin1 : GaussianZ.WeightedInformation.mi C.law C.X₁ C.Y₁ ≠ ∞ :=
    GaussianZ.PhysicalCoding.physical_information₁_ne_top C P
  have hfin2 : GaussianZ.WeightedInformation.mi C.law
      (fun ω ↦ a⁻¹ • C.X₂ ω) (fun ω ↦ a⁻¹ • C.Y₂ ω) ≠ ∞ :=
    GaussianZ.OriginalInformation.physical_information₂_inv_smul_ne_top C P ha
  have hWI := GaussianZ.WeightedInformation.weightedInformation_eq
    C.law C.X₁ C.Y₁ (fun ω ↦ a⁻¹ • C.X₂ ω) (fun ω ↦ a⁻¹ • C.Y₂ ω)
    hβ hfin1 hfin2
  have hI1 := information_one_toReal_entropy C P (a := a)
  have hI2 := information_two_toReal_entropy C P ha G.N₂_pos.le
    (by linarith [G.N₂_pos] : 0 < 1 + G.N₂) hN
  rw [hWI]
  unfold V11.RefinedGeneralReference.trialF V11.F
  rw [codeTrial_conditionalEntropy_Y2, codeTrial_conditionalEntropy_Y1,
    codeTrial_conditionalEntropy_T, codeTrial_secondMoment_one,
    codeTrial_secondMoment_two]
  rw [hI1, hI2]
  ring

/-- The raw conversion and Gaussian value combine at a physical enlarged
contact.  Supplying an upper bound for `G.trialF (codeTrial ...)` is precisely
the analytic input still needed to obtain a raw priced block inequality. -/
lemma rawPriced_refined_contact_eq {n : ℕ} (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : PrimedContact p v)
    (C : FiniteCode.FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a) :
    GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
        (fun ω ↦ p.a⁻¹ • C.X₂ ω) (fun ω ↦ p.a⁻¹ • C.Y₂ ω)
        (GaussianZ.Region.contactBeta p v) -
      contactLambda₁ p * C.power₁ - contactLambda₂ p v *
        GaussianZ.WeightedInformation.blockPower C.law (fun ω ↦ p.a⁻¹ • C.X₂ ω) =
      (contactRefinedGeneralReference p hv hContact).trialF (codeTrial p.a C) -
        V11.gaussianEntropy n 1 := by
  let G := contactRefinedGeneralReference p hv hContact
  have hConvert := rawPriced_eq_refinedTrialF_sub_noise G C P p.ha.ne'
    (contactRefinedGeneralReference_one_plus_N p hv hContact)
    (show 0 ≤ G.β from G.beta_ge_one.trans' zero_le_one)
  rw [contactRefinedGeneralReference_beta p hv hContact,
    contactRefinedGeneralReference_lambda1 p hv hContact,
    contactRefinedGeneralReference_lambda2 p hv hContact] at hConvert
  exact hConvert

/-- Conditional per-code comparison.  The single argument `hUpper` is the
remaining finite-block analytic input; this theorem does not manufacture it
from the scalar contact test. -/
lemma rawPriced_refined_contact_le_of_trialUpper {n : ℕ}
    (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : PrimedContact p v)
    (C : FiniteCode.FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a)
    (hUpper : (contactRefinedGeneralReference p hv hContact).trialF (codeTrial p.a C) ≤
      (contactRefinedGeneralReference p hv hContact).FG n) :
    GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
        (fun ω ↦ p.a⁻¹ • C.X₂ ω) (fun ω ↦ p.a⁻¹ • C.Y₂ ω)
        (GaussianZ.Region.contactBeta p v) -
      contactLambda₁ p * C.power₁ - contactLambda₂ p v *
        GaussianZ.WeightedInformation.blockPower C.law (fun ω ↦ p.a⁻¹ • C.X₂ ω) ≤
      (n : ℝ) * (GaussianZ.Region.weightedValue
          (GaussianZ.Region.contactBeta p v) (GaussianZ.Region.gaussianPoint p v) -
        contactLambda₁ p * p.P₁ - contactLambda₂ p v * equivalentPower p) := by
  rw [rawPriced_refined_contact_eq p hv hContact C P,
    ← contactRefinedGeneralReference_FG_sub_noise p hv hContact n]
  exact sub_le_sub_right hUpper _


end GaussianZ.RawV11Bridge

#print axioms GaussianZ.RawV11Bridge.rawPriced_eq_refinedTrialF_sub_noise
#print axioms GaussianZ.RawV11Bridge.rawPriced_refined_contact_eq
#print axioms GaussianZ.RawV11Bridge.rawPriced_refined_contact_le_of_trialUpper
