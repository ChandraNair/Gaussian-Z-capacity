import GaussianZ.GeneralReference
import GaussianZ.RawTrialBridge

/-!
# Physical contacts for `GeneralReference`

This is the enlarged-contact counterpart of `RawV11Bridge.contactReference`.
It preserves the traditional physical parameters, Costa normalization, total
power prices, and Gaussian support value.  It proves no raw priced dual: the
last raw-code equality isolates precisely where a later analytic block upper
bound must be supplied.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace GaussianZ.RawV11Bridge

open GaussianZ GaussianZ.V11 GaussianZ.FiniteCode
open GaussianZ.V11.ExactBoundaryPhysical
open GaussianZ.OperationalGeometry

/-- Complete optimized-width feasibility at a physical contact. -/
def EnlargedContact (p : GaussianZ.Region.Params) (v : ℝ) : Prop :=
  V11.OptimizedComparison.NewRegion (1 + v) (N p.a) (Q p.a p.P₂)

/-- Generalized reference attached to an actual physical contact. -/
def contactGeneralReference (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : EnlargedContact p v) : V11.GeneralReference where
  P₁ := p.P₁
  P₂ := Q p.a p.P₂
  N₂ := N p.a
  P₁P_star := v
  P₁_pos := p.hP₁
  P₂_pos := Q_pos p.a p.P₂ p.ha p.hP₂
  N₂_pos := N_pos p.a p.ha p.ha_one
  private_nonneg := hv.1
  private_le := hv.2
  contact := hContact

lemma contactGeneralReference_a (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : EnlargedContact p v) :
    (contactGeneralReference p hv hContact).a = 1 + v := rfl

lemma contactGeneralReference_beta (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : EnlargedContact p v) :
    (contactGeneralReference p hv hContact).β = GaussianZ.Region.contactBeta p v := by
  change V11.Parameters.betaOfPrivatePower (N p.a) (Q p.a p.P₂) v = _
  rw [betaOfPrivatePower_eq_note p.a p.P₂ v p.ha p.hP₂ hv.1]
  rfl

lemma contactGeneralReference_one_plus_N (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : EnlargedContact p v) :
    1 + (contactGeneralReference p hv hContact).N₂ = (p.a⁻¹) ^ 2 := by
  change 1 + N p.a = (p.a⁻¹) ^ 2
  unfold N
  rw [inv_pow]
  ring

lemma contactGeneralReference_V (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : EnlargedContact p v) :
    (contactGeneralReference p hv hContact).V =
      p.P₁ + (p.a⁻¹) ^ 2 + equivalentPower p := by
  have hN := contactGeneralReference_one_plus_N p hv hContact
  change p.P₁ + 1 + N p.a + Q p.a p.P₂ = _
  change 1 + N p.a = (p.a⁻¹) ^ 2 at hN
  unfold equivalentPower GaussianZ.WeightedInformation.normalizedPower Q
  nlinarith

lemma contactGeneralReference_lambda1 (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : EnlargedContact p v) :
    (contactGeneralReference p hv hContact).lambda₁ = contactLambda₁ p := by
  have hV := contactGeneralReference_V p hv hContact
  unfold V11.GeneralReference.lambda₁ contactLambda₁
  rw [hV]

lemma contactGeneralReference_C (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : EnlargedContact p v) :
    (contactGeneralReference p hv hContact).C =
      v + (p.a⁻¹) ^ 2 + equivalentPower p := by
  have hN := contactGeneralReference_one_plus_N p hv hContact
  change 1 + v + N p.a + Q p.a p.P₂ = _
  change 1 + N p.a = (p.a⁻¹) ^ 2 at hN
  unfold equivalentPower GaussianZ.WeightedInformation.normalizedPower Q
  nlinarith

lemma contactGeneralReference_lambda2 (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : EnlargedContact p v) :
    (contactGeneralReference p hv hContact).lambda₂ = contactLambda₂ p v := by
  let G := contactGeneralReference p hv hContact
  have hβ := contactGeneralReference_beta p hv hContact
  have hC := contactGeneralReference_C p hv hContact
  have hL1 := contactGeneralReference_lambda1 p hv hContact
  have hV : 1 / G.V = 2 * G.lambda₁ := by
    unfold V11.GeneralReference.lambda₁
    ring
  change (1 / G.V + (G.β - 1) / G.C) / 2 = contactLambda₂ p v
  unfold contactLambda₂
  rw [← hL1, ← hβ, ← hC, hV]
  ring

/-- The traditional physical formulation of the same full enlarged test.
There is no old exact threshold on either side. -/
lemma enlargedContact_iff_traditional (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : 0 ≤ v) :
    EnlargedContact p v ↔
      (p.a ^ 2 * (1 + v) ≤ p.P₂ ∧
        8 * Real.sqrt (p.a ^ 2 * (1 + v) * p.P₂) ≤
          1 + p.a ^ 2 * v + p.P₂ -
            4 * (1 - p.a ^ 2) * (1 - 1 / GaussianZ.Region.contactBeta p v)) := by
  have h := GaussianZ.NewContact.ParameterAudit.contact_test_traditional_iff
    p.a v p.P₂ p.ha hv p.hP₂
  dsimp only at h
  have hN : N p.a = 1 / p.a ^ 2 - 1 := by
    unfold N
    rw [one_div]
  constructor
  · rintro ⟨hAQ, hm⟩
    apply h.mp
    refine ⟨hAQ, ?_⟩
    have hm' : 8 * Real.sqrt ((1 + v) * Q p.a p.P₂) ≤
        (1 + v) + N p.a + Q p.a p.P₂ - 4 * N p.a *
          (1 - V11.ExactBoundary.theta (1 + v) (N p.a) (Q p.a p.P₂)) := by
      simpa only [OptimizedComparison.margin, OptimizedComparison.delta, sub_nonneg] using hm
    rw [hN] at hm'
    exact hm'
  · intro ht
    have hn := h.mpr ht
    rcases hn with ⟨hAQ, hm⟩
    refine ⟨hAQ, ?_⟩
    have hm' : 8 * Real.sqrt ((1 + v) * Q p.a p.P₂) ≤
        (1 + v) + N p.a + Q p.a p.P₂ - 4 * N p.a *
          (1 - V11.ExactBoundary.theta (1 + v) (N p.a) (Q p.a p.P₂)) := by
      rw [hN]
      exact hm
    simpa only [OptimizedComparison.margin, OptimizedComparison.delta, sub_nonneg] using hm'

/-- Raw-conversion compatibility: the newly constructed reference and the
legacy one have identical parameters whenever the legacy exact premise is
also available. -/
lemma contactGeneralReference_eq_ofReference (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : EnlargedContact p v)
    (hExact : physicalThreshold p.a p.P₁ ≤ p.P₂) :
    contactGeneralReference p hv hContact =
      V11.GeneralReference.ofReference (contactReference p hv hExact) := by
  cases p
  simp only [contactGeneralReference, contactReference, V11.GeneralReference.ofReference]

/-- Gaussian support with the generalized contact weight, derived directly
from the Gaussian point rather than from the legacy reference. -/
lemma gs_general_support_eq_public (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : EnlargedContact p v) :
    V11.ExactBoundaryEnvelope.GS_support p.P₁ (N p.a) (Q p.a p.P₂) v
        (contactGeneralReference p hv hContact).β =
      GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p v)
        (GaussianZ.Region.gaussianPoint p v) := by
  have hp := gs_point_eq_public p hv.1
  have hβ := contactGeneralReference_beta p hv hContact
  unfold V11.ExactBoundaryEnvelope.GS_support V11.ExactBoundaryEnvelope.weightedRate
    GaussianZ.Region.weightedValue
  rw [hp, hβ]

/-- The physical Gaussian support value is unchanged by enlarging the parameter
interface.  The proof uses only the explicit Gaussian objective. -/
lemma contactGeneralReference_FG_sub_noise (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : EnlargedContact p v) (n : ℕ) :
    (contactGeneralReference p hv hContact).FG n - V11.gaussianEntropy n 1 =
      (n : ℝ) * (GaussianZ.Region.weightedValue
          (GaussianZ.Region.contactBeta p v) (GaussianZ.Region.gaussianPoint p v) -
        contactLambda₁ p * p.P₁ - contactLambda₂ p v * equivalentPower p) := by
  let G := contactGeneralReference p hv hContact
  have hnorm := V11.ExactBoundaryEnvelope.gaussian_obj_eq_support n
    G.P₁ G.N₂ G.P₂ G.P₁P_star G.β G.lambda₁ G.lambda₂
    G.P₁_pos.le G.N₂_pos.le G.P₂_pos.le G.private_nonneg
  change G.FG n + G.lambda₁ * (n : ℝ) * p.P₁ +
    G.lambda₂ * (n : ℝ) * equivalentPower p - V11.gaussianEntropy n 1 =
      (n : ℝ) * V11.ExactBoundaryEnvelope.GS_support p.P₁ (N p.a) (Q p.a p.P₂) v
        G.β at hnorm
  rw [gs_general_support_eq_public p hv hContact,
    contactGeneralReference_lambda1 p hv hContact,
    contactGeneralReference_lambda2 p hv hContact] at hnorm
  change G.FG n - V11.gaussianEntropy n 1 = _
  linear_combination hnorm

/-- Same raw physical-code conversion as the legacy bridge, now parameterized
by `GeneralReference`.  This is an equality on each actual finite code. -/
lemma rawPriced_eq_generalTrialF_sub_noise {n : ℕ} (G : V11.GeneralReference)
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
  unfold V11.GeneralReference.trialF V11.F
  rw [codeTrial_conditionalEntropy_Y2, codeTrial_conditionalEntropy_Y1,
    codeTrial_conditionalEntropy_T, codeTrial_secondMoment_one,
    codeTrial_secondMoment_two]
  rw [hI1, hI2]
  ring

/-- The raw conversion and Gaussian value combine at a physical enlarged
contact.  Supplying an upper bound for `G.trialF (codeTrial ...)` is precisely
the analytic input still needed to obtain a raw priced block inequality. -/
lemma rawPriced_general_contact_eq {n : ℕ} (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : EnlargedContact p v)
    (C : FiniteCode.FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a) :
    GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
        (fun ω ↦ p.a⁻¹ • C.X₂ ω) (fun ω ↦ p.a⁻¹ • C.Y₂ ω)
        (GaussianZ.Region.contactBeta p v) -
      contactLambda₁ p * C.power₁ - contactLambda₂ p v *
        GaussianZ.WeightedInformation.blockPower C.law (fun ω ↦ p.a⁻¹ • C.X₂ ω) =
      (contactGeneralReference p hv hContact).trialF (codeTrial p.a C) -
        V11.gaussianEntropy n 1 := by
  let G := contactGeneralReference p hv hContact
  have hConvert := rawPriced_eq_generalTrialF_sub_noise G C P p.ha.ne'
    (contactGeneralReference_one_plus_N p hv hContact)
    (show 0 ≤ G.β from G.beta_ge_one.trans' zero_le_one)
  rw [contactGeneralReference_beta p hv hContact,
    contactGeneralReference_lambda1 p hv hContact,
    contactGeneralReference_lambda2 p hv hContact] at hConvert
  exact hConvert

/-- Conditional per-code comparison.  The single argument `hUpper` is the
remaining finite-block analytic input; this theorem does not manufacture it
from the scalar contact test. -/
lemma rawPriced_general_contact_le_of_trialUpper {n : ℕ}
    (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : EnlargedContact p v)
    (C : FiniteCode.FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a)
    (hUpper : (contactGeneralReference p hv hContact).trialF (codeTrial p.a C) ≤
      (contactGeneralReference p hv hContact).FG n) :
    GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
        (fun ω ↦ p.a⁻¹ • C.X₂ ω) (fun ω ↦ p.a⁻¹ • C.Y₂ ω)
        (GaussianZ.Region.contactBeta p v) -
      contactLambda₁ p * C.power₁ - contactLambda₂ p v *
        GaussianZ.WeightedInformation.blockPower C.law (fun ω ↦ p.a⁻¹ • C.X₂ ω) ≤
      (n : ℝ) * (GaussianZ.Region.weightedValue
          (GaussianZ.Region.contactBeta p v) (GaussianZ.Region.gaussianPoint p v) -
        contactLambda₁ p * p.P₁ - contactLambda₂ p v * equivalentPower p) := by
  rw [rawPriced_general_contact_eq p hv hContact C P,
    ← contactGeneralReference_FG_sub_noise p hv hContact n]
  exact sub_le_sub_right hUpper _

end GaussianZ.RawV11Bridge

#print axioms GaussianZ.RawV11Bridge.contactGeneralReference
#print axioms GaussianZ.RawV11Bridge.enlargedContact_iff_traditional
#print axioms GaussianZ.RawV11Bridge.contactGeneralReference_FG_sub_noise
#print axioms GaussianZ.RawV11Bridge.rawPriced_eq_generalTrialF_sub_noise
#print axioms GaussianZ.RawV11Bridge.rawPriced_general_contact_eq
#print axioms GaussianZ.RawV11Bridge.rawPriced_general_contact_le_of_trialUpper
