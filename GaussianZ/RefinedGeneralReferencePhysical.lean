import GaussianZ.RefinedGeneralReference
import GaussianZ.GeneralReferencePhysical
import GaussianZ.EnlargedStrictWitness

/-!
# Physical contacts for the arbitrary-width/primed reference
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace GaussianZ.RawV11Bridge

open GaussianZ GaussianZ.V11 GaussianZ.FiniteCode
open GaussianZ.V11.ExactBoundaryPhysical
open GaussianZ.OperationalGeometry
open GaussianZ.EnlargedCapacity.PowerCondition

/-- The primed power condition at a physical private-power contact. -/
def PrimedContact (p : GaussianZ.Region.Params) (v : ℝ) : Prop :=
  PrimedPowerCondition (1 + v) (N p.a) (Q p.a p.P₂)

/-- Arbitrary-width reference attached to a primed physical contact. -/
def contactRefinedGeneralReference (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : PrimedContact p v) : V11.RefinedGeneralReference where
  P₁ := p.P₁
  P₂ := Q p.a p.P₂
  N₂ := N p.a
  P₁P_star := v
  P₁_pos := p.hP₁
  P₂_pos := Q_pos p.a p.P₂ p.ha p.hP₂
  N₂_pos := N_pos p.a p.ha p.ha_one
  private_nonneg := hv.1
  private_le := hv.2
  certificate := V11.EnlargedCapacity.ScalarCertificate.ofPrimedPowerCondition
    (1 + v) (N p.a) (Q p.a p.P₂)
    (by linarith [hv.1]) (N_pos p.a p.ha p.ha_one)
    (Q_pos p.a p.P₂ p.ha p.hP₂) hContact

lemma contactRefinedGeneralReference_a (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : PrimedContact p v) :
    (contactRefinedGeneralReference p hv hContact).a = 1 + v := rfl

lemma contactRefinedGeneralReference_beta (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : PrimedContact p v) :
    (contactRefinedGeneralReference p hv hContact).β = GaussianZ.Region.contactBeta p v := by
  change V11.Parameters.betaOfPrivatePower (N p.a) (Q p.a p.P₂) v = _
  rw [betaOfPrivatePower_eq_note p.a p.P₂ v p.ha p.hP₂ hv.1]
  rfl

lemma contactRefinedGeneralReference_one_plus_N (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : PrimedContact p v) :
    1 + (contactRefinedGeneralReference p hv hContact).N₂ = (p.a⁻¹) ^ 2 := by
  change 1 + N p.a = (p.a⁻¹) ^ 2
  unfold N
  rw [inv_pow]
  ring

lemma contactRefinedGeneralReference_V (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : PrimedContact p v) :
    (contactRefinedGeneralReference p hv hContact).V =
      p.P₁ + (p.a⁻¹) ^ 2 + equivalentPower p := by
  have hN := contactRefinedGeneralReference_one_plus_N p hv hContact
  change p.P₁ + 1 + N p.a + Q p.a p.P₂ = _
  change 1 + N p.a = (p.a⁻¹) ^ 2 at hN
  unfold equivalentPower GaussianZ.WeightedInformation.normalizedPower Q
  nlinarith

lemma contactRefinedGeneralReference_lambda1 (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : PrimedContact p v) :
    (contactRefinedGeneralReference p hv hContact).lambda₁ = contactLambda₁ p := by
  have hV := contactRefinedGeneralReference_V p hv hContact
  unfold V11.RefinedGeneralReference.lambda₁ contactLambda₁
  rw [hV]

lemma contactRefinedGeneralReference_C (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : PrimedContact p v) :
    (contactRefinedGeneralReference p hv hContact).C =
      v + (p.a⁻¹) ^ 2 + equivalentPower p := by
  have hN := contactRefinedGeneralReference_one_plus_N p hv hContact
  change 1 + v + N p.a + Q p.a p.P₂ = _
  change 1 + N p.a = (p.a⁻¹) ^ 2 at hN
  unfold equivalentPower GaussianZ.WeightedInformation.normalizedPower Q
  nlinarith

lemma contactRefinedGeneralReference_lambda2 (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : PrimedContact p v) :
    (contactRefinedGeneralReference p hv hContact).lambda₂ = contactLambda₂ p v := by
  let G := contactRefinedGeneralReference p hv hContact
  have hβ := contactRefinedGeneralReference_beta p hv hContact
  have hC := contactRefinedGeneralReference_C p hv hContact
  have hL1 := contactRefinedGeneralReference_lambda1 p hv hContact
  have hV : 1 / G.V = 2 * G.lambda₁ := by
    unfold V11.RefinedGeneralReference.lambda₁
    ring
  change (1 / G.V + (G.β - 1) / G.C) / 2 = contactLambda₂ p v
  unfold contactLambda₂
  rw [← hL1, ← hβ, ← hC, hV]
  ring

/-- The primed condition propagates from Sato to every smaller private power. -/
theorem primedContact_of_sato_feasible (p : GaussianZ.Region.Params)
    {v : ℝ} (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hSato : PrimedContact p p.P₁) : PrimedContact p v := by
  exact primed_propagate_privatePower (by linarith [hv.2]) hSato

/-- The physical power line (6′) is exactly the Sato form of (4′). -/
theorem primedContact_sato_iff_powerLine (p : GaussianZ.Region.Params) :
    PrimedContact p p.P₁ ↔
      GaussianZ.Improvement.StrictEnlargement.enlargedPowerLine p.a p.P₁ p.P₂ := by
  have ha2 : 0 < p.a ^ 2 := sq_pos_of_pos p.ha
  change min (28 * (1 + p.P₁) + 5 * N p.a) (54 * (1 + p.P₁) + 3 * N p.a) ≤
      Q p.a p.P₂ ↔
    min (5 + 23 * p.a ^ 2 + 28 * p.a ^ 2 * p.P₁)
      (3 + 51 * p.a ^ 2 + 54 * p.a ^ 2 * p.P₁) ≤ p.P₂
  unfold N Q
  rw [min_le_iff, min_le_iff]
  apply or_congr <;>
    constructor <;> intro h
  · have h' := (le_div_iff₀ ha2).mp h
    convert h' using 1
    field_simp [p.ha.ne']
    ring
  · apply (le_div_iff₀ ha2).mpr
    convert h using 1
    field_simp [p.ha.ne']
    ring
  · have h' := (le_div_iff₀ ha2).mp h
    convert h' using 1
    field_simp [p.ha.ne']
    ring
  · apply (le_div_iff₀ ha2).mpr
    convert h using 1
    field_simp [p.ha.ne']
    ring

/-- Gaussian support with the refined contact weight. -/
lemma gs_refined_support_eq_public (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : PrimedContact p v) :
    V11.ExactBoundaryEnvelope.GS_support p.P₁ (N p.a) (Q p.a p.P₂) v
        (contactRefinedGeneralReference p hv hContact).β =
      GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p v)
        (GaussianZ.Region.gaussianPoint p v) := by
  have hp := gs_point_eq_public p hv.1
  have hβ := contactRefinedGeneralReference_beta p hv hContact
  unfold V11.ExactBoundaryEnvelope.GS_support V11.ExactBoundaryEnvelope.weightedRate
    GaussianZ.Region.weightedValue
  rw [hp, hβ]

/-- The physical Gaussian support value is independent of the proof certificate. -/
lemma contactRefinedGeneralReference_FG_sub_noise (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : PrimedContact p v) (n : ℕ) :
    (contactRefinedGeneralReference p hv hContact).FG n - V11.gaussianEntropy n 1 =
      (n : ℝ) * (GaussianZ.Region.weightedValue
          (GaussianZ.Region.contactBeta p v) (GaussianZ.Region.gaussianPoint p v) -
        contactLambda₁ p * p.P₁ - contactLambda₂ p v * equivalentPower p) := by
  let G := contactRefinedGeneralReference p hv hContact
  have hnorm := V11.ExactBoundaryEnvelope.gaussian_obj_eq_support n
    G.P₁ G.N₂ G.P₂ G.P₁P_star G.β G.lambda₁ G.lambda₂
    G.P₁_pos.le G.N₂_pos.le G.P₂_pos.le G.private_nonneg
  change G.FG n + G.lambda₁ * (n : ℝ) * p.P₁ +
    G.lambda₂ * (n : ℝ) * equivalentPower p - V11.gaussianEntropy n 1 =
      (n : ℝ) * V11.ExactBoundaryEnvelope.GS_support p.P₁ (N p.a) (Q p.a p.P₂) v
        G.β at hnorm
  rw [gs_refined_support_eq_public p hv hContact,
    contactRefinedGeneralReference_lambda1 p hv hContact,
    contactRefinedGeneralReference_lambda2 p hv hContact] at hnorm
  change G.FG n - V11.gaussianEntropy n 1 = _
  linear_combination hnorm

end GaussianZ.RawV11Bridge

#print axioms GaussianZ.RawV11Bridge.contactRefinedGeneralReference
#print axioms GaussianZ.RawV11Bridge.primedContact_of_sato_feasible
#print axioms GaussianZ.RawV11Bridge.primedContact_sato_iff_powerLine
#print axioms GaussianZ.RawV11Bridge.contactRefinedGeneralReference_FG_sub_noise
