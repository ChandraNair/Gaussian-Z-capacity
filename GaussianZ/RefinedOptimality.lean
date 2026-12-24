import GaussianZ.RefinedPricedDeficit
import GaussianZ.RefinedRawPhysical

/-!
# Centered-trial and Gaussian optimality for a primed contact

The divergence integration and Gaussian-dual argument are unconditional. The
only input is the actual statewise comparison, isolated as
`ActualLocalComparison` so that this file does not silently replace it by the
old receiver certificate, width, margin, or contact hypothesis.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

namespace GaussianZ.V11

variable {n : ℕ} {U : Type} [MeasurableSpace U]

namespace RefinedGeneralReference

/-- The actual fixed-state comparison needed by the priced-deficit identity.
This is a proposition about original trial output data, not a receiver or
scalar-certificate hypothesis. -/
def ActualLocalComparison (G : RefinedGeneralReference) : Prop :=
  ∀ {n : ℕ} {U : Type} [MeasurableSpace U]
    (trial : Trial n U) (u : U), Centered trial →
    HasFiniteSecondMoment (trial.P_Y1_given_U u) →
    HasFiniteSecondMoment (trial.P_T_given_U G.N₂ u) →
    HasFiniteSecondMoment (trial.P_Y2_given_U G.N₂ u) →
    HasFiniteDifferentialEntropy (trial.P_Y1_given_U u) →
    HasFiniteDifferentialEntropy (trial.P_T_given_U G.N₂ u) →
    HasFiniteDifferentialEntropy (trial.P_Y2_given_U G.N₂ u) →
    mean (trial.P_Y1_given_U u) = mean (trial.P_X1_given_U u) →
    mean (trial.P_T_given_U G.N₂ u) = mean (trial.P_X1_given_U u) →
    mean (trial.P_Y2_given_U G.N₂ u) = mean (trial.P_X1_given_U u) →
    G.β * G.D_T trial u ≤ G.D₁ trial u + (G.β - 1) * G.D₂ trial u

/-- The weighted local comparison integrates over every centered trial's
standard-Borel auxiliary. All output moment, entropy and mean obligations are
obtained from the trial itself. -/
theorem centered_trialUpper_of_actualLocalComparison (G : RefinedGeneralReference)
    (hLocal : ActualLocalComparison G) (t : Trial n U) (hc : Centered t) :
    G.trialF t ≤ G.FG n := by
  obtain ⟨hOut, _, hD₁, hDT, hD₂, hdiv⟩ := G.part1 t hc
  have hpoint : ∀ᵐ u ∂t.P_U,
      G.β * G.D_T t u ≤ G.D₁ t u + (G.β - 1) * G.D₂ t u := by
    filter_upwards [t.finiteMoment_Y1_given_U_ae,
      t.finiteMoment_T_given_U_ae G.N₂, t.finiteMoment_Y2_given_U_ae G.N₂,
      hOut.2.2.1.1, hOut.2.2.2.1, hOut.2.1.1,
      t.conditional_output_means hc G.N₂] with u hM₁ hMT hM₂ hE₁ hET hE₂ hMean
    exact hLocal t u hc hM₁ hMT hM₂ hE₁ hET hE₂
      hMean.1 hMean.2.1 hMean.2.2
  have havg := Algebra.averaged_weighted_divergence_le t.P_U G.β
    (G.D₁ t) (G.D_T t) (G.D₂ t) hD₁ hDT hD₂ hpoint
  exact Algebra.priced_objective_le (G.trialF t) (G.FG n) G.β
    (G.D₂₀ t) (∫ u, G.D₁ t u ∂t.P_U) (∫ u, G.D_T t u ∂t.P_U)
    (∫ u, G.D₂ t u ∂t.P_U) hdiv ENNReal.toReal_nonneg havg

/-- Centering only increases the priced objective, so the actual local
comparison bounds every finite-power trial, centered or not. -/
theorem trialUpper_of_actualLocalComparison (G : RefinedGeneralReference)
    (hLocal : ActualLocalComparison G) (t : Trial n U) : G.trialF t ≤ G.FG n := by
  have hOut := Smoothing.trial_outputsFinite t G.N₂ G.N₂_pos
  have hcenter : G.trialF t ≤ G.trialF t.centeredTrial :=
    t.F_le_centeredTrial G.β G.N₂ G.lambda₁ G.lambda₂
      G.lambda₁_pos.le G.lambda₂_pos.le hOut
  exact hcenter.trans (G.centered_trialUpper_of_actualLocalComparison hLocal
    t.centeredTrial t.centeredTrial_centered)

/-- Equality of the unrestricted and Gaussian duals at a primed contact. -/
def GaussianOptimality (G : RefinedGeneralReference) (n : ℕ) : Prop :=
  D n G.β G.N₂ G.lambda₁ G.lambda₂ = G.FG n ∧
    D_G n G.β G.N₂ G.lambda₁ G.lambda₂ = G.FG n

/-- Generalized Gaussian optimality at every blocklength. The Gaussian member
is the actual superposition trial at the contact powers; the reverse inclusion
uses the verified vector Gaussian entropy formula. -/
theorem gaussianOptimality_of_actualLocalComparison (G : RefinedGeneralReference)
    (hLocal : ActualLocalComparison G) (n : ℕ) : G.GaussianOptimality n := by
  have hmem : G.FG n ∈ gaussianValues n G.β G.N₂ G.lambda₁ G.lambda₂ := by
    exact ⟨G.P₁, G.P₂, G.P₁P_star,
      ⟨G.P₁_pos.le, G.P₂_pos.le, G.private_nonneg, G.private_le⟩, rfl⟩
  have hupper : ∀ x ∈ trialValues n G.β G.N₂ G.lambda₁ G.lambda₂, x ≤ G.FG n := by
    intro x hx
    obtain ⟨U, mU, trial, rfl⟩ := hx
    exact G.trialUpper_of_actualLocalComparison hLocal trial
  exact Algebra.dual_eq_of_maximum _ _ _ hmem
    (gaussianValues_subset_trialValues_of_entropyFormula n (gaussianEntropyFormula n)
      G.β G.N₂ G.lambda₁ G.lambda₂ G.N₂_pos) hupper

/-- The actual fixed-state comparison at every refined reference. This is
the single analytic output to be supplied by the arbitrary-width replica
assembly; it contains no physical-contact or codebook quantifier. -/
def UniversalActualLocalComparison : Prop :=
  ∀ G : RefinedGeneralReference, ActualLocalComparison G

/-- The exact universal centered-trial shape consumed by the raw and
operational integration layers. -/
theorem universal_centered_trialUpper_of_actualLocalComparison
    (hLocal : UniversalActualLocalComparison) :
    ∀ (G : RefinedGeneralReference) (n : ℕ) {U : Type} [MeasurableSpace U]
      (t : Trial n U), Centered t → G.trialF t ≤ G.FG n := by
  intro G n U _ t hc
  exact G.centered_trialUpper_of_actualLocalComparison (hLocal G) t hc

/-- Universal arbitrary-trial form of the same comparison. -/
theorem universal_trialUpper_of_actualLocalComparison
    (hLocal : UniversalActualLocalComparison) :
    ∀ (G : RefinedGeneralReference) {n : ℕ} {U : Type} [MeasurableSpace U]
      (t : Trial n U), G.trialF t ≤ G.FG n := by
  intro G n U _ t
  exact G.trialUpper_of_actualLocalComparison (hLocal G) t

end RefinedGeneralReference
end GaussianZ.V11

#print axioms GaussianZ.V11.RefinedGeneralReference.centered_trialUpper_of_actualLocalComparison
#print axioms GaussianZ.V11.RefinedGeneralReference.trialUpper_of_actualLocalComparison
#print axioms GaussianZ.V11.RefinedGeneralReference.gaussianOptimality_of_actualLocalComparison
#print axioms GaussianZ.V11.RefinedGeneralReference.universal_centered_trialUpper_of_actualLocalComparison
#print axioms GaussianZ.V11.RefinedGeneralReference.universal_trialUpper_of_actualLocalComparison

namespace GaussianZ.RawV11Bridge

open GaussianZ GaussianZ.V11 GaussianZ.FiniteCode
open GaussianZ.OperationalGeometry

/-- Direct raw priced physical-code consequence of the actual statewise
comparison.  No intermediate code-specific optimality premise occurs. -/
theorem rawPriced_refined_contact_le_of_actualLocalComparison {n : ℕ}
    (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hContact : PrimedContact p v)
    (C : FiniteCode.FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a)
    (hLocal : V11.RefinedGeneralReference.UniversalActualLocalComparison) :
    GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
        (fun ω ↦ p.a⁻¹ • C.X₂ ω) (fun ω ↦ p.a⁻¹ • C.Y₂ ω)
        (GaussianZ.Region.contactBeta p v) -
      contactLambda₁ p * C.power₁ - contactLambda₂ p v *
        GaussianZ.WeightedInformation.blockPower C.law (fun ω ↦ p.a⁻¹ • C.X₂ ω) ≤
      (n : ℝ) * (GaussianZ.Region.weightedValue
          (GaussianZ.Region.contactBeta p v) (GaussianZ.Region.gaussianPoint p v) -
        contactLambda₁ p * p.P₁ - contactLambda₂ p v * equivalentPower p) := by
  let G := contactRefinedGeneralReference p hv hContact
  apply rawPriced_refined_contact_le_of_trialUpper p hv hContact C P
  exact G.trialUpper_of_actualLocalComparison (hLocal G) (codeTrial p.a C)

end GaussianZ.RawV11Bridge

#print axioms GaussianZ.RawV11Bridge.rawPriced_refined_contact_le_of_actualLocalComparison

namespace GaussianZ.RawV11Bridge

open GaussianZ GaussianZ.V11 GaussianZ.FiniteCode
open GaussianZ.OperationalGeometry

/-- Sato primed feasibility plus the actual local comparison gives the full
raw priced dual, with propagation to every smaller private power. -/
theorem rawPricedContactDual_of_satoPrimed_of_actualLocalComparison
    (p : GaussianZ.Region.Params) (hSato : PrimedContact p p.P₁)
    (hLocal : V11.RefinedGeneralReference.UniversalActualLocalComparison) :
    GaussianZ.OperationalGeometry.RawPricedContactDual p := by
  intro v hv n C P _hn
  exact rawPriced_refined_contact_le_of_actualLocalComparison p hv
    (primedContact_of_sato_feasible p hv hSato) C P hLocal

/-- Expected-power raw block dual obtained from the same priced bound. -/
theorem rawContactBlockDual_of_satoPrimed_of_actualLocalComparison
    (p : GaussianZ.Region.Params) (hSato : PrimedContact p p.P₁)
    (hLocal : V11.RefinedGeneralReference.UniversalActualLocalComparison) :
    GaussianZ.OperationalGeometry.RawContactBlockDual p :=
  GaussianZ.OperationalGeometry.rawContactBlockDual_of_priced p
    (rawPricedContactDual_of_satoPrimed_of_actualLocalComparison p hSato hLocal)

end GaussianZ.RawV11Bridge

#print axioms GaussianZ.RawV11Bridge.rawPricedContactDual_of_satoPrimed_of_actualLocalComparison
#print axioms GaussianZ.RawV11Bridge.rawContactBlockDual_of_satoPrimed_of_actualLocalComparison
