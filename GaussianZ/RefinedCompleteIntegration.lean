import GaussianZ.RefinedActualComparison
import GaussianZ.RefinedOptimality
import GaussianZ.RefinedRawPhysicalComplete
import GaussianZ.RefinedOperational

/-!
# Completed operational composition for the primed Gaussian--Z enlargement

The actual statewise comparison discharges centered-trial optimality.  This
file then specializes the already checked raw and operational wrappers.  The
strict-witness conclusions have no analytic premise and do not use the old
power line, old contact margin, or old replica-width certificate.
-/

noncomputable section

namespace GaussianZ.PrimedIntegration

open GaussianZ GaussianZ.V11
open GaussianZ.OperationalGeometry
open GaussianZ.RawV11Bridge
open GaussianZ.Region

/-- The operational wrapper's universal centered-trial premise, discharged by
actual original reproduction/output data. -/
theorem universalOperationalCenteredTrialUpper :
    UniversalRefinedCenteredTrialUpper := by
  intro G n U _ trial hcenter
  exact RefinedGeneralReference.universal_centered_trialUpper_of_actualLocalComparison
    universalActualLocalComparison G n trial hcenter

/-- Refined centered-trial optimality, with no separate local-comparison or
joint-KL premise. -/
theorem centered_trialUpper_actual {n : ℕ} {U : Type} [MeasurableSpace U]
    (G : RefinedGeneralReference) (trial : Trial n U) (hc : Centered trial) :
    G.trialF trial ≤ G.FG n :=
  G.centered_trialUpper_of_actualLocalComparison
    (universalActualLocalComparison G) trial hc

/-- Refined Gaussian optimality at every blocklength. -/
theorem gaussianOptimality_actual (G : RefinedGeneralReference) (n : ℕ) :
    G.GaussianOptimality n :=
  G.gaussianOptimality_of_actualLocalComparison (universalActualLocalComparison G) n

/-- Full operational region from Sato primed feasibility. -/
theorem operational_full_region_of_sato_primed_actual
    (p : Region.Params) (hSato : PrimedContact p p.P₁) :
    OperationalRegion p = Region.gaussianSuperpositionRegion p :=
  operational_full_region_of_sato_primed p hSato universalOperationalCenteredTrialUpper

/-- Full operational region directly from the displayed physical power line
(6′), using its exact conversion to Sato (4′). -/
theorem operational_full_region_of_primedPowerLine_actual
    (p : Region.Params)
    (hLine : GaussianZ.Improvement.StrictEnlargement.enlargedPowerLine p.a p.P₁ p.P₂) :
    OperationalRegion p = Region.gaussianSuperpositionRegion p :=
  operational_full_region_of_primedPowerLine p hLine universalOperationalCenteredTrialUpper

/-- Every operational weighted-contact upper bound from Sato primed
feasibility. -/
theorem operational_weightedContactUpper_of_sato_primed_actual
    (p : Region.Params) (hSato : PrimedContact p p.P₁) :
    Region.WeightedContactUpper operationalModel p :=
  operational_weightedContactUpper_of_sato_primed p hSato
    universalOperationalCenteredTrialUpper

/-- Exact attained weighted support throughout the contact multiplier range. -/
theorem operational_contactRange_support_of_sato_primed_actual
    (p : Region.Params) (hSato : PrimedContact p p.P₁)
    {lambda : ℝ} (hlow : Region.contactBeta p p.P₁ ≤ lambda)
    (hhigh : lambda ≤ Region.contactBeta p 0) :
    ∃ v ∈ Region.privatePowerInterval p,
      IsGreatest (Region.weightedValue lambda '' OperationalRegion p)
        (Region.weightedValue lambda (Region.gaussianPoint p v)) :=
  operational_contactRange_support_of_sato_primed p hSato
    universalOperationalCenteredTrialUpper hlow hhigh

/-- Exact attained support on the Sato-facing closed ray, including zero. -/
theorem operational_sato_support_of_sato_primed_actual
    (p : Region.Params) (hSato : PrimedContact p p.P₁)
    {lambda : ℝ} (hlambda0 : 0 ≤ lambda)
    (hlambda : lambda ≤ Region.contactBeta p p.P₁) :
    IsGreatest (Region.weightedValue lambda '' OperationalRegion p)
      (Region.weightedValue lambda (Region.satoPoint p)) :=
  operational_sato_support_of_sato_primed p hSato
    universalOperationalCenteredTrialUpper hlambda0 hlambda

/-- Every nonnegative weighted operational objective has an attained maximum
under Sato primed feasibility. -/
theorem operational_weightedSupport_of_sato_primed_actual
    (p : Region.Params) (hSato : PrimedContact p p.P₁)
    {lambda : ℝ} (hlambda0 : 0 ≤ lambda) :
    ∃ y ∈ OperationalRegion p,
      IsGreatest (Region.weightedValue lambda '' OperationalRegion p)
        (Region.weightedValue lambda y) :=
  operational_weightedSupport_of_sato_primed p hSato
    universalOperationalCenteredTrialUpper hlambda0

/-- Full-region conclusion at the strict-enlargement physical witness, with no
remaining analytic premise.  The other conjuncts record that this point
satisfies neither the old sufficient power line nor the old complete
condition. -/
theorem operational_full_region_strict_enlargement_witness_actual :
    OperationalRegion strictParams = Region.gaussianSuperpositionRegion strictParams ∧
      ¬ GaussianZ.Improvement.StrictEnlargement.oldPowerLine
        strictParams.a strictParams.P₁ strictParams.P₂ ∧
      ¬ GaussianZ.Improvement.StrictEnlargement.oldCompleteCondition
        (GaussianZ.Improvement.StrictEnlargement.channelA strictParams.P₁)
        (GaussianZ.Improvement.StrictEnlargement.channelN strictParams.a)
        (GaussianZ.Improvement.StrictEnlargement.channelQ strictParams.a strictParams.P₂) :=
  operational_full_region_strict_enlargement_witness_with_oldComplete
    universalOperationalCenteredTrialUpper

/-- All weighted-contact cuts at the same strict-enlargement witness. -/
theorem operational_weightedContactUpper_strict_enlargement_witness_actual :
    Region.WeightedContactUpper operationalModel strictParams :=
  operational_weightedContactUpper_of_sato_primed_actual strictParams strictParams_sato_primed

/-- Attained nonnegative weighted support at the strict-enlargement witness,
with no residual optimality premise. -/
theorem operational_weightedSupport_strict_enlargement_witness_actual
    {lambda : ℝ} (hlambda0 : 0 ≤ lambda) :
    ∃ y ∈ OperationalRegion strictParams,
      IsGreatest (Region.weightedValue lambda '' OperationalRegion strictParams)
        (Region.weightedValue lambda y) :=
  operational_weightedSupport_strict_enlargement_witness
    universalOperationalCenteredTrialUpper hlambda0

end GaussianZ.PrimedIntegration

namespace GaussianZ.RawV11Bridge

open GaussianZ GaussianZ.V11 GaussianZ.OperationalGeometry
open GaussianZ.PrimedIntegration

/-- Raw priced physical-code dual from Sato primed feasibility, with centered
optimality discharged by the actual statewise comparison. -/
theorem rawPricedContactDual_of_satoPrimed_actual
    (p : GaussianZ.Region.Params) (hSato : PrimedContact p p.P₁) :
    RawPricedContactDual p :=
  rawPricedContactDual_of_satoPrimed_of_actualLocalComparison p hSato
    universalActualLocalComparison

/-- Raw priced dual at the operational strict-enlargement witness. -/
theorem rawPricedContactDual_strict_enlargement_witness_actual :
    RawPricedContactDual strictParams :=
  rawPricedContactDual_of_satoPrimed_actual strictParams strictParams_sato_primed

end GaussianZ.RawV11Bridge

namespace GaussianZ.PrimedIntegration

open GaussianZ GaussianZ.V11
open GaussianZ.OperationalGeometry
open GaussianZ.RawV11Bridge
open GaussianZ.Region
open GaussianZ.V11.ExactBoundaryPhysical
open GaussianZ.V11.ExactBoundaryEnvelope

/-- Full normalized Gaussian hypograph, with no optimality premise. -/
theorem operational_eq_GSRegion_of_sato_primed_actual
    (p : Region.Params) (hSato : PrimedContact p p.P₁) :
    OperationalRegion p = GSRegion p.P₁ (N p.a) (Q p.a p.P₂) :=
  operational_eq_GSRegion_of_sato_primed p hSato universalOperationalCenteredTrialUpper

/-- Full physical Gaussian-superposition hypograph, with no optimality premise. -/
theorem operational_physical_region_of_sato_primed_actual
    (p : Region.Params) (hSato : PrimedContact p p.P₁) :
    OperationalRegion p = PhysicalGSRegion p.a p.P₁ p.P₂ :=
  operational_physical_region_of_sato_primed p hSato universalOperationalCenteredTrialUpper

/-- Theorem 2′ with the actual statewise comparison supplying optimality. -/
theorem operational_weightedSupport_of_primedContact_actual
    (p : Region.Params) {v₀ : ℝ} (hv₀ : v₀ ∈ Region.privatePowerInterval p)
    (hContact : PrimedContact p v₀)
    {lambda : ℝ} (hlow : Region.contactBeta p v₀ ≤ lambda) :
    ∃ y ∈ OperationalRegion p,
      IsGreatest (Region.weightedValue lambda '' OperationalRegion p)
        (Region.weightedValue lambda y) :=
  operational_weightedSupport_of_primedContact p hv₀ hContact
    universalOperationalCenteredTrialUpper hlow

/-- Exact Costa-facing support, including the high-weight ray. -/
theorem operational_costa_support_of_sato_primed_actual
    (p : Region.Params) (hSato : PrimedContact p p.P₁)
    {lambda : ℝ} (hlambda0 : 0 ≤ lambda)
    (hlow : Region.contactBeta p 0 ≤ lambda) :
    IsGreatest (Region.weightedValue lambda '' OperationalRegion p)
      (Region.weightedValue lambda (Region.costaPoint p)) :=
  operational_costa_support_of_primedZero p
    (primedContact_of_le p.hP₁.le hSato) universalOperationalCenteredTrialUpper
    hlambda0 hlow

/-- Weighted support directly from the physical (6′) power line. -/
theorem operational_weightedSupport_of_primedPowerLine_actual
    (p : Region.Params)
    (hLine : GaussianZ.Improvement.StrictEnlargement.enlargedPowerLine p.a p.P₁ p.P₂)
    {lambda : ℝ} (hlambda0 : 0 ≤ lambda) :
    ∃ y ∈ OperationalRegion p,
      IsGreatest (Region.weightedValue lambda '' OperationalRegion p)
        (Region.weightedValue lambda y) :=
  operational_weightedSupport_of_primedPowerLine p hLine
    universalOperationalCenteredTrialUpper hlambda0

/-- Strict-witness full region with the actual old complete condition excluded. -/
theorem operational_full_region_strict_enlargement_witness_with_oldComplete_actual :
    OperationalRegion strictParams = Region.gaussianSuperpositionRegion strictParams ∧
      ¬ GaussianZ.Improvement.StrictEnlargement.oldPowerLine
        strictParams.a strictParams.P₁ strictParams.P₂ ∧
      ¬ GaussianZ.Improvement.StrictEnlargement.oldCompleteCondition
        (GaussianZ.Improvement.StrictEnlargement.channelA strictParams.P₁)
        (GaussianZ.Improvement.StrictEnlargement.channelN strictParams.a)
        (GaussianZ.Improvement.StrictEnlargement.channelQ strictParams.a strictParams.P₂) :=
  operational_full_region_strict_enlargement_witness_with_oldComplete
    universalOperationalCenteredTrialUpper

end GaussianZ.PrimedIntegration

#print axioms GaussianZ.PrimedIntegration.universalOperationalCenteredTrialUpper
#print axioms GaussianZ.PrimedIntegration.centered_trialUpper_actual
#print axioms GaussianZ.PrimedIntegration.gaussianOptimality_actual
#print axioms GaussianZ.PrimedIntegration.operational_full_region_of_sato_primed_actual
#print axioms GaussianZ.PrimedIntegration.operational_full_region_of_primedPowerLine_actual
#print axioms GaussianZ.PrimedIntegration.operational_weightedContactUpper_of_sato_primed_actual
#print axioms GaussianZ.PrimedIntegration.operational_contactRange_support_of_sato_primed_actual
#print axioms GaussianZ.PrimedIntegration.operational_sato_support_of_sato_primed_actual
#print axioms GaussianZ.PrimedIntegration.operational_weightedSupport_of_sato_primed_actual
#print axioms GaussianZ.PrimedIntegration.operational_full_region_strict_enlargement_witness_actual
#print axioms GaussianZ.PrimedIntegration.operational_weightedContactUpper_strict_enlargement_witness_actual
#print axioms GaussianZ.PrimedIntegration.operational_weightedSupport_strict_enlargement_witness_actual
#print axioms GaussianZ.RawV11Bridge.rawPricedContactDual_of_satoPrimed_actual
#print axioms GaussianZ.RawV11Bridge.rawPricedContactDual_strict_enlargement_witness_actual
#print axioms GaussianZ.PrimedIntegration.operational_eq_GSRegion_of_sato_primed_actual
#print axioms GaussianZ.PrimedIntegration.operational_physical_region_of_sato_primed_actual
#print axioms GaussianZ.PrimedIntegration.operational_weightedSupport_of_primedContact_actual
#print axioms GaussianZ.PrimedIntegration.operational_weightedSupport_of_sato_primed_actual
#print axioms GaussianZ.PrimedIntegration.operational_costa_support_of_sato_primed_actual
#print axioms GaussianZ.PrimedIntegration.operational_full_region_of_primedPowerLine_actual
#print axioms GaussianZ.PrimedIntegration.operational_weightedSupport_of_primedPowerLine_actual
#print axioms GaussianZ.PrimedIntegration.operational_full_region_strict_enlargement_witness_with_oldComplete_actual
#print axioms GaussianZ.PrimedIntegration.operational_weightedSupport_strict_enlargement_witness_actual
