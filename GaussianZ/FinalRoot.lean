import GaussianZ.RawTrialBridge
import GaussianZ.RegionGeometry
import GaussianZ.FinalIntegrationAudit

/-!
# Thresholded final Gaussian-Z integration

This module discharges the raw priced dual using the two already-proved
threshold theorems.  It does not assert Gaussian-support achievability: that
remains an explicit premise in each forward theorem, and is the exact sole
right-hand side in each equivalence.
-/

namespace GaussianZ.FinalIntegration

noncomputable section

open GaussianZ.OperationalGeometry
open GaussianZ.V11.ExactBoundaryEnvelope
open GaussianZ.V11.ExactBoundaryPhysical

/-- Under the exact physical threshold, genuine Gaussian-support coding and
the already-proved raw priced dual give the public operational region. -/
theorem operational_full_region_of_exact_threshold
    (p : GaussianZ.Region.Params)
    (hExact : physicalThreshold p.a p.P₁ ≤ p.P₂)
    (hGauss : GaussianZ.Region.GaussianSupportAchievable operationalModel p) :
    OperationalRegion p = GaussianZ.Region.gaussianSuperpositionRegion p :=
  operational_full_region_reduction_of_priced p hGauss
    (GaussianZ.RawV11Bridge.rawPricedContactDual_of_exactThreshold p hExact)

/-- The same conclusion under the explicit simple sufficient power line. -/
theorem operational_full_region_of_simple_threshold
    (p : GaussianZ.Region.Params)
    (hSimple : 6 + 56 * p.a ^ 2 + 62 * p.a ^ 2 * p.P₁ ≤ p.P₂)
    (hGauss : GaussianZ.Region.GaussianSupportAchievable operationalModel p) :
    OperationalRegion p = GaussianZ.Region.gaussianSuperpositionRegion p :=
  operational_full_region_reduction_of_priced p hGauss
    (GaussianZ.RawV11Bridge.rawPricedContactDual_of_simpleThreshold p hSimple)

/-- Public operational equality with the physical Gaussian-superposition
region.  No `OperationalBridge`, raw-dual, or geometric hypothesis remains. -/
theorem operational_physical_region_of_exact_threshold
    (p : GaussianZ.Region.Params)
    (hExact : physicalThreshold p.a p.P₁ ≤ p.P₂)
    (hGauss : GaussianZ.Region.GaussianSupportAchievable operationalModel p) :
    OperationalRegion p = PhysicalGSRegion p.a p.P₁ p.P₂ :=
  (operational_full_region_of_exact_threshold p hExact hGauss).trans
    (GaussianZ.RegionGeometry.gaussianSuperpositionRegion_eq_physicalGSRegion_of_physical_exact_threshold
      p hExact)

/-- Simple-threshold form of the physical final-region theorem. -/
theorem operational_physical_region_of_simple_threshold
    (p : GaussianZ.Region.Params)
    (hSimple : 6 + 56 * p.a ^ 2 + 62 * p.a ^ 2 * p.P₁ ≤ p.P₂)
    (hGauss : GaussianZ.Region.GaussianSupportAchievable operationalModel p) :
    OperationalRegion p = PhysicalGSRegion p.a p.P₁ p.P₂ :=
  (operational_full_region_of_simple_threshold p hSimple hGauss).trans
    (GaussianZ.RegionGeometry.gaussianSuperpositionRegion_eq_physicalGSRegion_of_simple_threshold
      p hSimple)

/-- At the exact threshold, the public full-region assertion is equivalent to
actual achievability of every Gaussian support point. -/
theorem operational_full_region_iff_gaussianSupport_of_exact_threshold
    (p : GaussianZ.Region.Params)
    (hExact : physicalThreshold p.a p.P₁ ≤ p.P₂) :
    OperationalRegion p = GaussianZ.Region.gaussianSuperpositionRegion p ↔
      GaussianZ.Region.GaussianSupportAchievable operationalModel p :=
  GaussianZ.OperationalGeometry.FinalAudit.full_region_iff_gaussianSupport_of_priced p
    (GaussianZ.RawV11Bridge.rawPricedContactDual_of_exactThreshold p hExact)

/-- The physical-region equality has the same sole remaining coding premise.
The reverse implication uses only thresholded geometry and genuine support
achievability; the forward implication extracts achievability from equality. -/
theorem operational_physical_region_iff_gaussianSupport_of_exact_threshold
    (p : GaussianZ.Region.Params)
    (hExact : physicalThreshold p.a p.P₁ ≤ p.P₂) :
    OperationalRegion p = PhysicalGSRegion p.a p.P₁ p.P₂ ↔
      GaussianZ.Region.GaussianSupportAchievable operationalModel p := by
  constructor
  · intro hRegion
    apply (operational_full_region_iff_gaussianSupport_of_exact_threshold
      p hExact).mp
    exact hRegion.trans
      (GaussianZ.RegionGeometry.gaussianSuperpositionRegion_eq_physicalGSRegion_of_physical_exact_threshold
        p hExact).symm
  · exact operational_physical_region_of_exact_threshold p hExact

/-- Fully explicit finite-code remaining obligation, with no named coding
predicate hiding its quantifiers or its `Nonempty` sequence witness. -/
theorem operational_physical_region_iff_explicit_support_of_exact_threshold
    (p : GaussianZ.Region.Params)
    (hExact : physicalThreshold p.a p.P₁ ≤ p.P₂) :
    OperationalRegion p = PhysicalGSRegion p.a p.P₁ p.P₂ ↔
      ∀ v ∈ GaussianZ.Region.privatePowerInterval p,
        Nonempty (GaussianZ.FiniteCode.AchievableGaussianZSequence
          (toFiniteParams p) (GaussianZ.Region.gaussianPoint p v)) := by
  change OperationalRegion p = PhysicalGSRegion p.a p.P₁ p.P₂ ↔
    GaussianZ.Region.GaussianSupportAchievable operationalModel p
  exact operational_physical_region_iff_gaussianSupport_of_exact_threshold p hExact

end

end GaussianZ.FinalIntegration

#print axioms GaussianZ.FinalIntegration.operational_full_region_of_exact_threshold
#print axioms GaussianZ.FinalIntegration.operational_full_region_of_simple_threshold
#print axioms GaussianZ.FinalIntegration.operational_physical_region_of_exact_threshold
#print axioms GaussianZ.FinalIntegration.operational_physical_region_of_simple_threshold
#print axioms GaussianZ.FinalIntegration.operational_full_region_iff_gaussianSupport_of_exact_threshold
#print axioms GaussianZ.FinalIntegration.operational_physical_region_iff_gaussianSupport_of_exact_threshold
#print axioms GaussianZ.FinalIntegration.operational_physical_region_iff_explicit_support_of_exact_threshold
