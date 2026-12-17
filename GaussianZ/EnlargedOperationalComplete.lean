import GaussianZ.EnlargedOperationalIntegration
import GaussianZ.RawPhysicalBlockComplete

/-!
# Completed enlarged-contact operational wrappers

Directions A and B discharge the arbitrary-trial and raw finite-code bounds.
Consequently the theorems below require only enlarged feasibility at every
private power.  Gaussian achievability is supplied by actual finite-code
quantized-power diagonal sequences; there is no `hGauss` or second coding
premise, no old fixed-width threshold, and no Gaussian-codebook assumption.
-/

noncomputable section

namespace GaussianZ.EnlargedIntegration

open GaussianZ GaussianZ.V11
open GaussianZ.RawV11Bridge
open GaussianZ.OperationalGeometry
open GaussianZ.Region

/-- The old exact endpoint threshold is a sufficient, non-vacuous way to
establish enlarged feasibility at every private-power contact. -/
theorem allPhysicalContactsEnlarged_of_exactThreshold
    (p : Params)
    (hExact : GaussianZ.V11.ExactBoundaryPhysical.physicalThreshold p.a p.P₁ ≤ p.P₂) :
    AllPhysicalContactsEnlarged p := by
  intro v hv
  exact OptimizedComparison.old_region_subset_new
    (1 + v) (GaussianZ.V11.ExactBoundaryPhysical.N p.a)
    (GaussianZ.V11.ExactBoundaryPhysical.Q p.a p.P₂)
    (by linarith [hv.1])
    (GaussianZ.V11.ExactBoundaryPhysical.N_pos p.a p.ha p.ha_one)
    (GaussianZ.V11.ExactBoundaryPhysical.Q_pos p.a p.P₂ p.ha p.hP₂).le
    (GaussianZ.V11.ExactBoundaryPhysical.exact_threshold_at_every_contact
      p.a p.P₁ p.P₂ v p.ha p.ha_one hv.1 hv.2 hExact)

/-- The completed A+B block analysis supplies the contactwise raw input used
by the operational integration interface. -/
theorem enlargedRawPricedContactDual (p : Params) :
    EnlargedRawPricedContactDual p := by
  intro v hv hContact n C P _hn
  exact rawPriced_general_contact_le p hv hContact C P

/-- All operational contact cuts under the enlarged all-private-power domain. -/
theorem operational_weightedContactUpper_of_allPhysicalContactsEnlarged
    (p : Params) (hContacts : AllPhysicalContactsEnlarged p) :
    WeightedContactUpper operationalModel p :=
  operational_weightedContactUpper_of_enlargedContacts
    p hContacts (enlargedRawPricedContactDual p)

/-- Fixed-power closed convex downward Gaussian-superposition region under
the complete enlarged contact test.  Time sharing is included in the region
and in the operational inner inclusion. -/
theorem operational_full_region_of_allPhysicalContactsEnlarged
    (p : Params) (hContacts : AllPhysicalContactsEnlarged p) :
    OperationalRegion p = gaussianSuperpositionRegion p :=
  operational_full_region_of_enlargedContacts
    p hContacts (enlargedRawPricedContactDual p)

/-- Normalized Gaussian hypograph form, using exact operational support from
the completed raw block dual and direct Gaussian attainment. -/
theorem operational_eq_GSRegion_of_allPhysicalContactsEnlarged
    (p : Params) (hContacts : AllPhysicalContactsEnlarged p) :
    OperationalRegion p = GaussianZ.V11.ExactBoundaryEnvelope.GSRegion p.P₁
      (GaussianZ.V11.ExactBoundaryPhysical.N p.a)
      (GaussianZ.V11.ExactBoundaryPhysical.Q p.a p.P₂) :=
  operational_eq_GSRegion_of_enlargedContacts
    p hContacts (enlargedRawPricedContactDual p)

/-- Physical Gaussian-superposition hypograph form of the completed enlarged
wrapper.  This is not a claim of unrestricted Gaussian-Z necessity. -/
theorem operational_physical_region_of_allPhysicalContactsEnlarged
    (p : Params) (hContacts : AllPhysicalContactsEnlarged p) :
    OperationalRegion p = GaussianZ.V11.ExactBoundaryEnvelope.PhysicalGSRegion p.a p.P₁ p.P₂ :=
  operational_physical_region_of_enlargedContacts
    p hContacts (enlargedRawPricedContactDual p)

/-- The public time-sharing region and the physical hypograph agree on the
complete enlarged domain. -/
theorem gaussianSuperpositionRegion_eq_physicalGSRegion_of_allPhysicalContactsEnlarged
    (p : Params) (hContacts : AllPhysicalContactsEnlarged p) :
    gaussianSuperpositionRegion p =
      GaussianZ.V11.ExactBoundaryEnvelope.PhysicalGSRegion p.a p.P₁ p.P₂ :=
  (operational_full_region_of_allPhysicalContactsEnlarged p hContacts).symm.trans
    (operational_physical_region_of_allPhysicalContactsEnlarged p hContacts)

/-- Costa endpoint cut, now with the raw block input discharged by A+B. -/
theorem costa_contactUpper_of_allPhysicalContactsEnlarged
    (p : Params) (hContacts : AllPhysicalContactsEnlarged p)
    {r : RatePair} (hr : r ∈ OperationalRegion p) :
    weightedValue (contactBeta p 0) r ≤
      weightedValue (contactBeta p 0) (gaussianPoint p 0) :=
  costa_contactUpper_of_enlargedContacts
    p hContacts (enlargedRawPricedContactDual p) hr

/-- Sato endpoint cut, including the full-private-power endpoint. -/
theorem sato_contactUpper_of_allPhysicalContactsEnlarged
    (p : Params) (hContacts : AllPhysicalContactsEnlarged p)
    {r : RatePair} (hr : r ∈ OperationalRegion p) :
    weightedValue (contactBeta p p.P₁) r ≤
      weightedValue (contactBeta p p.P₁) (gaussianPoint p p.P₁) :=
  sato_contactUpper_of_enlargedContacts
    p hContacts (enlargedRawPricedContactDual p) hr

/-- The existing normalized witness is genuinely beyond the old fixed-width
boundary.  This is a contact-domain separation only, not an operational
witness and not a proof of `AllPhysicalContactsEnlarged` at that point. -/
theorem enlarged_contact_strictly_beyond_fixedWidth :
    ∃ G : GeneralReference,
      0 < OptimizedComparison.margin G.a G.N₂ G.P₂ ∧
      ExactBoundary.F G.a G.N₂ G.P₂ < 0 :=
  exists_strictly_beyond_legacy

end GaussianZ.EnlargedIntegration

#print axioms GaussianZ.EnlargedIntegration.allPhysicalContactsEnlarged_of_exactThreshold
#print axioms GaussianZ.EnlargedIntegration.enlargedRawPricedContactDual
#print axioms GaussianZ.EnlargedIntegration.operational_weightedContactUpper_of_allPhysicalContactsEnlarged
#print axioms GaussianZ.EnlargedIntegration.operational_full_region_of_allPhysicalContactsEnlarged
#print axioms GaussianZ.EnlargedIntegration.operational_eq_GSRegion_of_allPhysicalContactsEnlarged
#print axioms GaussianZ.EnlargedIntegration.operational_physical_region_of_allPhysicalContactsEnlarged
#print axioms GaussianZ.EnlargedIntegration.gaussianSuperpositionRegion_eq_physicalGSRegion_of_allPhysicalContactsEnlarged
#print axioms GaussianZ.EnlargedIntegration.costa_contactUpper_of_allPhysicalContactsEnlarged
#print axioms GaussianZ.EnlargedIntegration.sato_contactUpper_of_allPhysicalContactsEnlarged
#print axioms GaussianZ.EnlargedIntegration.enlarged_contact_strictly_beyond_fixedWidth
