import GaussianZ.EnlargedRawContact
import GaussianZ.QuantizedPowerDiagonal

namespace GaussianZ.EnlargedIntegration

open GaussianZ.OperationalGeometry
open GaussianZ.LayeredAchievability.QuantizedPowerDiagonal

/-- Full operational Gaussian-superposition region under only the enlarged
Sato contact test, using the independently verified finite-code achievability
construction and the enlarged posterior-replica block dual. -/
theorem operational_full_region_of_sato_enlarged
    (p : GaussianZ.Region.Params) (hSato : RawV11Bridge.EnlargedContact p p.P₁) :
    OperationalRegion p = GaussianZ.Region.gaussianSuperpositionRegion p := by
  exact GaussianZ.OperationalGeometry.operational_full_region_reduction_of_priced p
    (gaussianSupportAchievable_quantizedPowerDiagonal p)
    (RawV11Bridge.rawPricedContactDual_of_sato_enlarged p hSato)

end GaussianZ.EnlargedIntegration

#print axioms GaussianZ.EnlargedIntegration.operational_full_region_of_sato_enlarged
