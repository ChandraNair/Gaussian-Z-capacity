import GaussianZ.QuantizedPowerDiagonal
import GaussianZ.FinalRoot
import GaussianZ.FinalIntegrationAudit

namespace GaussianZ.FinalIntegration
open GaussianZ.OperationalGeometry
open GaussianZ.LayeredAchievability.QuantizedPowerDiagonal

/-- Public capacity region under the exact threshold, now without an
achievability premise. -/
theorem operational_full_region_of_quantizedPowerDiagonal_exactThreshold
    (p : GaussianZ.Region.Params)
    (hExact : GaussianZ.V11.ExactBoundaryPhysical.physicalThreshold p.a p.P₁ ≤ p.P₂) :
    OperationalRegion p = GaussianZ.Region.gaussianSuperpositionRegion p := by
  exact GaussianZ.FinalIntegration.operational_full_region_of_exact_threshold p hExact
    (gaussianSupportAchievable_quantizedPowerDiagonal p)

/-- Public capacity region under the simple threshold, now without an
achievability premise. -/
theorem operational_full_region_of_quantizedPowerDiagonal_simpleThreshold
    (p : GaussianZ.Region.Params)
    (hSimple : 6 + 56 * p.a ^ 2 + 62 * p.a ^ 2 * p.P₁ ≤ p.P₂) :
    OperationalRegion p = GaussianZ.Region.gaussianSuperpositionRegion p := by
  exact GaussianZ.FinalIntegration.operational_full_region_of_simple_threshold p hSimple
    (gaussianSupportAchievable_quantizedPowerDiagonal p)

/-- Physical Gaussian-superposition region under the exact threshold. -/
theorem operational_physical_region_of_quantizedPowerDiagonal_exactThreshold
    (p : GaussianZ.Region.Params)
    (hExact : GaussianZ.V11.ExactBoundaryPhysical.physicalThreshold p.a p.P₁ ≤ p.P₂) :
    OperationalRegion p = GaussianZ.V11.ExactBoundaryEnvelope.PhysicalGSRegion p.a p.P₁ p.P₂ := by
  exact GaussianZ.FinalIntegration.operational_physical_region_of_exact_threshold p hExact
    (gaussianSupportAchievable_quantizedPowerDiagonal p)

/-- Physical Gaussian-superposition region under the simple threshold. -/
theorem operational_physical_region_of_quantizedPowerDiagonal_simpleThreshold
    (p : GaussianZ.Region.Params)
    (hSimple : 6 + 56 * p.a ^ 2 + 62 * p.a ^ 2 * p.P₁ ≤ p.P₂) :
    OperationalRegion p = GaussianZ.V11.ExactBoundaryEnvelope.PhysicalGSRegion p.a p.P₁ p.P₂ := by
  exact GaussianZ.FinalIntegration.operational_physical_region_of_simple_threshold p hSimple
    (gaussianSupportAchievable_quantizedPowerDiagonal p)

end GaussianZ.FinalIntegration

#print axioms GaussianZ.LayeredAchievability.QuantizedPowerDiagonal.gaussianSupportAchievable_quantizedPowerDiagonal
#print axioms GaussianZ.FinalIntegration.operational_full_region_of_quantizedPowerDiagonal_exactThreshold
#print axioms GaussianZ.FinalIntegration.operational_full_region_of_quantizedPowerDiagonal_simpleThreshold
#print axioms GaussianZ.FinalIntegration.operational_physical_region_of_quantizedPowerDiagonal_exactThreshold
#print axioms GaussianZ.FinalIntegration.operational_physical_region_of_quantizedPowerDiagonal_simpleThreshold


/-! A numerical non-vacuity check: an actual finite-code witness is constructed,
not inferred from a schematic Gaussian trial. -/
namespace GaussianZ.OperationalGeometry.FinalAudit

open GaussianZ.LayeredAchievability.QuantizedPowerDiagonal

/-- An explicit operational code at the strict contact with a=1/2, P1=1,
P2=36, private power v=1/2. -/
noncomputable def audit_strict_support_sequence_of_quantizedPowerDiagonal :
    FiniteCode.AchievableGaussianZSequence (toFiniteParams auditParams)
      (GaussianZ.Region.gaussianPoint auditParams (1 / 2 : ℝ)) :=
  achievableGaussianZSequence_strictInterior auditParams
    (by norm_num) (by norm_num [auditParams])

/-- The same witness at the explicit positive logarithmic rate pair. -/
theorem audit_strict_support_nonempty_of_quantizedPowerDiagonal :
    Nonempty (FiniteCode.AchievableGaussianZSequence (toFiniteParams auditParams)
      (Real.log (149 / 99 : ℝ) / 2, Real.log 33 / 2)) := by
  rw [← audit_gaussianPoint_half]
  exact ⟨audit_strict_support_sequence_of_quantizedPowerDiagonal⟩

/-- A concrete instance of the new simple threshold, rather than the obsolete
sufficient line. -/
theorem audit_operational_full_region_of_quantizedPowerDiagonal :
    OperationalRegion auditParams = GaussianZ.Region.gaussianSuperpositionRegion auditParams :=
  GaussianZ.FinalIntegration.operational_full_region_of_quantizedPowerDiagonal_simpleThreshold
    auditParams auditParams_simpleThreshold

/-- The physical form at the exact radical threshold for the same rates. -/
theorem audit_operational_physical_region_of_quantizedPowerDiagonal :
    OperationalRegion auditParams = GaussianZ.V11.ExactBoundaryEnvelope.PhysicalGSRegion
      auditParams.a auditParams.P₁ auditParams.P₂ :=
  GaussianZ.FinalIntegration.operational_physical_region_of_quantizedPowerDiagonal_exactThreshold
    auditParams auditParams_exactThreshold

end GaussianZ.OperationalGeometry.FinalAudit

#print axioms GaussianZ.OperationalGeometry.FinalAudit.audit_strict_support_sequence_of_quantizedPowerDiagonal
#print axioms GaussianZ.OperationalGeometry.FinalAudit.audit_strict_support_nonempty_of_quantizedPowerDiagonal
#print axioms GaussianZ.OperationalGeometry.FinalAudit.audit_operational_full_region_of_quantizedPowerDiagonal
#print axioms GaussianZ.OperationalGeometry.FinalAudit.audit_operational_physical_region_of_quantizedPowerDiagonal
