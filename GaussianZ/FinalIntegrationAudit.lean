import GaussianZ.OperationalGeometry
import GaussianZ.V11.ExactBoundaryEnvelope

/-!
# Final operational integration audit

This file proves the exact reverse implications omitted by a one-way reduction:
full-region equality, and even just the inner inclusion, force genuine Gaussian
support achievability by actual finite-code sequences. Consequently, after the
raw priced dual is supplied, Gaussian-support achievability is the *only*
remaining premise in the public full-region wrapper.

The numerical example at the end uses `a = 1/2`, `P₁ = 1`, `P₂ = 36`.
It satisfies the new simple threshold but not the older one, and its strict
private power is `v = 1/2`. No support code is asserted at that point: the
last theorems precisely expose the finite-code witness that a full-region
proof would entail.
-/

namespace GaussianZ.OperationalGeometry.FinalAudit

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open GaussianZ.FiniteCode

/-- A full-region equality cannot be proved by a geometric placeholder: it
implies actual achievability of every Gaussian support point. -/
theorem gaussianSupportAchievable_of_region_eq {p : GaussianZ.Region.Params}
    (h : OperationalRegion p = GaussianZ.Region.gaussianSuperpositionRegion p) :
    GaussianZ.Region.GaussianSupportAchievable operationalModel p := by
  intro v hv
  change GaussianZ.Region.gaussianPoint p v ∈ OperationalRegion p
  rw [h]
  exact GaussianZ.Region.gaussianCurve_subset_gaussianSuperpositionRegion p
    ⟨v, hv, rfl⟩

/-- The inner inclusion is exactly Gaussian-support achievability. The
reverse direction uses the already-proved closedness, convexity, origin and
independent downward-closure constructions for physical code sequences. -/
theorem inner_region_iff_gaussianSupport (p : GaussianZ.Region.Params) :
    GaussianZ.Region.gaussianSuperpositionRegion p ⊆ OperationalRegion p ↔
      GaussianZ.Region.GaussianSupportAchievable operationalModel p := by
  constructor
  · intro h v hv
    change GaussianZ.Region.gaussianPoint p v ∈ OperationalRegion p
    apply h
    exact GaussianZ.Region.gaussianCurve_subset_gaussianSuperpositionRegion p
      ⟨v, hv, rfl⟩
  · exact operational_inner_region_of_gaussianSupport p

/-- Full-region equality separates exactly into the outer inclusion and actual
support-point coding. No further geometric premise is hidden in the wrapper. -/
theorem full_region_iff_outer_and_gaussianSupport (p : GaussianZ.Region.Params) :
    OperationalRegion p = GaussianZ.Region.gaussianSuperpositionRegion p ↔
      OperationalRegion p ⊆ GaussianZ.Region.gaussianSuperpositionRegion p ∧
        GaussianZ.Region.GaussianSupportAchievable operationalModel p := by
  constructor
  · intro h
    exact ⟨h.le, gaussianSupportAchievable_of_region_eq h⟩
  · rintro ⟨hOuter, hGauss⟩
    exact Set.Subset.antisymm hOuter
      (operational_inner_region_of_gaussianSupport p hGauss)

/-- Once the raw priced dual has been established, the full operational
capacity theorem is equivalent to genuine Gaussian-support achievability. -/
theorem full_region_iff_gaussianSupport_of_priced (p : GaussianZ.Region.Params)
    (hPriced : RawPricedContactDual p) :
    OperationalRegion p = GaussianZ.Region.gaussianSuperpositionRegion p ↔
      GaussianZ.Region.GaussianSupportAchievable operationalModel p := by
  constructor
  · exact gaussianSupportAchievable_of_region_eq
  · intro hGauss
    exact operational_full_region_reduction_of_priced p hGauss hPriced

/-- A concrete parameter record in the stated physical range. -/
def auditParams : GaussianZ.Region.Params where
  a := 1 / 2
  P₁ := 1
  P₂ := 36
  ha := by norm_num
  ha_one := by norm_num
  hP₁ := by norm_num
  hP₂ := by norm_num

/-- The new simple physical line holds at the numerical example. -/
theorem auditParams_simpleThreshold :
    6 + 56 * auditParams.a ^ 2 + 62 * auditParams.a ^ 2 * auditParams.P₁ ≤
      auditParams.P₂ := by
  norm_num [auditParams]

/-- The older physical line does not hold there, so this example specifically
exercises the new threshold rather than the obsolete sufficient condition. -/
theorem auditParams_not_oldThreshold :
    ¬ 7 + 56 * auditParams.a ^ 2 + 63 * auditParams.a ^ 2 * auditParams.P₁ ≤
      auditParams.P₂ := by
  norm_num [auditParams]

/-- The exact radical threshold also holds, via the proved simple-line
implication (not via a numerical approximation of the radical). -/
theorem auditParams_exactThreshold :
    GaussianZ.V11.ExactBoundaryPhysical.physicalThreshold
      auditParams.a auditParams.P₁ ≤ auditParams.P₂ := by
  exact GaussianZ.V11.ExactBoundaryPhysical.exact_threshold_of_simple
    auditParams.a auditParams.P₁ auditParams.P₂ auditParams.ha auditParams.ha_one
    auditParams.hP₁.le auditParams_simpleThreshold

/-- The private power `1/2` is strict in both senses: positive and below the
sender-1 budget `P₁ = 1`. -/
theorem audit_strictPrivatePower :
    (1 / 2 : ℝ) ∈ GaussianZ.Region.privatePowerInterval auditParams ∧
      0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < auditParams.P₁ := by
  norm_num [GaussianZ.Region.privatePowerInterval, auditParams]

/-- The strict-contact target is a positive, non-symbolic rate pair, not a
schema label or an origin degeneracy. -/
theorem audit_gaussianPoint_half :
    GaussianZ.Region.gaussianPoint auditParams (1 / 2 : ℝ) =
      (Real.log (149 / 99 : ℝ) / 2, Real.log 33 / 2) := by
  norm_num [GaussianZ.Region.gaussianPoint, GaussianZ.Region.gaussianR₁,
    GaussianZ.Region.gaussianR₂, auditParams]
  constructor <;> ring

theorem audit_support_rates_pos :
    0 < (GaussianZ.Region.gaussianPoint auditParams (1 / 2 : ℝ)).1 ∧
      0 < (GaussianZ.Region.gaussianPoint auditParams (1 / 2 : ℝ)).2 := by
  rw [audit_gaussianPoint_half]
  have h₁ : 0 < Real.log (149 / 99 : ℝ) := Real.log_pos (by norm_num)
  have h₂ : 0 < Real.log (33 : ℝ) := Real.log_pos (by norm_num)
  exact ⟨by dsimp; positivity, by dsimp; positivity⟩

/-- Nonvacuity test for any proposed final proof at the strict contact: the
capacity equality yields an actual sequence of finite-message physical codes
at the exact support rate, with both error probabilities tending to zero as
required by `AchievableGaussianZSequence`. This theorem does not manufacture
that sequence from the threshold alone. -/
theorem audit_strict_support_sequence_of_region_eq
    (h : OperationalRegion auditParams =
      GaussianZ.Region.gaussianSuperpositionRegion auditParams) :
    Nonempty (AchievableGaussianZSequence (toFiniteParams auditParams)
      (GaussianZ.Region.gaussianPoint auditParams (1 / 2 : ℝ))) := by
  exact gaussianSupportAchievable_of_region_eq h (1 / 2 : ℝ)
    audit_strictPrivatePower.1

/-- The same required witness displayed with its numerical logarithmic rates. -/
theorem audit_explicit_strict_support_sequence_of_region_eq
    (h : OperationalRegion auditParams =
      GaussianZ.Region.gaussianSuperpositionRegion auditParams) :
    Nonempty (AchievableGaussianZSequence (toFiniteParams auditParams)
      (Real.log (149 / 99 : ℝ) / 2, Real.log 33 / 2)) := by
  rw [← audit_gaussianPoint_half]
  exact audit_strict_support_sequence_of_region_eq h

/-- At the same numerical threshold, after the raw dual is discharged, the
only unresolved input to the public full-region equality is the strict-contact
(and all other contacts') Gaussian coding theorem. -/
theorem audit_full_region_iff_gaussianSupport
    (hPriced : RawPricedContactDual auditParams) :
    OperationalRegion auditParams =
        GaussianZ.Region.gaussianSuperpositionRegion auditParams ↔
      GaussianZ.Region.GaussianSupportAchievable operationalModel auditParams :=
  full_region_iff_gaussianSupport_of_priced auditParams hPriced

end

end GaussianZ.OperationalGeometry.FinalAudit

#print axioms GaussianZ.OperationalGeometry.FinalAudit.gaussianSupportAchievable_of_region_eq
#print axioms GaussianZ.OperationalGeometry.FinalAudit.inner_region_iff_gaussianSupport
#print axioms GaussianZ.OperationalGeometry.FinalAudit.full_region_iff_outer_and_gaussianSupport
#print axioms GaussianZ.OperationalGeometry.FinalAudit.full_region_iff_gaussianSupport_of_priced
#print axioms GaussianZ.OperationalGeometry.FinalAudit.auditParams_simpleThreshold
#print axioms GaussianZ.OperationalGeometry.FinalAudit.auditParams_not_oldThreshold
#print axioms GaussianZ.OperationalGeometry.FinalAudit.auditParams_exactThreshold
#print axioms GaussianZ.OperationalGeometry.FinalAudit.audit_strictPrivatePower
#print axioms GaussianZ.OperationalGeometry.FinalAudit.audit_gaussianPoint_half
#print axioms GaussianZ.OperationalGeometry.FinalAudit.audit_support_rates_pos
#print axioms GaussianZ.OperationalGeometry.FinalAudit.audit_strict_support_sequence_of_region_eq
#print axioms GaussianZ.OperationalGeometry.FinalAudit.audit_explicit_strict_support_sequence_of_region_eq
#print axioms GaussianZ.OperationalGeometry.FinalAudit.audit_full_region_iff_gaussianSupport
