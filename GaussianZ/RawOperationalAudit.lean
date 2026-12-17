import GaussianZ.RawPhysicalCode
import GaussianZ.ReceiverTwoAWGN

/-!
# Operational audit starting below the old Markov/finiteness fields

This file extends `RawPhysicalCode` to sequences and checks that the existing
pointwise AWGN/Fano converse can be consumed without ever supplying the four
old redundant fields.  The rates are logarithms of the actual finite message
alphabet sizes and the errors use deterministic decoders of the receiver's own
output.  Power remains an expected total-block constraint.
-/

namespace GaussianZ.PhysicalCoding.RawAudit

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ FiniteCode ReceiverTwoAWGN
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode

/-- A physical achievable sequence built solely from raw codes. -/
structure RawAchievableGaussianZSequence (p : GaussianZParameters) (r : ℝ × ℝ) where
  code : ∀ n : ℕ, RawGaussianZCode n p.a
  power : ∀ n, (code n).power₁ ≤ (n : ℝ) * p.P₁ ∧
    (code n).power₂ ≤ (n : ℝ) * p.P₂
  rate₁_tendsto : Tendsto (fun n ↦ (code n).rate₁) atTop (nhds r.1)
  rate₂_tendsto : Tendsto (fun n ↦ (code n).rate₂) atTop (nhds r.2)
  error₁_tendsto : Tendsto (fun n ↦ (code n).error₁) atTop (nhds 0)
  error₂_tendsto : Tendsto (fun n ↦ (code n).error₂) atTop (nhds 0)

namespace RawAchievableGaussianZSequence

variable {p : GaussianZParameters} {r : ℝ × ℝ}

/-- Convert to the existing operational sequence.  All code and physical data
are definitionally preserved; only the four proof fields are reconstructed. -/
def toAchievableGaussianZSequence (S : RawAchievableGaussianZSequence p r) :
    AchievableGaussianZSequence p r where
  codes :=
    { code := fun n ↦ (S.code n).toFiniteTwoUserBlockCode
      power := S.power
      rate₁_tendsto := S.rate₁_tendsto
      rate₂_tendsto := S.rate₂_tendsto
      error₁_tendsto := S.error₁_tendsto
      error₂_tendsto := S.error₂_tendsto }
  physical := fun n ↦ (S.code n).toGaussianZPhysicalCode

/-- The two actual single-user rate constraints for a raw physical sequence.
This is not a weighted block dual or a positive-rate achievability theorem. -/
theorem raw_physical_pointwise_awgn_bounds (S : RawAchievableGaussianZSequence p r) :
    r.1 ≤ AchievableCodeSequence.awgnCapacity p.P₁ ∧
      r.2 ≤ AchievableCodeSequence.awgnCapacity p.P₂ := by
  exact ReceiverTwoAWGN.physical_pointwise_awgn_bounds S.toAchievableGaussianZSequence

/-- Raw achievable rates are nonnegative, using actual finite-block rates. -/
theorem raw_rate_nonneg (S : RawAchievableGaussianZSequence p r) : 0 ≤ r.1 ∧ 0 ≤ r.2 := by
  exact ⟨AchievableCodeSequence.rate₁_nonneg S.toAchievableGaussianZSequence.codes,
    AchievableCodeSequence.rate₂_nonneg S.toAchievableGaussianZSequence.codes⟩

end RawAchievableGaussianZSequence

end
end GaussianZ.PhysicalCoding.RawAudit

#print axioms GaussianZ.PhysicalCoding.RawAudit.RawAchievableGaussianZSequence.toAchievableGaussianZSequence
#print axioms GaussianZ.PhysicalCoding.RawAudit.RawAchievableGaussianZSequence.raw_physical_pointwise_awgn_bounds
#print axioms GaussianZ.PhysicalCoding.RawAudit.RawAchievableGaussianZSequence.raw_rate_nonneg
