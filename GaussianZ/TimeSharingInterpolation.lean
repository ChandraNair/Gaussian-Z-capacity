import GaussianZ.TimeShareSequences

/-!
# Direct convex-combination form of operational Gaussian-Z time sharing

The substantive construction is the public finite-code concatenation development:
independent product messages and noises, own-output segment decoders, exact
power constraints, and the proved error/rate limits. This file only removes the
pair-of-coordinates normal form from its public interface and audits the actual
transitive axioms of the resulting operational object.
-/

namespace GaussianZ.FiniteCode.TimeSharing.Verified

noncomputable section

open GaussianZ.FiniteCode

variable {p : GaussianZParameters} {r s : ℝ × ℝ}

/-- The public time-sharing rate is the ordinary convex combination in `ℝ × ℝ`. -/
theorem timeShareRate_eq_convexCombo (θ : ℝ) (r s : ℝ × ℝ) :
    timeShareRate θ r s = θ • r + (1 - θ) • s := by
  ext <;> simp [timeShareRate]

/-- Achievability of the exact convex-combination rate, with no limiting-point
or closure shortcut. The result contains an explicit sequence of finite
physical codes. -/
noncomputable def timeShareSequenceConvex
    (S : AchievableGaussianZSequence p r)
    (T : AchievableGaussianZSequence p s)
    (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    AchievableGaussianZSequence p (θ • r + (1 - θ) • s) := by
  rw [← timeShareRate_eq_convexCombo]
  exact timeShareSequence S T θ hθ₀ hθ₁

/-- Two nonnegative weights summing to one can be used directly. -/
noncomputable def timeShareSequenceOfConvexWeights
    (S : AchievableGaussianZSequence p r)
    (T : AchievableGaussianZSequence p s)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    AchievableGaussianZSequence p (a • r + b • s) := by
  have ha₁ : a ≤ 1 := by linarith
  have hba : b = 1 - a := by linarith
  subst b
  exact timeShareSequenceConvex S T a ha ha₁

end

end GaussianZ.FiniteCode.TimeSharing.Verified

#print axioms GaussianZ.FiniteCode.TimeSharing.timeShareSequence
#print axioms GaussianZ.FiniteCode.TimeSharing.Verified.timeShareRate_eq_convexCombo
#print axioms GaussianZ.FiniteCode.TimeSharing.Verified.timeShareSequenceConvex
#print axioms GaussianZ.FiniteCode.TimeSharing.Verified.timeShareSequenceOfConvexWeights
