import GaussianZ.Coding.OperationalErrors

/-!
# Exact remaining implication for positive-rate achievability

Given genuine finite superposition codebooks, the preceding files prove the
channel, decoding, finite-information and expected-power semantics.  If their
actual rates converge and their two explicit Gaussian pairwise sums vanish,
this file constructs the public achievable sequence.  It does not construct
those asymptotically good codebooks.
-/

namespace GaussianZ.PositiveRateBase

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode

/-- First receiver's explicit finite-codebook error majorant. -/
noncomputable def firstPairwiseBound {M : ℕ} [NeZero M]
    {n : ℕ} (c : Fin M → GaussianZ.FiniteCode.Block n) : ℝ :=
  (M : ℝ)⁻¹ * ∑ w : Fin M, ∑ j ∈ Finset.univ.erase w,
    Real.exp (-‖c j - c w‖ ^ 2 / 8)

/-- Joint-cloud pairwise majorant for the second receiver's own-message error. -/
noncomputable def jointPairwiseBound {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂]
    (a : ℝ) (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block n) : ℝ :=
  (M₁ * M₂ : ℝ)⁻¹ * ∑ w : Fin (M₁ * M₂), ∑ j ∈ Finset.univ.erase w,
    Real.exp (-‖superposedCodeword a c₁ c₂ j - superposedCodeword a c₁ c₂ w‖ ^ 2 / 8)

lemma error₁_le_firstPairwiseBound {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂]
    (a : ℝ) (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block n) :
    (superpositionCode a c₁ c₂).error₁ ≤ firstPairwiseBound c₁ :=
  superpositionCode_error₁_le a c₁ c₂

lemma error₂_le_jointPairwiseBound {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂]
    (a : ℝ) (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block n) :
    (superpositionCode a c₁ c₂).error₂ ≤ jointPairwiseBound a c₁ c₂ :=
  superpositionCode_error₂_le a c₁ c₂

/-- **The precise remaining codebook implication.**  Given actual finite
superposition codebooks at every blocklength, codeword energy bounds, actual
log-message rate convergence and vanishing explicit pairwise majorants, the
constructed codes form an operationally achievable Gaussian-Z sequence.

No rate positivity is assumed or proved here.  A positive-rate application
requires this theorem together with `0 < r.1` or `0 < r.2` and, most
importantly, the still-missing asymptotically good codebook sequence. -/
def achievableGaussianZSequence_of_pairwise_vanishing
    (p : GaussianZParameters) (r : ℝ × ℝ)
    (M₁ M₂ : ℕ → ℕ) [∀ n, NeZero (M₁ n)] [∀ n, NeZero (M₂ n)]
    (c₁ : ∀ n, Fin (M₁ n) → GaussianZ.FiniteCode.Block n)
    (c₂ : ∀ n, Fin (M₂ n) → GaussianZ.FiniteCode.Block n)
    (henergy₁ : ∀ n w, ‖c₁ n w‖ ^ 2 ≤ (n : ℝ) * p.P₁)
    (henergy₂ : ∀ n w, ‖c₂ n w‖ ^ 2 ≤ (n : ℝ) * p.P₂)
    (hrate₁ : Tendsto (fun n ↦ Real.log (M₁ n) / (n : ℝ)) atTop (nhds r.1))
    (hrate₂ : Tendsto (fun n ↦ Real.log (M₂ n) / (n : ℝ)) atTop (nhds r.2))
    (hbound₁ : Tendsto (fun n ↦ firstPairwiseBound (c₁ n)) atTop (nhds 0))
    (hbound₂ : Tendsto (fun n ↦ jointPairwiseBound p.a (c₁ n) (c₂ n)) atTop (nhds 0)) :
    AchievableGaussianZSequence p r where
  codes :=
    { code := fun n ↦ superpositionCode p.a (c₁ n) (c₂ n)
      power := fun n ↦ superpositionCode_powerConstrained_of_energy_bounds p.a
        (c₁ n) (c₂ n) (henergy₁ n) (henergy₂ n)
      rate₁_tendsto := by
        change Tendsto (fun n ↦ Real.log (M₁ n) / (n : ℝ)) atTop (nhds r.1)
        exact hrate₁
      rate₂_tendsto := by
        change Tendsto (fun n ↦ Real.log (M₂ n) / (n : ℝ)) atTop (nhds r.2)
        exact hrate₂
      error₁_tendsto := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound₁
        · exact Eventually.of_forall fun n ↦ (superpositionCode p.a (c₁ n) (c₂ n)).error₁_nonneg
        · exact Eventually.of_forall fun n ↦ error₁_le_firstPairwiseBound p.a (c₁ n) (c₂ n)
      error₂_tendsto := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound₂
        · exact Eventually.of_forall fun n ↦ (superpositionCode p.a (c₁ n) (c₂ n)).error₂_nonneg
        · exact Eventually.of_forall fun n ↦ error₂_le_jointPairwiseBound p.a (c₁ n) (c₂ n) }
  physical := fun n ↦ superpositionPhysicalCode p.a (c₁ n) (c₂ n)

end
end GaussianZ.PositiveRateBase
