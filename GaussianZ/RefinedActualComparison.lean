import GaussianZ.RefinedComponentKL
import GaussianZ.RefinedReplicaAssembly
import GaussianZ.RefinedOptimality

/-!
# Actual-output discharge of the refined receiver's joint-KL guard

This module only composes the component-KL theorem with the actual statewise
replica certificate.  No joint Gaussian-reference KL hypothesis remains in its
public actual-output comparison.
-/

noncomputable section

namespace GaussianZ.PrimedIntegration

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace
open GaussianZ GaussianZ.V11 GaussianZ.PosteriorReplica

variable {n : ℕ} {U : Type} [MeasurableSpace U]

/-- The statewise local comparison with its joint-KL guard discharged by the
actual intermediate-output moment, entropy, mean, and MI data in the
certificate. -/
theorem localComparison_of_statewise_replica_actual
    (G : RefinedGeneralReference) (trial : Trial n U) (u : U) (Q : Reproduction n)
    (h : RefinedGeneralReference.StatewiseReplicaCertificate G trial u Q) :
    G.β * G.D_T trial u ≤ G.D₁ trial u + (G.β - 1) * G.D₂ trial u := by
  let ρ : Measure (Block n) := isotropicGaussian 0 G.N₂
  let κT : Kernel (Block n) (Block n) := addIndependent Q.κ ρ
  let _ : IsMarkovKernel κT := by dsimp [κT]; infer_instance
  have hρ : HasFiniteSecondMoment ρ := by
    dsimp [ρ]
    exact isotropicGaussian_finiteSecondMoment 0 G.N₂
  have hY : HasFiniteSecondMoment (Q.ν.bind ⇑Q.κ) := by
    rw [h.marginalFirst]
    exact h.finiteFirstMoment
  have hEntropy : HasFiniteDifferentialEntropy (Q.ν.bind ⇑κT) := by
    dsimp [κT, ρ]
    rw [h.marginalIntermediate]
    exact h.finiteIntermediateEntropy
  have hfinC : mutualInformation (intermediateJoint Q ρ) ≠ ⊤ := by
    exact h.finiteIQIntermediate
  have hKL : KL ((Q.ν.compProd (centerReplicaConditional Q ρ)).compProd
      (intermediateResidualGivenCenterReplicaConditional Q ρ))
      ((Q.ν.compProd (centerReplicaConditional Q ρ)).prod
        (isotropicGaussian 0 G.b)) ≠ ⊤ := by
    exact replica_jointKL_ne_top_of_actual_data Q ρ G.b_pos h.finitePower hY hρ
      hEntropy hfinC
  exact RefinedGeneralReference.localComparison_of_statewise_replica_of_jointKL
    G trial u Q h hKL

/-- Actual arbitrary-width local comparison using only the original centered
trial's conditional-output moments, entropies, and mean identities. -/
theorem localComparison_of_actual_outputs
    (G : RefinedGeneralReference) (trial : Trial n U) (u : U)
    (hc : Centered trial)
    (hM₁ : HasFiniteSecondMoment (trial.P_Y1_given_U u))
    (hMT : HasFiniteSecondMoment (trial.P_T_given_U G.N₂ u))
    (hM₂ : HasFiniteSecondMoment (trial.P_Y2_given_U G.N₂ u))
    (hE₁ : HasFiniteDifferentialEntropy (trial.P_Y1_given_U u))
    (hET : HasFiniteDifferentialEntropy (trial.P_T_given_U G.N₂ u))
    (hE₂ : HasFiniteDifferentialEntropy (trial.P_Y2_given_U G.N₂ u))
    (hMean₁ : mean (trial.P_Y1_given_U u) = mean (trial.P_X1_given_U u))
    (hMeanT : mean (trial.P_T_given_U G.N₂ u) = mean (trial.P_X1_given_U u))
    (hMean₂ : mean (trial.P_Y2_given_U G.N₂ u) = mean (trial.P_X1_given_U u)) :
    G.β * G.D_T trial u ≤ G.D₁ trial u + (G.β - 1) * G.D₂ trial u := by
  obtain ⟨Q, hQ⟩ := RefinedGeneralReference.exists_statewiseReplicaCertificate_actual
    G trial u hc hM₁ hMT hM₂ hE₁ hET hE₂ hMean₁ hMeanT hMean₂
  exact localComparison_of_statewise_replica_actual G trial u Q hQ

/-- Close the sole analytic premise of the refined optimality/raw interface
from the actual statewise assembly and exact joint-KL chain identities. -/
theorem universalActualLocalComparison :
    RefinedGeneralReference.UniversalActualLocalComparison := by
  intro G n U _ trial u hc hM₁ hMT hM₂ hE₁ hET hE₂ hMean₁ hMeanT hMean₂
  exact localComparison_of_actual_outputs G trial u hc hM₁ hMT hM₂ hE₁ hET hE₂
    hMean₁ hMeanT hMean₂

end GaussianZ.PrimedIntegration

#print axioms GaussianZ.PrimedIntegration.localComparison_of_statewise_replica_actual
#print axioms GaussianZ.PrimedIntegration.localComparison_of_actual_outputs
#print axioms GaussianZ.PrimedIntegration.universalActualLocalComparison
