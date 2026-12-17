import GaussianZ.ReplicaFiniteness
import GaussianZ.ReplicaAssembly

/-!
# Guard-free actual-data assembly

`ReplicaAssembly` isolates the replica guards.  The exact finiteness lemmas in
`m1.ReplicaFiniteness` discharge them from the actual intermediate channel MI;
that MI is finite by DPI from the attained Gibbs reproduction.  Squared error
is integrable because both the original center and the replica have the finite-
second-moment reproduction marginal.
-/

noncomputable section

namespace GaussianZ.V11.GeneralReference

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace ProbabilityTheory
open GaussianZ GaussianZ.PosteriorReplica
open GaussianZ.PosteriorReplica.FirstReceiverGibbs

variable {n : ℕ} {U : Type} [MeasurableSpace U]

/-- The complete generalized statewise certificate from actual output data and
an attained RD/Gibbs reproduction.  There are no replica-finiteness, squared-
error, F, L, C, or rotation hypotheses left in this statement. -/
theorem statewiseReplicaCertificate_of_gibbs_actual
    (G : GeneralReference) (trial : Trial n U) (u : U)
    (A : FirstReceiverGibbs (trial.P_Y1_given_U u) G.ell)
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
    StatewiseReplicaCertificate G trial u A.gibbs.Q := by
  let ρ : Measure (Block n) := isotropicGaussian 0 G.N₂
  have hfinIntermediate : mutualInformation (intermediateJoint A.gibbs.Q ρ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top A.gibbs.finiteMI
    dsimp [intermediateJoint, ρ]
    exact mutualInformation_addIndependent_le A.gibbs.Q.ν A.gibbs.Q.κ
      (isotropicGaussian 0 G.N₂)
  obtain ⟨hfinI, hfinS, hfinZ, hfinG⟩ :=
    replica_information_finite_of_intermediate A.gibbs.Q ρ hfinIntermediate
  exact statewiseReplicaCertificate_of_gibbs G trial u A hc hM₁ hMT hM₂ hE₁ hET hE₂
    hMean₁ hMeanT hMean₂ hfinI hfinS hfinZ hfinG
    (integrable_replicaError_of_finiteSecondMoment A.gibbs.Q ρ A.gibbs.finitePower)

/-- RD attainment yields a reproduction with the entire generalized statewise
replica certificate, using only the usual actual conditional-output data.
In particular, this is not an existential Gaussian-achievability assertion. -/
theorem exists_statewiseReplicaCertificate_actual
    (G : GeneralReference) (trial : Trial n U) (u : U)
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
    ∃ Q : Reproduction n, StatewiseReplicaCertificate G trial u Q := by
  obtain ⟨A⟩ := exists_firstReceiverGibbs (trial.P_Y1_given_U u) hM₁ G.ell G.ell_pos
  exact ⟨A.gibbs.Q, statewiseReplicaCertificate_of_gibbs_actual G trial u A hc
    hM₁ hMT hM₂ hE₁ hET hE₂ hMean₁ hMeanT hMean₂⟩

/-- The resulting exact statewise local comparison.  This is only the fixed-
state block comparison; no unconditional capacity statement is made. -/
theorem localComparison_of_actual_outputs
    (G : GeneralReference) (trial : Trial n U) (u : U)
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
  obtain ⟨Q, hQ⟩ := exists_statewiseReplicaCertificate_actual G trial u hc
    hM₁ hMT hM₂ hE₁ hET hE₂ hMean₁ hMeanT hMean₂
  exact localComparison_of_statewise_replica G trial u Q hQ

end GaussianZ.V11.GeneralReference

#print axioms GaussianZ.V11.GeneralReference.statewiseReplicaCertificate_of_gibbs_actual
#print axioms GaussianZ.V11.GeneralReference.exists_statewiseReplicaCertificate_actual
#print axioms GaussianZ.V11.GeneralReference.localComparison_of_actual_outputs
