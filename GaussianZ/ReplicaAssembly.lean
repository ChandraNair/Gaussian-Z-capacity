import GaussianZ.GeneralReferenceReplica
import GaussianZ.FirstReceiverOrthogonality
import GaussianZ.LateReceiver
import GaussianZ.ReceiverC

/-!
# Assembly of the generalized statewise replica certificate

This file contains only the actual-data assembly layer.  The four replica
information finiteness statements and integrability of the squared replica
error are explicit inputs; they are proved separately from the finite
intermediate joint information.  No F/L/C receiver conclusion is an input.
-/

noncomputable section

namespace GaussianZ.V11.GeneralReference

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace ProbabilityTheory
open GaussianZ GaussianZ.PosteriorReplica
open GaussianZ.PosteriorReplica.FirstReceiverGibbs

variable {n : ℕ} {U : Type} [MeasurableSpace U]

/-- Construct the complete generalized certificate from an attained Gibbs
reproduction and actual conditional-output moments, entropies and means.

The five hypotheses `hfinI`, `hfinS`, `hfinZ`, `hfinG`, `hError` are precisely
the local replica guards.  Everything else in the receiver certificate,
including its first, late and C conclusions and its orthogonality identity,
is derived here. -/
theorem statewiseReplicaCertificate_of_gibbs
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
    (hMean₂ : mean (trial.P_Y2_given_U G.N₂ u) = mean (trial.P_X1_given_U u))
    (hfinI : mutualInformation (centerReplicaJoint A.gibbs.Q
      (isotropicGaussian 0 G.N₂)) ≠ ⊤)
    (hfinS : mutualInformation ((extendedJoint A.gibbs.Q
      (isotropicGaussian 0 G.N₂)).map
      (fun p : ReplicaState n => (p.2, (p.1.1.1, residual p)))) ≠ ⊤)
    (hfinZ : GaussianZ.condMutualInformation A.gibbs.Q.ν
      (residualReplicaConditional A.gibbs.Q (isotropicGaussian 0 G.N₂)) ≠ ⊤)
    (hfinG : GaussianZ.condMutualInformation
      ((extendedJoint A.gibbs.Q (isotropicGaussian 0 G.N₂)).map
        (fun p : ReplicaState n => (p.1.1.1, residual p)))
      (noiseReplicaConditional A.gibbs.Q (isotropicGaussian 0 G.N₂)) ≠ ⊤)
    (hError : Integrable (fun p : ReplicaState n => ‖p.2-p.1.1.1‖^2)
      (extendedJoint A.gibbs.Q (isotropicGaussian 0 G.N₂))) :
    StatewiseReplicaCertificate G trial u A.gibbs.Q := by
  let Q := A.gibbs.Q
  let ρ : Measure (Block n) := isotropicGaussian 0 G.N₂
  let κT : Kernel (Block n) (Block n) := addIndependent Q.κ ρ
  let κL : Kernel (Block n) (Block n) := addIndependent κT trial.P_X2
  let _ : IsMarkovKernel κT := by
    dsimp [κT]
    infer_instance
  let _ : IsMarkovKernel κL := by
    dsimp [κL]
    infer_instance
  have hρ : HasFiniteSecondMoment ρ := by
    dsimp [ρ]
    exact isotropicGaussian_finiteSecondMoment 0 G.N₂
  have hbind : Q.ν.bind ⇑Q.κ = trial.P_Y1_given_U u := A.gibbs.marginal
  have hBindT : Q.ν.bind ⇑κT = trial.P_T_given_U G.N₂ u := by
    dsimp [κT, ρ]
    rw [bind_addIndependent, hbind, Trial.P_T_given_U, addIndependent_apply]
  have hBindL : Q.ν.bind ⇑κL = trial.P_Y2_given_U G.N₂ u := by
    dsimp [κL]
    rw [bind_addIndependent, hBindT, Trial.P_Y2_given_U, addIndependent_apply]
  have hM₁' : HasFiniteSecondMoment (Q.ν.bind ⇑Q.κ) := by
    rw [hbind]
    exact hM₁
  have hMT' : HasFiniteSecondMoment (Q.ν.bind ⇑κT) := by
    rw [hBindT]
    exact hMT
  have hM₂' : HasFiniteSecondMoment (Q.ν.bind ⇑κL) := by
    rw [hBindL]
    exact hM₂
  have hMeanQT : ∀ᵐ q ∂Q.ν, mean (κT q) = q := by
    filter_upwards [A.gibbs.posteriorMean,
      Measure.ae_integrable_of_integrable_comp hM₁'] with q hm hp
    dsimp [κT, ρ]
    rw [addIndependent_apply, mean_independentSum _ _ hp
      (isotropicGaussian_finiteSecondMoment 0 G.N₂), hm,
      mean_isotropicGaussian, add_zero]
  have hMeanQL : ∀ᵐ q ∂Q.ν, mean (κL q) = q := by
    filter_upwards [hMeanQT, Measure.ae_integrable_of_integrable_comp hMT'] with q hm hp
    dsimp [κL]
    rw [addIndependent_apply, mean_independentSum _ _ hp trial.finitePower_X2,
      hm, hc.2, add_zero]
  have hIT : mutualInformation (Q.ν.compProd κT) ≠ ⊤ := by
    apply ne_top_of_le_ne_top A.gibbs.finiteMI
    dsimp [κT, ρ]
    exact mutualInformation_addIndependent_le Q.ν Q.κ (isotropicGaussian 0 G.N₂)
  have hIL : mutualInformation (Q.ν.compProd κL) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hIT
    dsimp [κL]
    exact mutualInformation_addIndependent_le Q.ν κT trial.P_X2
  obtain ⟨_, hFin₁, hInt₁, hEq₁⟩ :=
    ComponentIdentity.component_identity Q.ν Q.κ A.gibbs.finitePower hM₁'
      (by rw [hbind]; exact hE₁) A.gibbs.finiteMI A.gibbs.posteriorMean G.a G.a_pos
  obtain ⟨_, hFinT, hIntT, hEqT⟩ :=
    ComponentIdentity.component_identity Q.ν κT A.gibbs.finitePower hMT'
      (by rw [hBindT]; exact hET) hIT hMeanQT G.b G.b_pos
  obtain ⟨_, hFinL, hIntL, hEqL⟩ :=
    ComponentIdentity.component_identity Q.ν κL A.gibbs.finitePower hM₂'
      (by rw [hBindL]; exact hE₂) hIL hMeanQL G.C G.C_pos
  have hOrth : (∫ p, inner ℝ (residual p) (p.2-p.1.1.1) ∂extendedJoint Q ρ) =
      replicaError Q ρ * (1/2-noiseRegressionParameter Q ρ) := by
    exact orthogonality_of_output_moments Q ρ A.gibbs.finitePower hM₁' hρ
  have hFirst : Q.IQ Q.κ ≤ replicaResidualInformation Q ρ +
      replicaError Q ρ * noiseRegressionParameter Q ρ / G.ell := by
    exact firstReceiver_public_of_output_moments A G.ell_pos hM₁ ρ hρ hfinS hError
  have hLate : lateInformation Q κL G.C ≤ replicaCenterInformation Q ρ +
      replicaError Q ρ / (2*G.C) := by
    exact lateInformation_le_replicaCenter Q ρ κL G.C_pos A.gibbs.finitePower
      hM₂' (by rw [hBindL]; exact hE₂) hIL hfinI hMeanQL hError
  have hNoiseMGF : DirectionalSubgaussian G.N₂ ρ := by
    dsimp [ρ]
    exact directionalSubgaussian_isotropicGaussian G.N₂ G.N₂_pos.le
  obtain ⟨hChain, hResidual, hNoise⟩ :=
    receiverC_of_actual_fibers Q ρ G.ell G.N₂ G.θ G.δ G.ell_pos G.N₂_pos
      G.theta_add_delta A.gibbs.subgaussian hNoiseMGF hfinI hfinS hfinZ hfinG
      hError hOrth
  have hReceiver : ReplicaReceiverCertificate Q ρ κL G.ell G.N₂ G.C G.θ G.δ := {
    ell_pos := G.ell_pos
    N_pos := G.N₂_pos
    w_pos := G.C_pos
    theta_pos := G.theta_pos
    delta_pos := G.delta_pos
    theta_add_delta := G.theta_add_delta
    finitePower := A.gibbs.finitePower
    centeredResidual := A.gibbs.posteriorMean
    residualMGF := A.gibbs.subgaussian
    noiseMGF := hNoiseMGF
    finiteIQFirst := A.gibbs.finiteMI
    finiteIQIntermediate := hIT
    finiteIQLate := hIL
    finiteReplicaCenter := hfinI
    finiteReplicaResidual := hfinS
    finiteResidualConditional := hfinZ
    finiteNoiseConditional := hfinG
    integrableError := hError
    orthogonality := hOrth
    firstReceiver := hFirst
    lateReceiver := hLate
    intermediateReceiver := hChain
    residualRegression := hResidual
    noiseRegression := hNoise
    width := G.replica_width
  }
  rw [hbind, hMean₁] at hEq₁
  rw [hBindT, hMeanT] at hEqT
  rw [hBindL, hMean₂] at hEqL
  refine {
    finitePower := A.gibbs.finitePower
    finiteFirstMoment := hM₁
    finiteIntermediateMoment := hMT
    finiteLateMoment := hM₂
    finiteFirstEntropy := hE₁
    finiteIntermediateEntropy := hET
    finiteLateEntropy := hE₂
    finiteIQFirst := A.gibbs.finiteMI
    finiteIQIntermediate := hIT
    finiteIQLate := hIL
    finiteComponentKL := ?_
    integrableComponentFirst := hInt₁
    integrableComponentIntermediate := hIntT
    marginalFirst := hbind
    marginalIntermediate := hBindT
    marginalLate := hBindL
    eqFirst := hEq₁
    eqIntermediate := hEqT
    eqLate := hEqL
    receiver := hReceiver
  }
  filter_upwards [hFin₁, hFinT, hFinL] with q h₁ hT hL
  exact ⟨h₁, hT, hL⟩

end GaussianZ.V11.GeneralReference

#print axioms GaussianZ.V11.GeneralReference.statewiseReplicaCertificate_of_gibbs
