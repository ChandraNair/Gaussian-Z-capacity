import GaussianZ.RefinedGeneralReference
import GaussianZ.FirstReceiverOrthogonality
import GaussianZ.LateReceiver
import GaussianZ.ReceiverC
import GaussianZ.ReplicaFiniteness
import GaussianZ.RefinedReceiver
import GaussianZ.EnlargedRotationPrime
import GaussianZ.EnlargedJointAssembly

/-!
# Actual arbitrary-width statewise replica assembly

The analytic receiver facts are obtained from an attained Gibbs reproduction
and the actual conditional output data.  The local comparison uses Lemma 13',
Lemma 15'/(H), nonnegativity of `B_s`, and the exact joint brackets.
-/

noncomputable section

namespace GaussianZ.V11.RefinedGeneralReference

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace ProbabilityTheory
open GaussianZ GaussianZ.PosteriorReplica
open GaussianZ.PosteriorReplica.FirstReceiverGibbs

variable {n : ℕ} {U : Type} [MeasurableSpace U]

/-- Fixed-state actual-data certificate for the primed argument.  Unlike the
legacy certificate, the receiver has no width polynomial and no old margin. -/
structure StatewiseReplicaCertificate
    (G : RefinedGeneralReference) (trial : Trial n U) (u : U)
    (Q : Reproduction n) : Prop where
  finitePower : HasFiniteSecondMoment Q.ν
  finiteFirstMoment : HasFiniteSecondMoment (trial.P_Y1_given_U u)
  finiteIntermediateMoment : HasFiniteSecondMoment (trial.P_T_given_U G.N₂ u)
  finiteLateMoment : HasFiniteSecondMoment (trial.P_Y2_given_U G.N₂ u)
  finiteFirstEntropy : HasFiniteDifferentialEntropy (trial.P_Y1_given_U u)
  finiteIntermediateEntropy : HasFiniteDifferentialEntropy (trial.P_T_given_U G.N₂ u)
  finiteLateEntropy : HasFiniteDifferentialEntropy (trial.P_Y2_given_U G.N₂ u)
  finiteIQFirst : mutualInformation (Q.ν.compProd Q.κ) ≠ ⊤
  finiteIQIntermediate : mutualInformation
    (Q.ν.compProd (addIndependent Q.κ (isotropicGaussian 0 G.N₂))) ≠ ⊤
  finiteIQLate : mutualInformation (Q.ν.compProd
    (addIndependent (addIndependent Q.κ (isotropicGaussian 0 G.N₂)) trial.P_X2)) ≠ ⊤
  finiteComponentKL : ∀ᵐ q ∂Q.ν,
    KL (Q.κ q) (isotropicGaussian q G.a) ≠ ⊤ ∧
    KL (addIndependent Q.κ (isotropicGaussian 0 G.N₂) q)
      (isotropicGaussian q G.b) ≠ ⊤ ∧
    KL (addIndependent (addIndependent Q.κ (isotropicGaussian 0 G.N₂)) trial.P_X2 q)
      (isotropicGaussian q G.C) ≠ ⊤
  integrableComponentFirst : Integrable
    (fun q => KLReal (Q.κ q) (isotropicGaussian q G.a)) Q.ν
  integrableComponentIntermediate : Integrable (fun q => KLReal
    (addIndependent Q.κ (isotropicGaussian 0 G.N₂) q)
    (isotropicGaussian q G.b)) Q.ν
  marginalFirst : Q.ν.bind ⇑Q.κ = trial.P_Y1_given_U u
  marginalIntermediate : Q.ν.bind ⇑(addIndependent Q.κ (isotropicGaussian 0 G.N₂)) =
    trial.P_T_given_U G.N₂ u
  marginalLate : Q.ν.bind
      ⇑(addIndependent (addIndependent Q.κ (isotropicGaussian 0 G.N₂)) trial.P_X2) =
    trial.P_Y2_given_U G.N₂ u
  eqFirst : G.D₁ trial u = Q.averagedDiv Q.κ G.a +
    varianceTrace Q.ν / (2 * G.a) - Q.IQ Q.κ
  eqIntermediate : G.D_T trial u =
    Q.averagedDiv (addIndependent Q.κ (isotropicGaussian 0 G.N₂)) G.b +
      varianceTrace Q.ν / (2 * G.b) -
        Q.IQ (addIndependent Q.κ (isotropicGaussian 0 G.N₂))
  eqLate : G.D₂ trial u = Q.averagedDiv
      (addIndependent (addIndependent Q.κ (isotropicGaussian 0 G.N₂)) trial.P_X2) G.C +
      varianceTrace Q.ν / (2 * G.C) - Q.IQ
        (addIndependent (addIndependent Q.κ (isotropicGaussian 0 G.N₂)) trial.P_X2)
  posteriorMean : ∀ᵐ q ∂Q.ν, mean (Q.κ q) = q
  intermediateMean : ∀ᵐ q ∂Q.ν,
    mean (addIndependent Q.κ (isotropicGaussian 0 G.N₂) q) = q
  residualMGF : ∀ᵐ q ∂Q.ν, DirectionalSubgaussianAbout G.ell (Q.κ q) q
  receiver : PosteriorReplica.RefinedReplicaReceiverCertificate Q
    (isotropicGaussian 0 G.N₂)
    (addIndependent (addIndependent Q.κ (isotropicGaussian 0 G.N₂)) trial.P_X2)
    G.ell G.N₂ G.C G.θ G.δ

/-- Construct the primed certificate from an attained Gibbs reproduction and
actual conditional-output moments, entropies and means. -/
theorem statewiseReplicaCertificate_of_gibbs_actual
    (G : RefinedGeneralReference) (trial : Trial n U) (u : U)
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
  let Q := A.gibbs.Q
  let ρ : Measure (Block n) := isotropicGaussian 0 G.N₂
  let κT : Kernel (Block n) (Block n) := addIndependent Q.κ ρ
  let κL : Kernel (Block n) (Block n) := addIndependent κT trial.P_X2
  let _ : IsMarkovKernel κT := by dsimp [κT]; infer_instance
  let _ : IsMarkovKernel κL := by dsimp [κL]; infer_instance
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
  have hM₁' : HasFiniteSecondMoment (Q.ν.bind ⇑Q.κ) := by rwa [hbind]
  have hMT' : HasFiniteSecondMoment (Q.ν.bind ⇑κT) := by rwa [hBindT]
  have hM₂' : HasFiniteSecondMoment (Q.ν.bind ⇑κL) := by rwa [hBindL]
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
  have hfinIntermediate : mutualInformation (intermediateJoint Q ρ) ≠ ⊤ := hIT
  obtain ⟨hfinI, hfinS, hfinZ, hfinG⟩ :=
    replica_information_finite_of_intermediate Q ρ hfinIntermediate
  have hError : Integrable (fun p : ReplicaState n => ‖p.2-p.1.1.1‖^2)
      (extendedJoint Q ρ) := integrable_replicaError_of_finiteSecondMoment Q ρ A.gibbs.finitePower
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
  have hReceiver : RefinedReplicaReceiverCertificate Q ρ κL G.ell G.N₂ G.C G.θ G.δ := {
    ell_pos := G.ell_pos
    N_pos := G.N₂_pos
    w_pos := G.C_pos
    theta_pos := G.theta_pos
    delta_pos := G.delta_pos
    theta_add_delta := G.theta_add_delta
    firstReceiver := hFirst
    lateReceiver := hLate
    intermediateReceiver := hChain
    residualRegression := hResidual
    noiseRegression := hNoise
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
    posteriorMean := A.gibbs.posteriorMean
    intermediateMean := hMeanQT
    residualMGF := A.gibbs.subgaussian
    receiver := hReceiver
  }
  filter_upwards [hFin₁, hFinT, hFinL] with q h₁ hT hL
  exact ⟨h₁, hT, hL⟩

/-- RD attainment yields the primed statewise certificate from actual output
data alone. -/
theorem exists_statewiseReplicaCertificate_actual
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
    ∃ Q : Reproduction n, StatewiseReplicaCertificate G trial u Q := by
  obtain ⟨A⟩ := exists_firstReceiverGibbs (trial.P_Y1_given_U u) hM₁ G.ell G.ell_pos
  exact ⟨A.gibbs.Q, statewiseReplicaCertificate_of_gibbs_actual G trial u A hc
    hM₁ hMT hM₂ hE₁ hET hE₂ hMean₁ hMeanT hMean₂⟩

/-- Local comparison from the actual certificate.  This version isolates the
centered joint KL guard so that its independent finiteness proof can be plugged
in without changing any receiver or bracket code. -/
theorem localComparison_of_statewise_replica_of_jointKL
    (G : RefinedGeneralReference) (trial : Trial n U) (u : U) (Q : Reproduction n)
    (h : StatewiseReplicaCertificate G trial u Q)
    (hKL : KL ((Q.ν.compProd (centerReplicaConditional Q (isotropicGaussian 0 G.N₂))).compProd
        (intermediateResidualGivenCenterReplicaConditional Q (isotropicGaussian 0 G.N₂)))
      ((Q.ν.compProd (centerReplicaConditional Q (isotropicGaussian 0 G.N₂))).prod
        (isotropicGaussian 0 G.b)) ≠ ⊤) :
    G.β * G.D_T trial u ≤ G.D₁ trial u + (G.β - 1) * G.D₂ trial u := by
  let ρ : Measure (Block n) := isotropicGaussian 0 G.N₂
  let κT : Kernel (Block n) (Block n) := addIndependent Q.κ ρ
  let κL : Kernel (Block n) (Block n) := addIndependent κT trial.P_X2
  let _ : IsMarkovKernel κT := by dsimp [κT]; infer_instance
  let _ : IsMarkovKernel κL := by dsimp [κL]; infer_instance
  have hρ : HasFiniteSecondMoment ρ := by
    dsimp [ρ]
    exact isotropicGaussian_finiteSecondMoment 0 G.N₂
  have hY : HasFiniteSecondMoment (Q.ν.bind ⇑Q.κ) := by
    rw [h.marginalFirst]
    exact h.finiteFirstMoment
  have hfinC : mutualInformation (intermediateJoint Q ρ) ≠ ⊤ := h.finiteIQIntermediate
  have hmid := refined_receiver_comparison_actual Q ρ κL G.ell G.N₂ G.C G.θ G.δ G.a G.s
    h.receiver h.finitePower hY hρ hfinC hKL G.b_pos G.s_nonneg G.s_le_delta
  change replicaError Q ρ / 2 * refinedB G.ell G.N₂ G.C G.a G.θ G.δ G.s
      (noiseRegressionParameter Q ρ) ≤
    G.s * Q.averagedDiv κT G.b + Q.IQ κT - G.θ * Q.IQ Q.κ -
      G.δ * lateInformation Q κL G.C at hmid
  have hrot := ITALogSobolev.EnlargedRotation.reproduction_rotation_arbitrary_width
    Q G.a G.N₂ G.ell G.a_pos G.N₂_pos.le G.a_le_ell h.residualMGF
    (h.finiteComponentKL.mono fun _ hq => hq.1)
    h.integrableComponentFirst h.integrableComponentIntermediate
  change Q.averagedDiv κT G.b ≤
    (G.a / G.b * (1 + 5 * G.N₂ / (2 * G.ell + 3 * G.a)) ^ (-((2 : ℝ) / 5))) *
      Q.averagedDiv Q.κ G.a at hrot
  have hH := ITALogSobolev.EnlargedRotation.theta_DY_sub_DT_ge_s_DT
    (A := G.a) (N := G.N₂) (Q := G.P₂) (ell := G.ell) (s := G.s)
    (DY := Q.averagedDiv Q.κ G.a) (DT := Q.averagedDiv κT G.b)
    G.a_pos G.N₂_pos G.P₂_pos G.a_le_ell G.s_nonneg
    (averagedDiv_nonneg Q Q.κ G.a) hrot G.rotationGate
  have hrotation : (1 + G.s) * Q.averagedDiv κT G.b ≤
      G.θ * Q.averagedDiv Q.κ G.a := by
    rw [G.theta_eq_enlarged]
    linarith
  have hB : 0 ≤ refinedB G.ell G.N₂ G.C G.a G.θ G.δ G.s
      (noiseRegressionParameter Q ρ) := by
    exact G.quadratic_nonneg (noiseRegressionParameter Q ρ)
  have hnonneg : 0 ≤ replicaError Q ρ / 2 *
      refinedB G.ell G.N₂ G.C G.a G.θ G.δ G.s (noiseRegressionParameter Q ρ) :=
    mul_nonneg (div_nonneg (replicaError_nonneg Q ρ) (by norm_num)) hB
  have hinformation : 0 ≤ Enlarged.JointAudit.informationBracket G.θ G.δ G.s
      (Q.averagedDiv κT G.b) (Q.averagedDiv κL G.C) (Q.IQ Q.κ) (Q.IQ κT) (Q.IQ κL) := by
    unfold Enlarged.JointAudit.informationBracket
    exact hnonneg.trans hmid
  exact Enlarged.JointAudit.localComparison_of_disintegrations
    G.β G.θ G.δ G.s G.a G.b G.C (varianceTrace Q.ν)
    (G.D₁ trial u) (G.D_T trial u) (G.D₂ trial u)
    (Q.averagedDiv Q.κ G.a) (Q.averagedDiv κT G.b) (Q.averagedDiv κL G.C)
    (Q.IQ Q.κ) (Q.IQ κT) (Q.IQ κL)
    G.a_pos G.b_pos G.C_pos G.theta_pos G.supporting_weight
    G.beta_mul_theta G.beta_mul_delta h.eqFirst h.eqIntermediate h.eqLate
    hrotation hinformation

end GaussianZ.V11.RefinedGeneralReference

#print axioms GaussianZ.V11.RefinedGeneralReference.statewiseReplicaCertificate_of_gibbs_actual
#print axioms GaussianZ.V11.RefinedGeneralReference.exists_statewiseReplicaCertificate_actual
#print axioms GaussianZ.V11.RefinedGeneralReference.localComparison_of_statewise_replica_of_jointKL
