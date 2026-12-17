import GaussianZ.GeneralReference

/-!
# F/L/C local interface at an enlarged-feasible contact

This file is the `GeneralReference` counterpart of the statewise replica
assembly.  It uses the actual V11 trial, reproduction measure, kernels, KLs and
mutual informations.  The two rotation gates are derived from the enlarged
contact condition and genuine integrability/subgaussian hypotheses; there is
no `Reference` and hence no hidden `Reference.contact_power` in the statement.

The remaining fields are analytic obligations.  In particular, this file does
not assert their existence for every admissible trial.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace GaussianZ.V11.GeneralReference

open GaussianZ GaussianZ.PosteriorReplica

variable {n : ℕ}

/-- Fixed-state analytic certificate for the enlarged optimized-width route.
Compared with the legacy certificate, rotation is not an extra assumption: it
is proved below from `residualMGF`, finite component KL, and the two displayed
integrability guards. -/
structure StatewiseReplicaCertificate {U : Type} [MeasurableSpace U]
    (G : GeneralReference) (trial : Trial n U) (u : U) (Q : Reproduction n) : Prop where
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
  receiver : PosteriorReplica.ReplicaReceiverCertificate Q (isotropicGaussian 0 G.N₂)
    (addIndependent (addIndependent Q.κ (isotropicGaussian 0 G.N₂)) trial.P_X2)
    G.ell G.N₂ G.C G.θ G.δ

/-- Rotation is discharged directly by the new `Q ≥ A` and contact-margin
fields at the selected width `ell = √(A*Q)`. -/
lemma rotation_of_statewise_replica {U : Type} [MeasurableSpace U]
    (G : GeneralReference) (trial : Trial n U) (u : U) (Q : Reproduction n)
    (h : StatewiseReplicaCertificate G trial u Q) :
    G.β * Q.averagedDiv (addIndependent Q.κ (isotropicGaussian 0 G.N₂)) G.b ≤
      Q.averagedDiv Q.κ G.a := by
  apply G.optimized_reproduction_rotation Q h.receiver.residualMGF _
    h.integrableComponentFirst h.integrableComponentIntermediate
  filter_upwards [h.finiteComponentKL] with q hq
  exact hq.1

/-- Exact generalized statewise local comparison through the actual F/L/C
posterior replica.  No old exact-boundary or fixed-width hypothesis occurs. -/
theorem localComparison_of_statewise_replica {U : Type} [MeasurableSpace U]
    (G : GeneralReference) (trial : Trial n U) (u : U) (Q : Reproduction n)
    (h : StatewiseReplicaCertificate G trial u Q) :
    G.β * G.D_T trial u ≤ G.D₁ trial u + (G.β - 1) * G.D₂ trial u := by
  let ρ : Measure (Block n) := isotropicGaussian 0 G.N₂
  let κL : Kernel (Block n) (Block n) := addIndependent (addIndependent Q.κ ρ) trial.P_X2
  have hmid := PosteriorReplica.receiver_comparison Q ρ κL G.ell G.N₂ G.C G.θ G.δ
    h.receiver
  have hm := mul_le_mul_of_nonneg_left hmid G.beta_pos.le
  change G.β * (G.θ * Q.IQ Q.κ + G.δ * lateInformation Q κL G.C) ≤
    G.β * Q.IQ (addIndependent Q.κ ρ) at hm
  rw [mul_add, ← mul_assoc, G.beta_mul_theta, one_mul,
    ← mul_assoc, G.beta_mul_delta] at hm
  have hr := Algebra.reassembly_identity G.β G.a G.b G.C (varianceTrace Q.ν)
    (G.D₁ trial u) (G.D_T trial u) (G.D₂ trial u)
    (Q.averagedDiv Q.κ G.a) (Q.averagedDiv (addIndependent Q.κ ρ) G.b)
    (Q.averagedDiv κL G.C) (Q.IQ Q.κ) (Q.IQ (addIndependent Q.κ ρ)) (Q.IQ κL)
    G.a_pos G.b_pos G.C_pos G.supporting_weight h.eqFirst h.eqIntermediate h.eqLate
  unfold lateInformation at hm
  have hrot := rotation_of_statewise_replica G trial u Q h
  change G.β * Q.averagedDiv (addIndependent Q.κ ρ) G.b ≤ Q.averagedDiv Q.κ G.a at hrot
  linarith

/-- Scalar fields of the public receiver certificate supplied by every
`GeneralReference`; all other fields remain measure-theoretic obligations. -/
lemma receiver_scalar_obligations (G : GeneralReference) :
    0 < G.ell ∧ 0 < G.N₂ ∧ 0 < G.C ∧ 0 < G.θ ∧ 0 < G.δ ∧
      G.θ + G.δ = 1 ∧
      4 * G.ell ^ 2 + (4 * G.N₂ * G.δ - G.C) * G.ell +
        4 * G.N₂ * G.C * G.θ / G.δ ≤ 0 :=
  ⟨G.ell_pos, G.N₂_pos, G.C_pos, G.theta_pos, G.delta_pos,
    G.theta_add_delta, G.replica_width⟩

end GaussianZ.V11.GeneralReference

#print axioms GaussianZ.V11.GeneralReference.rotation_of_statewise_replica
#print axioms GaussianZ.V11.GeneralReference.localComparison_of_statewise_replica
#print axioms GaussianZ.V11.GeneralReference.receiver_scalar_obligations
