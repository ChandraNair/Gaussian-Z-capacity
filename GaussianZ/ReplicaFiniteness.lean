import GaussianZ.ReceiverC
import GaussianZ.LateReceiver

/-!
# Finiteness of the actual posterior-replica information quantities

The generic chain rule in `LateReceiver` retains infinite values. Using it
before the specialized finite chain rules avoids any circular finiteness
assumption.
-/

noncomputable section

namespace GaussianZ.PosteriorReplica

open GaussianZ GaussianZ.V11 MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ}

/-- The residual chain identity without a finiteness hypothesis. -/
lemma replicaResidual_information_chain_unconditional
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ] :
    mutualInformation ((extendedJoint Q ρ).map
      (fun p : ReplicaState n => (p.2, (p.1.1.1, residual p)))) =
      mutualInformation (centerReplicaJoint Q ρ) +
        GaussianZ.condMutualInformation Q.ν (residualReplicaConditional Q ρ) := by
  let L : Measure ((Block n × Block n) × Block n) := (extendedJoint Q ρ).map
    (fun p : ReplicaState n => ((p.1.1.1, residual p), p.2))
  have hLmeas : Measurable (fun p : ReplicaState n =>
      ((p.1.1.1, residual p), p.2)) :=
    (measurable_fst.fst.fst.prodMk measurable_residual).prodMk measurable_snd
  haveI : IsProbabilityMeasure L := Measure.isProbabilityMeasure_map hLmeas.aemeasurable
  have h := mutualInformation_chain (extendedJoint Q ρ)
    (fun p : ReplicaState n => p.1.1.1) residual (fun p => p.2)
    (by fun_prop) measurable_residual measurable_snd
  rw [extendedJoint_originalCenter_marginal] at h
  change mutualInformation L = mutualInformation (centerReplicaJoint Q ρ) +
    GaussianZ.condMutualInformation Q.ν (residualReplicaConditional Q ρ) at h
  have hswap : L.map Prod.swap = (extendedJoint Q ρ).map
      (fun p : ReplicaState n => (p.2, (p.1.1.1, residual p))) := by
    dsimp [L]
    rw [Measure.map_map measurable_swap hLmeas]
    rfl
  rw [← hswap, mutualInformation_swap]
  exact h

/-- The full residual/noise chain identity without a finiteness hypothesis. -/
lemma fullReplicaJoint_information_chain_unconditional
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ] :
    mutualInformation (fullReplicaJoint Q ρ) =
      mutualInformation ((extendedJoint Q ρ).map
        (fun p : ReplicaState n => (p.2, (p.1.1.1, residual p)))) +
      GaussianZ.condMutualInformation
        ((extendedJoint Q ρ).map (fun p : ReplicaState n => (p.1.1.1, residual p)))
        (noiseReplicaConditional Q ρ) := by
  let L : Measure (((Block n × Block n) × Block n) × Block n) :=
    (extendedJoint Q ρ).map
      (fun p : ReplicaState n => (((p.1.1.1, residual p), noise p), p.2))
  let B : Measure ((Block n × Block n) × Block n) := (extendedJoint Q ρ).map
    (fun p : ReplicaState n => ((p.1.1.1, residual p), p.2))
  have hLmeas : Measurable (fun p : ReplicaState n =>
      (((p.1.1.1, residual p), noise p), p.2)) :=
    ((measurable_fst.fst.fst.prodMk measurable_residual).prodMk measurable_noise).prodMk
      measurable_snd
  have hBmeas : Measurable (fun p : ReplicaState n =>
      ((p.1.1.1, residual p), p.2)) :=
    (measurable_fst.fst.fst.prodMk measurable_residual).prodMk measurable_snd
  haveI : IsProbabilityMeasure L := Measure.isProbabilityMeasure_map hLmeas.aemeasurable
  haveI : IsProbabilityMeasure B := Measure.isProbabilityMeasure_map hBmeas.aemeasurable
  have h := mutualInformation_chain (extendedJoint Q ρ)
    (fun p : ReplicaState n => (p.1.1.1, residual p)) noise (fun p => p.2)
    (measurable_fst.fst.fst.prodMk measurable_residual) measurable_noise measurable_snd
  change mutualInformation L = mutualInformation B +
    GaussianZ.condMutualInformation
      ((extendedJoint Q ρ).map (fun p : ReplicaState n => (p.1.1.1, residual p)))
      (noiseReplicaConditional Q ρ) at h
  have hswapL : L.map Prod.swap = fullReplicaJoint Q ρ := by
    dsimp [L]
    unfold fullReplicaJoint
    rw [Measure.map_map measurable_swap hLmeas]
    rfl
  have hswapB : B.map Prod.swap = (extendedJoint Q ρ).map
      (fun p : ReplicaState n => (p.2, (p.1.1.1, residual p))) := by
    dsimp [B]
    rw [Measure.map_map measurable_swap hBmeas]
    rfl
  rw [← hswapL, ← hswapB, mutualInformation_swap, mutualInformation_swap]
  exact h

/-- Forgetting the added noise is a coordinate-wise processing of the full
replica law, so residual-replica information is bounded by full information. -/
lemma replicaResidual_information_le_full
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ] :
    mutualInformation ((extendedJoint Q ρ).map
      (fun p : ReplicaState n => (p.2, (p.1.1.1, residual p)))) ≤
      mutualInformation (fullReplicaJoint Q ρ) := by
  have hmap : (fullReplicaJoint Q ρ).map
      (Prod.map (id : Block n → Block n)
        (Prod.fst : (Block n × Block n) × Block n → Block n × Block n)) =
      (extendedJoint Q ρ).map
        (fun p : ReplicaState n => (p.2, (p.1.1.1, residual p))) := by
    unfold fullReplicaJoint
    rw [Measure.map_map (measurable_id.prodMap measurable_fst)
      (measurable_snd.prodMk
        ((measurable_fst.fst.fst.prodMk measurable_residual).prodMk measurable_noise))]
    rfl
  rw [← hmap]
  exact GaussianZ.jointMutualInformation_map_le (fullReplicaJoint Q ρ)
    id Prod.fst measurable_id measurable_fst

/-- All four replica information guards follow from finiteness of the actual
intermediate channel information. -/
theorem replica_information_finite_of_intermediate
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hfin : mutualInformation (intermediateJoint Q ρ) ≠ ⊤) :
    mutualInformation (centerReplicaJoint Q ρ) ≠ ⊤ ∧
    mutualInformation ((extendedJoint Q ρ).map
      (fun p : ReplicaState n => (p.2, (p.1.1.1, residual p)))) ≠ ⊤ ∧
    GaussianZ.condMutualInformation Q.ν (residualReplicaConditional Q ρ) ≠ ⊤ ∧
    GaussianZ.condMutualInformation
      ((extendedJoint Q ρ).map (fun p : ReplicaState n => (p.1.1.1, residual p)))
      (noiseReplicaConditional Q ρ) ≠ ⊤ := by
  have hfull : mutualInformation (fullReplicaJoint Q ρ) ≠ ⊤ := by
    rwa [fullReplicaJoint_information]
  have hres : mutualInformation ((extendedJoint Q ρ).map
      (fun p : ReplicaState n => (p.2, (p.1.1.1, residual p)))) ≠ ⊤ :=
    ne_top_of_le_ne_top hfull (replicaResidual_information_le_full Q ρ)
  have hchainR := replicaResidual_information_chain_unconditional Q ρ
  have hchainF := fullReplicaJoint_information_chain_unconditional Q ρ
  have hcenter : mutualInformation (centerReplicaJoint Q ρ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hres
    calc
      mutualInformation (centerReplicaJoint Q ρ) ≤
          mutualInformation (centerReplicaJoint Q ρ) +
            GaussianZ.condMutualInformation Q.ν (residualReplicaConditional Q ρ) :=
        le_add_right le_rfl
      _ = _ := hchainR.symm
  have hresCond : GaussianZ.condMutualInformation Q.ν
      (residualReplicaConditional Q ρ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hres
    calc
      GaussianZ.condMutualInformation Q.ν (residualReplicaConditional Q ρ) ≤
          mutualInformation (centerReplicaJoint Q ρ) +
            GaussianZ.condMutualInformation Q.ν (residualReplicaConditional Q ρ) :=
        le_add_left le_rfl
      _ = _ := hchainR.symm
  have hnoiseCond : GaussianZ.condMutualInformation
      ((extendedJoint Q ρ).map (fun p : ReplicaState n => (p.1.1.1, residual p)))
      (noiseReplicaConditional Q ρ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hfull
    calc
      GaussianZ.condMutualInformation
          ((extendedJoint Q ρ).map (fun p : ReplicaState n => (p.1.1.1, residual p)))
          (noiseReplicaConditional Q ρ) ≤
          mutualInformation ((extendedJoint Q ρ).map
            (fun p : ReplicaState n => (p.2, (p.1.1.1, residual p)))) +
          GaussianZ.condMutualInformation
            ((extendedJoint Q ρ).map (fun p : ReplicaState n => (p.1.1.1, residual p)))
            (noiseReplicaConditional Q ρ) := le_add_left le_rfl
      _ = _ := hchainF.symm
  exact ⟨hcenter, hres, hresCond, hnoiseCond⟩

/-- Finite second moment of the reproduction marginal gives integrability of
the squared replica error, using the exact original and replica marginals. -/
lemma integrable_replicaError_of_finiteSecondMoment
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hν : HasFiniteSecondMoment Q.ν) :
    Integrable (fun p : ReplicaState n => ‖p.2 - p.1.1.1‖ ^ 2)
      (extendedJoint Q ρ) := by
  have hν' : MemLp id 2 Q.ν :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hν
  have hQ : MemLp (fun p : ReplicaState n => p.1.1.1) 2 (extendedJoint Q ρ) := by
    have hm : MemLp id 2 ((extendedJoint Q ρ).map
        (fun p : ReplicaState n => p.1.1.1)) := by
      rw [extendedJoint_originalCenter_marginal]
      exact hν'
    exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).1 hm
  have hJ : MemLp (fun p : ReplicaState n => p.2) 2 (extendedJoint Q ρ) := by
    have hm : MemLp id 2 ((extendedJoint Q ρ).map
        (fun p : ReplicaState n => p.2)) := by
      rw [extendedJoint_replica_marginal]
      exact hν'
    exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).1 hm
  exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).1 (hJ.sub hQ)

end GaussianZ.PosteriorReplica


namespace GaussianZ.PosteriorReplica

open GaussianZ GaussianZ.V11 MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ}

/-- Field-shaped center guard, for direct use in a receiver constructor. -/
lemma finiteReplicaCenter_of_intermediate
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hfin : mutualInformation (intermediateJoint Q ρ) ≠ ⊤) :
    mutualInformation (centerReplicaJoint Q ρ) ≠ ⊤ :=
  (replica_information_finite_of_intermediate Q ρ hfin).1

/-- Field-shaped residual-replica guard. -/
lemma finiteReplicaResidual_of_intermediate
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hfin : mutualInformation (intermediateJoint Q ρ) ≠ ⊤) :
    mutualInformation ((extendedJoint Q ρ).map
      (fun p : ReplicaState n => (p.2, (p.1.1.1, residual p)))) ≠ ⊤ :=
  (replica_information_finite_of_intermediate Q ρ hfin).2.1

/-- Field-shaped residual conditional-information guard. -/
lemma finiteResidualConditional_of_intermediate
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hfin : mutualInformation (intermediateJoint Q ρ) ≠ ⊤) :
    GaussianZ.condMutualInformation Q.ν (residualReplicaConditional Q ρ) ≠ ⊤ :=
  (replica_information_finite_of_intermediate Q ρ hfin).2.2.1

/-- Field-shaped noise conditional-information guard. -/
lemma finiteNoiseConditional_of_intermediate
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hfin : mutualInformation (intermediateJoint Q ρ) ≠ ⊤) :
    GaussianZ.condMutualInformation
      ((extendedJoint Q ρ).map (fun p : ReplicaState n => (p.1.1.1, residual p)))
      (noiseReplicaConditional Q ρ) ≠ ⊤ :=
  (replica_information_finite_of_intermediate Q ρ hfin).2.2.2

/-- The complete intermediate-receiver identity needs only the actual finite
intermediate channel information, not any of its four derived guards as extra
premises. -/
theorem intermediateReceiver_of_finite_intermediate
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (θ δ : ℝ) (hsum : θ + δ = 1)
    (hfin : mutualInformation (intermediateJoint Q ρ) ≠ ⊤) :
    Q.IQ (addIndependent Q.κ ρ) - θ * replicaResidualInformation Q ρ -
      δ * replicaCenterInformation Q ρ =
    δ * residualConditionalInformation Q ρ + noiseConditionalInformation Q ρ := by
  have h := replica_information_finite_of_intermediate Q ρ hfin
  exact intermediateReceiver_of_actual_chains Q ρ θ δ hsum h.1 h.2.1 h.2.2.1 h.2.2.2

end GaussianZ.PosteriorReplica

#print axioms GaussianZ.PosteriorReplica.replicaResidual_information_chain_unconditional
#print axioms GaussianZ.PosteriorReplica.fullReplicaJoint_information_chain_unconditional
#print axioms GaussianZ.PosteriorReplica.replica_information_finite_of_intermediate
#print axioms GaussianZ.PosteriorReplica.integrable_replicaError_of_finiteSecondMoment
#print axioms GaussianZ.PosteriorReplica.intermediateReceiver_of_finite_intermediate
