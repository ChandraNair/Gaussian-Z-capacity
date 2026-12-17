import GaussianZ.FirstReceiver
import GaussianZ.ReplicaMoments
import GaussianZ.ReplicaCorrelation

noncomputable section
namespace GaussianZ.PosteriorReplica.FirstReceiverGibbs

open GaussianZ GaussianZ.V11 MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace ProbabilityTheory

/-- Inner products of two differences are integrable whenever all four vector
coordinates are square integrable. -/
lemma integrable_inner_sub_of_memLp
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) (f g h c : Ω → E)
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hh : MemLp h 2 P) (hc : MemLp c 2 P) :
    Integrable (fun x => inner ℝ (f x - g x) (h x - c x)) P := by
  let X := (hf.sub hg).toLp (fun x => f x - g x)
  let Y := (hh.sub hc).toLp (fun x => h x - c x)
  have hi := L2.integrable_inner (𝕜 := ℝ) X Y
  refine hi.congr ?_
  filter_upwards [(hf.sub hg).coeFn_toLp, (hh.sub hc).coeFn_toLp] with x hx hy
  change inner ℝ (X x) (Y x) = inner ℝ (f x - g x) (h x - c x)
  change (X x : E) = f x - g x at hx
  change (Y x : E) = h x - c x at hy
  rw [hx, hy]

/-- Transfer a finite second moment from an explicitly identified projection. -/
lemma memLp_of_map_eq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) (f : Ω → E) (M : Measure E)
    (hf : Measurable f) (hmap : P.map f = M) (hM : MemLp id 2 M) :
    MemLp f 2 P := by
  refine (memLp_map_measure_iff aestronglyMeasurable_id hf.aemeasurable).1 ?_
  rwa [hmap]

/-- The independent-noise marginal of the common replica law is exactly
its original law, not an invented surrogate. -/
lemma extendedJoint_noise_marginal {n : ℕ}
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ] :
    (extendedJoint Q ρ).map (@noise n) = ρ := by
  calc
    (extendedJoint Q ρ).map (@noise n) =
        ((extendedJoint Q ρ).map (fun p : ReplicaState n => p.1)).map Prod.snd := by
      rw [Measure.map_map measurable_snd measurable_fst]
      rfl
    _ = (baseJoint Q ρ).map Prod.snd := by rw [extendedJoint_fst]
    _ = ρ := by unfold baseJoint; exact Measure.snd_prod

/-- The correlation decomposition used in the certificate's residual
orthogonality field.  No divisor appears in this equation. -/
lemma residual_add_noise_correlation_eq_half {n : ℕ}
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hν : HasFiniteSecondMoment Q.ν)
    (hY : HasFiniteSecondMoment (Q.ν.bind ⇑Q.κ))
    (hρ : HasFiniteSecondMoment ρ) :
    (∫ p, inner ℝ (residual p) (p.2 - p.1.1.1) ∂extendedJoint Q ρ) +
      noiseCorrelation Q ρ = replicaError Q ρ / 2 := by
  have hνLp : MemLp id 2 Q.ν :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hν
  have hYLp : MemLp id 2 (Q.ν.bind ⇑Q.κ) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hY
  have hρLp : MemLp id 2 ρ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hρ
  have hQ : MemLp (fun p : ReplicaState n => p.1.1.1) 2 (extendedJoint Q ρ) :=
    memLp_of_map_eq _ _ _ (by fun_prop) (extendedJoint_originalCenter_marginal Q ρ) hνLp
  have hJ : MemLp (fun p : ReplicaState n => p.2) 2 (extendedJoint Q ρ) :=
    memLp_of_map_eq _ _ _ (by fun_prop) (extendedJoint_replica_marginal Q ρ) hνLp
  have hmapY : (extendedJoint Q ρ).map (fun p : ReplicaState n => p.1.1.2) =
      Q.ν.bind ⇑Q.κ := by
    rw [← candidateLaw_fst Q ρ]
    unfold candidateLaw Measure.fst
    rw [Measure.map_map measurable_fst measurable_candidateLaw_map]
    rfl
  have hYmem : MemLp (fun p : ReplicaState n => p.1.1.2) 2 (extendedJoint Q ρ) :=
    memLp_of_map_eq _ _ _ (by fun_prop) hmapY hYLp
  have hN : MemLp (@noise n) 2 (extendedJoint Q ρ) :=
    memLp_of_map_eq _ _ _ measurable_noise (extendedJoint_noise_marginal Q ρ) hρLp
  have hR : Integrable (fun p => inner ℝ (residual p) (p.2 - p.1.1.1))
      (extendedJoint Q ρ) := by
    unfold residual
    exact integrable_inner_sub_of_memLp _ _ _ _ _ hYmem hQ hJ hQ
  have hG : Integrable (fun p => inner ℝ (noise p) (p.2 - p.1.1.1))
      (extendedJoint Q ρ) := by
    have h := integrable_inner_sub_of_memLp (extendedJoint Q ρ) (@noise n)
      (fun _ => (0 : Block n)) (fun p => p.2) (fun p => p.1.1.1) hN (memLp_const 0) hJ hQ
    simpa using h
  have hsplit : (∫ p, inner ℝ (intermediateObservation p.1 - p.1.1.1)
      (p.2 - p.1.1.1) ∂extendedJoint Q ρ) =
      (∫ p, inner ℝ (residual p) (p.2 - p.1.1.1) ∂extendedJoint Q ρ) +
        noiseCorrelation Q ρ := by
    unfold noiseCorrelation
    rw [← integral_add hR hG]
    apply integral_congr_ae
    filter_upwards with p
    rw [show intermediateObservation p.1 - p.1.1.1 = residual p + noise p by
      unfold intermediateObservation residual noise
      abel, inner_add_left]
  rw [← hsplit]
  exact extendedJoint_discrepancy_inner_half_of_output_moments Q ρ hν hY hρ

/-- The certificate's residual-orthogonality field follows from the actual
finite moments, including the `e=0` case. -/
theorem orthogonality_of_output_moments {n : ℕ}
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hν : HasFiniteSecondMoment Q.ν)
    (hY : HasFiniteSecondMoment (Q.ν.bind ⇑Q.κ))
    (hρ : HasFiniteSecondMoment ρ) :
    (∫ p, inner ℝ (residual p) (p.2 - p.1.1.1) ∂extendedJoint Q ρ) =
      replicaError Q ρ * (1/2 - noiseRegressionParameter Q ρ) := by
  have h := residual_add_noise_correlation_eq_half Q ρ hν hY hρ
  calc
    (∫ p, inner ℝ (residual p) (p.2 - p.1.1.1) ∂extendedJoint Q ρ) =
        replicaError Q ρ / 2 - noiseCorrelation Q ρ := by linarith
    _ = replicaError Q ρ * (1/2 - noiseRegressionParameter Q ρ) := by
      by_cases he : replicaError Q ρ = 0
      · have hνLp : MemLp id 2 Q.ν :=
          (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hν
        have hρLp : MemLp id 2 ρ :=
          (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hρ
        have hQ : MemLp (fun p : ReplicaState n => p.1.1.1) 2 (extendedJoint Q ρ) :=
          memLp_of_map_eq _ _ _ (by fun_prop) (extendedJoint_originalCenter_marginal Q ρ) hνLp
        have hJ : MemLp (fun p : ReplicaState n => p.2) 2 (extendedJoint Q ρ) :=
          memLp_of_map_eq _ _ _ (by fun_prop) (extendedJoint_replica_marginal Q ρ) hνLp
        have hN : MemLp (@noise n) 2 (extendedJoint Q ρ) :=
          memLp_of_map_eq _ _ _ measurable_noise (extendedJoint_noise_marginal Q ρ) hρLp
        have hD : MemLp (fun p : ReplicaState n => p.2 - p.1.1.1) 2
            (extendedJoint Q ρ) := hJ.sub hQ
        have hDi : Integrable (fun p : ReplicaState n => ‖p.2 - p.1.1.1‖ ^ 2)
            (extendedJoint Q ρ) :=
          (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).1 hD
        have hNi : Integrable (fun p : ReplicaState n => ‖noise p‖ ^ 2)
            (extendedJoint Q ρ) :=
          (memLp_two_iff_integrable_sq_norm hN.aestronglyMeasurable).1 hN
        have hc := integral_inner_sq_le_of_integrable_sq (extendedJoint Q ρ)
          (@noise n) (fun p => p.2 - p.1.1.1)
          hN.aestronglyMeasurable hNi hD.aestronglyMeasurable hDi
        change (noiseCorrelation Q ρ) ^ 2 ≤
          (∫ p : ReplicaState n, ‖noise p‖ ^ 2 ∂extendedJoint Q ρ) *
            replicaError Q ρ at hc
        rw [he, mul_zero] at hc
        have hnoise : noiseCorrelation Q ρ = 0 := by
          nlinarith [sq_nonneg (noiseCorrelation Q ρ)]
        rw [hnoise, he] at h
        simpa [hnoise, he] using h
      · unfold noiseRegressionParameter
        field_simp [he]

/-- First-receiver bound with the residual orthogonality discharged from
actual output moments, rather than supplied as a further hypothesis. -/
theorem firstReceiver_public_of_output_moments
    {μ : Measure (Block n)} [IsProbabilityMeasure μ] {ℓ : ℝ}
    (A : FirstReceiverGibbs μ ℓ) (hℓ : 0 < ℓ)
    (hμ : HasFiniteSecondMoment μ) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hρ : HasFiniteSecondMoment ρ)
    (hfin : mutualInformation ((extendedJoint A.gibbs.Q ρ).map
      (fun p : ReplicaState n => (p.2, (p.1.1.1, residual p)))) ≠ ⊤)
    (hE : Integrable (fun p : ReplicaState n => ‖p.2-p.1.1.1‖^2)
      (extendedJoint A.gibbs.Q ρ)) :
    A.gibbs.Q.IQ A.gibbs.Q.κ ≤ replicaResidualInformation A.gibbs.Q ρ +
      replicaError A.gibbs.Q ρ * noiseRegressionParameter A.gibbs.Q ρ / ℓ := by
  have hY : HasFiniteSecondMoment (A.gibbs.Q.ν.bind ⇑A.gibbs.Q.κ) := by
    rw [A.gibbs.marginal]
    exact hμ
  exact firstReceiver_public A hℓ hμ ρ hfin hE
    (orthogonality_of_output_moments A.gibbs.Q ρ A.gibbs.finitePower hY hρ)

end GaussianZ.PosteriorReplica.FirstReceiverGibbs

#print axioms GaussianZ.PosteriorReplica.FirstReceiverGibbs.orthogonality_of_output_moments
#print axioms GaussianZ.PosteriorReplica.FirstReceiverGibbs.residual_add_noise_correlation_eq_half
#print axioms GaussianZ.PosteriorReplica.FirstReceiverGibbs.firstReceiver_public_of_output_moments
