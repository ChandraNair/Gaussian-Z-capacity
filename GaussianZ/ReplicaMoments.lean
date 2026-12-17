import GaussianZ.PosteriorReplica
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
namespace GaussianZ.PosteriorReplica

open GaussianZ GaussianZ.V11 MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

/-- If `(T,Q)` and `(T,J)` have the same law, the replica discrepancy is
orthogonal to the original posterior error.  The three `MemLp` hypotheses are
exactly the finite-second-moment inputs needed to expand the squares. -/
lemma posterior_discrepancy_inner_half
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure ((E × E) × E))
    (hlaw : P.map (fun p => (p.1.2, p.1.1)) = P.map (fun p => (p.1.2, p.2)))
    (hQ : MemLp (fun p : (E × E) × E => p.1.1) 2 P)
    (hT : MemLp (fun p : (E × E) × E => p.1.2) 2 P)
    (hJ : MemLp (fun p : (E × E) × E => p.2) 2 P) :
    (∫ p, inner ℝ (p.1.2 - p.1.1) (p.2 - p.1.1) ∂P) =
      (∫ p, ‖p.2 - p.1.1‖ ^ 2 ∂P) / 2 := by
  have hTQ : Integrable (fun p : (E × E) × E => ‖p.1.2 - p.1.1‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).1 (hT.sub hQ)
  have hTJ : Integrable (fun p : (E × E) × E => ‖p.1.2 - p.2‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).1 (hT.sub hJ)
  have hE : Integrable (fun p : (E × E) × E => ‖p.2 - p.1.1‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).1 (hJ.sub hQ)
  have hInner : Integrable (fun p : (E × E) × E =>
      inner ℝ (p.1.2 - p.1.1) (p.2 - p.1.1)) P := by
    let X := (hT.sub hQ).toLp (fun p : (E × E) × E => p.1.2 - p.1.1)
    let Y := (hJ.sub hQ).toLp (fun p : (E × E) × E => p.2 - p.1.1)
    have h := L2.integrable_inner (𝕜 := ℝ) X Y
    refine h.congr ?_
    filter_upwards [MemLp.coeFn_toLp (hT.sub hQ),
      MemLp.coeFn_toLp (hJ.sub hQ)] with p hXp hYp
    change (X p : E) = p.1.2 - p.1.1 at hXp
    change (Y p : E) = p.2 - p.1.1 at hYp
    rw [hXp, hYp]
  have hdist : (∫ p : (E × E) × E, ‖p.1.2 - p.2‖ ^ 2 ∂P) =
      ∫ p : (E × E) × E, ‖p.1.2 - p.1.1‖ ^ 2 ∂P := by
    calc
      (∫ p : (E × E) × E, ‖p.1.2 - p.2‖ ^ 2 ∂P) =
          ∫ r : E × E, ‖r.1-r.2‖ ^ 2 ∂P.map (fun p => (p.1.2, p.2)) :=
        (integral_map (φ := fun p : (E × E) × E => (p.1.2, p.2))
          (f := fun r : E × E => ‖r.1-r.2‖ ^ 2) (by fun_prop) (by fun_prop)).symm
      _ = ∫ r : E × E, ‖r.1-r.2‖ ^ 2 ∂P.map (fun p => (p.1.2, p.1.1)) := by
        rw [hlaw]
      _ = (∫ p : (E × E) × E, ‖p.1.2 - p.1.1‖ ^ 2 ∂P) :=
        integral_map (φ := fun p : (E × E) × E => (p.1.2, p.1.1))
          (f := fun r : E × E => ‖r.1-r.2‖ ^ 2) (by fun_prop) (by fun_prop)
  have hpoint : ∀ p : (E × E) × E,
      ‖p.1.2 - p.2‖ ^ 2 - ‖p.1.2 - p.1.1‖ ^ 2 =
        ‖p.2 - p.1.1‖ ^ 2 - 2 * inner ℝ (p.1.2 - p.1.1) (p.2 - p.1.1) := by
    intro p
    simp only [norm_sub_sq_real, inner_sub_left, inner_sub_right,
      real_inner_self_eq_norm_sq]
    rw [real_inner_comm p.1.1 p.2]
    ring
  have hzero : (∫ p : (E × E) × E,
      (‖p.1.2 - p.2‖ ^ 2 - ‖p.1.2 - p.1.1‖ ^ 2) ∂P) = 0 := by
    rw [integral_sub hTJ hTQ, hdist, sub_self]
  simp_rw [hpoint] at hzero
  rw [integral_sub hE (hInner.const_mul 2), integral_const_mul] at hzero
  linarith


/-- The `(Q,T,J)` coordinates of the actual common replica law. -/
def posteriorCoordinates {n : ℕ} (p : ReplicaState n) :
    (Block n × Block n) × Block n :=
  ((p.1.1.1, intermediateObservation p.1), p.2)

lemma measurable_posteriorCoordinates {n : ℕ} :
    Measurable (@posteriorCoordinates n) := by
  exact (measurable_fst.fst.fst.prodMk
    (measurable_intermediateObservation.comp measurable_fst)).prodMk measurable_snd

/-- The joint law of `(Q,T,J)`, with `T` the actual noised intermediate output. -/
def posteriorTriple {n : ℕ} (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : Measure ((Block n × Block n) × Block n) :=
  (extendedJoint Q ρ).map posteriorCoordinates

lemma posteriorTriple_time_center {n : ℕ} (Q : Reproduction n)
    (ρ : Measure (Block n)) [IsProbabilityMeasure ρ] :
    (posteriorTriple Q ρ).map (fun p => (p.1.2, p.1.1)) =
      (intermediateJoint Q ρ).map Prod.swap := by
  have hqt : Measurable (fun p : ReplicaState n =>
      (p.1.1.1, intermediateObservation p.1)) :=
    measurable_fst.fst.fst.prodMk
      (measurable_intermediateObservation.comp measurable_fst)
  calc
    (posteriorTriple Q ρ).map (fun p => (p.1.2, p.1.1)) =
        (extendedJoint Q ρ).map
          (fun p : ReplicaState n => (intermediateObservation p.1, p.1.1.1)) := by
      unfold posteriorTriple
      rw [Measure.map_map (by fun_prop) measurable_posteriorCoordinates]
      rfl
    _ = ((extendedJoint Q ρ).map
          (fun p : ReplicaState n => (p.1.1.1, intermediateObservation p.1))).map
            Prod.swap := by
      rw [Measure.map_map measurable_swap hqt]
      rfl
    _ = (intermediateJoint Q ρ).map Prod.swap := by
      rw [extendedJoint_original_intermediate]

lemma posteriorTriple_time_replica {n : ℕ} (Q : Reproduction n)
    (ρ : Measure (Block n)) [IsProbabilityMeasure ρ] :
    (posteriorTriple Q ρ).map (fun p => (p.1.2, p.2)) =
      (intermediateJoint Q ρ).map Prod.swap := by
  calc
    (posteriorTriple Q ρ).map (fun p => (p.1.2, p.2)) =
        (extendedJoint Q ρ).map
          (fun p : ReplicaState n => (intermediateObservation p.1, p.2)) := by
      unfold posteriorTriple
      rw [Measure.map_map (by fun_prop) measurable_posteriorCoordinates]
      rfl
    _ = (intermediateJoint Q ρ).map Prod.swap :=
      extendedJoint_replica_intermediate Q ρ

/-- On the actual posterior-replica law, the orthogonality identity holds in
ordinary Bochner integrals as soon as `Q`, `T` and `J` have second moments. -/
lemma extendedJoint_discrepancy_inner_half {n : ℕ} (Q : Reproduction n)
    (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hQ : MemLp (fun p : ReplicaState n => p.1.1.1) 2 (extendedJoint Q ρ))
    (hT : MemLp (intermediateObservation ∘ (fun p : ReplicaState n => p.1)) 2
      (extendedJoint Q ρ))
    (hJ : MemLp (fun p : ReplicaState n => p.2) 2 (extendedJoint Q ρ)) :
    (∫ p, inner ℝ (intermediateObservation p.1 - p.1.1.1)
        (p.2 - p.1.1.1) ∂extendedJoint Q ρ) =
      (∫ p, ‖p.2 - p.1.1.1‖ ^ 2 ∂extendedJoint Q ρ) / 2 := by
  have hlaw := (posteriorTriple_time_center Q ρ).trans
    (posteriorTriple_time_replica Q ρ).symm
  have hQ' : MemLp (fun p : (Block n × Block n) × Block n => p.1.1) 2
      (posteriorTriple Q ρ) := by
    refine (memLp_map_measure_iff (by fun_prop)
      measurable_posteriorCoordinates.aemeasurable).2 ?_
    simpa [posteriorCoordinates, Function.comp_def] using hQ
  have hT' : MemLp (fun p : (Block n × Block n) × Block n => p.1.2) 2
      (posteriorTriple Q ρ) := by
    refine (memLp_map_measure_iff (by fun_prop)
      measurable_posteriorCoordinates.aemeasurable).2 ?_
    simpa [posteriorCoordinates, Function.comp_def] using hT
  have hJ' : MemLp (fun p : (Block n × Block n) × Block n => p.2) 2
      (posteriorTriple Q ρ) := by
    refine (memLp_map_measure_iff (by fun_prop)
      measurable_posteriorCoordinates.aemeasurable).2 ?_
    simpa [posteriorCoordinates, Function.comp_def] using hJ
  have h := posterior_discrepancy_inner_half (posteriorTriple Q ρ)
    hlaw hQ' hT' hJ'
  unfold posteriorTriple at h
  rw [integral_map measurable_posteriorCoordinates.aemeasurable (by fun_prop),
    integral_map measurable_posteriorCoordinates.aemeasurable (by fun_prop)] at h
  simpa [posteriorCoordinates] using h


/-- The intermediate-observation marginal of the common replica law is the
actual second marginal of `(Q,T)`. -/
lemma extendedJoint_map_intermediateObservation {n : ℕ} (Q : Reproduction n)
    (ρ : Measure (Block n)) [IsProbabilityMeasure ρ] :
    (extendedJoint Q ρ).map
        (intermediateObservation ∘ (fun p : ReplicaState n => p.1)) =
      (intermediateJoint Q ρ).snd := by
  calc
    (extendedJoint Q ρ).map
        (intermediateObservation ∘ (fun p : ReplicaState n => p.1)) =
        ((extendedJoint Q ρ).map (fun p : ReplicaState n => p.1)).map
          intermediateObservation := by
      rw [Measure.map_map measurable_intermediateObservation measurable_fst]
    _ = (baseJoint Q ρ).map intermediateObservation := by
      rw [extendedJoint_fst]
    _ = (intermediateJoint Q ρ).snd := baseJoint_map_intermediateObservation Q ρ

/-- Finite second moments of the original reproduction and noised output
suffice for the posterior `e/2` identity; the replica moments are discharged by
its exact marginal, not postulated separately. -/
lemma extendedJoint_discrepancy_inner_half_of_moments {n : ℕ}
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hν : HasFiniteSecondMoment Q.ν)
    (hT : HasFiniteSecondMoment (intermediateJoint Q ρ).snd) :
    (∫ p, inner ℝ (intermediateObservation p.1 - p.1.1.1)
        (p.2 - p.1.1.1) ∂extendedJoint Q ρ) =
      (∫ p, ‖p.2 - p.1.1.1‖ ^ 2 ∂extendedJoint Q ρ) / 2 := by
  have hν' : MemLp id 2 Q.ν :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hν
  have hT' : MemLp id 2 (intermediateJoint Q ρ).snd :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hT
  apply extendedJoint_discrepancy_inner_half Q ρ
  · have hm : MemLp id 2 ((extendedJoint Q ρ).map
        (fun p : ReplicaState n => p.1.1.1)) := by
      rw [extendedJoint_originalCenter_marginal]
      exact hν'
    exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).1 hm
  · have hm : MemLp id 2 ((extendedJoint Q ρ).map
        (intermediateObservation ∘ (fun p : ReplicaState n => p.1))) := by
      rw [extendedJoint_map_intermediateObservation]
      exact hT'
    exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).1 hm
  · have hm : MemLp id 2 ((extendedJoint Q ρ).map
        (fun p : ReplicaState n => p.2)) := by
      rw [extendedJoint_replica_marginal]
      exact hν'
    exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).1 hm


/-- Second moments are preserved by independent addition in the actual
intermediate-output marginal. -/
lemma intermediateJoint_snd_finiteSecondMoment {n : ℕ} (Q : Reproduction n)
    (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hY : HasFiniteSecondMoment (Q.ν.bind ⇑Q.κ))
    (hρ : HasFiniteSecondMoment ρ) :
    HasFiniteSecondMoment (intermediateJoint Q ρ).snd := by
  have hmarg : (intermediateJoint Q ρ).snd =
      independentSum (Q.ν.bind ⇑Q.κ) ρ := by
    unfold intermediateJoint
    rw [Measure.snd_compProd]
    exact bind_addIndependent Q.ν Q.κ ρ
  rw [hmarg]
  exact independentSum_finiteSecondMoment _ _ hY hρ

/-- The posterior `e/2` identity from the original reproduction/output and
independent-noise second moments alone. -/
lemma extendedJoint_discrepancy_inner_half_of_output_moments {n : ℕ}
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hν : HasFiniteSecondMoment Q.ν)
    (hY : HasFiniteSecondMoment (Q.ν.bind ⇑Q.κ))
    (hρ : HasFiniteSecondMoment ρ) :
    (∫ p, inner ℝ (intermediateObservation p.1 - p.1.1.1)
        (p.2 - p.1.1.1) ∂extendedJoint Q ρ) =
      (∫ p, ‖p.2 - p.1.1.1‖ ^ 2 ∂extendedJoint Q ρ) / 2 := by
  exact extendedJoint_discrepancy_inner_half_of_moments Q ρ hν
    (intermediateJoint_snd_finiteSecondMoment Q ρ hY hρ)

end GaussianZ.PosteriorReplica
