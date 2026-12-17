import GaussianZ.PosteriorReplicaProjection

/-! # The posterior-replica orthogonality identity -/
noncomputable section
namespace GaussianZ.PosteriorReplica

open GaussianZ.V11 MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- Swapping the observer/replica pair again recovers the original
reproduction/observer joint. -/
theorem replicaTriplet_map_replica_original (ν : Measure E) (κ : Kernel E E)
    [IsProbabilityMeasure ν] [IsMarkovKernel κ] :
    (replicaTriplet ν κ).map (fun p => (p.2.2, p.2.1)) = ν.compProd κ := by
  rw [show (fun p : E × (E × E) => (p.2.2, p.2.1)) = Prod.swap ∘ Prod.snd by rfl,
    ← Measure.map_map measurable_swap measurable_snd,
    replicaTriplet_map_observation_replica, observationReplica_eq_map_swap,
    Measure.map_map measurable_swap measurable_swap]
  simp

/-- The exact `1/2` orthogonality identity for one posterior replica.  The
three hypotheses are genuine finite quadratic/cross moments of the explicitly
constructed triplet. -/
theorem replica_orthogonality (ν : Measure E) (κ : Kernel E E)
    [IsProbabilityMeasure ν] [IsMarkovKernel κ]
    (hD : Integrable (fun p : E × (E × E) => ‖p.2.1 - p.1‖ ^ 2)
      (replicaTriplet ν κ))
    (hE : Integrable (fun p : E × (E × E) => ‖p.2.2 - p.1‖ ^ 2)
      (replicaTriplet ν κ))
    (hI : Integrable (fun p : E × (E × E) => inner ℝ (p.2.1 - p.1) (p.2.2 - p.1))
      (replicaTriplet ν κ)) :
    2 * (∫ p, inner ℝ (p.2.1 - p.1) (p.2.2 - p.1) ∂replicaTriplet ν κ) =
      ∫ p, ‖p.2.2 - p.1‖ ^ 2 ∂replicaTriplet ν κ := by
  have hOrig : (∫ p, ‖p.2.1 - p.1‖ ^ 2 ∂replicaTriplet ν κ) =
      ∫ r, ‖r.2 - r.1‖ ^ 2 ∂ν.compProd κ := by
    rw [← replicaTriplet_map_original ν κ]
    exact (integral_map (μ := replicaTriplet ν κ)
      (φ := fun p : E × (E × E) => (p.1, p.2.1))
      (f := fun r : E × E => ‖r.2 - r.1‖ ^ 2) (by fun_prop) (by fun_prop)).symm
  have hSwap : (∫ p, ‖p.2.1 - p.2.2‖ ^ 2 ∂replicaTriplet ν κ) =
      ∫ r, ‖r.2 - r.1‖ ^ 2 ∂ν.compProd κ := by
    rw [← replicaTriplet_map_replica_original ν κ]
    exact (integral_map (μ := replicaTriplet ν κ)
      (φ := fun p : E × (E × E) => (p.2.2, p.2.1))
      (f := fun r : E × E => ‖r.2 - r.1‖ ^ 2) (by fun_prop) (by fun_prop)).symm
  have hSquare : (∫ p, ‖p.2.1 - p.1‖ ^ 2 ∂replicaTriplet ν κ) =
      ∫ p, ‖p.2.1 - p.2.2‖ ^ 2 ∂replicaTriplet ν κ := hOrig.trans hSwap.symm
  have hExpand : (∫ p, ‖p.2.1 - p.2.2‖ ^ 2 ∂replicaTriplet ν κ) =
      (∫ p, ‖p.2.1 - p.1‖ ^ 2 ∂replicaTriplet ν κ) -
        2 * (∫ p, inner ℝ (p.2.1 - p.1) (p.2.2 - p.1) ∂replicaTriplet ν κ) +
        ∫ p, ‖p.2.2 - p.1‖ ^ 2 ∂replicaTriplet ν κ := by
    calc
      _ = ∫ p, ((‖p.2.1 - p.1‖ ^ 2 -
            2 * inner ℝ (p.2.1 - p.1) (p.2.2 - p.1)) + ‖p.2.2 - p.1‖ ^ 2)
          ∂replicaTriplet ν κ := by
        apply integral_congr_ae
        filter_upwards [] with p
        have hp : p.2.1 - p.2.2 = (p.2.1 - p.1) - (p.2.2 - p.1) := by abel
        rw [hp, norm_sub_sq_real]
      _ = (∫ p, ‖p.2.1 - p.1‖ ^ 2 -
            2 * inner ℝ (p.2.1 - p.1) (p.2.2 - p.1) ∂replicaTriplet ν κ) +
          ∫ p, ‖p.2.2 - p.1‖ ^ 2 ∂replicaTriplet ν κ := by
        exact integral_add (hD.sub (hI.const_mul 2)) hE
      _ = _ := by
        rw [integral_sub hD (hI.const_mul 2), integral_const_mul]
  rw [hExpand] at hSquare
  linarith

end GaussianZ.PosteriorReplica
