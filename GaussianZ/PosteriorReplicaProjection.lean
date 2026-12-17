import GaussianZ.ReplicaConstruction
import GaussianZ.V11.ReproductionCost
import GaussianZ.V11.ChannelInformation
import GaussianZ.V11.ChannelMoments

/-! # Posterior replicas as KL projections -/
noncomputable section
namespace GaussianZ.PosteriorReplica

open GaussianZ.V11 MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- Reverse conditional of the first coordinate on the second coordinate of
`ν ⊗ₘ κ`. -/
def observationPosterior (ν : Measure E) (κ : Kernel E E)
    [IsProbabilityMeasure ν] [IsMarkovKernel κ] : Kernel E E :=
  condDistrib Prod.fst Prod.snd (ν.compProd κ)

/-- The observation/replica joint law. -/
def observationReplica (ν : Measure E) (κ : Kernel E E)
    [IsProbabilityMeasure ν] [IsMarkovKernel κ] : Measure (E × E) :=
  (ν.compProd κ).snd.compProd (observationPosterior ν κ)

/-- Original reproduction and observation, followed by a posterior draw given
only the observation. A point is `(q, (y, j))`. -/
def replicaTriplet (ν : Measure E) (κ : Kernel E E)
    [IsProbabilityMeasure ν] [IsMarkovKernel κ] : Measure (E × (E × E)) :=
  ν.compProd (κ ⊗ₖ (observationPosterior ν κ).prodMkLeft E)

instance observationPosterior_isMarkovKernel (ν : Measure E) (κ : Kernel E E)
    [IsProbabilityMeasure ν] [IsMarkovKernel κ] :
    IsMarkovKernel (observationPosterior ν κ) := by
  unfold observationPosterior
  infer_instance

instance replicaTriplet_isProbabilityMeasure (ν : Measure E) (κ : Kernel E E)
    [IsProbabilityMeasure ν] [IsMarkovKernel κ] :
    IsProbabilityMeasure (replicaTriplet ν κ) := by
  unfold replicaTriplet
  infer_instance

/-- Sampling the observer marginal and then the posterior gives exactly the
swapped original joint law. -/
theorem observationReplica_eq_map_swap (ν : Measure E) (κ : Kernel E E)
    [IsProbabilityMeasure ν] [IsMarkovKernel κ] :
    observationReplica ν κ = (ν.compProd κ).map Prod.swap := by
  unfold observationReplica observationPosterior
  exact compProd_map_condDistrib
    (μ := ν.compProd κ) (X := Prod.snd) (Y := Prod.fst)
    measurable_snd.aemeasurable measurable_fst.aemeasurable

/-- The first two coordinates of the triplet recover the original joint law. -/
theorem replicaTriplet_map_original (ν : Measure E) (κ : Kernel E E)
    [IsProbabilityMeasure ν] [IsMarkovKernel κ] :
    (replicaTriplet ν κ).map (fun p => (p.1, p.2.1)) = ν.compProd κ := by
  let η := (observationPosterior ν κ).prodMkLeft E
  change (ν.compProd (κ ⊗ₖ η)).map (Prod.map id Prod.fst) = ν.compProd κ
  rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq,
    Kernel.fst_compProd]

/-- Marginalizing away the original reproduction leaves the observation and
its posterior replica. -/
theorem replicaTriplet_map_observation_replica (ν : Measure E) (κ : Kernel E E)
    [IsProbabilityMeasure ν] [IsMarkovKernel κ] :
    (replicaTriplet ν κ).map Prod.snd = observationReplica ν κ := by
  let ρ := observationPosterior ν κ
  change (ν.compProd (κ ⊗ₖ ρ.prodMkLeft E)).snd = observationReplica ν κ
  rw [Measure.snd_compProd]
  change (κ ⊗ₖ ρ.prodMkLeft E) ∘ₘ ν = observationReplica ν κ
  rw [Kernel.compProd_prodMkLeft_eq_comp, ← Measure.comp_assoc]
  change (Kernel.id ×ₖ ρ) ∘ₘ (κ ∘ₘ ν) = observationReplica ν κ
  rw [← Measure.snd_compProd ν κ]
  exact (Measure.compProd_eq_comp_prod (ν.compProd κ).snd ρ).symm

/-- The two reproduction coordinates have the backward reproduction law. -/
theorem replicaTriplet_map_reproduction_replica (ν : Measure E) (κ : Kernel E E)
    [IsProbabilityMeasure ν] [IsMarkovKernel κ] :
    (replicaTriplet ν κ).map (fun p => (p.1, p.2.2)) =
      ν.compProd ((observationPosterior ν κ) ∘ₖ κ) := by
  let ρ := observationPosterior ν κ
  change (ν.compProd (κ ⊗ₖ ρ.prodMkLeft E)).map (Prod.map id Prod.snd) = _
  rw [← Measure.compProd_map measurable_snd, ← Kernel.snd_eq,
    Kernel.snd_compProd_prodMkLeft]

/-- Ordinary Markov/reproduction triplet supporting all three receiver laws. -/
structure IsPosteriorReproductionTriplet (ν : Measure E) (κ : Kernel E E)
    [IsProbabilityMeasure ν] [IsMarkovKernel κ]
    (T : Measure (E × (E × E))) : Prop where
  original : T.map (fun p => (p.1, p.2.1)) = ν.compProd κ
  backward : T.map Prod.snd = observationReplica ν κ
  reproduction : T.map (fun p => (p.1, p.2.2)) =
    ν.compProd ((observationPosterior ν κ) ∘ₖ κ)

theorem isPosteriorReproductionTriplet (ν : Measure E) (κ : Kernel E E)
    [IsProbabilityMeasure ν] [IsMarkovKernel κ] :
    IsPosteriorReproductionTriplet ν κ (replicaTriplet ν κ) :=
  ⟨replicaTriplet_map_original ν κ,
    replicaTriplet_map_observation_replica ν κ,
    replicaTriplet_map_reproduction_replica ν κ⟩

/-- Intermediate observation with genuine independent Gaussian noise. -/
def noisyObservationKernel {n : ℕ} (Q : Reproduction n) (N : ℝ) :
    Kernel (Block n) (Block n) := addIndependent Q.κ (isotropicGaussian 0 N)

instance noisyObservationKernel_isMarkovKernel {n : ℕ} (Q : Reproduction n) (N : ℝ) :
    IsMarkovKernel (noisyObservationKernel Q N) := by
  unfold noisyObservationKernel
  infer_instance

/-- Reverse conditional of the noisy joint law, not of the noiseless kernel. -/
def noisyPosteriorKernel {n : ℕ} (Q : Reproduction n) (N : ℝ) :
    Kernel (Block n) (Block n) := observationPosterior Q.ν (noisyObservationKernel Q N)

/-- Actual independent-Gaussian-output kernel used at the late receiver. -/
def lateNoiseKernel {n : ℕ} (Q : Reproduction n) (R : Reference)
    (P_X₂ : Measure (Block n)) : Kernel (Block n) (Block n) := Q.κ₂ R P_X₂

end GaussianZ.PosteriorReplica
