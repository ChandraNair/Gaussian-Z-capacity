import GaussianZ.PosteriorReplicaProjection

/-! # Exact backward-reproduction identities -/
noncomputable section
namespace GaussianZ.PosteriorReplica

open GaussianZ.V11 MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

instance observationReplica_isProbabilityMeasure (ν : Measure E) (κ : Kernel E E)
    [IsProbabilityMeasure ν] [IsMarkovKernel κ] :
    IsProbabilityMeasure (observationReplica ν κ) := by
  unfold observationReplica
  infer_instance

/-- The observation marginal of the reversed pair is the original observer
marginal. -/
theorem observationReplica_fst (ν : Measure E) (κ : Kernel E E)
    [IsProbabilityMeasure ν] [IsMarkovKernel κ] :
    (observationReplica ν κ).fst = (ν.compProd κ).snd := by
  exact Measure.fst_compProd _ _

/-- Posterior sampling reproduces the prior exactly: the second marginal of
the reversed pair is `ν`. -/
theorem observationReplica_snd (ν : Measure E) (κ : Kernel E E)
    [IsProbabilityMeasure ν] [IsMarkovKernel κ] :
    (observationReplica ν κ).snd = ν := by
  rw [observationReplica_eq_map_swap, Measure.snd_map_swap,
    Measure.fst_compProd]

/-- The backward channel also reproduces the prior after independent addition
of the channel observation. -/
theorem posterior_comp_original (ν : Measure E) (κ : Kernel E E)
    [IsProbabilityMeasure ν] [IsMarkovKernel κ] :
    (observationPosterior ν κ) ∘ₘ (κ ∘ₘ ν) = ν := by
  rw [← Measure.snd_compProd ν κ, ← Measure.snd_compProd]
  exact observationReplica_snd ν κ

/-- If the original pair is independent with a deterministic first marginal,
then the genuine `condDistrib` posterior is the corresponding point-mass
kernel almost everywhere.  This is a uniqueness theorem, not a definition of
a preferred replica distribution. -/
theorem observationPosterior_dirac_const_ae (q : E) (μ : Measure E)
    [IsProbabilityMeasure μ] :
    observationPosterior (Measure.dirac q) (Kernel.const E μ) =ᵐ[μ]
      Kernel.const E (Measure.dirac q) := by
  let P := (Measure.dirac q).compProd (Kernel.const E μ)
  have hP : P = (Measure.dirac q).prod μ := Measure.compProd_const
  have hPsnd : P.snd = μ := by rw [hP]; simp
  change condDistrib Prod.fst Prod.snd P =ᵐ[μ] Kernel.const E (Measure.dirac q)
  have h : condDistrib Prod.fst Prod.snd P =ᵐ[P.snd]
      Kernel.const E (Measure.dirac q) := by
    apply condDistrib_ae_eq_of_measure_eq_compProd
      (μ := P) (X := Prod.snd) (Y := Prod.fst)
      measurable_snd.aemeasurable measurable_fst.aemeasurable
    change P.map Prod.swap = P.snd.compProd (Kernel.const E (Measure.dirac q))
    rw [hPsnd, Measure.compProd_const, hP]
    exact Measure.prod_swap
  simpa only [hPsnd] using h

/-- In particular, a deterministic reproduction at zero has a genuine zero
posterior replica, also after any constant Gaussian observer channel. -/
theorem constant_gaussian_backward_reproduction {n : ℕ} (v : ℝ) :
    observationPosterior (Measure.dirac (0 : Block n))
      (Kernel.const (Block n) (isotropicGaussian 0 v)) =ᵐ[isotropicGaussian 0 v]
      Kernel.const (Block n) (Measure.dirac 0) := by
  exact observationPosterior_dirac_const_ae 0 (isotropicGaussian 0 v)

end GaussianZ.PosteriorReplica
