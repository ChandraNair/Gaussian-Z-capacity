import GaussianZ.V11.Part2
import GaussianZ.ReplicaConstruction
import GaussianZ.ConditionalInformation

/-!
# The actual posterior-replica receiver law

`Q.κ` is the reverse RD kernel `Y | Q`.  The definitions below construct a
single ordinary probability law containing `(Q,Y,G,J)`.  Its last coordinate
is sampled by `condDistrib` from the law of `Q` given `T = Y + G`.  In
particular, no marginal or Markov property of the replica is postulated.
-/

noncomputable section

namespace GaussianZ.PosteriorReplica

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

open GaussianZ GaussianZ.V11

variable {n : ℕ}

/-- Generic backward conditional of reproduction center given output. -/
def backwardKernel (Q : Reproduction n) (κ : Kernel (Block n) (Block n))
    [IsMarkovKernel κ] :
    Kernel (Block n) (Block n) :=
  condDistrib (fun p : Block n × Block n ↦ p.1) Prod.snd (Q.ν.compProd κ)

instance backwardKernel_isMarkov (Q : Reproduction n) (κ : Kernel (Block n) (Block n))
    [IsMarkovKernel κ] : IsMarkovKernel (backwardKernel Q κ) := by
  unfold backwardKernel
  infer_instance

lemma compProd_backwardKernel (Q : Reproduction n) (κ : Kernel (Block n) (Block n))
    [IsMarkovKernel κ] :
    (Q.ν.compProd κ).snd.compProd (backwardKernel Q κ) =
      (Q.ν.compProd κ).map Prod.swap := by
  exact compProd_map_condDistrib (μ := Q.ν.compProd κ) (X := Prod.snd)
    (Y := Prod.fst) (by fun_prop) (by fun_prop)

/-- The posterior kernel for the intermediate, C-noise-smoothed output. -/
def intermediatePosteriorKernel (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : Kernel (Block n) (Block n) :=
  backwardKernel Q (addIndependent Q.κ ρ)

instance intermediatePosteriorKernel_isMarkov (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : IsMarkovKernel (intermediatePosteriorKernel Q ρ) := by
  unfold intermediatePosteriorKernel
  infer_instance

/-- Markov channel from the first output to the posterior replica: add the
independent C-noise and then apply the actual posterior conditional. -/
def firstReplicaKernel (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : Kernel (Block n) (Block n) :=
  (intermediatePosteriorKernel Q ρ) ∘ₖ (addIndependent Kernel.id ρ)

instance firstReplicaKernel_isMarkov (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : IsMarkovKernel (firstReplicaKernel Q ρ) := by
  unfold firstReplicaKernel
  infer_instance

/-- The original joint law of `(Q,T)` after independent C-noise addition. -/
def intermediateJoint (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : Measure (Block n × Block n) :=
  Q.ν.compProd (addIndependent Q.κ ρ)

instance intermediateJoint_snd_isProbability (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (intermediateJoint Q ρ).snd := by
  change IsProbabilityMeasure ((Q.ν.compProd (addIndependent Q.κ ρ)).snd)
  infer_instance

lemma compProd_intermediatePosteriorKernel (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] :
    (intermediateJoint Q ρ).snd.compProd (intermediatePosteriorKernel Q ρ) =
      (intermediateJoint Q ρ).map Prod.swap := by
  exact compProd_backwardKernel Q (addIndependent Q.κ ρ)

/-- Coordinates of the common replica law are `(((Q,Y),G),J)`. -/
abbrev ReplicaState (n : ℕ) := (((Block n × Block n) × Block n) × Block n)

/-- Original `(Q,Y,G)` law. -/
def baseJoint (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : Measure ((Block n × Block n) × Block n) :=
  (Q.ν.compProd Q.κ).prod ρ

instance baseJoint_isProbability (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (baseJoint Q ρ) := by
  unfold baseJoint
  infer_instance

/-- The intermediate observation as a function of the original coordinates. -/
def intermediateObservation (p : (Block n × Block n) × Block n) : Block n :=
  p.1.2 + p.2

lemma measurable_intermediateObservation :
    Measurable (@intermediateObservation n) := by
  unfold intermediateObservation
  fun_prop

/-- Sampling the posterior replica from `T`, ignoring the other original
coordinates conditionally on `T`. -/
def replicaConditional (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : Kernel ((Block n × Block n) × Block n) (Block n) :=
  Kernel.comap (intermediatePosteriorKernel Q ρ) intermediateObservation
    measurable_intermediateObservation

instance replicaConditional_isMarkov (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : IsMarkovKernel (replicaConditional Q ρ) := by
  unfold replicaConditional
  infer_instance

/-- The common ordinary probability law of `(Q,Y,G,J)`. -/
def extendedJoint (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : Measure (ReplicaState n) :=
  (baseJoint Q ρ).compProd (replicaConditional Q ρ)

instance extendedJoint_isProbability (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (extendedJoint Q ρ) := by
  unfold extendedJoint
  infer_instance

/-- Marginalizing the replica returns exactly the original law. -/
lemma extendedJoint_fst (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] :
    (extendedJoint Q ρ).map (fun p : ReplicaState n ↦ p.1) = baseJoint Q ρ := by
  exact Measure.fst_compProd (baseJoint Q ρ) (replicaConditional Q ρ)

/-- The original `(Q,T)` coordinates inside the common law have precisely
`Q.ν.compProd (addIndependent Q.κ ρ)` as their distribution. -/
lemma extendedJoint_original_intermediate (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] :
    (extendedJoint Q ρ).map
        (fun p : ReplicaState n ↦ (p.1.1.1, intermediateObservation p.1)) =
      intermediateJoint Q ρ := by
  let f : ((Block n × Block n) × Block n) → Block n × Block n :=
    fun p ↦ (p.1.1, intermediateObservation p)
  have hf : Measurable f := by
    exact measurable_fst.fst.prodMk measurable_intermediateObservation
  calc
    (extendedJoint Q ρ).map
        (fun p : ReplicaState n ↦ (p.1.1.1, intermediateObservation p.1)) =
        ((extendedJoint Q ρ).map (fun p : ReplicaState n ↦ p.1)).map f := by
          rw [Measure.map_map hf (by fun_prop)]
          rfl
    _ = (baseJoint Q ρ).map f := by rw [extendedJoint_fst]
    _ = intermediateJoint Q ρ := by
      exact (compProd_addIndependent Q.ν Q.κ ρ).symm

/-- The observation marginal of `baseJoint` is the second marginal of the
original intermediate joint. -/
lemma baseJoint_map_intermediateObservation (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] :
    (baseJoint Q ρ).map intermediateObservation = (intermediateJoint Q ρ).snd := by
  rw [intermediateJoint, compProd_addIndependent]
  exact (Measure.snd_map_prodMk measurable_fst.fst measurable_intermediateObservation).symm

/-- The replica and intermediate observation inside the common law have the
reversed original intermediate distribution. -/
lemma extendedJoint_replica_intermediate (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] :
    (extendedJoint Q ρ).map
        (fun p : ReplicaState n ↦ (intermediateObservation p.1, p.2)) =
      (intermediateJoint Q ρ).map Prod.swap := by
  have hg : Measurable (fun p : ReplicaState n ↦ (intermediateObservation p.1, p.2)) :=
    (measurable_intermediateObservation.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hg hs]
  change (baseJoint Q ρ).compProd (replicaConditional Q ρ)
      ((fun p : ReplicaState n ↦ (intermediateObservation p.1, p.2)) ⁻¹' s) = _
  rw [Measure.compProd_apply (hg hs)]
  simp_rw [replicaConditional, Kernel.comap_apply']
  rw [← compProd_intermediatePosteriorKernel Q ρ, Measure.compProd_apply hs,
    ← baseJoint_map_intermediateObservation]
  rw [lintegral_map (Kernel.measurable_kernel_prodMk_left hs)
    measurable_intermediateObservation]
  rfl

/-- The original reproduction center in the common law has marginal `Q.ν`. -/
lemma extendedJoint_originalCenter_marginal (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] :
    (extendedJoint Q ρ).map (fun p : ReplicaState n ↦ p.1.1.1) = Q.ν := by
  have hf : Measurable (fun p : ReplicaState n ↦
      (p.1.1.1, intermediateObservation p.1)) :=
    measurable_fst.fst.fst.prodMk (measurable_intermediateObservation.comp measurable_fst)
  calc
    (extendedJoint Q ρ).map (fun p : ReplicaState n ↦ p.1.1.1) =
        ((extendedJoint Q ρ).map (fun p : ReplicaState n ↦
          (p.1.1.1, intermediateObservation p.1))).map Prod.fst := by
      rw [Measure.map_map measurable_fst hf]
      rfl
    _ = (intermediateJoint Q ρ).map Prod.fst := by rw [extendedJoint_original_intermediate]
    _ = Q.ν := by exact Measure.fst_compProd Q.ν _

/-- The posterior replica in the common law has the same marginal `Q.ν`. -/
lemma extendedJoint_replica_marginal (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] :
    (extendedJoint Q ρ).map (fun p : ReplicaState n ↦ p.2) = Q.ν := by
  have hg : Measurable (fun p : ReplicaState n ↦ (intermediateObservation p.1, p.2)) :=
    (measurable_intermediateObservation.comp measurable_fst).prodMk measurable_snd
  calc
    (extendedJoint Q ρ).map (fun p : ReplicaState n ↦ p.2) =
        ((extendedJoint Q ρ).map (fun p : ReplicaState n ↦
          (intermediateObservation p.1, p.2))).map Prod.snd := by
      rw [Measure.map_map measurable_snd hg]
      rfl
    _ = ((intermediateJoint Q ρ).map Prod.swap).map Prod.snd := by
      rw [extendedJoint_replica_intermediate]
    _ = (intermediateJoint Q ρ).map Prod.fst := by
      rw [Measure.map_map measurable_snd measurable_swap]
      rfl
    _ = Q.ν := by exact Measure.fst_compProd Q.ν _

/-- The actual joint distribution of the original center and its posterior replica. -/
def centerReplicaJoint (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : Measure (Block n × Block n) :=
  (extendedJoint Q ρ).map (fun p : ReplicaState n ↦ (p.1.1.1, p.2))

instance centerReplicaJoint_isProbability (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (centerReplicaJoint Q ρ) := by
  unfold centerReplicaJoint
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma centerReplicaJoint_fst (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : (centerReplicaJoint Q ρ).fst = Q.ν := by
  unfold centerReplicaJoint Measure.fst
  rw [Measure.map_map measurable_fst (by fun_prop)]
  exact extendedJoint_originalCenter_marginal Q ρ

lemma centerReplicaJoint_snd (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : (centerReplicaJoint Q ρ).snd = Q.ν := by
  unfold centerReplicaJoint Measure.snd
  rw [Measure.map_map measurable_snd (by fun_prop)]
  exact extendedJoint_replica_marginal Q ρ

/-- Fresh late-output channel: it depends on `Q`, not on the replica `J`. -/
def lateConditional (_Q : Reproduction n) (κ : Kernel (Block n) (Block n))
    [IsMarkovKernel κ] : Kernel (Block n × Block n) (Block n) :=
  Kernel.comap κ Prod.fst measurable_fst

instance lateConditional_isMarkov (Q : Reproduction n) (κ : Kernel (Block n) (Block n))
    [IsMarkovKernel κ] : IsMarkovKernel (lateConditional Q κ) := by
  unfold lateConditional
  infer_instance

/-- Late receiver: retain the actual `(Q,J)` law, then draw `L | Q`. -/
def lateJoint (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (κ : Kernel (Block n) (Block n)) [IsMarkovKernel κ] :
    Measure ((Block n × Block n) × Block n) :=
  (centerReplicaJoint Q ρ).compProd (lateConditional Q κ)

/-- Forgetting `J` in the late law recovers exactly the original backward
reproduction `Q.ν.compProd κ`. -/
lemma lateJoint_original_backward (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] (κ : Kernel (Block n) (Block n)) [IsMarkovKernel κ] :
    (lateJoint Q ρ κ).map (fun p : (Block n × Block n) × Block n ↦ (p.1.1, p.2)) =
      Q.ν.compProd κ := by
  have hg : Measurable (fun p : (Block n × Block n) × Block n ↦ (p.1.1, p.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hg hs]
  change (centerReplicaJoint Q ρ).compProd (lateConditional Q κ)
      ((fun p : (Block n × Block n) × Block n ↦ (p.1.1, p.2)) ⁻¹' s) = _
  rw [Measure.compProd_apply (hg hs), Measure.compProd_apply hs]
  simp_rw [lateConditional, Kernel.comap_apply']
  change (∫⁻ p, (κ p.1) (Prod.mk p.1 ⁻¹' s) ∂(centerReplicaJoint Q ρ)) = _
  have hπ : (centerReplicaJoint Q ρ).map Prod.fst = Q.ν := centerReplicaJoint_fst Q ρ
  rw [← hπ, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_fst]

/-- First-user residual `Z = Y-Q` in the common law. -/
def residual (p : ReplicaState n) : Block n := p.1.1.2 - p.1.1.1

/-- Added noise in the common law. -/
def noise (p : ReplicaState n) : Block n := p.1.2

lemma measurable_residual : Measurable (@residual n) := by
  unfold residual
  fun_prop

lemma measurable_noise : Measurable (@noise n) := by
  unfold noise
  fun_prop

/-- Conditional law of `(Z,J)` given `Q`. -/
def residualReplicaConditional (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : Kernel (Block n) (Block n × Block n) :=
  condDistrib (fun p : ReplicaState n ↦ (residual p, p.2))
    (fun p ↦ p.1.1.1) (extendedJoint Q ρ)

instance residualReplicaConditional_isMarkov (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : IsMarkovKernel (residualReplicaConditional Q ρ) := by
  unfold residualReplicaConditional
  infer_instance

lemma compProd_residualReplicaConditional (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] :
    Q.ν.compProd (residualReplicaConditional Q ρ) = (extendedJoint Q ρ).map
      (fun p : ReplicaState n ↦ (p.1.1.1, (residual p, p.2))) := by
  rw [← extendedJoint_originalCenter_marginal Q ρ]
  exact compProd_map_condDistrib (by fun_prop)
    (measurable_residual.prodMk measurable_snd).aemeasurable

/-- Conditional law of `(G,J)` given `(Q,Z)`. -/
def noiseReplicaConditional (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : Kernel (Block n × Block n) (Block n × Block n) :=
  condDistrib (fun p : ReplicaState n ↦ (noise p, p.2))
    (fun p ↦ (p.1.1.1, residual p)) (extendedJoint Q ρ)

instance noiseReplicaConditional_isMarkov (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : IsMarkovKernel (noiseReplicaConditional Q ρ) := by
  unfold noiseReplicaConditional
  infer_instance

lemma compProd_noiseReplicaConditional (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] :
    ((extendedJoint Q ρ).map (fun p : ReplicaState n ↦ (p.1.1.1, residual p))).compProd
        (noiseReplicaConditional Q ρ) = (extendedJoint Q ρ).map
      (fun p : ReplicaState n ↦ ((p.1.1.1, residual p), (noise p, p.2))) := by
  exact compProd_map_condDistrib
    (measurable_fst.fst.fst.prodMk measurable_residual).aemeasurable
    (measurable_noise.prodMk measurable_snd).aemeasurable

/-- `I(J;Q)`, evaluated on the actual center-replica joint. -/
def replicaCenterInformation (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : ℝ :=
  (mutualInformation (centerReplicaJoint Q ρ)).toReal

/-- `I(J;(Q,Z))`, again evaluated on the common law. -/
def replicaResidualInformation (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : ℝ :=
  (mutualInformation ((extendedJoint Q ρ).map
    (fun p : ReplicaState n ↦ (p.2, (p.1.1.1, residual p))))).toReal

/-- `L_Z = I(J;Z | Q)`. -/
def residualConditionalInformation (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : ℝ :=
  (GaussianZ.condMutualInformation Q.ν (residualReplicaConditional Q ρ)).toReal

/-- `L_G = I(J;G | Q,Z)`. -/
def noiseConditionalInformation (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : ℝ :=
  (GaussianZ.condMutualInformation
    ((extendedJoint Q ρ).map (fun p : ReplicaState n ↦ (p.1.1.1, residual p)))
    (noiseReplicaConditional Q ρ)).toReal

lemma residualConditionalInformation_nonneg (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : 0 ≤ residualConditionalInformation Q ρ := by
  exact GaussianZ.toReal_condMutualInformation_nonneg _ _

lemma noiseConditionalInformation_nonneg (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : 0 ≤ noiseConditionalInformation Q ρ := by
  exact GaussianZ.toReal_condMutualInformation_nonneg _ _

/-- Mean square discrepancy between the original and posterior reproductions. -/
def replicaError (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : ℝ :=
  ∫ p, ‖p.2-p.1.1.1‖^2 ∂(extendedJoint Q ρ)

lemma replicaError_nonneg (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : 0 ≤ replicaError Q ρ := by
  unfold replicaError
  exact integral_nonneg fun p ↦ sq_nonneg ‖p.2-p.1.1.1‖

/-- Correlation of added noise with the replica discrepancy. -/
def noiseCorrelation (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : ℝ :=
  ∫ p, inner ℝ (noise p) (p.2-p.1.1.1) ∂(extendedJoint Q ρ)

/-- The real regression parameter `t`; Lean's zero divisor convention also
covers the `e = 0` case without introducing an arbitrary second parameter. -/
def noiseRegressionParameter (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : ℝ :=
  noiseCorrelation Q ρ / replicaError Q ρ

/-- The late receiver quantity `I(Q;L) - E D(P_{L|Q} || N(Q,wI))`. -/
def lateInformation (Q : Reproduction n) (κ : Kernel (Block n) (Block n)) (w : ℝ) : ℝ :=
  Q.IQ κ - Q.averagedDiv κ w

/-- Exact quadratic regression consequence of the width polynomial. -/
lemma regression_quadratic_nonneg
    (ell N w θ δ t : ℝ) (hell : 0 < ell) (hN : 0 < N) (hw : 0 < w)
    (hδ : 0 < δ) (hsum : θ+δ = 1)
    (hwidth : 4*ell^2 + (4*N*δ-w)*ell + 4*N*w*θ/δ ≤ 0) :
    0 ≤ t^2/N + δ*(1/2-t)^2/ell - 2*θ*t/ell - δ/w := by
  let K : ℝ := ell+N*δ
  let t₀ : ℝ := N*(δ+2*θ)/(2*K)
  let m : ℝ := (ell*δ-4*N*θ*(θ+δ))/(4*ell*K) - δ/w
  have hK : 0 < K := by dsimp [K]; positivity
  have hden : 0 < w*(4*ell*K) := by positivity
  have hδform : δ*(4*ell^2 + (4*N*δ-w)*ell + 4*N*w*θ/δ) =
      4*ell*δ*K - w*(ell*δ-4*N*θ) := by
    dsimp [K]
    field_simp [hδ.ne']
    ring
  have hpoly := mul_nonpos_of_nonneg_of_nonpos hδ.le hwidth
  rw [hδform] at hpoly
  have hcross : 4*ell*δ*K ≤ w*(ell*δ-4*N*θ) := by linarith
  have hm_eq : m = (w*(ell*δ-4*N*θ)-4*ell*δ*K)/(w*(4*ell*K)) := by
    dsimp [m]
    rw [hsum]
    field_simp [hden.ne']
  have hm : 0 ≤ m := by
    rw [hm_eq]
    exact div_nonneg (sub_nonneg.mpr hcross) hden.le
  have hsquare : t^2/N + δ*(1/2-t)^2/ell - 2*θ*t/ell - δ/w =
      (K/(N*ell))*(t-t₀)^2 + m := by
    dsimp [K, t₀, m]
    field_simp [hN.ne', hell.ne', hw.ne']
    ring
  rw [hsquare]
  have hs : 0 ≤ (K/(N*ell))*(t-t₀)^2 :=
    mul_nonneg (div_nonneg hK.le (mul_nonneg hN.le hell.le)) (sq_nonneg _)
  linarith

/-- Algebraic combination of the three receiver treatments.  The first five
information inequalities/equalities are precisely the remaining analytic
obligations; no posterior or capacity inequality is assumed here. -/
theorem receiver_algebra
    (F C L S I e t LZ LG ell N w θ δ : ℝ)
    (hell : 0 < ell) (hN : 0 < N) (hw : 0 < w) (hθ : 0 < θ) (hδ : 0 < δ)
    (hsum : θ+δ = 1)
    (he : 0 ≤ e)
    (hfirst : F ≤ S + e*t/ell)
    (hlate : L ≤ I + e/(2*w))
    (hchain : C - θ*S - δ*I = δ*LZ + LG)
    (hZ : e*(1/2-t)^2/(2*ell) ≤ LZ)
    (hG : e*t^2/(2*N) ≤ LG)
    (hwidth : 4*ell^2 + (4*N*δ-w)*ell + 4*N*w*θ/δ ≤ 0) :
    θ*F + δ*L ≤ C := by
  have hθF := mul_le_mul_of_nonneg_left hfirst hθ.le
  have hδL := mul_le_mul_of_nonneg_left hlate hδ.le
  have hδZ := mul_le_mul_of_nonneg_left hZ hδ.le
  have hquad := regression_quadratic_nonneg ell N w θ δ t hell hN hw hδ hsum hwidth
  have hterm : 0 ≤ e/2 *
      (t^2/N + δ*(1/2-t)^2/ell - 2*θ*t/ell - δ/w) :=
    mul_nonneg (div_nonneg he (by norm_num)) hquad
  have hrough : δ*LZ+LG-θ*(e*t/ell)-δ*(e/(2*w)) ≤ C-θ*F-δ*L := by
    nlinarith [hchain, hθF, hδL]
  have hbound : e/2 * (t^2/N + δ*(1/2-t)^2/ell - 2*θ*t/ell - δ/w) ≤
      C-θ*F-δ*L := by
    calc
      e/2 * (t^2/N + δ*(1/2-t)^2/ell - 2*θ*t/ell - δ/w) =
          δ*(e*(1/2-t)^2/(2*ell)) + e*t^2/(2*N) -
            θ*(e*t/ell)-δ*(e/(2*w)) := by ring
      _ ≤ δ*LZ+LG-θ*(e*t/ell)-δ*(e/(2*w)) := by
        linarith [hδZ, hG]
      _ ≤ C-θ*F-δ*L := hrough
  have hnonneg : 0 ≤ C-θ*F-δ*L := hterm.trans hbound
  linarith

/-- Complete analytic obligations of the three receiver treatments at a fixed
state.  Every information and regression symbol on the right was defined above
from the original RD kernel and its actual posterior replica law. -/
structure ReplicaReceiverCertificate (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] (κLate : Kernel (Block n) (Block n)) [IsMarkovKernel κLate]
    (ell N w θ δ : ℝ) : Prop where
  ell_pos : 0 < ell
  N_pos : 0 < N
  w_pos : 0 < w
  theta_pos : 0 < θ
  delta_pos : 0 < δ
  theta_add_delta : θ+δ = 1
  finitePower : HasFiniteSecondMoment Q.ν
  centeredResidual : ∀ᵐ q ∂Q.ν, mean (Q.κ q) = q
  residualMGF : ∀ᵐ q ∂Q.ν, DirectionalSubgaussianAbout ell (Q.κ q) q
  noiseMGF : DirectionalSubgaussian N ρ
  finiteIQFirst : mutualInformation (Q.ν.compProd Q.κ) ≠ ⊤
  finiteIQIntermediate : mutualInformation (Q.ν.compProd (addIndependent Q.κ ρ)) ≠ ⊤
  finiteIQLate : mutualInformation (Q.ν.compProd κLate) ≠ ⊤
  finiteReplicaCenter : mutualInformation (centerReplicaJoint Q ρ) ≠ ⊤
  finiteReplicaResidual : mutualInformation ((extendedJoint Q ρ).map
    (fun p : ReplicaState n ↦ (p.2, (p.1.1.1, residual p)))) ≠ ⊤
  finiteResidualConditional : GaussianZ.condMutualInformation Q.ν
    (residualReplicaConditional Q ρ) ≠ ⊤
  finiteNoiseConditional : GaussianZ.condMutualInformation
    ((extendedJoint Q ρ).map (fun p : ReplicaState n ↦ (p.1.1.1, residual p)))
    (noiseReplicaConditional Q ρ) ≠ ⊤
  integrableError : Integrable (fun p : ReplicaState n ↦ ‖p.2-p.1.1.1‖^2)
    (extendedJoint Q ρ)
  orthogonality : (∫ p, inner ℝ (residual p) (p.2-p.1.1.1) ∂(extendedJoint Q ρ)) =
    replicaError Q ρ * (1/2-noiseRegressionParameter Q ρ)
  firstReceiver : Q.IQ Q.κ ≤ replicaResidualInformation Q ρ +
    replicaError Q ρ * noiseRegressionParameter Q ρ / ell
  lateReceiver : lateInformation Q κLate w ≤ replicaCenterInformation Q ρ +
    replicaError Q ρ / (2*w)
  intermediateReceiver : Q.IQ (addIndependent Q.κ ρ) -
      θ*replicaResidualInformation Q ρ - δ*replicaCenterInformation Q ρ =
    δ*residualConditionalInformation Q ρ + noiseConditionalInformation Q ρ
  residualRegression : replicaError Q ρ *
      (1/2-noiseRegressionParameter Q ρ)^2/(2*ell) ≤
    residualConditionalInformation Q ρ
  noiseRegression : replicaError Q ρ * noiseRegressionParameter Q ρ^2/(2*N) ≤
    noiseConditionalInformation Q ρ
  width : 4*ell^2 + (4*N*δ-w)*ell + 4*N*w*θ/δ ≤ 0

/-- The exact statewise information comparison obtained by using the first,
late and intermediate receiver treatments together. -/
theorem receiver_comparison (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] (κLate : Kernel (Block n) (Block n)) [IsMarkovKernel κLate]
    (ell N w θ δ : ℝ) (h : ReplicaReceiverCertificate Q ρ κLate ell N w θ δ) :
    θ*Q.IQ Q.κ + δ*lateInformation Q κLate w ≤ Q.IQ (addIndependent Q.κ ρ) := by
  exact receiver_algebra (Q.IQ Q.κ) (Q.IQ (addIndependent Q.κ ρ))
    (lateInformation Q κLate w) (replicaResidualInformation Q ρ)
    (replicaCenterInformation Q ρ) (replicaError Q ρ) (noiseRegressionParameter Q ρ)
    (residualConditionalInformation Q ρ) (noiseConditionalInformation Q ρ)
    ell N w θ δ h.ell_pos h.N_pos h.w_pos h.theta_pos h.delta_pos h.theta_add_delta
    (replicaError_nonneg Q ρ) h.firstReceiver h.lateReceiver h.intermediateReceiver
    h.residualRegression h.noiseRegression h.width

/-- Reciprocal contact weight used in the receiver comparison. -/
def contactTheta (R : Reference) : ℝ := 1/R.β

/-- Complementary contact weight used in the receiver comparison. -/
def contactDelta (R : Reference) : ℝ := 1-contactTheta R

lemma contact_beta_gt_one (R : Reference) : 1 < R.β := by
  have hpos : 0 < R.N₂/R.a := div_pos R.N₂_pos R.a_pos
  have h₁ : 1 < 1+R.N₂/R.a := by linarith
  exact lt_of_lt_of_le h₁ R.beta_ge_smoothing_ratio

lemma contact_beta_pos (R : Reference) : 0 < R.β := by linarith [contact_beta_gt_one R]

lemma contactTheta_pos (R : Reference) : 0 < contactTheta R := by
  unfold contactTheta
  positivity [contact_beta_pos R]

lemma contactDelta_pos (R : Reference) : 0 < contactDelta R := by
  have hβ := contact_beta_gt_one R
  have hβ0 := contact_beta_pos R
  unfold contactDelta contactTheta
  rw [sub_pos, div_lt_one hβ0]
  exact hβ

lemma contactTheta_addDelta (R : Reference) : contactTheta R + contactDelta R = 1 := by
  unfold contactDelta
  ring

lemma beta_mul_contactTheta (R : Reference) : R.β*contactTheta R = 1 := by
  unfold contactTheta
  field_simp [contact_beta_pos R |>.ne']

lemma beta_mul_contactDelta (R : Reference) : R.β*contactDelta R = R.β-1 := by
  unfold contactDelta
  rw [mul_sub, beta_mul_contactTheta, mul_one]

/-- The contact weight minus one, in the form used by the width polynomial. -/
lemma contact_beta_sub_one (R : Reference) :
    R.β-1 = R.N₂*R.C/(R.a*R.P₂) := by
  unfold Reference.β Reference.C Reference.b
  field_simp [R.a_pos.ne', R.P₂_pos.ne']
  ring

lemma contactTheta_div_contactDelta (R : Reference) :
    contactTheta R/contactDelta R = 1/(R.β-1) := by
  have hβ0 := (contact_beta_pos R).ne'
  have hβ1 := (sub_pos.mpr (contact_beta_gt_one R)).ne'
  simp only [contactTheta, contactDelta]
  field_simp [hβ0, hβ1]

/-- The last constant in the manuscript's width polynomial is indeed
`4*A*P₂'`; this proof uses only the definitions of the contact parameters. -/
lemma contact_width_constant (R : Reference) :
    4*R.N₂*R.C*contactTheta R/contactDelta R = 4*R.a*R.P₂ := by
  rw [show 4*R.N₂*R.C*contactTheta R/contactDelta R =
      4*R.N₂*R.C*(contactTheta R/contactDelta R) by ring,
    contactTheta_div_contactDelta, contact_beta_sub_one]
  field_simp [R.N₂_pos.ne', R.C_pos.ne', R.a_pos.ne', R.P₂_pos.ne']

/-- Fixed-state analytic certificate for the new receiver proof.  This is the
V11 component data with the two old information bounds replaced by the actual
F/L/C receiver construction above. -/
structure StatewiseReplicaCertificate {U : Type} [MeasurableSpace U]
    (R : Reference) (trial : Trial n U) (u : U) (Q : Reproduction n) (ell : ℝ) : Prop where
  finitePower : HasFiniteSecondMoment Q.ν
  finiteFirstMoment : HasFiniteSecondMoment (trial.P_Y1_given_U u)
  finiteIntermediateMoment : HasFiniteSecondMoment (trial.P_T_given_U R.N₂ u)
  finiteLateMoment : HasFiniteSecondMoment (trial.P_Y2_given_U R.N₂ u)
  finiteFirstEntropy : HasFiniteDifferentialEntropy (trial.P_Y1_given_U u)
  finiteIntermediateEntropy : HasFiniteDifferentialEntropy (trial.P_T_given_U R.N₂ u)
  finiteLateEntropy : HasFiniteDifferentialEntropy (trial.P_Y2_given_U R.N₂ u)
  finiteIQFirst : mutualInformation (Q.ν.compProd Q.κ) ≠ ⊤
  finiteIQIntermediate : mutualInformation
    (Q.ν.compProd (addIndependent Q.κ (isotropicGaussian 0 R.N₂))) ≠ ⊤
  finiteIQLate : mutualInformation (Q.ν.compProd
    (addIndependent (addIndependent Q.κ (isotropicGaussian 0 R.N₂)) trial.P_X2)) ≠ ⊤
  finiteComponentKL : ∀ᵐ q ∂Q.ν,
    KL (Q.κ q) (isotropicGaussian q R.a) ≠ ⊤ ∧
    KL (addIndependent Q.κ (isotropicGaussian 0 R.N₂) q)
      (isotropicGaussian q R.b) ≠ ⊤ ∧
    KL (addIndependent (addIndependent Q.κ (isotropicGaussian 0 R.N₂)) trial.P_X2 q)
      (isotropicGaussian q R.C) ≠ ⊤
  marginalFirst : Q.ν.bind ⇑Q.κ = trial.P_Y1_given_U u
  marginalIntermediate : Q.ν.bind ⇑(addIndependent Q.κ (isotropicGaussian 0 R.N₂)) =
    trial.P_T_given_U R.N₂ u
  marginalLate : Q.ν.bind
      ⇑(addIndependent (addIndependent Q.κ (isotropicGaussian 0 R.N₂)) trial.P_X2) =
    trial.P_Y2_given_U R.N₂ u
  eqFirst : D₁ R trial u = Q.averagedDiv Q.κ R.a + varianceTrace Q.ν/(2*R.a) - Q.IQ Q.κ
  eqIntermediate : D_T R trial u =
    Q.averagedDiv (addIndependent Q.κ (isotropicGaussian 0 R.N₂)) R.b +
      varianceTrace Q.ν/(2*R.b) - Q.IQ (addIndependent Q.κ (isotropicGaussian 0 R.N₂))
  eqLate : D₂ R trial u = Q.averagedDiv
      (addIndependent (addIndependent Q.κ (isotropicGaussian 0 R.N₂)) trial.P_X2) R.C +
      varianceTrace Q.ν/(2*R.C) - Q.IQ
        (addIndependent (addIndependent Q.κ (isotropicGaussian 0 R.N₂)) trial.P_X2)
  rotation : R.β*Q.averagedDiv (addIndependent Q.κ (isotropicGaussian 0 R.N₂)) R.b ≤
    Q.averagedDiv Q.κ R.a
  receiver : ReplicaReceiverCertificate Q (isotropicGaussian 0 R.N₂)
    (addIndependent (addIndependent Q.κ (isotropicGaussian 0 R.N₂)) trial.P_X2)
    ell R.N₂ R.C (contactTheta R) (contactDelta R)

/-- Statewise local comparison discharged through the actual F/L/C posterior
replica, rather than through the old `posterior`/`mixture` certificate fields. -/
theorem localComparison_of_statewise_replica {U : Type} [MeasurableSpace U]
    (R : Reference) (trial : Trial n U) (u : U) (Q : Reproduction n) (ell : ℝ)
    (h : StatewiseReplicaCertificate R trial u Q ell) :
    R.β*D_T R trial u ≤ D₁ R trial u + (R.β-1)*D₂ R trial u := by
  let ρ : Measure (Block n) := isotropicGaussian 0 R.N₂
  let κL : Kernel (Block n) (Block n) := addIndependent (addIndependent Q.κ ρ) trial.P_X2
  have hmid := receiver_comparison Q ρ κL ell R.N₂ R.C (contactTheta R) (contactDelta R)
    h.receiver
  have hm := mul_le_mul_of_nonneg_left hmid (contact_beta_pos R).le
  change R.β*(contactTheta R*Q.IQ Q.κ + contactDelta R*lateInformation Q κL R.C) ≤
    R.β*Q.IQ (addIndependent Q.κ ρ) at hm
  rw [mul_add, ← mul_assoc, beta_mul_contactTheta, one_mul,
    ← mul_assoc, beta_mul_contactDelta] at hm
  have hr := Algebra.reassembly_identity R.β R.a R.b R.C (varianceTrace Q.ν)
    (D₁ R trial u) (D_T R trial u) (D₂ R trial u)
    (Q.averagedDiv Q.κ R.a) (Q.averagedDiv (addIndependent Q.κ ρ) R.b)
    (Q.averagedDiv κL R.C) (Q.IQ Q.κ) (Q.IQ (addIndependent Q.κ ρ)) (Q.IQ κL)
    R.a_pos R.b_pos R.C_pos R.supporting_weight h.eqFirst h.eqIntermediate h.eqLate
  unfold lateInformation at hm
  have hrot := h.rotation
  change R.β*Q.averagedDiv (addIndependent Q.κ ρ) R.b ≤ Q.averagedDiv Q.κ R.a at hrot
  linarith

end GaussianZ.PosteriorReplica
