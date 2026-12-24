import GaussianZ.PosteriorReplica
import GaussianZ.ReplicaCorrelation
import GaussianZ.LateReceiver
import GaussianZ.ReplicaFiniteness
import GaussianZ.ReplicaMoments

/-!
# Lemma 13′: the refined replica-information algebra

This file proves Lemma 13′, including the joint estimate (24′), first for a
general conditional kernel pair and then for the actual posterior replica.
The actual conclusion is

  `e / (8 * (A + N)) ≤ D_T + LZ + LG`.

The conditional-MI identification uses exact information chain rules, and the
output-KL identification uses translation invariance of Gaussian KL.  The
positive-error and zero-error branches are proved together.  The final theorem
uses a width-free receiver certificate: neither the old width polynomial nor
any old power-condition gate occurs.  Its only KL finiteness guard is the
joint Gaussian-reference guard needed by the variational argument.
-/

noncomputable section

namespace GaussianZ.PosteriorReplica

open GaussianZ GaussianZ.V11 MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

/-- Genuine conditional law of the posterior replica given the original center. -/
def centerReplicaConditional {n : ℕ} (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : Kernel (Block n) (Block n) :=
  condDistrib (fun p : ReplicaState n => p.2) (fun p => p.1.1.1) (extendedJoint Q ρ)

instance centerReplicaConditional_isMarkov {n : ℕ} (Q : Reproduction n)
    (ρ : Measure (Block n)) [IsProbabilityMeasure ρ] :
    IsMarkovKernel (centerReplicaConditional Q ρ) := by
  unfold centerReplicaConditional
  infer_instance

lemma compProd_centerReplicaConditional {n : ℕ} (Q : Reproduction n)
    (ρ : Measure (Block n)) [IsProbabilityMeasure ρ] :
    Q.ν.compProd (centerReplicaConditional Q ρ) = centerReplicaJoint Q ρ := by
  rw [← extendedJoint_originalCenter_marginal Q ρ]
  unfold centerReplicaJoint centerReplicaConditional
  exact compProd_map_condDistrib (by fun_prop) (by fun_prop)

/-- The centered intermediate output `T - Q` in the common replica law. -/
def intermediateResidual {n : ℕ} (p : ReplicaState n) : Block n :=
  intermediateObservation p.1 - p.1.1.1

lemma measurable_intermediateResidual {n : ℕ} :
    Measurable (@intermediateResidual n) := by
  exact (measurable_intermediateObservation.comp measurable_fst).sub measurable_fst.fst.fst

/-- Genuine conditional law of `T - Q` given the center and its replica. -/
def intermediateResidualGivenCenterReplicaConditional {n : ℕ}
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ] :
    Kernel (Block n × Block n) (Block n) :=
  condDistrib intermediateResidual (fun p : ReplicaState n => (p.1.1.1, p.2))
    (extendedJoint Q ρ)

instance intermediateResidualGivenCenterReplicaConditional_isMarkov {n : ℕ}
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ] :
    IsMarkovKernel (intermediateResidualGivenCenterReplicaConditional Q ρ) := by
  unfold intermediateResidualGivenCenterReplicaConditional
  infer_instance

lemma compProd_intermediateResidualGivenCenterReplicaConditional {n : ℕ}
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ] :
    (Q.ν.compProd (centerReplicaConditional Q ρ)).compProd
        (intermediateResidualGivenCenterReplicaConditional Q ρ) =
      (extendedJoint Q ρ).map (fun p : ReplicaState n =>
        ((p.1.1.1, p.2), intermediateResidual p)) := by
  rw [compProd_centerReplicaConditional]
  unfold centerReplicaJoint intermediateResidualGivenCenterReplicaConditional
  exact compProd_map_condDistrib (by fun_prop) measurable_intermediateResidual.aemeasurable

/-- The law of `((Q,T-Q),J)` in the common replica experiment. -/
def centeredPosteriorTriple {n : ℕ} (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : Measure ((Block n × Block n) × Block n) :=
  (extendedJoint Q ρ).map (fun p : ReplicaState n =>
    ((p.1.1.1, intermediateResidual p), p.2))

instance centeredPosteriorTriple_isProbability {n : ℕ} (Q : Reproduction n)
    (ρ : Measure (Block n)) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (centeredPosteriorTriple Q ρ) := by
  unfold centeredPosteriorTriple
  exact Measure.isProbabilityMeasure_map
    (((measurable_fst.fst.fst.prodMk measurable_intermediateResidual).prodMk
      measurable_snd).aemeasurable)

/-- The ordinary posterior triple is the composition of the intermediate
law with its genuine posterior kernel. -/
lemma posteriorTriple_eq_compProd {n : ℕ} (Q : Reproduction n)
    (ρ : Measure (Block n)) [IsProbabilityMeasure ρ] :
    posteriorTriple Q ρ = (intermediateJoint Q ρ).compProd
      (Kernel.comap (intermediatePosteriorKernel Q ρ) Prod.snd measurable_snd) := by
  let g : (Block n × Block n) × Block n → Block n × Block n :=
    fun p => (p.1.1, intermediateObservation p)
  have hg : Measurable g := measurable_fst.fst.prodMk measurable_intermediateObservation
  have hη : (baseJoint Q ρ).map g = intermediateJoint Q ρ := by
    calc
      _ = ((extendedJoint Q ρ).map (fun p : ReplicaState n => p.1)).map g := by
        rw [extendedJoint_fst]
      _ = (extendedJoint Q ρ).map (fun p : ReplicaState n =>
          (p.1.1.1, intermediateObservation p.1)) := by
        rw [Measure.map_map hg measurable_fst]
        rfl
      _ = _ := extendedJoint_original_intermediate Q ρ
  rw [← hη]
  unfold posteriorTriple extendedJoint replicaConditional
  ext s hs
  rw [Measure.map_apply measurable_posteriorCoordinates hs,
    Measure.compProd_apply hs,
    Measure.compProd_apply (measurable_posteriorCoordinates hs),
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hg]
  rfl

/-- Posterior sampling preserves intermediate mutual information. -/
lemma posteriorTriple_information {n : ℕ} (Q : Reproduction n)
    (ρ : Measure (Block n)) [IsProbabilityMeasure ρ] :
    mutualInformation (posteriorTriple Q ρ) = mutualInformation (intermediateJoint Q ρ) := by
  let _ : IsProbabilityMeasure (intermediateJoint Q ρ) := by
    unfold intermediateJoint
    infer_instance
  rw [posteriorTriple_eq_compProd]
  calc
    _ = mutualInformation ((intermediateJoint Q ρ).snd.compProd
        (intermediatePosteriorKernel Q ρ)) := by
      exact mutualInformation_compProd_comap (intermediateJoint Q ρ) Prod.snd measurable_snd
        (intermediatePosteriorKernel Q ρ)
    _ = mutualInformation ((intermediateJoint Q ρ).map Prod.swap) := by
      rw [compProd_intermediatePosteriorKernel]
    _ = _ := mutualInformation_swap _

/-- Shear `(q,r) ↦ (q,q+r)` used to identify centered and ordinary outputs. -/
def centerSumEquiv {n : ℕ} : (Block n × Block n) ≃ᵐ (Block n × Block n) :=
  MeasurableEquiv.mk
    { toFun := fun p => (p.1, p.1 + p.2)
      invFun := fun p => (p.1, p.2 - p.1)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
    (by change Measurable (fun p : Block n × Block n => (p.1, p.1 + p.2)); fun_prop)
    (by change Measurable (fun p : Block n × Block n => (p.1, p.2 - p.1)); fun_prop)

lemma centeredPosteriorTriple_map_centerSum {n : ℕ} (Q : Reproduction n)
    (ρ : Measure (Block n)) [IsProbabilityMeasure ρ] :
    (centeredPosteriorTriple Q ρ).map
        (Prod.map centerSumEquiv (MeasurableEquiv.refl (Block n))) = posteriorTriple Q ρ := by
  unfold centeredPosteriorTriple posteriorTriple
  rw [Measure.map_map
    (centerSumEquiv.measurable.prodMap (MeasurableEquiv.refl (Block n)).measurable)
    (((measurable_fst.fst.fst.prodMk measurable_intermediateResidual).prodMk measurable_snd))]
  congr 1
  funext p
  simp [centerSumEquiv, intermediateResidual, posteriorCoordinates]

lemma centeredPosteriorTriple_information {n : ℕ} (Q : Reproduction n)
    (ρ : Measure (Block n)) [IsProbabilityMeasure ρ] :
    mutualInformation (centeredPosteriorTriple Q ρ) =
      mutualInformation (intermediateJoint Q ρ) := by
  have h := mutualInformation_prod_map_equiv_actual (centeredPosteriorTriple Q ρ)
    centerSumEquiv (MeasurableEquiv.refl (Block n))
  rw [centeredPosteriorTriple_map_centerSum] at h
  exact h.symm.trans (posteriorTriple_information Q ρ)

/-- Original second moments give integrability of `‖T-Q‖²` in the common law. -/
lemma extendedJoint_intermediateResidual_integrable_sq {n : ℕ}
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hν : HasFiniteSecondMoment Q.ν)
    (hY : HasFiniteSecondMoment (Q.ν.bind ⇑Q.κ))
    (hρ : HasFiniteSecondMoment ρ) :
    Integrable (fun p : ReplicaState n => ‖intermediateResidual p‖ ^ 2)
      (extendedJoint Q ρ) := by
  have hTsec := intermediateJoint_snd_finiteSecondMoment Q ρ hY hρ
  have hν' : MemLp id 2 Q.ν :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hν
  have hT' : MemLp id 2 (intermediateJoint Q ρ).snd :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hTsec
  have hQ : MemLp (fun p : ReplicaState n => p.1.1.1) 2 (extendedJoint Q ρ) := by
    have hm : MemLp id 2 ((extendedJoint Q ρ).map
        (fun p : ReplicaState n => p.1.1.1)) := by
      rw [extendedJoint_originalCenter_marginal]
      exact hν'
    exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).1 hm
  have hT : MemLp (intermediateObservation ∘ (fun p : ReplicaState n => p.1)) 2
      (extendedJoint Q ρ) := by
    have hm : MemLp id 2 ((extendedJoint Q ρ).map
        (intermediateObservation ∘ (fun p : ReplicaState n => p.1))) := by
      rw [extendedJoint_map_intermediateObservation]
      exact hT'
    exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).1 hm
  exact (memLp_two_iff_integrable_sq_norm
    measurable_intermediateResidual.aestronglyMeasurable).1 (hT.sub hQ)

/-- Centered version of an arbitrary output kernel. -/
def centeredOutputKernel {n : ℕ} (κ : Kernel (Block n) (Block n)) :
    Kernel (Block n) (Block n) :=
  (Kernel.id ⊗ₖ Kernel.prodMkLeft (Block n) κ).map (fun p : Block n × Block n => p.2 - p.1)

instance centeredOutputKernel_isMarkov {n : ℕ} (κ : Kernel (Block n) (Block n))
    [IsMarkovKernel κ] : IsMarkovKernel (centeredOutputKernel κ) := by
  unfold centeredOutputKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

lemma centeredOutputKernel_apply {n : ℕ} (κ : Kernel (Block n) (Block n))
    [IsMarkovKernel κ] (q : Block n) :
    centeredOutputKernel κ q = (κ q).map (fun y => y - q) := by
  ext s hs
  have hm : Measurable (fun p : Block n × Block n => p.2 - p.1) := by fun_prop
  rw [centeredOutputKernel, Kernel.map_apply _ hm, Measure.map_apply hm hs,
    Kernel.compProd_apply (hm hs)]
  simp only [Kernel.id_apply, Kernel.prodMkLeft_apply, lintegral_dirac]
  rw [Measure.map_apply (by fun_prop) hs]
  rfl

lemma compProd_centeredOutputKernel {n : ℕ} (ν : Measure (Block n)) [SFinite ν]
    (κ : Kernel (Block n) (Block n)) [IsMarkovKernel κ] :
    ν.compProd (centeredOutputKernel κ) =
      (ν.compProd κ).map (fun p : Block n × Block n => (p.1, p.2 - p.1)) := by
  ext s hs
  have hf : Measurable (fun p : Block n × Block n => (p.1, p.2 - p.1)) := by fun_prop
  rw [Measure.compProd_apply hs, Measure.map_apply hf hs,
    Measure.compProd_apply (hf hs)]
  apply lintegral_congr_ae
  filter_upwards [] with q
  rw [centeredOutputKernel_apply]
  have hm : Measurable (fun p : Block n × Block n => p.2 - p.1) := by fun_prop
  rw [Measure.map_apply (by fun_prop)]
  · rfl
  · exact hs.preimage (by fun_prop)

/-- Translation by a fixed center as a measurable equivalence. -/
def subtractCenterEquiv {n : ℕ} (q : Block n) : Block n ≃ᵐ Block n :=
  MeasurableEquiv.mk
    { toFun := fun x => x - q
      invFun := fun x => x + q
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
    (by change Measurable (fun x : Block n => x - q); fun_prop)
    (by change Measurable (fun x : Block n => x + q); fun_prop)

/-- KL against a centered Gaussian is unchanged when the output and the
Gaussian reference are translated by the same center. -/
lemma klReal_centeredOutputKernel {n : ℕ} (κ : Kernel (Block n) (Block n))
    [IsMarkovKernel κ] (q : Block n) (b : ℝ) :
    KLReal (centeredOutputKernel κ q) (isotropicGaussian 0 b) =
      KLReal (κ q) (isotropicGaussian q b) := by
  have hmap : (isotropicGaussian q b).map (fun x : Block n => x - q) =
      isotropicGaussian 0 b := by
    rw [show (fun x : Block n => x - q) = (fun x => (-q) + x) by
      funext x; simp [sub_eq_add_neg, add_comm]]
    rw [isotropicGaussian_map_add]
    simp
  have h := congrArg ENNReal.toReal
    (V11.RelativeEntropy.klDiv_map_equiv (κ q) (isotropicGaussian q b)
      (subtractCenterEquiv q))
  change (klDiv ((κ q).map (fun x : Block n => x - q))
    ((isotropicGaussian q b).map (fun x : Block n => x - q))).toReal = _ at h
  rw [hmap] at h
  rw [centeredOutputKernel_apply]
  exact h

lemma averagedDiv_nonneg {n : ℕ} (Q : Reproduction n)
    (κ : Kernel (Block n) (Block n)) (v : ℝ) : 0 ≤ Q.averagedDiv κ v := by
  unfold Reproduction.averagedDiv
  exact integral_nonneg fun _ => ENNReal.toReal_nonneg

/-- The quadratic `B_s(t)` in display (27′) of the proposed addition. -/
def refinedB (ell N w A θ δ s t : ℝ) : ℝ :=
  (1 - s) * t ^ 2 / N + (δ - s) * (1 / 2 - t) ^ 2 / ell -
    2 * θ * t / ell + s / (4 * (A + N)) - δ / w

/-- At `s = 0`, the refined quadratic is exactly the old quadratic (27). -/
lemma refinedB_zero (ell N w A θ δ t : ℝ) :
    refinedB ell N w A θ δ 0 t =
      t ^ 2 / N + δ * (1 / 2 - t) ^ 2 / ell - 2 * θ * t / ell - δ / w := by
  unfold refinedB
  ring

/-- Generic Gaussian-correlation form of the joint estimate (24′).
For a conditional pair law generated by `r` and `κ`, the joint KL against an
independent centered Gaussian reference is conditional MI plus output KL.
The correlation test with regression coefficient `1/2` therefore gives the
constant `1/8`. -/
theorem joint_regression_eighth
    {n : ℕ} {U : Type*} [MeasurableSpace U]
    [MeasurableSpace.CountableOrCountablyGenerated U (Block n)]
    [MeasurableSpace.CountableOrCountablyGenerated U (Block n × Block n)]
    (μ : Measure U) [IsProbabilityMeasure μ]
    (r : Kernel U (Block n)) [IsMarkovKernel r]
    (κ : Kernel (U × Block n) (Block n)) [IsMarkovKernel κ]
    {b : ℝ} (hb : 0 < b)
    (hmean : ∀ᵐ p ∂μ.compProd r, Integrable (fun y : Block n => y) (κ p))
    (hKL : KL ((μ.compProd r).compProd κ)
      ((μ.compProd r).prod (isotropicGaussian 0 b)) ≠ ∞)
    (Δ : U × Block n → Block n)
    (hΔm : AEStronglyMeasurable Δ (μ.compProd r))
    (hΔ : Integrable (fun x => ‖Δ x‖ ^ 2) (μ.compProd r))
    (hmeanSq : Integrable (fun x => ‖mean (κ x)‖ ^ 2) (μ.compProd r))
    (e : ℝ) (he : 0 < e)
    (hE : e = ∫ x, ‖Δ x‖ ^ 2 ∂(μ.compProd r))
    (hcorr : (∫ x, inner ℝ (Δ x) (mean (κ x)) ∂(μ.compProd r)) = e / 2) :
    e / (8 * b) ≤
      (GaussianZ.condMutualInformation μ (r.compProd κ)).toReal +
        ∫ u, KLReal ((r.compProd κ) u).snd (isotropicGaussian 0 b) ∂μ := by
  let γ : Kernel U (Block n) := Kernel.const U (isotropicGaussian 0 b)
  have hKL' : KL ((μ.compProd r).compProd κ)
      ((μ.compProd r).compProd (Kernel.const (U × Block n) (isotropicGaussian 0 b))) ≠ ∞ := by
    simpa only [Measure.compProd_const] using hKL
  have hCondFin : (∫⁻ p, klDiv (κ p) (isotropicGaussian 0 b) ∂(μ.compProd r)) ≠ ∞ := by
    have hfin := hKL'
    change klDiv ((μ.compProd r).compProd κ)
      ((μ.compProd r).compProd
        (Kernel.const (U × Block n) (isotropicGaussian 0 b))) ≠ ∞ at hfin
    rw [RelativeEntropy.klDiv_compProd_same_left_eq_lintegral] at hfin
    simpa only [Kernel.const_apply] using hfin
  have hae : ∀ᵐ p ∂(μ.compProd r), klDiv (κ p) (isotropicGaussian 0 b) < ∞ := by
    apply ae_lt_top _ hCondFin
    simpa only [Kernel.const_apply] using
      (RelativeEntropy.measurable_klDiv_kernel κ
        (Kernel.const (U × Block n) (isotropicGaussian 0 b)))
  have hFin : ∀ᵐ p ∂(μ.compProd r), KL (κ p) (isotropicGaussian 0 b) ≠ ∞ :=
    hae.mono fun _ hp => hp.ne
  have hInt : Integrable (fun p => KLReal (κ p) (isotropicGaussian 0 b))
      (μ.compProd r) := by
    change Integrable (fun p => (klDiv (κ p) (isotropicGaussian 0 b)).toReal) _
    simpa only [Kernel.const_apply] using
      (RelativeEntropy.integrable_klDiv_kernel_real κ
        (Kernel.const (U × Block n) (isotropicGaussian 0 b)) (μ.compProd r) hKL')
  obtain ⟨hjfin, hjint, hjavg⟩ := jointKL_guards_of_components μ r κ γ
    (by simpa only [γ, Kernel.const_apply] using hFin)
    (by simpa only [γ, Kernel.const_apply] using hInt)
  obtain ⟨_hcne, _houtint, hdecomp⟩ := jointKL_eq_condMI_add_output μ r κ γ hjfin hjint
  obtain ⟨_hglobal, hAvg⟩ := V11.klDiv_compProd_same_left_of_integrable
    (μ.compProd r) κ (Kernel.const (U × Block n) (isotropicGaussian 0 b)) hFin hInt
  simp only [Measure.compProd_const, Kernel.const_apply] at hAvg
  have hcorr' : (∫ x, inner ℝ (Δ x) (mean (κ x)) ∂(μ.compProd r)) = e * (1 / 2 : ℝ) := by
    rw [hcorr]
    ring
  have hreg := correlation_regression_le_gaussianCNoise (μ.compProd r) κ hb hmean hKL
    Δ hΔm hΔ hmeanSq e (1 / 2 : ℝ) he hE hcorr'
  have hcoef : e * (1 / 2 : ℝ) ^ 2 / (2 * b) = e / (8 * b) := by ring
  rw [hcoef, hAvg] at hreg
  dsimp only [γ] at hjavg hdecomp
  simp only [Kernel.const_apply] at hjavg hdecomp
  calc
    e / (8 * b) ≤ ∫ p, KLReal (κ p) (isotropicGaussian 0 b) ∂(μ.compProd r) := hreg
    _ = (GaussianZ.condMutualInformation μ (r.compProd κ)).toReal +
        ∫ u, KLReal ((r.compProd κ) u).snd (isotropicGaussian 0 b) ∂μ :=
      hjavg.symm.trans hdecomp

/-- Actual posterior-replica form of the joint estimate (24′).  The only KL
finiteness input is the joint Gaussian-reference guard needed by the
variational argument; all replica information and moment guards are derived
from the original intermediate information and second moments. -/
theorem replica_joint_eighth
    {n : ℕ} (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    {b : ℝ} (hb : 0 < b)
    (hν : HasFiniteSecondMoment Q.ν)
    (hY : HasFiniteSecondMoment (Q.ν.bind ⇑Q.κ))
    (hρ : HasFiniteSecondMoment ρ)
    (hfinC : mutualInformation (intermediateJoint Q ρ) ≠ ∞)
    (hKL : KL ((Q.ν.compProd (centerReplicaConditional Q ρ)).compProd
        (intermediateResidualGivenCenterReplicaConditional Q ρ))
      ((Q.ν.compProd (centerReplicaConditional Q ρ)).prod (isotropicGaussian 0 b)) ≠ ∞)
    (he : 0 < replicaError Q ρ) :
    replicaError Q ρ / (8 * b) ≤
      Q.averagedDiv (addIndependent Q.κ ρ) b +
        residualConditionalInformation Q ρ + noiseConditionalInformation Q ρ := by
  obtain ⟨hfinI, _hfinS, hfinZ, hfinG⟩ := replica_information_finite_of_intermediate Q ρ hfinC
  let r : Kernel (Block n) (Block n) := centerReplicaConditional Q ρ
  let a : Kernel (Block n × Block n) (Block n) :=
    intermediateResidualGivenCenterReplicaConditional Q ρ
  let B : Measure (Block n × Block n) := Q.ν.compProd r
  let K : Kernel (Block n) (Block n × Block n) := r.compProd a
  let Λ : Measure (Block n × (Block n × Block n)) := Q.ν.compProd K
  let T : Measure ((Block n × Block n) × Block n) := Λ.map
    (fun p : Block n × (Block n × Block n) => ((p.1, p.2.2), p.2.1))
  let Δ : Block n × Block n → Block n := fun x => x.2 - x.1
  let baseMap : ReplicaState n → Block n × Block n := fun p => (p.1.1.1, p.2)
  let jointMap : ReplicaState n → (Block n × Block n) × Block n :=
    fun p => ((p.1.1.1, p.2), intermediateResidual p)
  let sourceMap : ReplicaState n → Block n × (Block n × Block n) :=
    fun p => (p.1.1.1, (p.2, intermediateResidual p))
  have hbaseMap : Measurable baseMap := measurable_fst.fst.fst.prodMk measurable_snd
  have hjointMap : Measurable jointMap :=
    (measurable_fst.fst.fst.prodMk measurable_snd).prodMk measurable_intermediateResidual
  have hsourceMap : Measurable sourceMap :=
    measurable_fst.fst.fst.prodMk (measurable_snd.prodMk measurable_intermediateResidual)
  have hbase : B = centerReplicaJoint Q ρ := compProd_centerReplicaConditional Q ρ
  have hbaseMapLaw : B = (extendedJoint Q ρ).map baseMap := hbase
  have hjoint : B.compProd a = (extendedJoint Q ρ).map jointMap :=
    compProd_intermediateResidualGivenCenterReplicaConditional Q ρ
  have hcan : Λ = (extendedJoint Q ρ).map sourceMap := by
    dsimp only [Λ, K, B]
    rw [← Measure.compProd_assoc', hjoint]
    dsimp only [sourceMap, jointMap]
    rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable hjointMap]
    rfl
  have hTlaw : T = centeredPosteriorTriple Q ρ := by
    dsimp only [T]
    rw [hcan]
    unfold centeredPosteriorTriple
    dsimp only [sourceMap]
    rw [Measure.map_map (by fun_prop) hsourceMap]
    rfl
  have hErr : Integrable (fun p : ReplicaState n => ‖p.2 - p.1.1.1‖ ^ 2)
      (extendedJoint Q ρ) := integrable_replicaError_of_finiteSecondMoment Q ρ hν
  have hErrLp : MemLp (fun p : ReplicaState n => p.2 - p.1.1.1) 2 (extendedJoint Q ρ) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 hErr
  have hΔ : MemLp Δ 2 B := by
    rw [hbaseMapLaw]
    apply (memLp_map_measure_iff (μ := extendedJoint Q ρ) (f := baseMap)
      (g := Δ) (by fun_prop) hbaseMap.aemeasurable).2
    simpa only [Function.comp_def, Δ, baseMap] using hErrLp
  have hΔm : AEStronglyMeasurable Δ B := hΔ.aestronglyMeasurable
  have hRint : Integrable (fun p : ReplicaState n => ‖intermediateResidual p‖ ^ 2)
      (extendedJoint Q ρ) := extendedJoint_intermediateResidual_integrable_sq Q ρ hν hY hρ
  have hOut : MemLp (fun x : (Block n × Block n) × Block n => x.2) 2 (B.compProd a) := by
    rw [hjoint]
    apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).2
    apply (integrable_map_measure (by fun_prop) hjointMap.aemeasurable).2
    simpa only [Function.comp_def, jointMap] using hRint
  have hmean : ∀ᵐ x ∂B, Integrable (fun y : Block n => y) (a x) := by
    have hOutInt : Integrable (fun x : (Block n × Block n) × Block n => x.2)
        ((extendedJoint Q ρ).map jointMap) := by
      rw [← hjoint]
      exact hOut.integrable (by norm_num)
    have hm := MeasureTheory.Integrable.condDistrib_ae_map
      (μ := extendedJoint Q ρ) (X := baseMap) (Y := intermediateResidual)
      hbaseMap.aemeasurable measurable_intermediateResidual.aemeasurable hOutInt
    rw [← hbaseMapLaw] at hm
    exact hm
  have hKL' : KL (B.compProd a)
      (B.compProd (Kernel.const (Block n × Block n) (isotropicGaussian 0 b))) ≠ ∞ := by
    simpa only [Measure.compProd_const] using hKL
  have hSub : ∀ᵐ x ∂B, DirectionalSubgaussian b
      ((Kernel.const (Block n × Block n) (isotropicGaussian (0 : Block n) b)) x) := by
    filter_upwards [] with x
    change DirectionalSubgaussian b (isotropicGaussian (0 : Block n) b)
    exact directionalSubgaussian_isotropicGaussian b hb.le
  have hmeanSq : Integrable (fun x => ‖mean (a x)‖ ^ 2) B :=
    integrable_norm_mean_sq_of_compProd_klReal B a
      (Kernel.const (Block n × Block n) (isotropicGaussian 0 b)) hb hSub hmean hKL'
  have hE : replicaError Q ρ = ∫ x, ‖Δ x‖ ^ 2 ∂B := by
    rw [hbaseMapLaw, integral_map hbaseMap.aemeasurable (by fun_prop)]
    rfl
  have hfst : (B.compProd a).map Prod.fst = B := Measure.fst_compProd _ _
  have hΔmapped : MemLp Δ 2 ((B.compProd a).map Prod.fst) := by
    rwa [hfst]
  have hΔmMapped : AEStronglyMeasurable Δ ((B.compProd a).map Prod.fst) := by
    rw [hfst]
    exact hΔm
  have hΔJoint : MemLp (fun x : (Block n × Block n) × Block n => Δ x.1) 2
      (B.compProd a) :=
    (memLp_map_measure_iff hΔmMapped measurable_fst.aemeasurable).1 hΔmapped
  let F : Lp (Block n) 2 (B.compProd a) := hΔJoint.toLp (fun x => Δ x.1)
  let G : Lp (Block n) 2 (B.compProd a) := hOut.toLp (fun x => x.2)
  have hcross : Integrable (fun x : (Block n × Block n) × Block n => inner ℝ (Δ x.1) x.2)
      (B.compProd a) := by
    have hc := L2.integrable_inner (𝕜 := ℝ) F G
    refine hc.congr ?_
    filter_upwards [MemLp.coeFn_toLp hΔJoint, MemLp.coeFn_toLp hOut] with x hfx hgx
    change inner ℝ (F x) (G x) = inner ℝ (Δ x.1) x.2
    change (F x : Block n) = Δ x.1 at hfx
    change (G x : Block n) = x.2 at hgx
    rw [hfx, hgx]
  have htower : (∫ x, inner ℝ (Δ x) (mean (a x)) ∂B) =
      ∫ x : (Block n × Block n) × Block n, inner ℝ (Δ x.1) x.2 ∂(B.compProd a) := by
    calc
      _ = ∫ x, ∫ y, inner ℝ (Δ x) y ∂(a x) ∂B := by
        apply integral_congr_ae
        filter_upwards [hmean] with x hx
        change inner ℝ (Δ x) (∫ y, y ∂(a x)) = ∫ y, inner ℝ (Δ x) y ∂(a x)
        exact (integral_inner hx _).symm
      _ = _ := (Measure.integral_compProd hcross).symm
  have hOrth : (∫ p, inner ℝ (intermediateResidual p) (p.2 - p.1.1.1)
      ∂extendedJoint Q ρ) = replicaError Q ρ / 2 := by
    exact extendedJoint_discrepancy_inner_half_of_output_moments Q ρ hν hY hρ
  have hcorr0 : (∫ x, inner ℝ (Δ x) (mean (a x)) ∂B) =
      ∫ p, inner ℝ (intermediateResidual p) (p.2 - p.1.1.1) ∂extendedJoint Q ρ := by
    rw [htower, hjoint, integral_map hjointMap.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [] with p
    exact real_inner_comm _ _
  have hcorr : (∫ x, inner ℝ (Δ x) (mean (a x)) ∂B) = replicaError Q ρ / 2 :=
    hcorr0.trans hOrth
  have hbound := joint_regression_eighth Q.ν r a hb hmean hKL Δ hΔm
    ((memLp_two_iff_integrable_sq_norm hΔm).1 hΔ) hmeanSq
    (replicaError Q ρ) he hE hcorr
  have hchain := (canonical_chain_decompositions Q.ν r a).1
  change mutualInformation T = mutualInformation B +
    GaussianZ.condMutualInformation Q.ν K at hchain
  rw [hbase, hTlaw, centeredPosteriorTriple_information] at hchain
  have hold : mutualInformation (intermediateJoint Q ρ) =
      mutualInformation (centerReplicaJoint Q ρ) +
        (GaussianZ.condMutualInformation Q.ν (residualReplicaConditional Q ρ) +
          GaussianZ.condMutualInformation
            ((extendedJoint Q ρ).map (fun p : ReplicaState n => (p.1.1.1, residual p)))
            (noiseReplicaConditional Q ρ)) := by
    rw [← fullReplicaJoint_information Q ρ,
      fullReplicaJoint_information_chain Q ρ hfinG,
      replicaResidual_information_chain Q ρ hfinZ, add_assoc]
  have hcondEq : GaussianZ.condMutualInformation Q.ν K =
      GaussianZ.condMutualInformation Q.ν (residualReplicaConditional Q ρ) +
        GaussianZ.condMutualInformation
          ((extendedJoint Q ρ).map (fun p : ReplicaState n => (p.1.1.1, residual p)))
          (noiseReplicaConditional Q ρ) :=
    (ENNReal.add_right_inj hfinI).mp (hchain.symm.trans hold)
  have hcondReal := congrArg ENNReal.toReal hcondEq
  rw [ENNReal.toReal_add hfinZ hfinG] at hcondReal
  change (GaussianZ.condMutualInformation Q.ν K).toReal =
    residualConditionalInformation Q ρ + noiseConditionalInformation Q ρ at hcondReal
  have hQT : Measurable (fun p : ReplicaState n =>
      (p.1.1.1, intermediateObservation p.1)) :=
    measurable_fst.fst.fst.prodMk (measurable_intermediateObservation.comp measurable_fst)
  have hResidualLaw : (extendedJoint Q ρ).map
        (fun p : ReplicaState n => (p.1.1.1, intermediateResidual p)) =
      (intermediateJoint Q ρ).map (fun p : Block n × Block n => (p.1, p.2 - p.1)) := by
    calc
      _ = ((extendedJoint Q ρ).map (fun p : ReplicaState n =>
          (p.1.1.1, intermediateObservation p.1))).map
          (fun p : Block n × Block n => (p.1, p.2 - p.1)) := by
        rw [Measure.map_map (by fun_prop) hQT]
        rfl
      _ = _ := by rw [extendedJoint_original_intermediate]
  have hOutKernel : Kernel.snd K =ᵐ[Q.ν]
      centeredOutputKernel (addIndependent Q.κ ρ) := by
    apply Kernel.ae_eq_of_compProd_eq
    rw [Kernel.snd_eq, Measure.compProd_map measurable_snd,
      compProd_centeredOutputKernel]
    change Λ.map (Prod.map id Prod.snd) = _
    rw [hcan]
    dsimp only [sourceMap]
    rw [Measure.map_map (by fun_prop) hsourceMap]
    exact hResidualLaw
  have hOutReal : (∫ q, KLReal (K q).snd (isotropicGaussian 0 b) ∂Q.ν) =
      Q.averagedDiv (addIndependent Q.κ ρ) b := by
    calc
      _ = ∫ q, KLReal (centeredOutputKernel (addIndependent Q.κ ρ) q)
          (isotropicGaussian 0 b) ∂Q.ν := by
        apply integral_congr_ae
        filter_upwards [hOutKernel] with q hq
        change KLReal (Measure.map Prod.snd (K q)) (isotropicGaussian 0 b) = _
        exact congrArg (fun m : Measure (Block n) => KLReal m (isotropicGaussian 0 b)) hq
      _ = ∫ q, KLReal ((addIndependent Q.κ ρ) q) (isotropicGaussian q b) ∂Q.ν := by
        apply integral_congr_ae
        filter_upwards [] with q
        exact klReal_centeredOutputKernel (addIndependent Q.κ ρ) q b
      _ = _ := rfl
  rw [hcondReal, hOutReal] at hbound
  linarith

/-- Scalar algebra behind Lemma 13′.  Here `L` already denotes
`I(Q;L) - D_L`, and `D` denotes `D_T`. -/
theorem refined_receiver_algebra
    (F C L S I D e t LZ LG ell N w A θ δ s : ℝ)
    (hell : 0 < ell) (hN : 0 < N) (hw : 0 < w) (hAN : 0 < A + N)
    (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hsum : θ + δ = 1)
    (hs : 0 ≤ s) (hsδ : s ≤ δ) (_he : 0 ≤ e)
    (hfirst : F ≤ S + e * t / ell)
    (hlate : L ≤ I + e / (2 * w))
    (hchain : C - θ * S - δ * I = δ * LZ + LG)
    (hZ : e * (1 / 2 - t) ^ 2 / (2 * ell) ≤ LZ)
    (hG : e * t ^ 2 / (2 * N) ≤ LG)
    (hjoint : e / (8 * (A + N)) ≤ D + LZ + LG) :
    e / 2 * refinedB ell N w A θ δ s t ≤ s * D + C - θ * F - δ * L := by
  have hs1 : s ≤ 1 := by linarith
  have hθF := mul_le_mul_of_nonneg_left hfirst hθ
  have hδL := mul_le_mul_of_nonneg_left hlate hδ
  have hrough : δ * LZ + LG - θ * (e * t / ell) - δ * (e / (2 * w)) ≤
      C - θ * F - δ * L := by
    nlinarith
  have hsJoint := mul_le_mul_of_nonneg_left hjoint hs
  have hδsZ := mul_le_mul_of_nonneg_left hZ (sub_nonneg.mpr hsδ)
  have h1sG := mul_le_mul_of_nonneg_left hG (sub_nonneg.mpr hs1)
  calc
    e / 2 * refinedB ell N w A θ δ s t =
        s * (e / (8 * (A + N))) +
          (δ - s) * (e * (1 / 2 - t) ^ 2 / (2 * ell)) +
          (1 - s) * (e * t ^ 2 / (2 * N)) -
          θ * (e * t / ell) - δ * (e / (2 * w)) := by
      unfold refinedB
      field_simp [hell.ne', hN.ne', hw.ne', hAN.ne']
      ring
    _ ≤ s * (D + LZ + LG) + (δ - s) * LZ + (1 - s) * LG -
          θ * (e * t / ell) - δ * (e / (2 * w)) := by
      linarith
    _ = s * D + (δ * LZ + LG - θ * (e * t / ell) - δ * (e / (2 * w))) := by
      ring
    _ ≤ s * D + C - θ * F - δ * L := by
      linarith

/-- The zero-error branch needs neither the joint estimate nor either
Cramér--Rao regression inequality. -/
theorem refined_receiver_algebra_zero
    (F C L S I D LZ LG θ δ s : ℝ)
    (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hD : 0 ≤ D)
    (hLZ : 0 ≤ LZ) (hLG : 0 ≤ LG)
    (hfirst : F ≤ S) (hlate : L ≤ I)
    (hchain : C - θ * S - δ * I = δ * LZ + LG) :
    0 ≤ s * D + C - θ * F - δ * L := by
  have hθF := mul_le_mul_of_nonneg_left hfirst hθ
  have hδL := mul_le_mul_of_nonneg_left hlate hδ
  have hδLZ : 0 ≤ δ * LZ := mul_nonneg hδ hLZ
  have hsD : 0 ≤ s * D := mul_nonneg hs hD
  nlinarith

/-- Width-free receiver facts used by Lemma 13′.  Unlike the old
`ReplicaReceiverCertificate`, this structure contains no width-polynomial
field and no old power-condition gate. -/
structure RefinedReplicaReceiverCertificate {n : ℕ}
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (κLate : Kernel (Block n) (Block n)) [IsMarkovKernel κLate]
    (ell N w θ δ : ℝ) : Prop where
  ell_pos : 0 < ell
  N_pos : 0 < N
  w_pos : 0 < w
  theta_pos : 0 < θ
  delta_pos : 0 < δ
  theta_add_delta : θ + δ = 1
  firstReceiver : Q.IQ Q.κ ≤ replicaResidualInformation Q ρ +
    replicaError Q ρ * noiseRegressionParameter Q ρ / ell
  lateReceiver : lateInformation Q κLate w ≤ replicaCenterInformation Q ρ +
    replicaError Q ρ / (2 * w)
  intermediateReceiver : Q.IQ (addIndependent Q.κ ρ) -
      θ * replicaResidualInformation Q ρ - δ * replicaCenterInformation Q ρ =
    δ * residualConditionalInformation Q ρ + noiseConditionalInformation Q ρ
  residualRegression : replicaError Q ρ *
      (1 / 2 - noiseRegressionParameter Q ρ) ^ 2 / (2 * ell) ≤
    residualConditionalInformation Q ρ
  noiseRegression : replicaError Q ρ * noiseRegressionParameter Q ρ ^ 2 / (2 * N) ≤
    noiseConditionalInformation Q ρ

/-- Lemma 13′ for the actual posterior-replica quantities, modulo precisely
the joint estimate (24′) in the positive-error case.  The conclusion also
contains the manuscript's zero-error assertion: when `replicaError = 0`, its
left side is definitionally zero. -/
theorem refined_receiver_comparison
    {n : ℕ} (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] (κLate : Kernel (Block n) (Block n))
    [IsMarkovKernel κLate] (ell N w θ δ D A s : ℝ)
    (h : RefinedReplicaReceiverCertificate Q ρ κLate ell N w θ δ)
    (hAN : 0 < A + N) (hs : 0 ≤ s) (hsδ : s ≤ δ) (hD : 0 ≤ D)
    (hjoint : 0 < replicaError Q ρ →
      replicaError Q ρ / (8 * (A + N)) ≤
        D + residualConditionalInformation Q ρ + noiseConditionalInformation Q ρ) :
    replicaError Q ρ / 2 *
        refinedB ell N w A θ δ s (noiseRegressionParameter Q ρ) ≤
      s * D + Q.IQ (addIndependent Q.κ ρ) - θ * Q.IQ Q.κ -
        δ * lateInformation Q κLate w := by
  have he : 0 ≤ replicaError Q ρ := replicaError_nonneg Q ρ
  rcases he.eq_or_lt with he0 | hepos
  · have hfirst : Q.IQ Q.κ ≤ replicaResidualInformation Q ρ := by
      simpa [← he0] using h.firstReceiver
    have hlate : lateInformation Q κLate w ≤ replicaCenterInformation Q ρ := by
      simpa [← he0] using h.lateReceiver
    have hzero := refined_receiver_algebra_zero
      (Q.IQ Q.κ) (Q.IQ (addIndependent Q.κ ρ)) (lateInformation Q κLate w)
      (replicaResidualInformation Q ρ) (replicaCenterInformation Q ρ) D
      (residualConditionalInformation Q ρ) (noiseConditionalInformation Q ρ)
      θ δ s h.theta_pos.le h.delta_pos.le hs hD
      (residualConditionalInformation_nonneg Q ρ)
      (noiseConditionalInformation_nonneg Q ρ) hfirst hlate h.intermediateReceiver
    rw [← he0]
    simpa using hzero
  · exact refined_receiver_algebra
      (Q.IQ Q.κ) (Q.IQ (addIndependent Q.κ ρ)) (lateInformation Q κLate w)
      (replicaResidualInformation Q ρ) (replicaCenterInformation Q ρ) D
      (replicaError Q ρ) (noiseRegressionParameter Q ρ)
      (residualConditionalInformation Q ρ) (noiseConditionalInformation Q ρ)
      ell N w A θ δ s h.ell_pos h.N_pos h.w_pos hAN h.theta_pos.le h.delta_pos.le
      h.theta_add_delta hs hsδ he h.firstReceiver h.lateReceiver h.intermediateReceiver
      h.residualRegression h.noiseRegression (hjoint hepos)

/-- Fully instantiated Lemma 13′ with the width-free receiver certificate.
The old width polynomial is absent.  In the positive-error branch the joint
bound is proved by `replica_joint_eighth`; in the zero-error branch it follows
from nonnegativity of the averaged intermediate divergence. -/
theorem refined_receiver_comparison_actual
    {n : ℕ} (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] (κLate : Kernel (Block n) (Block n))
    [IsMarkovKernel κLate] (ell N w θ δ A s : ℝ)
    (h : RefinedReplicaReceiverCertificate Q ρ κLate ell N w θ δ)
    (hν : HasFiniteSecondMoment Q.ν)
    (hY : HasFiniteSecondMoment (Q.ν.bind ⇑Q.κ))
    (hρ : HasFiniteSecondMoment ρ)
    (hfinC : mutualInformation (intermediateJoint Q ρ) ≠ ∞)
    (hKL : KL ((Q.ν.compProd (centerReplicaConditional Q ρ)).compProd
        (intermediateResidualGivenCenterReplicaConditional Q ρ))
      ((Q.ν.compProd (centerReplicaConditional Q ρ)).prod
        (isotropicGaussian 0 (A + N))) ≠ ∞)
    (hAN : 0 < A + N) (hs : 0 ≤ s) (hsδ : s ≤ δ) :
    replicaError Q ρ / 2 *
        refinedB ell N w A θ δ s (noiseRegressionParameter Q ρ) ≤
      s * Q.averagedDiv (addIndependent Q.κ ρ) (A + N) +
        Q.IQ (addIndependent Q.κ ρ) - θ * Q.IQ Q.κ -
          δ * lateInformation Q κLate w := by
  apply refined_receiver_comparison Q ρ κLate ell N w θ δ
    (Q.averagedDiv (addIndependent Q.κ ρ) (A + N)) A s h hAN hs hsδ
    (averagedDiv_nonneg Q (addIndependent Q.κ ρ) (A + N))
  intro he
  exact replica_joint_eighth Q ρ hAN hν hY hρ hfinC hKL he

end GaussianZ.PosteriorReplica

#print axioms GaussianZ.PosteriorReplica.refinedB_zero
#print axioms GaussianZ.PosteriorReplica.joint_regression_eighth
#print axioms GaussianZ.PosteriorReplica.replica_joint_eighth
#print axioms GaussianZ.PosteriorReplica.refined_receiver_algebra
#print axioms GaussianZ.PosteriorReplica.refined_receiver_algebra_zero
#print axioms GaussianZ.PosteriorReplica.refined_receiver_comparison
#print axioms GaussianZ.PosteriorReplica.refined_receiver_comparison_actual
