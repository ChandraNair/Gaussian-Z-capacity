import GaussianZ.PosteriorReplica
import GaussianZ.FirstReceiverProjection
import GaussianZ.V11.ReproductionBridge

/-! # The first receiver from the attained Gibbs reproduction -/

noncomputable section
namespace GaussianZ.PosteriorReplica

open GaussianZ GaussianZ.V11 MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace ProbabilityTheory

variable {n : ℕ}

/-- An attained Gibbs reproduction together with the reversed-joint identity
that is present in RD attainment but omitted from `GibbsReproduction`. -/
structure FirstReceiverGibbs (μ : Measure (Block n)) (ℓ : ℝ) where
  gibbs : V11.GibbsReproduction μ ℓ
  reversedJoint : gibbs.Q.ν.compProd gibbs.Q.κ =
    (V11.Reproduction.gibbsJoint μ gibbs.Q.ν ℓ).map Prod.swap

namespace FirstReceiverGibbs

variable {μ : Measure (Block n)} [IsProbabilityMeasure μ] {ℓ : ℝ}

/-- The actual residual-pair law `(J,(Q,Z))` used by the public receiver
interface. -/
def residualLaw (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ] :=
  (extendedJoint Q ρ).map (fun p : ReplicaState n => (p.2, (p.1.1.1, residual p)))

instance residualLaw_isProbability (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (residualLaw Q ρ) := by
  unfold residualLaw
  exact Measure.isProbabilityMeasure_map
    (measurable_snd.prodMk (measurable_fst.fst.fst.prodMk measurable_residual)).aemeasurable

/-- The actual RD competitor `(Y,J)`, with source output first. -/
def candidateLaw (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ] :=
  (extendedJoint Q ρ).map (fun p : ReplicaState n => (p.1.1.2, p.2))

instance candidateLaw_isProbability (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (candidateLaw Q ρ) := by
  unfold candidateLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma measurable_residualLaw_map : Measurable (fun p : ReplicaState n =>
    (p.2, (p.1.1.1, residual p))) :=
  measurable_snd.prodMk (measurable_fst.fst.fst.prodMk measurable_residual)

lemma measurable_candidateLaw_map : Measurable (fun p : ReplicaState n =>
    (p.1.1.2, p.2)) := by fun_prop

/-- Marginalizing `(G,J)` from the common law gives the original `(Q,Y)` law. -/
lemma extendedJoint_original_output (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] :
    (extendedJoint Q ρ).map (fun p : ReplicaState n => (p.1.1.1, p.1.1.2)) =
      Q.ν.compProd Q.κ := by
  have hf : Measurable (fun p : ReplicaState n => (p.1.1.1, p.1.1.2)) := by fun_prop
  calc
    (extendedJoint Q ρ).map (fun p : ReplicaState n => (p.1.1.1, p.1.1.2)) =
        ((extendedJoint Q ρ).map (fun p : ReplicaState n => p.1)).map Prod.fst := by
      rw [Measure.map_map measurable_fst (by fun_prop)]
      rfl
    _ = (baseJoint Q ρ).map Prod.fst := by rw [extendedJoint_fst]
    _ = Q.ν.compProd Q.κ := by
      unfold baseJoint
      exact Measure.fst_prod

/-- The first candidate has exactly the original output source marginal. -/
lemma candidateLaw_fst (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : (candidateLaw Q ρ).fst = Q.ν.bind ⇑Q.κ := by
  unfold candidateLaw Measure.fst
  rw [Measure.map_map measurable_fst measurable_candidateLaw_map]
  have heq : (Prod.fst ∘ fun p : ReplicaState n => (p.1.1.2, p.2)) =
      Prod.snd ∘ Prod.fst ∘ Prod.fst := by rfl
  rw [heq, ← Measure.map_map measurable_snd (measurable_fst.comp measurable_fst),
    ← Measure.map_map measurable_fst measurable_fst,
    show (extendedJoint Q ρ).map Prod.fst = baseJoint Q ρ from Measure.fst_compProd _ _,
    show (baseJoint Q ρ).map Prod.fst = Q.ν.compProd Q.κ from Measure.fst_prod]
  exact Measure.snd_compProd _ _

/-- The reproduction marginal is the true posterior-replica marginal. -/
lemma candidateLaw_snd (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : (candidateLaw Q ρ).snd = Q.ν := by
  unfold candidateLaw Measure.snd
  rw [Measure.map_map measurable_snd measurable_candidateLaw_map]
  exact extendedJoint_replica_marginal Q ρ

lemma residualLaw_fst (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] : (residualLaw Q ρ).fst = Q.ν := by
  unfold residualLaw Measure.fst
  rw [Measure.map_map measurable_fst measurable_residualLaw_map]
  exact extendedJoint_replica_marginal Q ρ

/-- Swap and then use `Y=Q+Z`: the RD candidate is a deterministic processing
of the public residual-pair law. -/
lemma residualLaw_processing (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] :
    ((residualLaw Q ρ).map Prod.swap).map
        (Prod.map (fun x : Block n × Block n => x.1 + x.2) id) = candidateLaw Q ρ := by
  unfold residualLaw candidateLaw
  have hf : Measurable (Prod.map (fun x : Block n × Block n => x.1 + x.2)
      (id : Block n → Block n)) :=
    (by fun_prop : Measurable (fun x : Block n × Block n => x.1 + x.2)).prodMap measurable_id
  rw [Measure.map_map hf measurable_swap]
  rw [Measure.map_map (hf.comp measurable_swap) measurable_residualLaw_map]
  congr 1
  funext p
  simp only [Function.comp_def, Prod.swap_prod_mk, Prod.map_apply, id_eq]
  change (p.1.1.1 + (p.1.1.2 - p.1.1.1), p.2) = (p.1.1.2, p.2)
  congr 1
  abel

/-- Mutual information is invariant under swapping the two coordinates. -/
lemma mutualInformation_map_swap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] :
    mutualInformation (P.map Prod.swap) = mutualInformation P := by
  let S : Measure (Y × X) := P.map Prod.swap
  letI : IsProbabilityMeasure S := Measure.isProbabilityMeasure_map measurable_swap.aemeasurable
  change klDiv S (S.fst.prod S.snd) = klDiv P (P.fst.prod P.snd)
  have hfst : S.fst = P.snd := by
    dsimp [S, Measure.fst]
    rw [Measure.map_map measurable_fst measurable_swap]
    rfl
  have hsnd : S.snd = P.fst := by
    dsimp [S, Measure.snd]
    rw [Measure.map_map measurable_snd measurable_swap]
    rfl
  rw [hfst, hsnd]
  change klDiv (P.map Prod.swap) (P.snd.prod P.fst) = _
  rw [← Measure.prod_swap (μ := P.fst) (ν := P.snd)]
  exact V11.RelativeEntropy.klDiv_map_swap _ _

/-- Separate measurable processing of two coordinates cannot increase MI. -/
lemma mutualInformation_map_prodMap_le {X Y X' Y' : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    (P : Measure (X × Y)) [IsProbabilityMeasure P] (f : X → X') (g : Y → Y')
    (hf : Measurable f) (hg : Measurable g) :
    mutualInformation (P.map (Prod.map f g)) ≤ mutualInformation P := by
  let S : Measure (X' × Y') := P.map (Prod.map f g)
  letI : IsProbabilityMeasure S := Measure.isProbabilityMeasure_map (hf.prodMap hg).aemeasurable
  change GaussianZ.jointMutualInformation S ≤ GaussianZ.jointMutualInformation P
  exact GaussianZ.jointMutualInformation_map_le P f g hf hg

lemma candidateLaw_mutualInformation_le (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] :
    mutualInformation (candidateLaw Q ρ) ≤ mutualInformation (residualLaw Q ρ) := by
  rw [← residualLaw_processing Q ρ]
  exact (mutualInformation_map_prodMap_le _ _ _ (by fun_prop) measurable_id).trans_eq
    (mutualInformation_map_swap _)

lemma candidateLaw_mutualInformation_ne_top (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ]
    (hfin : mutualInformation (residualLaw Q ρ) ≠ ⊤) :
    mutualInformation (candidateLaw Q ρ) ≠ ⊤ :=
  ne_top_of_le_ne_top hfin (candidateLaw_mutualInformation_le Q ρ)

/-- Finite product-reference KL, source moments and candidate distortion also
make the KL to the normalized Gibbs joint finite. -/
lemma klDiv_gibbsJoint_ne_top {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ℓ : ℝ} (hℓ : 0 < ℓ) (P : Measure (E × E)) [IsProbabilityMeasure P]
    (hfst : P.fst = μ) (hμ : Integrable (fun x : E => ‖x‖^2) μ)
    (hD : Integrable (V11.Reproduction.distortion ℓ) P)
    (hKL : klDiv P (μ.prod ν) ≠ ⊤) :
    klDiv P (V11.Reproduction.gibbsJoint μ ν ℓ) ≠ ⊤ := by
  letI : IsProbabilityMeasure (V11.Reproduction.gibbsJoint μ ν ℓ) :=
    V11.Reproduction.gibbsJoint_prob hℓ
  have hLog := V11.Reproduction.integrable_negLog_kernel (ν := ν) hℓ hμ
  have hLog' : Integrable (fun x => -Real.log (V11.Mixture.kernel ν ℓ x)) P.fst := by
    rwa [hfst]
  have hLogP : Integrable (fun p : E × E =>
      -Real.log (V11.Mixture.kernel ν ℓ p.1)) P :=
    (integrable_map_measure hLog'.aestronglyMeasurable measurable_fst.aemeasurable).1 hLog'
  have hf : Integrable (V11.Reproduction.gibbsScore ν ℓ) P := by
    have h := hD.neg.add hLogP
    exact h.congr (ae_of_all _ fun p => by simp [V11.Reproduction.gibbsScore, sub_eq_add_neg])
  obtain ⟨hAC, hInt⟩ := klDiv_ne_top_iff.mp hKL
  have hACG : P ≪ V11.Reproduction.gibbsJoint μ ν ℓ := by
    rw [V11.Reproduction.gibbsJoint_eq_tilted hℓ]
    exact hAC.trans (absolutelyContinuous_tilted
      (V11.Reproduction.integrable_exp_gibbsScore hℓ))
  have hIntG : Integrable (llr P (V11.Reproduction.gibbsJoint μ ν ℓ)) P := by
    rw [V11.Reproduction.gibbsJoint_eq_tilted hℓ]
    exact integrable_llr_tilted_right hAC hf hInt
      (V11.Reproduction.integrable_exp_gibbsScore hℓ)
  exact klDiv_ne_top hACG hIntG

/-- The reversed-joint identity recovers self-consistency of the Gibbs
reproduction marginal. -/
lemma gibbsJoint_snd (A : FirstReceiverGibbs μ ℓ) :
    (V11.Reproduction.gibbsJoint μ A.gibbs.Q.ν ℓ).snd = A.gibbs.Q.ν := by
  calc
    (V11.Reproduction.gibbsJoint μ A.gibbs.Q.ν ℓ).snd =
        ((V11.Reproduction.gibbsJoint μ A.gibbs.Q.ν ℓ).map Prod.swap).fst := by
      unfold Measure.snd Measure.fst
      rw [Measure.map_map measurable_fst measurable_swap]
      rfl
    _ = (A.gibbs.Q.ν.compProd A.gibbs.Q.κ).fst := by rw [← A.reversedJoint]
    _ = A.gibbs.Q.ν := Measure.fst_compProd _ _

lemma gibbsJoint_mutualInformation (A : FirstReceiverGibbs μ ℓ) (hℓ : 0 < ℓ) :
    mutualInformation (V11.Reproduction.gibbsJoint μ A.gibbs.Q.ν ℓ) =
      mutualInformation (A.gibbs.Q.ν.compProd A.gibbs.Q.κ) := by
  letI : IsProbabilityMeasure (V11.Reproduction.gibbsJoint μ A.gibbs.Q.ν ℓ) :=
    V11.Reproduction.gibbsJoint_prob hℓ
  calc
    mutualInformation (V11.Reproduction.gibbsJoint μ A.gibbs.Q.ν ℓ) =
        mutualInformation ((V11.Reproduction.gibbsJoint μ A.gibbs.Q.ν ℓ).map Prod.swap) :=
      (mutualInformation_map_swap _).symm
    _ = mutualInformation (A.gibbs.Q.ν.compProd A.gibbs.Q.κ) := by rw [← A.reversedJoint]

lemma gibbsJoint_distortion (A : FirstReceiverGibbs μ ℓ) (hℓ : 0 < ℓ) :
    (∫ p, V11.Reproduction.distortion ℓ p ∂V11.Reproduction.gibbsJoint μ A.gibbs.Q.ν ℓ) =
      ∫ p, V11.Reproduction.distortion ℓ p ∂A.gibbs.Q.ν.compProd A.gibbs.Q.κ := by
  letI : IsProbabilityMeasure (V11.Reproduction.gibbsJoint μ A.gibbs.Q.ν ℓ) :=
    V11.Reproduction.gibbsJoint_prob hℓ
  rw [A.reversedJoint, integral_map measurable_swap.aemeasurable
    (V11.Reproduction.distortion_measurable ℓ).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with p
  simp [V11.Reproduction.distortion, norm_sub_rev]

/-- The signed distortion gap on the common law.  In particular, no division
by `e` is performed: the formula remains valid when `e=0`, using Lean's
zero-divisor convention for `t=correlation/e`. -/
lemma candidate_distortion_gap (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hA : Integrable (fun p : ReplicaState n => ‖p.1.1.2-p.2‖^2) (extendedJoint Q ρ))
    (hB : Integrable (fun p : ReplicaState n => ‖residual p‖^2) (extendedJoint Q ρ))
    (hE : Integrable (fun p : ReplicaState n => ‖p.2-p.1.1.1‖^2) (extendedJoint Q ρ))
    (hOrtho : (∫ p, inner ℝ (residual p) (p.2-p.1.1.1) ∂extendedJoint Q ρ) =
      replicaError Q ρ * (1/2-noiseRegressionParameter Q ρ)) :
    (∫ p, ‖p.1.1.2-p.2‖^2 ∂extendedJoint Q ρ)/(2*ℓ) -
        (∫ p, ‖residual p‖^2 ∂extendedJoint Q ρ)/(2*ℓ) =
      replicaError Q ρ * noiseRegressionParameter Q ρ / ℓ := by
  let A : ReplicaState n → ℝ := fun p => ‖p.1.1.2-p.2‖^2
  let B : ReplicaState n → ℝ := fun p => ‖residual p‖^2
  let E : ReplicaState n → ℝ := fun p => ‖p.2-p.1.1.1‖^2
  let H : ReplicaState n → ℝ := fun p => inner ℝ (residual p) (p.2-p.1.1.1)
  have hpoint (p : ReplicaState n) : A p - B p = E p - 2*H p := by
    dsimp [A, B, E, H, residual]
    rw [show p.1.1.2-p.2 = (p.1.1.2-p.1.1.1)-(p.2-p.1.1.1) by abel,
      norm_sub_sq_real]
    ring
  have hHformula (p : ReplicaState n) : H p = (E p+B p-A p)/2 := by
    have h := hpoint p
    linarith
  have hHint : Integrable H (extendedJoint Q ρ) := by
    have hbase := ((hE.add hB).sub hA).div_const 2
    exact hbase.congr (ae_of_all _ fun p => (hHformula p).symm)
  have hInt : (∫ p, A p ∂extendedJoint Q ρ) - (∫ p, B p ∂extendedJoint Q ρ) =
      (∫ p, E p ∂extendedJoint Q ρ) - 2*(∫ p, H p ∂extendedJoint Q ρ) := by
    calc
      _ = ∫ p, (A p-B p) ∂extendedJoint Q ρ := (integral_sub hA hB).symm
      _ = ∫ p, (E p-2*H p) ∂extendedJoint Q ρ := integral_congr_ae (ae_of_all _ hpoint)
      _ = (∫ p, E p ∂extendedJoint Q ρ) - ∫ p, 2*H p ∂extendedJoint Q ρ :=
        integral_sub hE (hHint.const_mul 2)
      _ = _ := by rw [integral_const_mul]
  have hInt' : (∫ p, A p ∂extendedJoint Q ρ) - (∫ p, B p ∂extendedJoint Q ρ) =
      2*(replicaError Q ρ*noiseRegressionParameter Q ρ) := by
    have he : (∫ p, E p ∂extendedJoint Q ρ) = replicaError Q ρ := rfl
    have hH : (∫ p, H p ∂extendedJoint Q ρ) =
        replicaError Q ρ * (1/2-noiseRegressionParameter Q ρ) := hOrtho
    rw [he, hH] at hInt
    nlinarith
  change (∫ p, A p ∂extendedJoint Q ρ)/(2*ℓ) -
      (∫ p, B p ∂extendedJoint Q ρ)/(2*ℓ) = _
  rw [← sub_div, hInt']
  field_simp [hℓ.ne']
  <;> ring

/-- The unscaled signed distortion identity `E‖Y-J‖²-E‖Z‖²=2et`. -/
theorem candidate_squaredDistortion_gap (Q : Reproduction n) (ρ : Measure (Block n))
    [IsProbabilityMeasure ρ] {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hA : Integrable (fun p : ReplicaState n => ‖p.1.1.2-p.2‖^2) (extendedJoint Q ρ))
    (hB : Integrable (fun p : ReplicaState n => ‖residual p‖^2) (extendedJoint Q ρ))
    (hE : Integrable (fun p : ReplicaState n => ‖p.2-p.1.1.1‖^2) (extendedJoint Q ρ))
    (hOrtho : (∫ p, inner ℝ (residual p) (p.2-p.1.1.1) ∂extendedJoint Q ρ) =
      replicaError Q ρ * (1/2-noiseRegressionParameter Q ρ)) :
    (∫ p, ‖p.1.1.2-p.2‖^2 ∂extendedJoint Q ρ) -
        (∫ p, ‖residual p‖^2 ∂extendedJoint Q ρ) =
      2*(replicaError Q ρ*noiseRegressionParameter Q ρ) := by
  have h := candidate_distortion_gap Q ρ hℓ hA hB hE hOrtho
  rw [← sub_div] at h
  field_simp [hℓ.ne'] at h
  nlinarith

/-- The actual first-receiver inequality.  Its measures are the common
posterior-replica law and the attained Gibbs reproduction; the only analytic
inputs are source moments, finite residual-pair MI, error integrability and
the public orthogonality identity. -/
theorem firstReceiver (A : FirstReceiverGibbs μ ℓ) (hℓ : 0 < ℓ)
    (hμ : HasFiniteSecondMoment μ) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hfin : mutualInformation (residualLaw A.gibbs.Q ρ) ≠ ⊤)
    (hE : Integrable (fun p : ReplicaState n => ‖p.2-p.1.1.1‖^2)
      (extendedJoint A.gibbs.Q ρ))
    (hOrtho : (∫ p, inner ℝ (residual p) (p.2-p.1.1.1) ∂extendedJoint A.gibbs.Q ρ) =
      replicaError A.gibbs.Q ρ * (1/2-noiseRegressionParameter A.gibbs.Q ρ)) :
    A.gibbs.Q.IQ A.gibbs.Q.κ ≤
      (mutualInformation (residualLaw A.gibbs.Q ρ)).toReal +
        replicaError A.gibbs.Q ρ * noiseRegressionParameter A.gibbs.Q ρ / ℓ := by
  let Q := A.gibbs.Q
  let P := candidateLaw Q ρ
  let R := residualLaw Q ρ
  let G := V11.Reproduction.gibbsJoint μ Q.ν ℓ
  letI : IsProbabilityMeasure G := V11.Reproduction.gibbsJoint_prob hℓ
  have hμ' : Integrable (fun x : Block n => ‖x‖^2) μ := hμ
  have hν' : Integrable (fun x : Block n => ‖x‖^2) Q.ν := A.gibbs.finitePower
  have hfst : P.fst = μ := by
    dsimp [P, Q]
    exact (candidateLaw_fst A.gibbs.Q ρ).trans A.gibbs.marginal
  have hsnd : P.snd = Q.ν := by
    exact candidateLaw_snd Q ρ
  have hPfin : mutualInformation P ≠ ⊤ := candidateLaw_mutualInformation_ne_top Q ρ hfin
  have hKL : klDiv P (μ.prod Q.ν) ≠ ⊤ := by
    have h := hPfin
    change klDiv P (P.fst.prod P.snd) ≠ ⊤ at h
    rwa [hfst, hsnd] at h
  have hD : Integrable (V11.Reproduction.distortion ℓ) P :=
    V11.Reproduction.integrable_distortion_of_marginal_moments hℓ P hfst hsnd hμ' hν'
  have hKG : klDiv P G ≠ ⊤ := klDiv_gibbsJoint_ne_top hℓ P hfst hμ' hD hKL
  have hsndG : G.snd = Q.ν := gibbsJoint_snd A
  have hCost := gibbsCost_le_rateDistortionCost hℓ μ Q.ν hsndG P hfst hμ' hν' hD hKL hKG
  have hMI : (mutualInformation P).toReal ≤ (mutualInformation R).toReal :=
    ENNReal.toReal_mono hfin (candidateLaw_mutualInformation_le Q ρ)
  have hCD : (∫ p, V11.Reproduction.distortion ℓ p ∂P) =
      (∫ p : ReplicaState n, ‖p.1.1.2-p.2‖^2 ∂extendedJoint Q ρ)/(2*ℓ) := by
    dsimp [P]
    unfold candidateLaw
    rw [integral_map measurable_candidateLaw_map.aemeasurable
      (V11.Reproduction.distortion_measurable ℓ).aestronglyMeasurable]
    change (∫ p : ReplicaState n, ‖p.1.1.2-p.2‖^2/(2*ℓ) ∂extendedJoint Q ρ) = _
    simpa using (integral_div (r := (2*ℓ))
      (f := fun p : ReplicaState n => ‖p.1.1.2-p.2‖^2))

  have hJfst : (Q.ν.compProd Q.κ).fst = Q.ν := Measure.fst_compProd _ _
  have hJsnd : (Q.ν.compProd Q.κ).snd = μ := by
    rw [Measure.snd_compProd]
    exact A.gibbs.marginal
  have hDO : Integrable (V11.Reproduction.distortion ℓ) (Q.ν.compProd Q.κ) :=
    V11.Reproduction.integrable_distortion_of_marginal_moments hℓ
      (Q.ν.compProd Q.κ) hJfst hJsnd hν' hμ'
  have hOD : (∫ p, V11.Reproduction.distortion ℓ p ∂Q.ν.compProd Q.κ) =
      (∫ p : ReplicaState n, ‖residual p‖^2 ∂extendedJoint Q ρ)/(2*ℓ) := by
    have hm : Measurable (fun p : ReplicaState n => (p.1.1.1, p.1.1.2)) := by fun_prop
    calc
      _ = ∫ p, V11.Reproduction.distortion ℓ p ∂(extendedJoint Q ρ).map
          (fun p : ReplicaState n => (p.1.1.1, p.1.1.2)) := by
        rw [extendedJoint_original_output]
      _ = ∫ p : ReplicaState n, V11.Reproduction.distortion ℓ (p.1.1.1, p.1.1.2)
          ∂extendedJoint Q ρ := integral_map hm.aemeasurable
        (V11.Reproduction.distortion_measurable ℓ).aestronglyMeasurable
      _ = ∫ p : ReplicaState n, ‖residual p‖^2/(2*ℓ) ∂extendedJoint Q ρ := by
        apply integral_congr_ae
        filter_upwards with p
        simp [V11.Reproduction.distortion, residual, norm_sub_rev]
      _ = _ := by
        simpa using (integral_div (r := (2*ℓ))
          (f := fun p : ReplicaState n => ‖residual p‖^2))
  have hAdiv : Integrable (fun p : ReplicaState n =>
      V11.Reproduction.distortion ℓ (p.1.1.2, p.2)) (extendedJoint Q ρ) := by
    apply (integrable_map_measure
      (V11.Reproduction.distortion_measurable ℓ).aestronglyMeasurable
      measurable_candidateLaw_map.aemeasurable).1
    exact hD
  have hA : Integrable (fun p : ReplicaState n => ‖p.1.1.2-p.2‖^2)
      (extendedJoint Q ρ) := by
    have h := hAdiv.const_mul (2*ℓ)
    refine h.congr (ae_of_all _ fun p => ?_)
    simp only [V11.Reproduction.distortion]
    field_simp [hℓ.ne']
  have hBdiv : Integrable (fun p : ReplicaState n =>
      V11.Reproduction.distortion ℓ (p.1.1.1, p.1.1.2)) (extendedJoint Q ρ) := by
    have hm : Measurable (fun p : ReplicaState n => (p.1.1.1, p.1.1.2)) := by fun_prop
    have hj : Integrable (V11.Reproduction.distortion ℓ)
        ((extendedJoint Q ρ).map (fun p : ReplicaState n => (p.1.1.1, p.1.1.2))) := by
      rw [extendedJoint_original_output]
      exact hDO
    simpa only [Function.comp_def] using
      (integrable_map_measure (V11.Reproduction.distortion_measurable ℓ).aestronglyMeasurable
        hm.aemeasurable).1 hj
  have hB : Integrable (fun p : ReplicaState n => ‖residual p‖^2)
      (extendedJoint Q ρ) := by
    have h := hBdiv.const_mul (2*ℓ)
    refine h.congr (ae_of_all _ fun p => ?_)
    simp only [V11.Reproduction.distortion, residual]
    rw [norm_sub_rev]
    field_simp [hℓ.ne']
  have hgap := candidate_distortion_gap Q ρ hℓ hA hB hE hOrtho
  rw [gibbsJoint_mutualInformation A hℓ, gibbsJoint_distortion A hℓ] at hCost
  change (mutualInformation (Q.ν.compProd Q.κ)).toReal ≤
    (mutualInformation R).toReal + replicaError Q ρ * noiseRegressionParameter Q ρ / ℓ
  change (mutualInformation (Q.ν.compProd Q.κ)).toReal +
      (∫ p, V11.Reproduction.distortion ℓ p ∂Q.ν.compProd Q.κ) ≤
    (mutualInformation P).toReal + ∫ p, V11.Reproduction.distortion ℓ p ∂P at hCost
  linarith

/-- Exact public-interface form of `firstReceiver`. -/
theorem firstReceiver_public (A : FirstReceiverGibbs μ ℓ) (hℓ : 0 < ℓ)
    (hμ : HasFiniteSecondMoment μ) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hfin : mutualInformation ((extendedJoint A.gibbs.Q ρ).map
      (fun p : ReplicaState n => (p.2, (p.1.1.1, residual p)))) ≠ ⊤)
    (hE : Integrable (fun p : ReplicaState n => ‖p.2-p.1.1.1‖^2)
      (extendedJoint A.gibbs.Q ρ))
    (hOrtho : (∫ p, inner ℝ (residual p) (p.2-p.1.1.1) ∂extendedJoint A.gibbs.Q ρ) =
      replicaError A.gibbs.Q ρ * (1/2-noiseRegressionParameter A.gibbs.Q ρ)) :
    A.gibbs.Q.IQ A.gibbs.Q.κ ≤ replicaResidualInformation A.gibbs.Q ρ +
      replicaError A.gibbs.Q ρ * noiseRegressionParameter A.gibbs.Q ρ / ℓ := by
  exact firstReceiver A hℓ hμ ρ hfin hE hOrtho

/-- RD attainment supplies the dropped reversed-joint identity as the same
measure identity used to construct the original `GibbsReproduction`. -/
theorem exists_firstReceiverGibbs (μ : Measure (Block n)) [IsProbabilityMeasure μ]
    (hμ : HasFiniteSecondMoment μ) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    Nonempty (FirstReceiverGibbs μ ℓ) := by
  obtain ⟨ν,κ,hκ,_,hfirst,hjoint,hbind,_,hmgf,hcenter,hν,_⟩ :=
    V11.Attainment.exists_subgaussian_reproduction μ ℓ hℓ hμ
  let _ : IsMarkovKernel κ := hκ
  let Q : Reproduction n := ⟨(ν : Measure (Block n)), inferInstance, κ, hκ⟩
  have hS : ∀ᵐ q ∂Q.ν, DirectionalSubgaussianAbout ℓ (Q.κ q) q := by
    filter_upwards [hmgf] with q hq
    exact V11.directionalSubgaussianAbout_of_lintegral (κ q) ℓ hℓ.le q hq
  have hM : ∀ᵐ q ∂Q.ν, mean (Q.κ q) = q := hcenter.mono (fun q h => h.1)
  have hsnd := V11.Reproduction.gibbsJoint_snd_eq
    (μ := μ) (ν := (ν : Measure (Block n))) hℓ hfirst
  obtain ⟨hIFin, hIG⟩ := V11.Reproduction.finiteMI_gibbsJoint
    (μ := μ) (ν := (ν : Measure (Block n))) hℓ hsnd hμ hν
  have hI : mutualInformation (Q.ν.compProd Q.κ) =
      KL (V11.Reproduction.gibbsJoint μ Q.ν ℓ) (μ.prod Q.ν) := by
    unfold mutualInformation
    change KL (Q.ν.compProd Q.κ)
      ((Q.ν.compProd Q.κ).fst.prod (Q.ν.compProd Q.κ).snd) = _
    rw [Measure.fst_compProd, Measure.snd_compProd]
    change KL ((ν : Measure (Block n)).compProd κ)
      ((ν : Measure (Block n)).prod ((ν : Measure (Block n)).bind ⇑κ)) = _
    rw [hbind, hjoint, ← Measure.prod_swap
      (μ := μ) (ν := (ν : Measure (Block n)))]
    let _ := V11.Reproduction.gibbsJoint_prob
      (μ := μ) (ν := (ν : Measure (Block n))) hℓ
    exact V11.RelativeEntropy.klDiv_map_swap _ _
  have hScore : Q.IQ Q.κ = ∫ p,
      V11.Reproduction.gibbsScore Q.ν ℓ p.swap ∂(Q.ν.compProd Q.κ) := by
    unfold Reproduction.IQ
    rw [hI, hIG]
    change _ = ∫ p, V11.Reproduction.gibbsScore (ν : Measure (Block n)) ℓ p.swap
      ∂((ν : Measure (Block n)).compProd κ)
    rw [hjoint]
    have hMeas : Measurable (fun (p : Block n × Block n) =>
        V11.Reproduction.gibbsScore (ν : Measure (Block n)) ℓ p.swap) := by
      unfold V11.Reproduction.gibbsScore V11.Reproduction.distortion
      exact (by fun_prop : Measurable (fun p : Block n × Block n =>
        -(‖p.swap.1-p.swap.2‖^2/(2*ℓ)))).sub
        (Real.measurable_log.comp ((V11.Mixture.kernel_measurable
          (ν := (ν : Measure (Block n))) ℓ).comp (by fun_prop)))
    rw [integral_map measurable_swap.aemeasurable hMeas.aestronglyMeasurable]
    simp
  let G : V11.GibbsReproduction μ ℓ :=
    ⟨Q, hbind, hν, hM, hS, by rw [hI]; exact hIFin, hScore⟩
  refine ⟨⟨G, ?_⟩⟩
  exact hjoint

end FirstReceiverGibbs
end GaussianZ.PosteriorReplica

#print axioms GaussianZ.PosteriorReplica.FirstReceiverGibbs.firstReceiver_public
#print axioms GaussianZ.PosteriorReplica.FirstReceiverGibbs.exists_firstReceiverGibbs
#print axioms GaussianZ.PosteriorReplica.FirstReceiverGibbs.candidate_squaredDistortion_gap
#print axioms GaussianZ.PosteriorReplica.FirstReceiverGibbs.candidateLaw_mutualInformation_ne_top
