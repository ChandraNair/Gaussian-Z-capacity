import GaussianZ.V11.Main
import Mathlib.Probability.Kernel.Posterior
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Tactic.FunProp

/-!
# Conditional independent posterior replicas

For a joint law `S` on `Θ × X`, `jointReplicaLaw S` is the law of
`(x, (q, j))`, where `q` and `j` are drawn independently from the posterior
of `q` given `x`. Neither replica is assigned an artificial marginal:
both pair laws with `x` are proved to be exactly `S`.
-/

noncomputable section

namespace GaussianZ.PosteriorReplica

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

/-- Two independent draws from a common transition kernel. -/
def replicaPairKernel (r : Kernel X Θ) : Kernel X (Θ × Θ) := r ×ₖ r

instance replicaPairKernel_isSFinite (r : Kernel X Θ) :
    IsSFiniteKernel (replicaPairKernel r) := by
  unfold replicaPairKernel
  infer_instance

instance replicaPairKernel_isMarkov (r : Kernel X Θ) [IsMarkovKernel r] :
    IsMarkovKernel (replicaPairKernel r) := by
  unfold replicaPairKernel
  infer_instance

/-- The law of an observation and two conditionally independent draws. -/
def replicaLaw (μ : Measure X) (r : Kernel X Θ) : Measure (X × (Θ × Θ)) :=
  μ.compProd (replicaPairKernel r)

instance replicaLaw_isProbability (μ : Measure X) (r : Kernel X Θ)
    [IsProbabilityMeasure μ] [IsMarkovKernel r] :
    IsProbabilityMeasure (replicaLaw μ r) := by
  unfold replicaLaw
  infer_instance

lemma replicaPairKernel_apply (r : Kernel X Θ) [IsSFiniteKernel r] (x : X) :
    replicaPairKernel r x = (r x).prod (r x) := by
  exact Kernel.prod_apply r r x

/-- Different posterior representatives on a null set give the same twin law. -/
lemma replicaLaw_congr {μ : Measure X} {r r' : Kernel X Θ}
    [IsSFiniteKernel r] [IsSFiniteKernel r'] (h : r =ᵐ[μ] r') :
    replicaLaw μ r = replicaLaw μ r' := by
  apply Measure.compProd_congr
  filter_upwards [h] with x hx
  unfold replicaPairKernel
  rw [Kernel.prod_apply r r x, Kernel.prod_apply r' r' x, hx]

lemma map_replicaLaw_original (μ : Measure X) (r : Kernel X Θ)
    [SFinite μ] [IsMarkovKernel r] :
    (replicaLaw μ r).map (fun p ↦ (p.1, p.2.1)) = μ.compProd r := by
  change (μ.compProd (replicaPairKernel r)).map (Prod.map id Prod.fst) = _
  rw [← Measure.compProd_map (κ := replicaPairKernel r) (by fun_prop)]
  unfold replicaPairKernel
  rw [← Kernel.fst_eq, Kernel.fst_prod]

lemma map_replicaLaw_replica (μ : Measure X) (r : Kernel X Θ)
    [SFinite μ] [IsMarkovKernel r] :
    (replicaLaw μ r).map (fun p ↦ (p.1, p.2.2)) = μ.compProd r := by
  change (μ.compProd (replicaPairKernel r)).map (Prod.map id Prod.snd) = _
  rw [← Measure.compProd_map (κ := replicaPairKernel r) (by fun_prop)]
  unfold replicaPairKernel
  rw [← Kernel.snd_eq, Kernel.snd_prod]

lemma replicaLaw_observation (μ : Measure X) (r : Kernel X Θ)
    [SFinite μ] [IsMarkovKernel r] :
    (replicaLaw μ r).map Prod.fst = μ := by
  exact Measure.fst_compProd μ (replicaPairKernel r)

/-- Equality of backward joints is equivalent to equality of the complete
conditionally-iid replica laws, not merely of one replica marginal. -/
lemma backwardJoint_eq_iff_replicaLaw_eq {μ : Measure X} {r r' : Kernel X Θ}
    [MeasurableSpace.CountableOrCountablyGenerated X Θ]
    [IsFiniteMeasure μ] [IsMarkovKernel r] [IsMarkovKernel r'] :
    μ.compProd r = μ.compProd r' ↔ replicaLaw μ r = replicaLaw μ r' := by
  constructor
  · intro h
    exact replicaLaw_congr (Kernel.ae_eq_of_compProd_eq h)
  · intro h
    calc
      μ.compProd r = (replicaLaw μ r).map (fun p ↦ (p.1, p.2.1)) :=
        (map_replicaLaw_original μ r).symm
      _ = (replicaLaw μ r').map (fun p ↦ (p.1, p.2.1)) := by rw [h]
      _ = μ.compProd r' := map_replicaLaw_original μ r'

lemma backwardJoint_eq_iff_ae {μ : Measure X} {r r' : Kernel X Θ}
    [MeasurableSpace.CountableOrCountablyGenerated X Θ]
    [IsFiniteMeasure μ] [IsMarkovKernel r] [IsMarkovKernel r'] :
    μ.compProd r = μ.compProd r' ↔ r =ᵐ[μ] r' := by
  exact Kernel.compProd_eq_iff

lemma replicaLaw_eq_iff_ae {μ : Measure X} {r r' : Kernel X Θ}
    [MeasurableSpace.CountableOrCountablyGenerated X Θ]
    [IsFiniteMeasure μ] [IsMarkovKernel r] [IsMarkovKernel r'] :
    replicaLaw μ r = replicaLaw μ r' ↔ r =ᵐ[μ] r' := by
  rw [← backwardJoint_eq_iff_replicaLaw_eq, backwardJoint_eq_iff_ae]

section JointLaw

variable [StandardBorelSpace Θ] [Nonempty Θ]

/-- The reverse conditional of an actual joint law. -/
def backwardConditional (S : Measure (Θ × X)) [IsFiniteMeasure S] : Kernel X Θ :=
  condDistrib (fun p : Θ × X ↦ p.1) Prod.snd S

instance backwardConditional_isMarkov (S : Measure (Θ × X)) [IsFiniteMeasure S] :
    IsMarkovKernel (backwardConditional S) := by
  unfold backwardConditional
  infer_instance

lemma compProd_backwardConditional (S : Measure (Θ × X)) [IsFiniteMeasure S] :
    S.snd.compProd (backwardConditional S) = S.map Prod.swap := by
  exact compProd_map_condDistrib (μ := S) (X := Prod.snd) (Y := Prod.fst)
    (by fun_prop) (by fun_prop)

/-- A posterior twin constructed from the actual joint law. -/
def jointReplicaLaw (S : Measure (Θ × X)) [IsFiniteMeasure S] :
    Measure (X × (Θ × Θ)) :=
  replicaLaw S.snd (backwardConditional S)

instance jointReplicaLaw_isProbability (S : Measure (Θ × X)) [IsProbabilityMeasure S] :
    IsProbabilityMeasure (jointReplicaLaw S) := by
  constructor
  simp [jointReplicaLaw, replicaLaw, Measure.snd]

lemma map_jointReplicaLaw_backward_original (S : Measure (Θ × X))
    [IsFiniteMeasure S] :
    (jointReplicaLaw S).map (fun p ↦ (p.1, p.2.1)) = S.map Prod.swap := by
  rw [jointReplicaLaw, map_replicaLaw_original, compProd_backwardConditional]

lemma map_jointReplicaLaw_backward_replica (S : Measure (Θ × X))
    [IsFiniteMeasure S] :
    (jointReplicaLaw S).map (fun p ↦ (p.1, p.2.2)) = S.map Prod.swap := by
  rw [jointReplicaLaw, map_replicaLaw_replica, compProd_backwardConditional]

lemma map_jointReplicaLaw_original (S : Measure (Θ × X)) [IsFiniteMeasure S] :
    (jointReplicaLaw S).map (fun p ↦ (p.2.1, p.1)) = S := by
  have hproj : Measurable (fun p : X × (Θ × Θ) ↦ (p.1, p.2.1)) := by fun_prop
  calc
    (jointReplicaLaw S).map (fun p ↦ (p.2.1, p.1)) =
        ((jointReplicaLaw S).map (fun p ↦ (p.1, p.2.1))).map Prod.swap := by
      rw [Measure.map_map measurable_swap hproj]
      rfl
    _ = (S.map Prod.swap).map Prod.swap := by rw [map_jointReplicaLaw_backward_original]
    _ = S := by
      rw [Measure.map_map measurable_swap measurable_swap]
      simp

lemma map_jointReplicaLaw_replica (S : Measure (Θ × X)) [IsFiniteMeasure S] :
    (jointReplicaLaw S).map (fun p ↦ (p.2.2, p.1)) = S := by
  have hproj : Measurable (fun p : X × (Θ × Θ) ↦ (p.1, p.2.2)) := by fun_prop
  calc
    (jointReplicaLaw S).map (fun p ↦ (p.2.2, p.1)) =
        ((jointReplicaLaw S).map (fun p ↦ (p.1, p.2.2))).map Prod.swap := by
      rw [Measure.map_map measurable_swap hproj]
      rfl
    _ = (S.map Prod.swap).map Prod.swap := by rw [map_jointReplicaLaw_backward_replica]
    _ = S := by
      rw [Measure.map_map measurable_swap measurable_swap]
      simp

end JointLaw

section V11

open GaussianZ.V11

/-- The reverse conditional of the actual V11 reproduction joint. This is
self-contained so that compilation does not depend on a concurrently rebuilt
scratch module. -/
def reproductionReverseKernel {n : ℕ} (Q : Reproduction n) : Kernel (Block n) (Block n) :=
  backwardConditional (Q.ν.compProd Q.κ)

lemma compProd_reproductionReverseKernel {n : ℕ} (Q : Reproduction n) :
    (Q.ν.compProd Q.κ).snd.compProd (reproductionReverseKernel Q) =
      (Q.ν.compProd Q.κ).map Prod.swap := by
  exact compProd_backwardConditional (Q.ν.compProd Q.κ)

/-- The exact forward joint whose two backward reproductions are identified. -/
def reproductionReplicaLaw {n : ℕ} (Q : Reproduction n) :=
  jointReplicaLaw (Q.ν.compProd Q.κ)

lemma map_reproductionReplicaLaw_original {n : ℕ} (Q : Reproduction n) :
    (reproductionReplicaLaw Q).map (fun p ↦ (p.2.1, p.1)) = Q.ν.compProd Q.κ := by
  exact map_jointReplicaLaw_original (Q.ν.compProd Q.κ)

lemma map_reproductionReplicaLaw_replica {n : ℕ} (Q : Reproduction n) :
    (reproductionReplicaLaw Q).map (fun p ↦ (p.2.2, p.1)) = Q.ν.compProd Q.κ := by
  exact map_jointReplicaLaw_replica (Q.ν.compProd Q.κ)

instance κT_isMarkovKernel {n : ℕ} (Q : Reproduction n) (R : Reference) :
    IsMarkovKernel (Q.κT R) := by
  unfold Reproduction.κT
  infer_instance

/-- The same construction for the intermediate, noise-added observation. -/
def intermediateReplicaLaw {n : ℕ} (Q : Reproduction n) (R : Reference) :=
  jointReplicaLaw (Q.ν.compProd (Q.κT R))

lemma map_intermediateReplicaLaw_original {n : ℕ} (Q : Reproduction n) (R : Reference) :
    (intermediateReplicaLaw Q R).map (fun p ↦ (p.2.1, p.1)) =
      Q.ν.compProd (Q.κT R) := by
  exact map_jointReplicaLaw_original (Q.ν.compProd (Q.κT R))

lemma map_intermediateReplicaLaw_replica {n : ℕ} (Q : Reproduction n) (R : Reference) :
    (intermediateReplicaLaw Q R).map (fun p ↦ (p.2.2, p.1)) =
      Q.ν.compProd (Q.κT R) := by
  exact map_jointReplicaLaw_replica (Q.ν.compProd (Q.κT R))

end V11

end GaussianZ.PosteriorReplica
