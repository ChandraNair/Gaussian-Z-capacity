import GaussianZ.V11.Main

noncomputable section
namespace GaussianZ.PosteriorReplica

open GaussianZ.V11 MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

/-- Conditional sampling of the first reproduction given the second
observation, viewed through the usual joint law. -/
def reverseKernel {n : ℕ} (Q : Reproduction n) : Kernel (Block n) (Block n) :=
  condDistrib (fun p : (Block n × Block n) ↦ p.1) Prod.snd (Q.ν.compProd Q.κ)

/-- The reverse disintegration identity, with no independence assertion
between the original remainder and the replica variable. -/
lemma compProd_reverseKernel {n : ℕ} (Q : Reproduction n) :
    (Q.ν.compProd Q.κ).snd.compProd (reverseKernel Q) =
      (Q.ν.compProd Q.κ).map Prod.swap := by
  have h := compProd_map_condDistrib
    (μ := Q.ν.compProd Q.κ) (X := Prod.snd) (Y := Prod.fst)
    (by fun_prop) (by fun_prop)
  exact h

/-- The posterior replica's marginal is exactly the original reproduction
marginal; no extra marginal hypothesis is needed. -/
lemma replica_marginal {n : ℕ} (Q : Reproduction n) :
    ((Q.ν.compProd Q.κ).snd.compProd (reverseKernel Q)).snd = Q.ν := by
  rw [compProd_reverseKernel, Measure.snd_map_swap, Measure.fst_compProd]

end GaussianZ.PosteriorReplica
