/-
# Component 1: the Gaussian backward reproduction (`lem:backward-gibbs`)

For a probability law `μ` on `Block d` with finite second moment and a width
`ℓ > 0`, this file restates the backward Gibbs reproduction of
Lemma `lem:backward-gibbs` in the Hypercontractivity series:

* a reproduction law `Q.ν` and a Markov kernel `Q.κ` with source marginal `μ`;
* the exact swapped Gibbs joint law `Q.ν ⊗ Q.κ = (μ ⊗ Q.ν)_Gibbs ∘ swap`;
* the full-measure reversed kernel identity
  `Q.κ q = μ.withDensity (gibbsDensity Q.ν ℓ · q)`;
* the conditional mean and directional `ℓ`-subgaussian bound;
* finite mutual information and the rate-distortion minimisation property.
-/

import GaussianZ.V11.ReproductionBridge

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace GaussianZ.ITAReproduction

open GaussianZ.V11

variable {d : ℕ}

/-- A realized backward Gibbs reproduction at one finite-second-moment source law. -/
structure BackwardReproduction (μ : Measure (Block d)) (ℓ : ℝ) where
  /-- The reproduction law and its reverse noisy-output kernel. -/
  Q : Reproduction d
  /-- The source marginal identity `ν.bind κ = μ`. -/
  marginal : Q.ν.bind ⇑Q.κ = μ
  /-- The joint law is the swapped Gibbs joint law. -/
  jointGibbs : Q.ν.compProd Q.κ = (Reproduction.gibbsJoint μ Q.ν ℓ).map Prod.swap
  /-- The reversed conditional density `dP_{Y|Q=q}/dμ = gibbsDensity ν ℓ · q`. -/
  kernelGibbs : ∀ᵐ q ∂Q.ν, Q.κ q =
    μ.withDensity (fun y => Reproduction.gibbsDensity Q.ν ℓ y q)
  /-- The reproduction marginal has finite second moment. -/
  finitePower : HasFiniteSecondMoment Q.ν
  /-- The reproduction is a conditional mean: `E[Y | Q=q] = q`. -/
  posteriorMean : ∀ᵐ q ∂Q.ν, mean (Q.κ q) = q
  /-- The conditional fibre law has finite second moment. -/
  conditionalSecondMoment : ∀ᵐ q ∂Q.ν, Integrable (fun y : Block d => ‖y‖ ^ 2) (Q.κ q)
  /-- Conditional directional `ℓ`-subgaussianity: `E[e^{<s,Y-q>} | Q=q] ≤ e^{ℓ‖s‖²/2}`. -/
  subgaussian : ∀ᵐ q ∂Q.ν, DirectionalSubgaussianAbout ℓ (Q.κ q) q
  /-- The mutual information `I(Y;Q)` is finite. -/
  finiteMI : mutualInformation (Q.ν.compProd Q.κ) ≠ ⊤
  /-- The Gibbs comparison law minimizes the rate-distortion objective among all
  laws with first marginal `μ`. -/
  minimizes : ∀ P : Measure (Block d × Block d), IsProbabilityMeasure P → P.fst = μ →
    Reproduction.rateDistortionCost ℓ (Reproduction.gibbsJoint μ Q.ν ℓ) ≤
      Reproduction.rateDistortionCost ℓ P

/-- The explicit Gibbs joint has the normalization density of equation `eq:gibbs`. -/
lemma gibbsJoint_eq_withDensity (μ ν : Measure (Block d)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Reproduction.gibbsJoint μ ν ℓ = (μ.prod ν).withDensity
      (fun p : Block d × Block d => Reproduction.gibbsDensity ν ℓ p.1 p.2) :=
  Reproduction.gibbsJoint_eq_withDensity (μ := μ) (ν := ν) hℓ

/-- Existence of a backward Gibbs reproduction for every finite-second-moment source. -/
theorem exists_backwardReproduction (μ : Measure (Block d)) [IsProbabilityMeasure μ]
    (hμ : HasFiniteSecondMoment μ) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    Nonempty (BackwardReproduction μ ℓ) := by
  have hμ' : Integrable (fun x : Block d => ‖x‖ ^ 2) μ := hμ
  obtain ⟨ν, κ, hκ, hmin, hfirst, hjoint, hbind, hBayes, hmgf, hcenter,
    hfiniteQ, hmeanQ⟩ := Attainment.exists_subgaussian_reproduction μ ℓ hℓ hμ'
  let _ : IsMarkovKernel κ := hκ
  let Q : Reproduction d := ⟨(ν : Measure (Block d)), inferInstance, κ, hκ⟩
  have hS : ∀ᵐ q ∂Q.ν, DirectionalSubgaussianAbout ℓ (Q.κ q) q := by
    filter_upwards [hmgf] with q hq
    exact directionalSubgaussianAbout_of_lintegral (κ q) ℓ hℓ.le q hq
  have hM : ∀ᵐ q ∂Q.ν, mean (Q.κ q) = q := hcenter.mono (fun q hq => hq.1)
  have hCM : ∀ᵐ q ∂Q.ν, Integrable (fun y : Block d => ‖y‖ ^ 2) (Q.κ q) :=
    hcenter.mono (fun q hq => hq.2)
  have hsnd : (Reproduction.gibbsJoint μ (ν : Measure (Block d)) ℓ).snd =
      (ν : Measure (Block d)) := Reproduction.gibbsJoint_snd_eq hℓ hfirst
  have hrealmin (ξ : Measure (Block d)) (hξ : IsProbabilityMeasure ξ) :
      Reproduction.normalizationObjective μ (ν : Measure (Block d)) ℓ ≤
        Reproduction.normalizationObjective μ ξ ℓ :=
    hmin ⟨ξ, hξ⟩
  have hminRD := Reproduction.gibbsJoint_minimizes_rateDistortion hℓ hsnd hμ' hfiniteQ hrealmin
  have hIFin : mutualInformation (Q.ν.compProd Q.κ) ≠ ⊤ := by
    let _ := Reproduction.gibbsJoint_prob (μ := μ) (ν := (ν : Measure (Block d))) hℓ
    obtain ⟨hIFin, _⟩ := Reproduction.finiteMI_gibbsJoint (μ := μ) (ν := (ν : Measure (Block d)))
      hℓ hsnd hμ' hfiniteQ
    have hI : mutualInformation (Q.ν.compProd Q.κ) =
        KL (Reproduction.gibbsJoint μ (ν : Measure (Block d)) ℓ) (μ.prod (ν : Measure (Block d))) := by
      unfold mutualInformation
      change KL ((ν : Measure (Block d)).compProd κ)
        (((ν : Measure (Block d)).compProd κ).fst.prod ((ν : Measure (Block d)).compProd κ).snd) = _
      rw [Measure.fst_compProd, Measure.snd_compProd]
      rw [hbind, hjoint, ← Measure.prod_swap (μ := μ) (ν := (ν : Measure (Block d)))]
      exact RelativeEntropy.klDiv_map_swap _ _
    rw [hI]
    exact hIFin
  exact ⟨{
    Q := Q
    marginal := hbind
    jointGibbs := hjoint
    kernelGibbs := hBayes
    finitePower := hfiniteQ
    posteriorMean := hM
    conditionalSecondMoment := hCM
    subgaussian := hS
    finiteMI := hIFin
    minimizes := hminRD
  }⟩

end GaussianZ.ITAReproduction
