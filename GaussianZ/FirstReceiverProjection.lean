import GaussianZ.PosteriorReplicaProjection

/-! # First receiver: exact Pythagorean law for rate–distortion projections -/
noncomputable section
namespace GaussianZ.PosteriorReplica

open GaussianZ.V11 MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- The difference between the candidate RD cost and the Gibbs cost is the
joint KL residual after subtracting its reproduction marginal.  Unlike a bare
`D(P‖G) ≥ 0` argument, this identity also applies when the candidate
reproduction marginal is not the reference `ν`. -/
theorem rateDistortion_pythagorean
    {ℓ : ℝ} (hℓ : 0 < ℓ) (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hsnd : (V11.Reproduction.gibbsJoint μ ν ℓ).snd = ν)
    (P : Measure (E × E)) [IsProbabilityMeasure P] (hfst : P.fst = μ)
    (hμ : Integrable (fun x : E => ‖x‖ ^ 2) μ)
    (hν : Integrable (fun x : E => ‖x‖ ^ 2) ν)
    (hD : Integrable (V11.Reproduction.distortion ℓ) P)
    (hKL : klDiv P (μ.prod ν) ≠ ⊤) :
    (mutualInformation P).toReal + ∫ p, V11.Reproduction.distortion ℓ p ∂P =
      (mutualInformation (V11.Reproduction.gibbsJoint μ ν ℓ)).toReal +
        ∫ p, V11.Reproduction.distortion ℓ p ∂V11.Reproduction.gibbsJoint μ ν ℓ +
      ((klDiv P (V11.Reproduction.gibbsJoint μ ν ℓ)).toReal -
        (klDiv P.snd (V11.Reproduction.gibbsJoint μ ν ℓ).snd).toReal) := by
  let G := V11.Reproduction.gibbsJoint μ ν ℓ
  letI : IsProbabilityMeasure G := V11.Reproduction.gibbsJoint_prob hℓ
  have hKL' : klDiv P (P.fst.prod ν) ≠ ⊤ := by rwa [hfst]
  have hchain := V11.RelativeEntropy.klDiv_joint_prod_marginal_real P ν hKL'
  have hcomp := V11.Reproduction.gibbs_comparison hℓ P hfst hμ hD hKL
  have hopt := V11.Reproduction.rateDistortionCost_gibbsJoint hℓ hsnd hμ hν
  have hoptreal := V11.Reproduction.rateDistortionCost_toReal hℓ G hopt.1
  change (klDiv P (P.fst.prod P.snd)).toReal + _ =
    (klDiv G (G.fst.prod G.snd)).toReal + _ +
    ((klDiv P G).toReal - (klDiv P.snd G.snd).toReal)
  rw [hfst]
  change G.snd = ν at hsnd
  rw [hfst] at hchain
  change (klDiv P (μ.prod ν)).toReal =
    (klDiv P (μ.prod P.snd)).toReal + (klDiv P.snd ν).toReal at hchain
  change (klDiv P G).toReal =
    (klDiv P (μ.prod ν)).toReal + (∫ p, V11.Reproduction.distortion ℓ p ∂P) -
      V11.Reproduction.normalizationObjective μ ν ℓ at hcomp
  change (V11.Reproduction.rateDistortionCost ℓ G).toReal =
    (klDiv G (G.fst.prod G.snd)).toReal +
      ∫ p, V11.Reproduction.distortion ℓ p ∂G at hoptreal
  have hnorm : V11.Reproduction.normalizationObjective μ ν ℓ =
      (klDiv G (G.fst.prod G.snd)).toReal +
        ∫ p, V11.Reproduction.distortion ℓ p ∂G := by
    exact hopt.2.symm.trans hoptreal
  rw [hsnd] at hnorm ⊢
  change _ = (klDiv G (G.fst.prod ν)).toReal +
    (∫ p, V11.Reproduction.distortion ℓ p ∂G) + _
  linarith

/-- The residual in the Pythagorean law is nonnegative by data processing to
the reproduction coordinate. -/
theorem rateDistortion_projection_residual_nonneg
    {ℓ : ℝ} (hℓ : 0 < ℓ) (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (P : Measure (E × E)) [IsProbabilityMeasure P]
    (hKL : klDiv P (V11.Reproduction.gibbsJoint μ ν ℓ) ≠ ⊤) :
    0 ≤ (klDiv P (V11.Reproduction.gibbsJoint μ ν ℓ)).toReal -
      (klDiv P.snd (V11.Reproduction.gibbsJoint μ ν ℓ).snd).toReal := by
  letI : IsProbabilityMeasure (V11.Reproduction.gibbsJoint μ ν ℓ) :=
    V11.Reproduction.gibbsJoint_prob hℓ
  apply sub_nonneg.mpr
  exact ENNReal.toReal_mono hKL
    (klDiv_map_le P (V11.Reproduction.gibbsJoint μ ν ℓ) measurable_snd)

/-- First-receiver cost comparison, with the exact Pythagorean residual kept
visible.  This does not assume that the candidate has reproduction marginal
`ν`, finite entropy beyond what is encoded by finite KL, or Gaussianity. -/
theorem gibbsCost_le_rateDistortionCost
    {ℓ : ℝ} (hℓ : 0 < ℓ) (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hsnd : (V11.Reproduction.gibbsJoint μ ν ℓ).snd = ν)
    (P : Measure (E × E)) [IsProbabilityMeasure P] (hfst : P.fst = μ)
    (hμ : Integrable (fun x : E => ‖x‖ ^ 2) μ)
    (hν : Integrable (fun x : E => ‖x‖ ^ 2) ν)
    (hD : Integrable (V11.Reproduction.distortion ℓ) P)
    (hKL : klDiv P (μ.prod ν) ≠ ⊤)
    (hKG : klDiv P (V11.Reproduction.gibbsJoint μ ν ℓ) ≠ ⊤) :
    (mutualInformation (V11.Reproduction.gibbsJoint μ ν ℓ)).toReal +
        ∫ p, V11.Reproduction.distortion ℓ p ∂V11.Reproduction.gibbsJoint μ ν ℓ ≤
      (mutualInformation P).toReal + ∫ p, V11.Reproduction.distortion ℓ p ∂P := by
  have hEq := rateDistortion_pythagorean hℓ μ ν hsnd P hfst hμ hν hD hKL
  have hNonneg := rateDistortion_projection_residual_nonneg hℓ μ ν P hKG
  linarith

end GaussianZ.PosteriorReplica
