import GaussianZ.Analysis.Intermediate.Gaussian.PostNoise

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

namespace GaussianZ.Analysis.Intermediate

noncomputable section

/-- Add independent noise to the second coordinate of an actual joint law. -/
def additiveNoiseJoint
    {E : Type*} [MeasurableSpace E] [Add E]
    (P : Measure (E × E)) (η : Measure E) : Measure (E × E) :=
  (P.prod η).map (fun x ↦ (x.1.1, x.1.2 + x.2))

/-- Log-integrability on an arbitrary joint law with a specified first
marginal, obtained by its proper conditional disintegration. -/
theorem integrable_tiltedLog_joint_of_marginal_snd_secondMoment
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [StandardBorelSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (P : Measure (E × E)) [IsProbabilityMeasure P]
    {ℓ c : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c) (d : ℝ)
    (hfst : P.fst = ν)
    (hsecond : Integrable (fun j : E ↦ ‖j‖ ^ 2) ν)
    (hZ2 : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2) P) :
    Integrable (fun p : E × E ↦ tiltedLog ν ℓ c d p.1 p.2) P := by
  let χ := condDistrib Prod.snd Prod.fst P
  have hdis : P.fst ⊗ₘ χ = P := by
    have h := compProd_map_condDistrib (μ := P) (X := Prod.fst) (Y := Prod.snd)
      measurable_fst.aemeasurable measurable_snd.aemeasurable
    have hid : (fun p : E × E ↦ (p.1, p.2)) = id := rfl
    rw [hid, Measure.map_id] at h
    exact h
  have hZ2' : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2) (P.fst ⊗ₘ χ) := by
    rwa [hdis]
  have hsecond' : Integrable (fun j : E ↦ ‖j‖ ^ 2) P.fst := by
    rwa [hfst]
  have h := integrable_tiltedLog_compProd_of_secondMoment P.fst χ
    hℓ hc d hsecond' hZ2'
  rwa [hdis, hfst] at h

lemma additiveNoiseJoint_fst
    {E : Type*} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
    (P : Measure (E × E)) (η : Measure E) [IsProbabilityMeasure η] :
    (additiveNoiseJoint P η).fst = P.fst := by
  unfold additiveNoiseJoint Measure.fst
  rw [Measure.map_map measurable_fst (by fun_prop)]
  have hfun : (Prod.fst ∘ fun x : (E × E) × E ↦ (x.1.1, x.1.2 + x.2)) =
      (Prod.fst ∘ Prod.fst) := rfl
  have hp : Measure.map (Prod.fst : (E × E) × E → E × E) (P.prod η) = P := by
    simpa using (map_fst_prod (μ := P) (ν := η))
  rw [hfun, ← Measure.map_map measurable_fst measurable_fst, hp]

/-- Averaged post-noise estimate on the actual joint and noised measures. -/
theorem integral_postNoiseLog_le_integral_preNoiseLog
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [StandardBorelSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ]
    (η : Measure E) [IsProbabilityMeasure η]
    {N ℓ r : ℝ} (hN : 0 ≤ N) (hℓ : 0 < ℓ) (hr : 0 < r)
    (hc : 0 < r - N * r ^ 2 / ℓ)
    (hsecond : Integrable (fun j : E ↦ ‖j‖ ^ 2) ν)
    (hN2 : Integrable (fun n : E ↦ ‖n‖ ^ 2) η)
    (hmgf : ∀ t : E, Integrable (fun n : E ↦ Real.exp (inner ℝ t n)) η ∧
      (∫ n, Real.exp (inner ℝ t n) ∂η) = Real.exp (N * ‖t‖ ^ 2 / 2))
    (hZ20 : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2) (ν ⊗ₘ κ))
    (hZ22 : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2)
      (additiveNoiseJoint (ν ⊗ₘ κ) η)) :
    (∫ p : E × E, tiltedLog ν ℓ (r - N * r ^ 2 / ℓ) r p.1 p.2 ∂(ν ⊗ₘ κ)) ≤
      ∫ p : E × E, tiltedLog ν ℓ r r p.1 p.2
        ∂(additiveNoiseJoint (ν ⊗ₘ κ) η) := by
  let P0 : Measure (E × E) := ν ⊗ₘ κ
  let P2 : Measure (E × E) := additiveNoiseJoint P0 η
  letI : IsProbabilityMeasure P0 := by infer_instance
  letI : IsProbabilityMeasure P2 := by
    unfold P2 additiveNoiseJoint
    infer_instance
  have hP0fst : P0.fst = ν := Measure.fst_compProd ν κ
  have hP2fst : P2.fst = ν := by
    dsimp only [P2]
    rw [additiveNoiseJoint_fst, hP0fst]
  have hpost : Integrable (fun p : E × E ↦
      tiltedLog ν ℓ (r - N * r ^ 2 / ℓ) r p.1 p.2) P0 :=
    integrable_tiltedLog_joint_of_marginal_snd_secondMoment ν P0
      hℓ hc r hP0fst hsecond hZ20
  have hpre : Integrable (fun p : E × E ↦ tiltedLog ν ℓ r r p.1 p.2) P2 :=
    integrable_tiltedLog_joint_of_marginal_snd_secondMoment ν P2
      hℓ hr r hP2fst hsecond hZ22
  let T : (E × E) × E → E × E := fun x ↦ (x.1.1, x.1.2 + x.2)
  let g : E × E → ℝ := fun p ↦ tiltedLog ν ℓ r r p.1 p.2
  let G : (E × E) → E → ℝ := fun u n ↦ tiltedLog ν ℓ r r u.1 (u.2 + n)
  let F : (E × E) × E → ℝ := fun x ↦ G x.1 x.2
  have hT : Measurable T := by fun_prop
  have hpreJoint : Integrable F (P0.prod η) := by
    have hiff := integrable_map_measure (μ := P0.prod η) (f := T) (g := g)
      hpre.aestronglyMeasurable hT.aemeasurable
    have hm : Integrable g ((P0.prod η).map T) := hpre
    have hc := hiff.mp hm
    simpa only [F, G, T, g, Function.comp_def] using hc
  have houter : Integrable (fun u : E × E ↦ ∫ n, G u n ∂η) P0 :=
    hpreJoint.integral_prod_left
  calc
    (∫ p : E × E, tiltedLog ν ℓ (r - N * r ^ 2 / ℓ) r p.1 p.2 ∂(ν ⊗ₘ κ)) ≤
        ∫ u : E × E, ∫ n, G u n ∂η ∂P0 := by
      apply integral_mono hpost houter
      intro u
      exact postNoiseLog_le_integral_preNoiseLog η ν hN hℓ hr hc hsecond hN2 hmgf u.1 u.2
    _ = ∫ x, F x ∂(P0.prod η) := (integral_prod _ hpreJoint).symm
    _ = ∫ p : E × E, tiltedLog ν ℓ r r p.1 p.2
        ∂(additiveNoiseJoint (ν ⊗ₘ κ) η) := by
      change (∫ x, F x ∂(P0.prod η)) = ∫ p, g p ∂((P0.prod η).map T)
      rw [integral_map hT.aemeasurable hpre.aestronglyMeasurable]

end
end GaussianZ.Analysis.Intermediate
