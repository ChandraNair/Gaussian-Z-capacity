import GaussianZ.V11.PosteriorComparison
import GaussianZ.V11.ExactPosteriorParameters
import GaussianZ.V11.ExactBoundary

/-! # Generalized intermediate-receiver comparison -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace
namespace GaussianZ.V11.ExactPosterior

variable {n : ℕ}

/-- Actual intermediate-output mutual information comparison (7), using
the exact generalized intermediate condition. The auxiliary reproduction
and its Gibbs score are precisely those of the previous formalization.
The noise is the true centered Gaussian of variance N. -/
theorem equation7 (Q : Reproduction n) (ℓ N W β : ℝ)
    (hℓ : 0 < ℓ) (hN : 0 ≤ N) (hW : 0 < W) (hβ : 1 < β)
    (hcond : IntermediateCondition ℓ W (1/β) (N/ℓ))
    (hν : HasFiniteSecondMoment Q.ν)
    (hY : HasFiniteSecondMoment (Q.ν.bind ⇑Q.κ))
    (hSub : ∀ᵐ q ∂Q.ν, DirectionalSubgaussianAbout ℓ (Q.κ q) q)
    (hI : mutualInformation (Q.ν.compProd Q.κ) ≠ ⊤)
    (hGibbs : Q.IQ Q.κ =
      ∫ p, PosteriorComparison.logRatio Q.ν ℓ p.1 p.2 ∂Q.ν.compProd Q.κ) :
    Q.IQ Q.κ + (β-1)*B_w W Q.ν ≤
      β * Q.IQ (addIndependent Q.κ (isotropicGaussian 0 N)) := by
  let θ : ℝ := 1/β
  let α : ℝ := N/ℓ
  let r : ℝ := (1+θ)/(2*(1+α*(1-θ)))
  let u : ℝ := (r-θ)/(1-θ)
  let v : ℝ := u-α*r^2/(1-θ)
  have hβ0 : 0 < β := by linarith
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ1 : θ < 1 := by
    dsimp [θ]
    apply (div_lt_iff₀ hβ0).2
    simpa using hβ
  have hα0 : 0 ≤ α := by dsimp [α]; positivity
  obtain ⟨hres,hWidth⟩ := exact_width_of_intermediate ℓ W θ α r u v
    hℓ hW hθ0 hθ1 hα0 rfl rfl rfl hcond
  obtain ⟨hr,hqres⟩ := Parameters.posterior_exponents_positive θ α r u v
    hθ0 hθ1 hα0 rfl rfl rfl hres
  obtain ⟨hInterp1,hInterp2⟩ := Parameters.posterior_interpolation_identities θ α r u v
    hθ1 rfl rfl
  have hYmom : MemLp Prod.snd 2 (Q.ν.compProd Q.κ) := by
    have h : MemLp id 2 ((Q.ν.compProd Q.κ).map Prod.snd) := by
      rw [show (Q.ν.compProd Q.κ).map Prod.snd = Q.ν.bind ⇑Q.κ from
        Measure.snd_compProd Q.ν Q.κ]
      exact (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hY
    exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).1 h
  have hNoiseMom : MemLp id 2 (isotropicGaussian (0 : Block n) N) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2
      (isotropicGaussian_finiteSecondMoment 0 N)
  have hNoise := directionalSubgaussian_isotropicGaussian (n := n) N hN
  have hSG : ∀ᵐ q ∂Q.ν, DirectionalSubgaussian ℓ ((Q.κ q).map (fun y => y-q)) := by
    filter_upwards [hSub] with q hq
    exact directionalSubgaussian_residual_map (Q.κ q) ℓ q hq
  have h := PosteriorComparison.equation7_general Q.ν Q.κ (isotropicGaussian 0 N)
    ℓ N θ r u v W hℓ hθ0 hθ1.le hr hres hqres
    hInterp1 hInterp2 hWidth (integrable_id_of_finiteMoment _ hν) hν hYmom hNoiseMom
    hNoise hSG hI hGibbs
  have hm := mul_le_mul_of_nonneg_left h hβ0.le
  change β*(θ*Q.IQ Q.κ+(1-θ)*B_w W Q.ν) ≤
    β*Q.IQ (addIndependent Q.κ (isotropicGaussian 0 N)) at hm
  have hβθ : β*θ = 1 := by
    dsimp [θ]
    field_simp
  have hβθ' : β*(1-θ) = β-1 := by
    rw [mul_sub, mul_one, hβθ]
  rw [mul_add, ← mul_assoc, hβθ, one_mul, ← mul_assoc, hβθ'] at hm
  exact hm

/-- The Section 3 radical threshold implies the actual intermediate
information inequality at the fixed contact, with width ℓ = 8A. -/
theorem equation7_at_exact_threshold (R : Reproduction n) (A N Q : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (hThreshold : ExactBoundary.T A N ≤ Q)
    (hν : HasFiniteSecondMoment R.ν)
    (hY : HasFiniteSecondMoment (R.ν.bind ⇑R.κ))
    (hSub : ∀ᵐ q ∂R.ν, DirectionalSubgaussianAbout (8*A) (R.κ q) q)
    (hI : mutualInformation (R.ν.compProd R.κ) ≠ ⊤)
    (hGibbs : R.IQ R.κ =
      ∫ p, PosteriorComparison.logRatio R.ν (8*A) p.1 p.2 ∂R.ν.compProd R.κ) :
    R.IQ R.κ + (ExactBoundary.beta A N Q-1)*B_w (A+N+Q) R.ν ≤
      ExactBoundary.beta A N Q * R.IQ (addIndependent R.κ (isotropicGaussian 0 N)) := by
  have hβ : 1 < ExactBoundary.beta A N Q := by
    unfold ExactBoundary.beta
    have h1 : 1 < (A+N)/A := (lt_div_iff₀ hA).2 (by linarith)
    have h2 : 1 ≤ 1+N/Q := by linarith [div_nonneg hN.le hQ.le]
    calc
      (1:ℝ) < (A+N)/A := h1
      _ ≤ (A+N)/A * (1+N/Q) := by
        simpa using mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (A+N)/A)
  have hCond : IntermediateCondition (8*A) (A+N+Q)
      (1/ExactBoundary.beta A N Q) (N/(8*A)) := by
    unfold IntermediateCondition
    rw [show (4:ℝ)*(8*A) = 32*A by ring]
    exact (ExactBoundary.intermediate_iff A N Q hA hN hQ).2 hThreshold
  exact equation7 R (8*A) N (A+N+Q) (ExactBoundary.beta A N Q)
    (by positivity) hN.le (by positivity) hβ hCond hν hY hSub hI hGibbs

end GaussianZ.V11.ExactPosterior
