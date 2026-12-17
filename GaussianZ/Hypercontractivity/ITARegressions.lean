/-
# Component 4: the Cramér–Rao bounds (`lem:regressions`)

This file restates the variational/Cramér–Rao bounds of Section 4.4 in the
Hypercontractivity series.  The scalar variational engine is `varBound_vec`
from `ITAVarBound.lean`; the kernel averages and the two actual-fibre bounds
(`L_Z` and `L_G`) are stated with the exact definitions used in the manuscript.
-/

import GaussianZ.Hypercontractivity.ITAVarBound
import GaussianZ.ReceiverC
import GaussianZ.ReplicaRegression

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace InnerProductSpace NNReal

namespace GaussianZ.ITARegressions

open GaussianZ.V11 GaussianZ.PosteriorReplica

variable {n : ℕ}

/-! ## The variational bound and its kernel form -/

/-- The variational Cramér–Rao bound, derived from `ITAVarBound.varBound_vec`. -/
theorem norm_mean_sq_le_two_mul_klReal {K : ℝ}
    (P Q : Measure (Block n)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hK : 0 < K) (hP : Integrable (fun x : Block n => x) P)
    (hQ : DirectionalSubgaussian K Q) (hKL : KL P Q ≠ ⊤) :
    ‖mean P‖ ^ 2 ≤ 2 * K * KLReal P Q := by
  have hsub : ∀ s : Block n,
      Real.log (GaussianZ.ITAVarBound.tiltMv Q s) ≤ K * ‖s‖ ^ 2 / 2 := by
    intro s
    have hint := (hQ s).1
    have hpos : 0 < ∫ y, Real.exp ⟪s, y⟫_ℝ ∂Q := integral_exp_pos hint
    rw [GaussianZ.ITAVarBound.tiltMv]
    exact (Real.log_le_iff_le_exp hpos).2 (hQ s).2
  have hint : ∀ s : Block n, Integrable (fun y : Block n => Real.exp ⟪s, y⟫_ℝ) Q :=
    fun s => (hQ s).1
  have hbound := GaussianZ.ITAVarBound.varBound_vec (P := P) (R := Q) (κ := K)
    hK hKL hsub hint hP
  have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K)).1 hbound
  simpa [mean, KLReal, GaussianZ.V11.KL, mul_comm] using this

/-- Kernel/statewise form of the variational Cramér–Rao bound. -/
theorem kernel_variational_regression {X : Type*} [MeasurableSpace X] {K : ℝ}
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ η : Kernel X (Block n)) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hK : 0 < K) (hSub : ∀ᵐ x ∂μ, DirectionalSubgaussian K (η x))
    (hmean : ∀ᵐ x ∂μ, Integrable (fun y : Block n => y) (κ x))
    (hKL : KL (μ.compProd κ) (μ.compProd η) ≠ ⊤) :
    (∫ x, ‖mean (κ x)‖ ^ 2 ∂μ) ≤ 2 * K * KLReal (μ.compProd κ) (μ.compProd η) :=
  integral_norm_mean_sq_le_two_mul_compProd_klReal μ κ η hK hSub hmean hKL

/-- The Gaussian-reference form of the kernel Cramér–Rao bound. -/
theorem gaussian_reference_regression {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X (Block n)) [IsMarkovKernel κ] {N : ℝ} (hN : 0 < N)
    (hmean : ∀ᵐ x ∂μ, Integrable (fun y : Block n => y) (κ x))
    (hKL : KL (μ.compProd κ) (μ.prod (isotropicGaussian 0 N)) ≠ ⊤) :
    (∫ x, ‖mean (κ x)‖ ^ 2 ∂μ) ≤
      2 * N * KLReal (μ.compProd κ) (μ.prod (isotropicGaussian 0 N)) :=
  gaussianCNoise_regression μ κ hN hmean hKL

/-! ## The two actual-fibre Cramér–Rao bounds -/

/-- The residual-information Cramér–Rao bound `I(J;Z|Q*) ≥ E‖J-Q*‖² (1/2-t)^2/(2 ell)`. -/
theorem residual_regression {ell : ℝ}
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hell : 0 < ell)
    (hMGF : ∀ᵐ q ∂Q.ν, DirectionalSubgaussianAbout ell (Q.κ q) q)
    (hfinZ : GaussianZ.condMutualInformation Q.ν (residualReplicaConditional Q ρ) ≠ ∞)
    (hError : Integrable (fun p : ReplicaState n => ‖p.2-p.1.1.1‖^2)
      (extendedJoint Q ρ))
    (hOrth : (∫ p, inner ℝ (residual p) (p.2-p.1.1.1) ∂(extendedJoint Q ρ)) =
      replicaError Q ρ * (1/2-noiseRegressionParameter Q ρ)) :
    replicaError Q ρ * (1/2-noiseRegressionParameter Q ρ)^2/(2*ell) ≤
      residualConditionalInformation Q ρ :=
  residualRegression_of_actual_fibers Q ρ hell hMGF hfinZ hError hOrth

/-- The noise-information Cramér–Rao bound `I(J;G_N^d|Q*,Z) ≥ E‖J-Q*‖² t^2/(2 N)`. -/
theorem noise_regression {N : ℝ}
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hN : 0 < N) (hMGF : DirectionalSubgaussian N ρ)
    (hfinG : GaussianZ.condMutualInformation
      ((extendedJoint Q ρ).map (fun p : ReplicaState n => (p.1.1.1, residual p)))
      (noiseReplicaConditional Q ρ) ≠ ∞)
    (hError : Integrable (fun p : ReplicaState n => ‖p.2-p.1.1.1‖^2)
      (extendedJoint Q ρ)) :
    replicaError Q ρ * noiseRegressionParameter Q ρ^2/(2*N) ≤
      noiseConditionalInformation Q ρ :=
  noiseRegression_of_actual_fibers Q ρ hN hMGF hfinG hError

/-- Both Cramér–Rao bounds of Lemma `lem:regressions`, in the manuscript's terms. -/
theorem regression_bounds {ell N : ℝ}
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hell : 0 < ell) (hN : 0 < N)
    (hMGF : ∀ᵐ q ∂Q.ν, DirectionalSubgaussianAbout ell (Q.κ q) q)
    (hNoiseMGF : DirectionalSubgaussian N ρ)
    (hfinZ : GaussianZ.condMutualInformation Q.ν (residualReplicaConditional Q ρ) ≠ ∞)
    (hfinG : GaussianZ.condMutualInformation
      ((extendedJoint Q ρ).map (fun p : ReplicaState n => (p.1.1.1, residual p)))
      (noiseReplicaConditional Q ρ) ≠ ∞)
    (hError : Integrable (fun p : ReplicaState n => ‖p.2-p.1.1.1‖^2)
      (extendedJoint Q ρ))
    (hOrth : (∫ p, inner ℝ (residual p) (p.2-p.1.1.1) ∂(extendedJoint Q ρ)) =
      replicaError Q ρ * (1/2-noiseRegressionParameter Q ρ)) :
    replicaError Q ρ * (1/2-noiseRegressionParameter Q ρ)^2/(2*ell) ≤
        residualConditionalInformation Q ρ ∧
      replicaError Q ρ * noiseRegressionParameter Q ρ^2/(2*N) ≤
        noiseConditionalInformation Q ρ :=
  ⟨residualRegression_of_actual_fibers Q ρ hell hMGF hfinZ hError hOrth,
    noiseRegression_of_actual_fibers Q ρ hN hNoiseMGF hfinG hError⟩

end GaussianZ.ITARegressions
