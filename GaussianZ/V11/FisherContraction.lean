import GaussianZ.V11.ScoreChannel
import GaussianZ.V11.ComponentRotation
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.L2Space

/-! # Relative Fisher contraction under the actual OU posterior kernel

The conditional Jensen step controls the squared norm of the posterior mean
of any square-integrable vector. We apply it to the Gaussian channel's
actual disintegration, not to an independently specified posterior
distribution. The remaining smooth-input score identity is an explicit
hypothesis in the contraction statement.
-/

noncomputable section
open MeasureTheory ProbabilityTheory WithLp
open scoped RealInnerProductSpace ENNReal
namespace GaussianZ.V11.FisherContraction

/-- Jensen's inequality for the squared norm of an integrable vector. -/
theorem norm_integral_sq_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → E) (hS : Integrable S μ)
    (hSq : Integrable (fun x => ‖S x‖ ^ 2) μ) :
    ‖∫ x, S x ∂μ‖ ^ 2 ≤ ∫ x, ‖S x‖ ^ 2 ∂μ := by
  have h₁ : ‖∫ x, S x ∂μ‖ ^ 2 ≤ (∫ x, ‖S x‖ ∂μ)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm S) 2
  have h₂ : (∫ x, ‖S x‖ ∂μ)^2 ≤ ∫ x, ‖S x‖^2 ∂μ :=
    (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (continuous_pow 2).continuousOn
      isClosed_Ici (ae_of_all _ fun x => norm_nonneg (S x)) hS.norm hSq
  exact h₁.trans h₂

/-- Kernel conditional Jensen, including square integrability of the posterior
mean. The input marginal is the actual measure composition of the outer
distribution and the posterior kernel. -/
theorem kernel_mean_sq_le {U X E : Type*} [MeasurableSpace U] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure U) [IsProbabilityMeasure μ] (κ : Kernel U X) [IsMarkovKernel κ]
    (S : X → E) (hS : Measurable S)
    (hSq : Integrable (fun x => ‖S x‖^2) (μ.bind ⇑κ)) :
    Integrable (fun u => ‖∫ x, S x ∂κ u‖^2) μ ∧
      (∫ u, ‖∫ x, S x ∂κ u‖^2 ∂μ) ≤ ∫ x, ‖S x‖^2 ∂(μ.bind ⇑κ) := by
  have hInt : Integrable S (μ.bind ⇑κ) :=
    ((memLp_two_iff_integrable_sq_norm hS.aestronglyMeasurable).2 hSq).integrable (by norm_num)
  have hAE₁ := Measure.ae_integrable_of_integrable_comp hInt
  have hAE₂ := Measure.ae_integrable_of_integrable_comp hSq
  have hDom : Integrable (fun u => ∫ x, ‖S x‖^2 ∂κ u) μ := by
    have h := Measure.integrable_integral_norm_of_integrable_comp hSq
    have hNorm (x : X) : ‖‖S x‖^2‖ = ‖S x‖^2 := Real.norm_of_nonneg (sq_nonneg _)
    simpa only [hNorm] using h
  have hJensen : ∀ᵐ u ∂μ, ‖∫ x, S x ∂κ u‖^2 ≤ ∫ x, ‖S x‖^2 ∂κ u := by
    filter_upwards [hAE₁, hAE₂] with u hi hs
    exact norm_integral_sq_le (κ u) S hi hs
  have hMeanMeas : Measurable (fun u => ∫ x, S x ∂κ u) :=
    (hS.stronglyMeasurable.integral_kernel).measurable
  have hMeanSqInt : Integrable (fun u => ‖∫ x, S x ∂κ u‖^2) μ :=
    hDom.mono' (hMeanMeas.norm.pow_const 2).aestronglyMeasurable (by
      filter_upwards [hJensen] with u hu
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hu)
  have hBound := integral_mono_ae hMeanSqInt hDom hJensen
  have hJointInt : Integrable (fun p : U × X => ‖S p.2‖^2) (μ.compProd κ) :=
    (Measure.integrable_compProd_snd_iff hSq.aestronglyMeasurable).2 hSq
  refine ⟨hMeanSqInt, hBound.trans_eq ?_⟩
  rw [← Measure.integral_compProd hJointInt]
  rw [← Measure.snd_compProd]
  unfold Measure.snd
  rw [integral_map measurable_snd.aemeasurable (by fun_prop)]

/-- The actual OU posterior's input marginal really is the original input
measure P. -/
theorem ou_posterior_marginal {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (z : ℝ) (hz : z < 1)
    (hMoment : Integrable (id : Block n → Block n) P) :
    (ouSmoothing P z).bind ⇑(Score.posteriorKernel P (1-z) (Real.sqrt z)) = P := by
  have : IsProbabilityMeasure (ouSmoothing P z) := by
    unfold ouSmoothing
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  have : IsMarkovKernel (Score.posteriorKernel P (1-z) (Real.sqrt z)) :=
    Score.isMarkovKernel_posterior P _ _ (sub_pos.mpr hz) hMoment
  have hJoint : Score.gaussianJoint P (1-z) (Real.sqrt z) =
      (ouSmoothing P z).compProd (Score.posteriorKernel P (1-z) (Real.sqrt z)) := by
    rw [Score.ouSmoothing_eq_density P z hz hMoment]
    exact Score.gaussianJoint_eq_posterior P (1-z) (Real.sqrt z) (sub_pos.mpr hz) hMoment
  have hSnd : (Score.gaussianJoint P (1-z) (Real.sqrt z)).snd = P := by
    unfold Score.gaussianJoint
    rw [Measure.snd_map_prodMk (by fun_prop) measurable_fst]
    simp
  calc
    _ = ((ouSmoothing P z).compProd
      (Score.posteriorKernel P (1-z) (Real.sqrt z))).snd :=
      (Measure.snd_compProd (ouSmoothing P z)
        (Score.posteriorKernel P (1-z) (Real.sqrt z))).symm
    _ = (Score.gaussianJoint P (1-z) (Real.sqrt z)).snd :=
      (congrArg Measure.snd hJoint).symm
    _ = P := hSnd

/-- Square-integrable conditional score expectation, and its contraction,
for the true posterior in the OU channel. -/
theorem ou_conditionalScore_sq_le {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (z : ℝ) (hz : z < 1)
    (hMoment : Integrable (id : Block n → Block n) P)
    (S : Block n → Block n) (hS : Measurable S)
    (hSq : Integrable (fun x => ‖S x‖^2) P) :
    Integrable (fun y => ‖∫ x, S x ∂Score.posteriorKernel P (1-z) (Real.sqrt z) y‖^2)
      (ouSmoothing P z) ∧
    (∫ y, ‖∫ x, S x ∂Score.posteriorKernel P (1-z) (Real.sqrt z) y‖^2 ∂ouSmoothing P z)
      ≤ ∫ x, ‖S x‖^2 ∂P := by
  have : IsProbabilityMeasure (ouSmoothing P z) := by
    unfold ouSmoothing
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  have : IsMarkovKernel (Score.posteriorKernel P (1-z) (Real.sqrt z)) :=
    Score.isMarkovKernel_posterior P _ _ (sub_pos.mpr hz) hMoment
  have hMarg := ou_posterior_marginal P z hz hMoment
  have hSq' : Integrable (fun x => ‖S x‖^2)
      ((ouSmoothing P z).bind ⇑(Score.posteriorKernel P (1-z) (Real.sqrt z))) := by
    rwa [hMarg]
  have h := kernel_mean_sq_le (ouSmoothing P z) (Score.posteriorKernel P (1-z) (Real.sqrt z))
    S hS hSq'
  rw [hMarg] at h
  exact h

/-- The actual OU relative Fisher contraction given the conditional
relative-score identity. This is the Jensen step of (13); both sides are
actual squared vector norms integrated with respect to the original and
OU-smoothed distributions. -/
theorem ou_relativeFisher_contraction {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (z : ℝ) (hz₀ : 0 ≤ z) (hz : z < 1)
    (hMoment : Integrable (id : Block n → Block n) P)
    (S : Block n → Block n) (hS : Measurable S)
    (hSq : Integrable (fun x => ‖S x‖^2) P)
    (hScore : ∀ᵐ y ∂ouSmoothing P z, Score.ouRelativeScore P z y =
      Real.sqrt z • (∫ x, S x ∂Score.posteriorKernel P (1-z) (Real.sqrt z) y)) :
    Integrable (fun y => ‖Score.ouRelativeScore P z y‖^2) (ouSmoothing P z) ∧
    (∫ y, ‖Score.ouRelativeScore P z y‖^2 ∂ouSmoothing P z) ≤
      z * (∫ x, ‖S x‖^2 ∂P) := by
  obtain ⟨hInt,hBound⟩ := ou_conditionalScore_sq_le P z hz hMoment S hS hSq
  have hEq : (fun y => ‖Score.ouRelativeScore P z y‖^2) =ᵐ[ouSmoothing P z]
      fun y => z * ‖∫ x, S x ∂Score.posteriorKernel P (1-z) (Real.sqrt z) y‖^2 := by
    filter_upwards [hScore] with y hy
    rw [hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hz₀]
  refine ⟨(hInt.const_mul z).congr hEq.symm, ?_⟩
  rw [integral_congr_ae hEq, integral_const_mul]
  exact mul_le_mul_of_nonneg_left hBound hz₀

/-- The vector represented by the directional derivatives of the log-relative
density in the standard orthonormal basis. -/
def relativeScoreVector {n : ℕ} (p : Block n → ℝ) (c : ℝ) (x : Block n) : Block n :=
  (stdOrthonormalBasis ℝ (Block n)).repr.symm
    (toLp 2 fun i => Dissipation.relativeScore p c (stdOrthonormalBasis ℝ (Block n) i) x)

/-- The squared vector score is the sum of squared directional scores used
in the dissipation integration-by-parts formula. -/
theorem norm_sq_relativeScoreVector {n : ℕ} (p : Block n → ℝ) (c : ℝ) (x : Block n) :
    ‖relativeScoreVector p c x‖^2 =
      ∑ i, (Dissipation.relativeScore p c (stdOrthonormalBasis ℝ (Block n) i) x)^2 := by
  unfold relativeScoreVector
  rw [LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq]

/-- This coordinate representation agrees with the actual OU score derived
by differentiating the distinguished smooth density. -/
theorem relativeScoreVector_ouDensity {n : ℕ} (P : Measure (Block n)) [IsProbabilityMeasure P]
    (z : ℝ) (hz : z < 1) (hMoment : Integrable (id : Block n → Block n) P)
    (c : ℝ) (y : Block n) :
    relativeScoreVector (Score.ouDensity P z) c y = Score.ouRelativeScore P z y := by
  let b := stdOrthonormalBasis ℝ (Block n)
  apply b.repr.injective
  change b.repr (b.repr.symm _) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext i
  change Dissipation.relativeScore (Score.ouDensity P z) c (b i) y = b.repr _ i
  rw [OrthonormalBasis.repr_apply_apply, Score.relativeScore_ouDensity P z hz hMoment c]
  exact real_inner_comm _ _

/-- The Fisher information integrals with respect to a probability density
or to its corresponding probability measure are the same. -/
theorem integral_fisher_density_eq {n : ℕ} (p : Block n → ℝ) (c : ℝ)
    (hp : Measurable p) (hNonneg : ∀ x, 0 ≤ p x) :
    (∫ x, ‖relativeScoreVector p c x‖^2
      ∂(volume.withDensity (fun x => ENNReal.ofReal (p x)))) =
      ∫ x, Dissipation.fisherIntegrand p c x := by
  have hMeas : Measurable (fun x => ENNReal.ofReal (p x)) := ENNReal.measurable_ofReal.comp hp
  rw [integral_withDensity_eq_integral_toReal_smul hMeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hNonneg _), smul_eq_mul, norm_sq_relativeScoreVector,
    Dissipation.fisherIntegrand]

/-- The actual Fisher-contraction inequality in the same integral-density
notation as the entropy-dissipation theorem. The score identity is the only
analytical formula taken as a separate assumption. -/
theorem ou_fisherIntegrand_contraction {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (p : Block n → ℝ) (c z : ℝ)
    (hp : Measurable p) (hNonneg : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (hz₀ : 0 ≤ z) (hz : z < 1)
    (hMoment : Integrable (id : Block n → Block n) P)
    (hS : Measurable (relativeScoreVector p c))
    (hSq : Integrable (fun x => ‖relativeScoreVector p c x‖^2) P)
    (hScore : ∀ᵐ y ∂ouSmoothing P z, Score.ouRelativeScore P z y =
      Real.sqrt z • (∫ x, relativeScoreVector p c x
        ∂Score.posteriorKernel P (1-z) (Real.sqrt z) y)) :
    (∫ y, Dissipation.fisherIntegrand (Score.ouDensity P z) c y) ≤
      z * (∫ x, Dissipation.fisherIntegrand p c x) := by
  have hI := (ou_relativeFisher_contraction P z hz₀ hz hMoment
    (relativeScoreVector p c) hS hSq hScore).2
  have hOut : (∫ y, ‖Score.ouRelativeScore P z y‖^2 ∂ouSmoothing P z) =
      ∫ y, Dissipation.fisherIntegrand (Score.ouDensity P z) c y := by
    simp_rw [← relativeScoreVector_ouDensity P z hz hMoment c]
    rw [Score.ouSmoothing_eq_density P z hz hMoment]
    exact integral_fisher_density_eq _ c
      (continuous_const.mul (Score.partition_continuous P (1-z) _ (sub_pos.mpr hz) hMoment)).measurable
      (fun y => (Score.ouDensity_pos P z hz y).le)
  have hIn : (∫ x, ‖relativeScoreVector p c x‖^2 ∂P) =
      ∫ x, Dissipation.fisherIntegrand p c x := by
    rw [hP, integral_fisher_density_eq p c hp hNonneg]
  rw [hOut,hIn] at hI
  exact hI

end GaussianZ.V11.FisherContraction
