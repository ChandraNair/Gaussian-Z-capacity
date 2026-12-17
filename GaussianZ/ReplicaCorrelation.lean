import GaussianZ.ReplicaRegression
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Correlation form of the posterior-replica regression estimate -/

noncomputable section

namespace GaussianZ.PosteriorReplica

open GaussianZ.V11 MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace NNReal

variable {n : ℕ} {X : Type*} [MeasurableSpace X]

/-- Vector-valued Cauchy--Schwarz for genuine correlation integrals. -/
theorem integral_inner_sq_le_of_integrable_sq
    (μ : Measure X) (Δ S : X → Block n)
    (hΔm : AEStronglyMeasurable Δ μ)
    (hΔ : Integrable (fun x => ‖Δ x‖ ^ 2) μ)
    (hSm : AEStronglyMeasurable S μ)
    (hS : Integrable (fun x => ‖S x‖ ^ 2) μ) :
    (∫ x, inner ℝ (Δ x) (S x) ∂μ) ^ 2 ≤
      (∫ x, ‖Δ x‖ ^ 2 ∂μ) * (∫ x, ‖S x‖ ^ 2 ∂μ) := by
  have hΔLp : MemLp Δ 2 μ := (memLp_two_iff_integrable_sq_norm hΔm).2 hΔ
  have hSLp : MemLp S 2 μ := (memLp_two_iff_integrable_sq_norm hSm).2 hS
  let F : X →₂[μ] Block n := hΔLp.toLp Δ
  let G : X →₂[μ] Block n := hSLp.toLp S
  have hFG : inner ℝ F G = ∫ x, inner ℝ (Δ x) (S x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hΔLp.coeFn_toLp, hSLp.coeFn_toLp] with x hfx hgx
    change inner ℝ (F x) (G x) = inner ℝ (Δ x) (S x)
    rw [hfx, hgx]
  have hFnorm : ‖F‖ ^ 2 = ∫ x, ‖Δ x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq F, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hΔLp.coeFn_toLp] with x hfx
    change inner ℝ (F x) (F x) = ‖Δ x‖ ^ 2
    rw [hfx, real_inner_self_eq_norm_sq]
  have hGnorm : ‖G‖ ^ 2 = ∫ x, ‖S x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq G, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hSLp.coeFn_toLp] with x hgx
    change inner ℝ (G x) (G x) = ‖S x‖ ^ 2
    rw [hgx, real_inner_self_eq_norm_sq]
  have hc : ‖inner ℝ F G‖ ≤ ‖F‖ * ‖G‖ := norm_inner_le_norm _ _
  calc
    (∫ x, inner ℝ (Δ x) (S x) ∂μ) ^ 2 = ‖inner ℝ F G‖ ^ 2 := by
      rw [hFG, Real.norm_eq_abs, sq_abs]
    _ ≤ (‖F‖ * ‖G‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
    _ = (∫ x, ‖Δ x‖ ^ 2 ∂μ) * (∫ x, ‖S x‖ ^ 2 ∂μ) := by
      rw [mul_pow, hFnorm, hGnorm]

/-- Correlation versus a state-dependent conditional reference.  The second
argument is a genuine composition-product KL. -/
theorem correlation_sq_le_compProd_klReal
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ η : Kernel X (Block n)) [IsMarkovKernel κ] [IsMarkovKernel η]
    {K : ℝ} (hK : 0 < K)
    (hSub : ∀ᵐ x ∂μ, DirectionalSubgaussian K (η x))
    (hmean : ∀ᵐ x ∂μ, Integrable (fun y : Block n => y) (κ x))
    (hKL : KL (μ.compProd κ) (μ.compProd η) ≠ ⊤)
    (Δ : X → Block n) (hΔm : AEStronglyMeasurable Δ μ)
    (hΔ : Integrable (fun x => ‖Δ x‖ ^ 2) μ)
    (hmeanSq : Integrable (fun x => ‖mean (κ x)‖ ^ 2) μ) :
    (∫ x, inner ℝ (Δ x) (mean (κ x)) ∂μ) ^ 2 ≤
      (∫ x, ‖Δ x‖ ^ 2 ∂μ) *
        (2 * K * KLReal (μ.compProd κ) (μ.compProd η)) := by
  have hSm : StronglyMeasurable (fun x => mean (κ x)) := by
    unfold mean
    exact StronglyMeasurable.integral_kernel (κ := κ)
      (show StronglyMeasurable (fun y : Block n => y) from by fun_prop)
  have hc := integral_inner_sq_le_of_integrable_sq μ Δ (fun x => mean (κ x))
    hΔm hΔ hSm.aestronglyMeasurable hmeanSq
  have hr := integral_norm_mean_sq_le_two_mul_compProd_klReal μ κ η hK hSub hmean hKL
  have he : 0 ≤ ∫ x, ‖Δ x‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_left hr he
  exact hc.trans hm

/-- If the correlation equals `e*c` and the discrepancy has energy `e`, the
correlation/regression coefficient is lower bounded by joint KL. -/
theorem correlation_regression_le_compProd_klReal
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ η : Kernel X (Block n)) [IsMarkovKernel κ] [IsMarkovKernel η]
    {K : ℝ} (hK : 0 < K)
    (hSub : ∀ᵐ x ∂μ, DirectionalSubgaussian K (η x))
    (hmean : ∀ᵐ x ∂μ, Integrable (fun y : Block n => y) (κ x))
    (hKL : KL (μ.compProd κ) (μ.compProd η) ≠ ⊤)
    (Δ : X → Block n) (hΔm : AEStronglyMeasurable Δ μ)
    (hΔ : Integrable (fun x => ‖Δ x‖ ^ 2) μ)
    (hmeanSq : Integrable (fun x => ‖mean (κ x)‖ ^ 2) μ)
    (e c : ℝ) (he : 0 < e)
    (hE : e = ∫ x, ‖Δ x‖ ^ 2 ∂μ)
    (hcorr : (∫ x, inner ℝ (Δ x) (mean (κ x)) ∂μ) = e * c) :
    e * c ^ 2 / (2 * K) ≤ KLReal (μ.compProd κ) (μ.compProd η) := by
  have hh := correlation_sq_le_compProd_klReal μ κ η hK hSub hmean hKL
    Δ hΔm hΔ hmeanSq
  rw [← hE, hcorr] at hh
  have hmain : (e * c) ^ 2 ≤
      KLReal (μ.compProd κ) (μ.compProd η) * (2 * e * K) := by
    calc
      (e * c) ^ 2 ≤ e * (2 * K * KLReal (μ.compProd κ) (μ.compProd η)) := hh
      _ = KLReal (μ.compProd κ) (μ.compProd η) * (2 * e * K) := by ring
  calc
    e * c ^ 2 / (2 * K) = (e * c) ^ 2 / (2 * e * K) := by
      field_simp [he.ne', hK.ne']
    _ ≤ KLReal (μ.compProd κ) (μ.compProd η) :=
      (div_le_iff₀ (by positivity : 0 < 2 * e * K)).2 hmain

/-- The actual independent Gaussian C-noise specialization. -/
theorem correlation_sq_le_gaussianCNoise
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X (Block n)) [IsMarkovKernel κ] {N : ℝ} (hN : 0 < N)
    (hmean : ∀ᵐ x ∂μ, Integrable (fun y : Block n => y) (κ x))
    (hKL : KL (μ.compProd κ) (μ.prod (isotropicGaussian 0 N)) ≠ ⊤)
    (Δ : X → Block n) (hΔm : AEStronglyMeasurable Δ μ)
    (hΔ : Integrable (fun x => ‖Δ x‖ ^ 2) μ)
    (hmeanSq : Integrable (fun x => ‖mean (κ x)‖ ^ 2) μ) :
    (∫ x, inner ℝ (Δ x) (mean (κ x)) ∂μ) ^ 2 ≤
      (∫ x, ‖Δ x‖ ^ 2 ∂μ) *
        (2 * N * KLReal (μ.compProd κ) (μ.prod (isotropicGaussian 0 N))) := by
  let η : Kernel X (Block n) := Kernel.const X (isotropicGaussian 0 N)
  have hKL' : KL (μ.compProd κ) (μ.compProd η) ≠ ⊤ := by
    simpa [η, Measure.compProd_const] using hKL
  have hsub : ∀ᵐ x ∂μ, DirectionalSubgaussian N (η x) := by
    exact ae_of_all _ (fun _ => directionalSubgaussian_isotropicGaussian N hN.le)
  simpa [η, Measure.compProd_const] using
    (correlation_sq_le_compProd_klReal μ κ η hN hsub hmean hKL' Δ hΔm hΔ hmeanSq)

/-- With correlation `e*t`, this is the exact `e*t²/(2*N) ≤ L_G` step. -/
theorem correlation_regression_le_gaussianCNoise
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X (Block n)) [IsMarkovKernel κ] {N : ℝ} (hN : 0 < N)
    (hmean : ∀ᵐ x ∂μ, Integrable (fun y : Block n => y) (κ x))
    (hKL : KL (μ.compProd κ) (μ.prod (isotropicGaussian 0 N)) ≠ ⊤)
    (Δ : X → Block n) (hΔm : AEStronglyMeasurable Δ μ)
    (hΔ : Integrable (fun x => ‖Δ x‖ ^ 2) μ)
    (hmeanSq : Integrable (fun x => ‖mean (κ x)‖ ^ 2) μ)
    (e t : ℝ) (he : 0 < e)
    (hE : e = ∫ x, ‖Δ x‖ ^ 2 ∂μ)
    (hcorr : (∫ x, inner ℝ (Δ x) (mean (κ x)) ∂μ) = e * t) :
    e * t ^ 2 / (2 * N) ≤ KLReal (μ.compProd κ) (μ.prod (isotropicGaussian 0 N)) := by
  let η : Kernel X (Block n) := Kernel.const X (isotropicGaussian 0 N)
  have hKL' : KL (μ.compProd κ) (μ.compProd η) ≠ ⊤ := by
    simpa [η, Measure.compProd_const] using hKL
  have hsub : ∀ᵐ x ∂μ, DirectionalSubgaussian N (η x) := by
    exact ae_of_all _ (fun _ => directionalSubgaussian_isotropicGaussian N hN.le)
  simpa [η, Measure.compProd_const] using
    (correlation_regression_le_compProd_klReal μ κ η hN hsub hmean hKL'
      Δ hΔm hΔ hmeanSq e t he hE hcorr)

end GaussianZ.PosteriorReplica
