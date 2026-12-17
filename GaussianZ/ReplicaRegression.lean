import GaussianZ.V11.ReproductionBridge
import GaussianZ.V11.RelativeEntropy

/-!
# The conditional regression estimate used by the posterior replica

The exponential moment, finite KL and vector integrability hypotheses are
explicit. No KL is replaced by a covariance hypothesis.
-/

noncomputable section

namespace GaussianZ.PosteriorReplica

open GaussianZ.V11 MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace NNReal

variable {n : ℕ}

lemma directionalSubgaussian_mgf {K : ℝ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (hK : 0 ≤ K) (h : DirectionalSubgaussian K P) :
    Rotation.HasDirectionalSubgaussianMGF id (Real.toNNReal K) P := by
  apply Rotation.HasDirectionalSubgaussianMGF.of_exp_bound
  · exact fun t => (h t).1
  · intro t
    simpa [Real.coe_toNNReal _ hK] using (h t).2

lemma integrable_of_directionalSubgaussian {K : ℝ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (hK : 0 ≤ K) (h : DirectionalSubgaussian K P) :
    Integrable (fun x : Block n => x) P :=
  (directionalSubgaussian_mgf P hK h).integrable

lemma mean_eq_zero_of_directionalSubgaussian {K : ℝ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (hK : 0 ≤ K) (h : DirectionalSubgaussian K P) :
    mean P = 0 :=
  (directionalSubgaussian_mgf P hK h).mean_zero

/-- Donsker--Varadhan linear test, optimized over the test amplitude. -/
theorem norm_mean_sq_le_two_mul_klReal {K : ℝ}
    (P Q : Measure (Block n)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hK : 0 < K) (hP : Integrable (fun x : Block n => x) P)
    (hQ : DirectionalSubgaussian K Q) (hKL : KL P Q ≠ ⊤) :
    ‖mean P‖ ^ 2 ≤ 2 * K * (KL P Q).toReal := by
  let m : Block n := mean P
  let t : Block n := (1 / K) • m
  have htP : Integrable (fun x : Block n => inner ℝ t x) P :=
    (innerSL ℝ t).integrable_comp hP
  have htQ : Integrable (fun x : Block n => Real.exp (inner ℝ t x)) Q := (hQ t).1
  have hv := RelativeEntropy.klDiv_variational_lower_bound P Q
    (fun x : Block n => inner ℝ t x) hKL htP htQ
  have hint : (∫ x, inner ℝ t x ∂P) = ‖m‖ ^ 2 / K := by
    rw [integral_inner hP]
    change inner ℝ t m = ‖m‖ ^ 2 / K
    simp [t, real_inner_smul_left, real_inner_self_eq_norm_sq, div_eq_mul_inv,
      mul_comm]
  have hlog : Real.log (∫ x, Real.exp (inner ℝ t x) ∂Q) ≤ ‖m‖ ^ 2 / (2 * K) := by
    apply (Real.log_le_iff_le_exp (integral_exp_pos htQ)).2
    refine (hQ t).2.trans_eq ?_
    congr 1
    simp [t, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hK),
      mul_pow, real_inner_self_eq_norm_sq]
    field_simp
  rw [hint] at hv
  change ‖m‖ ^ 2 / K - Real.log (∫ x, Real.exp (inner ℝ t x) ∂Q) ≤
    (KL P Q).toReal at hv
  have hmain : ‖m‖ ^ 2 / (2 * K) ≤ (KL P Q).toReal := by
    calc
      ‖m‖ ^ 2 / (2 * K) = ‖m‖ ^ 2 / K - ‖m‖ ^ 2 / (2 * K) := by ring
      _ ≤ ‖m‖ ^ 2 / K - Real.log (∫ x, Real.exp (inner ℝ t x) ∂Q) := by
        linarith
      _ ≤ (KL P Q).toReal := hv
  change ‖m‖ ^ 2 ≤ 2 * K * (KL P Q).toReal
  have hfinal := (div_le_iff₀ (by positivity : 0 < 2 * K)).1 hmain
  simpa [mul_comm] using hfinal

/-- Kernel/statewise form.  The reference conditional law may depend on the
whole receiver state; this is what is needed when the state contains both the
original reproduction and its posterior replica. -/
theorem integral_norm_mean_sq_le_two_mul_compProd_klReal
    {X : Type*} [MeasurableSpace X] {K : ℝ}
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ η : Kernel X (Block n)) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hK : 0 < K) (hSub : ∀ᵐ x ∂μ, DirectionalSubgaussian K (η x))
    (hmean : ∀ᵐ x ∂μ, Integrable (fun y : Block n => y) (κ x))
    (hKL : KL (μ.compProd κ) (μ.compProd η) ≠ ⊤) :
    (∫ x, ‖mean (κ x)‖ ^ 2 ∂μ) ≤
      2 * K * KLReal (μ.compProd κ) (μ.compProd η) := by
  have hCondFin : (∫⁻ x, klDiv (κ x) (η x) ∂μ) ≠ ⊤ := by
    rwa [← RelativeEntropy.klDiv_compProd_same_left_eq_lintegral κ η μ]
  have hae : ∀ᵐ x ∂μ, klDiv (κ x) (η x) < ⊤ :=
    ae_lt_top (RelativeEntropy.measurable_klDiv_kernel κ η) hCondFin
  have hIntR0 := RelativeEntropy.integrable_klDiv_kernel_real κ η μ hKL
  have hPoint : ∀ᵐ x ∂μ,
      ‖mean (κ x)‖ ^ 2 ≤ 2 * K * (klDiv (κ x) (η x)).toReal := by
    filter_upwards [hae, hSub, hmean] with x hx hsub hm
    exact norm_mean_sq_le_two_mul_klReal (κ x) (η x) hK hm hsub hx.ne
  have hmeanS : StronglyMeasurable (fun x => mean (κ x)) := by
    unfold mean
    exact StronglyMeasurable.integral_kernel (κ := κ)
      (show StronglyMeasurable (fun y : Block n => y) from by fun_prop)
  have hIntR : Integrable (fun x => 2 * K * (klDiv (κ x) (η x)).toReal) μ :=
    hIntR0.const_mul _
  have hIntL : Integrable (fun x => ‖mean (κ x)‖ ^ 2) μ :=
    hIntR.mono_nonneg (hmeanS.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ (fun _ => by positivity)) hPoint
  calc
    _ ≤ ∫ x, 2 * K * (klDiv (κ x) (η x)).toReal ∂μ :=
      integral_mono_ae hIntL hIntR hPoint
    _ = _ := by
      rw [integral_const_mul,
        ← RelativeEntropy.klDiv_compProd_same_left_eq_integral_real κ η μ hKL]
      rfl

/-- The late/intermediate C-noise regression.  The reference is the actual
centered Gaussian of variance `N`, not a scalar covariance surrogate. -/
theorem gaussianCNoise_regression {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X (Block n)) [IsMarkovKernel κ] {N : ℝ} (hN : 0 < N)
    (hmean : ∀ᵐ x ∂μ, Integrable (fun y : Block n => y) (κ x))
    (hKL : KL (μ.compProd κ) (μ.prod (isotropicGaussian 0 N)) ≠ ⊤) :
    (∫ x, ‖mean (κ x)‖ ^ 2 ∂μ) ≤
      2 * N * KLReal (μ.compProd κ) (μ.prod (isotropicGaussian 0 N)) := by
  let η : Kernel X (Block n) := Kernel.const X (isotropicGaussian 0 N)
  have hKL' : KL (μ.compProd κ) (μ.compProd η) ≠ ⊤ := by
    simpa [η, Measure.compProd_const] using hKL
  have hsub : ∀ᵐ x ∂μ, DirectionalSubgaussian N (η x) := by
    exact ae_of_all _ (fun _ => directionalSubgaussian_isotropicGaussian N hN.le)
  simpa [η, Measure.compProd_const] using
    (integral_norm_mean_sq_le_two_mul_compProd_klReal μ κ η hN hsub hmean hKL')

end GaussianZ.PosteriorReplica
