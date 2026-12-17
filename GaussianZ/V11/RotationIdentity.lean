import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic
import GaussianZ.V11.RelativeEntropy
import GaussianZ.V11.Model

/-!
# The 45-degree Gaussian rotation identity

Equation (14) of the Gaussian-Z proof, for every finite-dimensional real
inner-product space. Unlike the score and dissipation parts of the argument,
this identity uses only the invariance of a standard Gaussian under an
orthogonal transformation and the decomposition of product relative entropy.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open GaussianZ.V11.RelativeEntropy

noncomputable section
namespace GaussianZ.V11.RotationIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def c : ℝ := Real.sqrt 2 / 2

private lemma c_sq : c ^ 2 = 1 / 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold c
  nlinarith

private lemma c_nonneg : 0 ≤ c := by unfold c; positivity

/-- The orthogonal rotation of an independent pair, using the genuine
Hilbert-product norm in the isometry proof. -/
def rotateLp : WithLp 2 (E × E) ≃ₗᵢ[ℝ] WithLp 2 (E × E) where
  toFun p := WithLp.toLp 2 (c • (p.fst + p.snd), c • (p.fst - p.snd))
  invFun p := WithLp.toLp 2 (c • (p.fst + p.snd), c • (p.fst - p.snd))
  left_inv p := by
    apply (WithLp.equiv 2 (E × E)).injective
    change (c • (c • (p.fst + p.snd) + c • (p.fst - p.snd)),
      c • (c • (p.fst + p.snd) - c • (p.fst - p.snd))) = (p.fst,p.snd)
    congr 1 <;> simp only [smul_add, smul_sub, smul_smul, ← pow_two, c_sq]
    all_goals module
  right_inv p := by
    apply (WithLp.equiv 2 (E × E)).injective
    change (c • (c • (p.fst + p.snd) + c • (p.fst - p.snd)),
      c • (c • (p.fst + p.snd) - c • (p.fst - p.snd))) = (p.fst,p.snd)
    congr 1 <;> simp only [smul_add, smul_sub, smul_smul, ← pow_two, c_sq]
    all_goals module
  map_add' x y := by
    apply (WithLp.equiv 2 (E × E)).injective
    change (c • (x.fst + y.fst + (x.snd + y.snd)),
      c • (x.fst + y.fst - (x.snd + y.snd))) =
      (c • (x.fst + x.snd) + c • (y.fst + y.snd),
       c • (x.fst - x.snd) + c • (y.fst - y.snd))
    congr 1 <;> module
  map_smul' r p := by
    apply (WithLp.equiv 2 (E × E)).injective
    change (c • (r • p.fst + r • p.snd), c • (r • p.fst - r • p.snd)) =
      (r • (c • (p.fst + p.snd)), r • (c • (p.fst - p.snd)))
    congr 1 <;> module
  norm_map' p := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖c • (p.fst + p.snd)‖ ^ 2 + ‖c • (p.fst - p.snd)‖ ^ 2 =
      ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg c_nonneg, mul_pow, c_sq]
    linarith [parallelogram_law_with_norm ℝ p.fst p.snd]

/-- Same rotation on the ordinary measurable product space. -/
def rotate : (E × E) ≃ᵐ (E × E) :=
  (MeasurableEquiv.toLp 2 (E × E)).trans
    (rotateLp.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (E × E)).symm)

lemma rotate_apply (p : E × E) :
    rotate p = (c • (p.1 + p.2), c • (p.1 - p.2)) := rfl

/-- The independent standard Gaussian pair is a standard Gaussian on the
Hilbert product. -/
lemma stdGaussian_prod_toLp :
    ((stdGaussian E).prod (stdGaussian E)).map (WithLp.toLp 2) =
      stdGaussian (WithLp 2 (E × E)) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
      ← Complex.exp_add]
  congr 1
  norm_cast
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change -‖t.fst‖ ^ 2 / 2 + -‖t.snd‖ ^ 2 / 2 = -(‖t.fst‖ ^ 2 + ‖t.snd‖ ^ 2) / 2
  ring

/-- Invariance of the genuinely independent standard Gaussian pair under the
45-degree rotation. -/
theorem stdGaussian_prod_rotate :
    ((stdGaussian E).prod (stdGaussian E)).map rotate =
      (stdGaussian E).prod (stdGaussian E) := by
  let e : E × E ≃ᵐ WithLp 2 (E × E) := MeasurableEquiv.toLp 2 (E × E)
  apply e.measurableEmbedding.map_injective
  rw [Measure.map_map e.measurable rotate.measurable]
  have hfun : (⇑e ∘ ⇑(rotate : (E × E) ≃ᵐ (E × E))) =
      ⇑(rotateLp : WithLp 2 (E × E) ≃ₗᵢ[ℝ] WithLp 2 (E × E)) ∘ ⇑e := rfl
  rw [hfun, ← Measure.map_map (by fun_prop) e.measurable]
  change (((stdGaussian E).prod (stdGaussian E)).map (WithLp.toLp 2)).map rotateLp =
    ((stdGaussian E).prod (stdGaussian E)).map (WithLp.toLp 2)
  rw [stdGaussian_prod_toLp, stdGaussian_map]

/-- Joint distribution of the pair of rotated outputs of H and a fresh
standard Gaussian. -/
def Ppm (P : Measure E) : Measure (E × E) :=
  (P.prod (stdGaussian E)).map rotate

/-- Adding or subtracting the independent standard Gaussian yields the same
marginal distribution. -/
lemma Ppm_fst_eq_snd (P : Measure E) [IsProbabilityMeasure P] :
    (Ppm P).fst = (Ppm P).snd := by
  have hg : (stdGaussian E).map (fun x => -x) = stdGaussian E :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  have hp : (P.prod (stdGaussian E)).map (Prod.map id (fun x => -x)) =
      P.prod (stdGaussian E) := by
    rw [← Measure.map_prod_map P (stdGaussian E) measurable_id (by fun_prop),
      Measure.map_id, hg]
  unfold Ppm Measure.fst Measure.snd
  rw [Measure.map_map measurable_fst rotate.measurable,
      Measure.map_map measurable_snd rotate.measurable]
  conv_rhs => rw [← hp, Measure.map_map (measurable_snd.comp rotate.measurable)
    (by fun_prop)]
  congr 1
  funext p
  simp [Function.comp_def, rotate_apply, sub_eq_add_neg]

/-- Exact extended-real version of equation (14): the original divergence
is twice the half-smoothed divergence plus the mutual information of the
rotated outputs. -/
theorem rotation_kl_identity (P : Measure E) [IsProbabilityMeasure P] :
    klDiv P (stdGaussian E) =
      klDiv (Ppm P).fst (stdGaussian E) +
      klDiv (Ppm P).fst (stdGaussian E) +
      klDiv (Ppm P) ((Ppm P).fst.prod (Ppm P).snd) := by
  have h1 := klDiv_map_equiv (P.prod (stdGaussian E))
    ((stdGaussian E).prod (stdGaussian E)) (rotate : (E × E) ≃ᵐ (E × E))
  rw [stdGaussian_prod_rotate, klDiv_prod_eq_add, klDiv_self, add_zero] at h1
  have h2 : IsProbabilityMeasure (Ppm P) :=
    Measure.isProbabilityMeasure_map rotate.measurable.aemeasurable
  -- Replace only the marginal divergence, retaining the mutual information
  -- in its original form.
  rw [← h1]
  change klDiv (Ppm P) ((stdGaussian E).prod (stdGaussian E)) = _
  have h4 := klDiv_joint_prod_eq_add (Ppm P) (stdGaussian E) (stdGaussian E)
  calc
    _ = klDiv (Ppm P) ((Ppm P).fst.prod (Ppm P).snd) +
          klDiv (Ppm P).fst (stdGaussian E) +
          klDiv (Ppm P).snd (stdGaussian E) := h4
    _ = _ := by rw [← Ppm_fst_eq_snd P]; ac_rfl

/-- The rotated first marginal is exactly the half-smoothed distribution
defined in the channel model. -/
lemma Ppm_fst_eq_halfSmoothing {n : ℕ} (P : Measure (Block n)) :
    (Ppm P).fst = ouSmoothing P (1/2) := by
  have hc : c = Real.sqrt (1/2 : ℝ) := by
    apply (sq_eq_sq₀ c_nonneg (Real.sqrt_nonneg _)).mp
    rw [c_sq, Real.sq_sqrt (by positivity)]
  unfold Ppm Measure.fst ouSmoothing
  rw [Measure.map_map measurable_fst rotate.measurable]
  congr 1
  funext p
  rw [Function.comp_apply, rotate_apply]
  change c • (p.1 + p.2) =
    Real.sqrt (1/2 : ℝ) • p.1 + Real.sqrt (1 - 1/2 : ℝ) • p.2
  rw [hc, show (1 - 1/2 : ℝ) = 1/2 by norm_num, smul_add]

/-- Equation (14) in precisely the notation of the channel model:
D_H = 2 D_{1/2} + J, with extended-real relative entropies. -/
theorem rotation_kl_identity_halfSmoothing {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] :
    KL P (stdGaussian (Block n)) =
      2 * KL (ouSmoothing P (1/2)) (stdGaussian (Block n)) +
      mutualInformation (Ppm P) := by
  change klDiv P (stdGaussian (Block n)) =
    2 * klDiv (ouSmoothing P (1/2)) (stdGaussian (Block n)) +
      klDiv (Ppm P) ((Ppm P).fst.prod (Ppm P).snd)
  conv_rhs => rw [← Ppm_fst_eq_halfSmoothing P, two_mul]
  exact rotation_kl_identity P

/-- Finite-real version of equation (14), justified whenever the initial
divergence is finite. It supplies the rotation identity for the improved
logarithmic-Sobolev estimate. -/
theorem rotation_kl_identity_halfSmoothing_real {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (h : KL P (stdGaussian (Block n)) ≠ ⊤) :
    KLReal P (stdGaussian (Block n)) =
      2 * KLReal (ouSmoothing P (1/2)) (stdGaussian (Block n)) +
      (mutualInformation (Ppm P)).toReal := by
  unfold KLReal
  have heq := rotation_kl_identity_halfSmoothing P
  rw [heq] at h ⊢
  rw [ENNReal.add_ne_top] at h
  rw [ENNReal.toReal_add h.1 h.2, ENNReal.toReal_mul]
  norm_num

/-- The subgaussian mean estimate obtained by testing the variational
formula with a linear function. This is the conditional pointwise estimate
used in (17), with effective parameter (K+1)/2 for the second rotated output. -/
theorem klDiv_mean_lower_of_subgaussian {n : ℕ} (K : ℝ) (P Q : Measure (Block n))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hK : 0 < K)
    (hQ : DirectionalSubgaussian K Q)
    (hmean : Integrable (fun x => x) P) (hKL : KL P Q ≠ ⊤) :
    ‖mean P‖ ^ 2 / (2 * K) ≤ KLReal P Q := by
  let t : Block n := K⁻¹ • mean P
  obtain ⟨h_exp, h_mgf⟩ := hQ t
  have h_var := klDiv_variational_lower_bound P Q (fun x => inner ℝ t x)
    hKL (hmean.const_inner t) h_exp
  have hlog : Real.log (∫ x, Real.exp (inner ℝ t x) ∂Q) ≤ K * ‖t‖ ^ 2 / 2 := by
    calc
      _ ≤ Real.log (Real.exp (K * ‖t‖ ^ 2 / 2)) :=
        Real.log_le_log (integral_exp_pos h_exp) h_mgf
      _ = _ := Real.log_exp _
  have h_int : (∫ x, inner ℝ t x ∂P) = ‖mean P‖ ^ 2 / K := by
    rw [integral_inner hmean]
    change inner ℝ (K⁻¹ • mean P) (mean P) = _
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have h_norm : K * ‖t‖ ^ 2 / 2 = ‖mean P‖ ^ 2 / (2 * K) := by
    simp only [t, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hK.le),
      mul_pow]
    field_simp
  unfold KLReal
  rw [h_int] at h_var
  rw [h_norm] at hlog
  linarith [show ‖mean P‖ ^ 2 / K = 2 * (‖mean P‖ ^ 2 / (2 * K)) by ring]

/-- Averaged conditional version of the subgaussian mean comparison.
For the kernel of the minus output given the plus output, and reference
the unconditional minus distribution, the right side is twice the
subgaussian parameter times mutual information. The left side is precisely
the squared conditional mean that appears in (17). -/
theorem conditionalMean_sq_le_klDiv {n : ℕ} {X : Type*} [MeasurableSpace X]
    (K : ℝ) (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X (Block n)) [IsMarkovKernel κ]
    (Q : Measure (Block n)) [IsProbabilityMeasure Q]
    (hK : 0 < K) (hQ : DirectionalSubgaussian K Q)
    (hmean : ∀ᵐ x ∂μ, Integrable (fun y => y) (κ x))
    (hKL : KL (μ.compProd κ) (μ.prod Q) ≠ ⊤) :
    (∫ x, ‖mean (κ x)‖ ^ 2 ∂μ) ≤
      2 * K * KLReal (μ.compProd κ) (μ.prod Q) := by
  let η : Kernel X (Block n) := Kernel.const X Q
  have hKL' : klDiv (μ.compProd κ) (μ.compProd η) ≠ ⊤ := by
    simpa [η, Measure.compProd_const] using hKL
  have hchain := klDiv_compProd_same_left_eq_lintegral κ η μ
  have hfinite : (∫⁻ x, klDiv (κ x) (η x) ∂μ) ≠ ⊤ := by rwa [← hchain]
  have hae : ∀ᵐ x ∂μ, klDiv (κ x) (η x) < ⊤ :=
    ae_lt_top (measurable_klDiv_kernel κ η) hfinite
  have h_int := integrable_klDiv_kernel_real κ η μ hKL'
  have hPoint : ∀ᵐ x ∂μ, ‖mean (κ x)‖ ^ 2 ≤ 2 * K * (klDiv (κ x) (η x)).toReal := by
    filter_upwards [hae, hmean] with x hx hm
    have h := klDiv_mean_lower_of_subgaussian K (κ x) Q hK hQ hm
      (show KL (κ x) Q ≠ ⊤ by simpa [η] using hx.ne)
    have h' := (div_le_iff₀ (show 0 < 2 * K by positivity)).mp h
    simpa [η, KLReal, mul_comm] using h'
  have hmeanS : StronglyMeasurable (fun x => mean (κ x)) := by
    unfold mean
    exact StronglyMeasurable.integral_kernel (κ := κ)
      (show StronglyMeasurable (fun y : Block n => y) from by fun_prop)
  have hMeas : AEStronglyMeasurable (fun x => ‖mean (κ x)‖ ^ 2) μ :=
    (hmeanS.norm.pow 2).aestronglyMeasurable
  have hIntR : Integrable (fun x => 2 * K * (klDiv (κ x) (η x)).toReal) μ :=
    h_int.const_mul _
  have hIntL : Integrable (fun x => ‖mean (κ x)‖ ^ 2) μ :=
    hIntR.mono_nonneg hMeas (ae_of_all _ (fun _ => by positivity)) hPoint
  calc
    _ ≤ ∫ x, 2 * K * (klDiv (κ x) (η x)).toReal ∂μ :=
      integral_mono_ae hIntL hIntR hPoint
    _ = _ := by
      rw [integral_const_mul, ← klDiv_compProd_same_left_eq_integral_real κ η μ hKL']
      simp [η, KLReal, Measure.compProd_const]

end GaussianZ.V11.RotationIdentity
