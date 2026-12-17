import GaussianZ.Analysis.OUResidualBoundary
import GaussianZ.RD.OriginalForward

/-!
# Finite-dimensional smooth Gaussian-mixture score

This file develops the joint (not coordinatewise-projected) vector Gaussian
mixture. The mixing law is arbitrary; positive Gaussian noise supplies the
smoothness. Integrability of the vector identity is the only moment premise.
Conditional absolute continuity is deliberately not inferred from it.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Euclidean-reference normalizer of an isotropic Gaussian with variance `v`. -/
def vectorGaussianNormalizer (v : ℝ≥0) : ℝ :=
  ((Real.sqrt (2 * Real.pi * (v : ℝ))) ^ (Module.finrank ℝ E))⁻¹

/-- Joint isotropic Gaussian density with mean `m`, not a product of
one-dimensional output marginals. -/
def vectorGaussianDensity (v : ℝ≥0) (m y : E) : ℝ :=
  vectorGaussianNormalizer (E := E) v *
    Real.exp (-(‖y - m‖ ^ 2) / (2 * (v : ℝ)))

lemma vectorGaussianNormalizer_pos {v : ℝ≥0} (hv : v ≠ 0) :
    0 < vectorGaussianNormalizer (E := E) v := by
  unfold vectorGaussianNormalizer
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  positivity

lemma vectorGaussianDensity_pos {v : ℝ≥0} (hv : v ≠ 0) (m y : E) :
    0 < vectorGaussianDensity v m y := by
  exact mul_pos (vectorGaussianNormalizer_pos (E := E) hv) (Real.exp_pos _)

lemma vectorGaussianDensity_nonneg (v : ℝ≥0) (m y : E) :
    0 ≤ vectorGaussianDensity v m y := by
  unfold vectorGaussianDensity vectorGaussianNormalizer
  positivity

lemma vectorGaussianDensity_le_normalizer {v : ℝ≥0} (hv : v ≠ 0) (m y : E) :
    vectorGaussianDensity v m y ≤ vectorGaussianNormalizer (E := E) v := by
  rw [vectorGaussianDensity]
  apply mul_le_of_le_one_right (vectorGaussianNormalizer_pos (E := E) hv).le
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

lemma measurable_vectorGaussianDensity (v : ℝ≥0) (m : E) :
    Measurable (vectorGaussianDensity v m) := by
  unfold vectorGaussianDensity
  fun_prop

lemma measurable_vectorGaussianDensity_left (v : ℝ≥0) (y : E) :
    Measurable (fun m : E ↦ vectorGaussianDensity v m y) := by
  unfold vectorGaussianDensity
  fun_prop

/-- The exact joint-Gaussian output derivative, represented in the dual by
`innerSL`. -/
lemma hasFDerivAt_vectorGaussianDensity {v : ℝ≥0} (hv : v ≠ 0) (m x : E) :
    HasFDerivAt (vectorGaussianDensity v m)
      (vectorGaussianDensity v m x •
        innerSL ℝ (((v : ℝ)⁻¹) • (m - x))) x := by
  have hvreal : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hsub : HasFDerivAt (fun y : E ↦ y - m) (ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id x).sub_const m
  have hq : HasFDerivAt (fun y : E ↦ -(‖y - m‖ ^ 2) / (2 * (v : ℝ)))
      (innerSL ℝ (((v : ℝ)⁻¹) • (m - x))) x := by
    have h := hsub.norm_sq.neg.mul_const (2 * (v : ℝ))⁻¹
    simp only [← div_eq_mul_inv] at h
    convert h using 1
    ext z
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
      innerSL_apply_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    rw [real_inner_comm]
    simp only [real_inner_smul_right]
    field_simp
    rw [real_inner_comm (m - x) z]
    simp only [inner_sub_left]
    ring
  have h := hq.exp.const_mul (vectorGaussianNormalizer (E := E) v)
  convert h using 1
  · rfl
  · ext z
    simp [vectorGaussianDensity, mul_assoc]

variable (μ : Measure E) [IsProbabilityMeasure μ]

/-- Joint output density of `a • H + √v • G`, with the full vector input
retained in the integral. -/
def vectorMixtureDensity (a : ℝ) (v : ℝ≥0) (y : E) : ℝ :=
  ∫ h, vectorGaussianDensity v (a • h) y ∂μ

/-- Unnormalised full-output Bayes first moment. -/
def vectorMixtureNumerator (a : ℝ) (v : ℝ≥0) (y : E) : E :=
  ∫ h, vectorGaussianDensity v (a • h) y • h ∂μ

/-- Full-output Bayes mean. The inverse acts by a real scalar on the vector. -/
def vectorMixturePosteriorMean (a : ℝ) (v : ℝ≥0) (y : E) : E :=
  (vectorMixtureDensity μ a v y)⁻¹ • vectorMixtureNumerator μ a v y

lemma integrable_vectorMixture_integrand (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : E) :
    Integrable (fun h ↦ vectorGaussianDensity v (a • h) y) μ := by
  apply Integrable.of_bound
    (((measurable_vectorGaussianDensity_left v y).comp
      (by fun_prop : Measurable (fun h : E ↦ a • h))).aestronglyMeasurable)
    (vectorGaussianNormalizer (E := E) v)
  filter_upwards with h
  change |vectorGaussianDensity v (a • h) y| ≤ _
  rw [abs_of_nonneg (vectorGaussianDensity_nonneg _ _ _)]
  exact vectorGaussianDensity_le_normalizer hv _ _

lemma integrable_vectorMixture_numerator_integrand (a : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (y : E) (hid : Integrable (fun h : E ↦ h) μ) :
    Integrable (fun h ↦ vectorGaussianDensity v (a • h) y • h) μ := by
  apply Integrable.mono' (hid.norm.const_mul (vectorGaussianNormalizer (E := E) v))
    ((((measurable_vectorGaussianDensity_left v y).comp
      (by fun_prop : Measurable (fun h : E ↦ a • h))).smul measurable_id).aestronglyMeasurable)
  filter_upwards with h
  change ‖vectorGaussianDensity v (a • h) y • h‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (vectorGaussianDensity_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_right
    (vectorGaussianDensity_le_normalizer hv _ _) (norm_nonneg _)

lemma vectorMixtureDensity_pos (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : E) :
    0 < vectorMixtureDensity μ a v y := by
  rw [vectorMixtureDensity, integral_pos_iff_support_of_nonneg
    (fun h ↦ (vectorGaussianDensity_pos hv _ _).le)
    (integrable_vectorMixture_integrand μ a hv y)]
  have hs : Function.support (fun h : E ↦ vectorGaussianDensity v (a • h) y) =
      Set.univ := by
    ext h
    simp [Function.support, (vectorGaussianDensity_pos hv _ _).ne']
  rw [hs]
  simp

/-- Differentiation under the full vector mixing integral. Only a first
Bochner moment is needed for the local domination bound. -/
lemma hasFDerivAt_vectorMixtureDensity (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hid : Integrable (fun h : E ↦ h) μ) (y : E) :
    HasFDerivAt (vectorMixtureDensity μ a v)
      (∫ h, vectorGaussianDensity v (a • h) y •
        innerSL ℝ (((v : ℝ)⁻¹) • (a • h - y)) ∂μ) y := by
  let C : ℝ := vectorGaussianNormalizer (E := E) v
  let B : E → ℝ := fun h ↦
    (v : ℝ)⁻¹ * (‖a‖ * ‖h‖ + ‖y‖ + 1) * C
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hC : 0 ≤ C := by exact (vectorGaussianNormalizer_pos (E := E) hv).le
  have hBint : Integrable B μ := by
    simpa only [B, Pi.add_apply, add_assoc] using
      (((hid.norm.const_mul ‖a‖).add
        (integrable_const (‖y‖ + 1))).const_mul (v : ℝ)⁻¹).mul_const C
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ)
    (F := fun x h ↦ vectorGaussianDensity v (a • h) x)
    (F' := fun x h ↦ vectorGaussianDensity v (a • h) x •
      innerSL ℝ (((v : ℝ)⁻¹) • (a • h - x)))
    (bound := B) (x₀ := y) (s := Metric.ball y 1)
    (Metric.ball_mem_nhds _ zero_lt_one)
    (Filter.Eventually.of_forall fun x ↦
      (((measurable_vectorGaussianDensity_left v x).comp
        (by fun_prop : Measurable (fun h : E ↦ a • h))).aestronglyMeasurable))
    (integrable_vectorMixture_integrand μ a hv y)
    (by
      have hg : Measurable (fun h : E ↦ vectorGaussianDensity v (a • h) y) :=
        (measurable_vectorGaussianDensity_left v y).comp (by fun_prop)
      have hi : Measurable (fun h : E ↦
          innerSL ℝ (((v : ℝ)⁻¹) • (a • h - y))) := by fun_prop
      exact (hg.smul hi).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun h x hx ↦ ?_)
    hBint (Filter.Eventually.of_forall fun h x _ ↦
      hasFDerivAt_vectorGaussianDensity hv (a • h) x)
  · exact hderiv
  · have hx_norm : ‖x‖ ≤ ‖y‖ + 1 := by
      have hx' : dist x y < 1 := by simpa [Metric.mem_ball, dist_comm] using hx
      calc
        ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_le_norm_sub_add x y
        _ ≤ 1 + ‖y‖ := by simpa [dist_eq_norm] using add_le_add_right hx'.le ‖y‖
        _ = ‖y‖ + 1 := by ring
    have hfactor : ‖a • h - x‖ ≤ ‖a‖ * ‖h‖ + ‖y‖ + 1 := by
      calc
        ‖a • h - x‖ ≤ ‖a • h‖ + ‖x‖ := norm_sub_le _ _
        _ = ‖a‖ * ‖h‖ + ‖x‖ := by rw [norm_smul]
        _ ≤ ‖a‖ * ‖h‖ + (‖y‖ + 1) := by gcongr
        _ = ‖a‖ * ‖h‖ + ‖y‖ + 1 := by ring
    have hp : ‖vectorGaussianDensity v (a • h) x •
        innerSL ℝ (((v : ℝ)⁻¹) • (a • h - x))‖ =
        (v : ℝ)⁻¹ * ‖a • h - x‖ * vectorGaussianDensity v (a • h) x := by
      rw [norm_smul, innerSL_apply_norm, norm_smul]
      simp only [Real.norm_eq_abs,
        abs_of_nonneg (vectorGaussianDensity_nonneg _ _ _),
        abs_of_pos (inv_pos.mpr hvpos)]
      ring
    rw [hp]
    dsimp [B]
    calc
      (v : ℝ)⁻¹ * ‖a • h - x‖ * vectorGaussianDensity v (a • h) x ≤
          (v : ℝ)⁻¹ * (‖a‖ * ‖h‖ + ‖y‖ + 1) *
            vectorGaussianDensity v (a • h) x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfactor (inv_nonneg.mpr hvpos.le))
          (vectorGaussianDensity_nonneg _ _ _)
      _ ≤ (v : ℝ)⁻¹ * (‖a‖ * ‖h‖ + ‖y‖ + 1) * C := by
        apply mul_le_mul_of_nonneg_left (vectorGaussianDensity_le_normalizer hv _ _)
        exact mul_nonneg (inv_nonneg.mpr hvpos.le) (by positivity)

/-- Vector representing the derivative of the unnormalised mixture density. -/
def vectorMixtureDerivativeVector (a : ℝ) (v : ℝ≥0) (y : E) : E :=
  (v : ℝ)⁻¹ • (a • vectorMixtureNumerator μ a v y -
    vectorMixtureDensity μ a v y • y)

/-- The dual-valued derivative integral is the dual of its full Bochner
first-moment expression. -/
lemma vectorMixtureDensity_deriv_dual (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hid : Integrable (fun h : E ↦ h) μ) (y : E) :
    (∫ h, vectorGaussianDensity v (a • h) y •
      innerSL ℝ (((v : ℝ)⁻¹) • (a • h - y)) ∂μ) =
      innerSL ℝ (vectorMixtureDerivativeVector μ a v y) := by
  have hg := integrable_vectorMixture_integrand μ a hv y
  have hn := integrable_vectorMixture_numerator_integrand μ a hv y hid
  let U : E → E := fun h ↦ vectorGaussianDensity v (a • h) y •
    ((v : ℝ)⁻¹ • (a • h - y))
  have hUeq : U = fun h ↦
      (a * (v : ℝ)⁻¹) • (vectorGaussianDensity v (a • h) y • h) -
        (v : ℝ)⁻¹ • (vectorGaussianDensity v (a • h) y • y) := by
    funext h
    dsimp [U]
    module
  have hn' : Integrable (fun h ↦ (a * (v : ℝ)⁻¹) •
      (vectorGaussianDensity v (a • h) y • h)) μ := hn.smul _
  have hg' : Integrable (fun h ↦ (v : ℝ)⁻¹ •
      (vectorGaussianDensity v (a • h) y • y)) μ := (hg.smul_const y).smul _
  have hU : Integrable U μ := by
    rw [hUeq]
    exact hn'.sub hg'
  have hUint : (∫ h, U h ∂μ) = vectorMixtureDerivativeVector μ a v y := by
    rw [hUeq]
    change (∫ h, (a * (v : ℝ)⁻¹) • (vectorGaussianDensity v (a • h) y • h) -
      (v : ℝ)⁻¹ • (vectorGaussianDensity v (a • h) y • y) ∂μ) = _
    rw [integral_sub hn' hg', integral_smul, integral_smul, integral_smul_const]
    unfold vectorMixtureDerivativeVector vectorMixtureNumerator vectorMixtureDensity
    module
  have hFU : (fun h ↦ vectorGaussianDensity v (a • h) y •
      innerSL ℝ (((v : ℝ)⁻¹) • (a • h - y))) =
      (fun h ↦ innerSL ℝ (U h)) := by
    funext h
    dsimp [U]
    simp only [map_smul]
  have hFint : Integrable (fun h ↦ vectorGaussianDensity v (a • h) y •
      innerSL ℝ (((v : ℝ)⁻¹) • (a • h - y))) μ := by
    rw [hFU]
    exact ContinuousLinearMap.integrable_comp (innerSL ℝ) hU
  apply ContinuousLinearMap.ext
  intro z
  rw [ContinuousLinearMap.integral_apply hFint]
  have heval : (fun h ↦ (vectorGaussianDensity v (a • h) y •
      innerSL ℝ (((v : ℝ)⁻¹) • (a • h - y))) z) =
      (fun h ↦ innerSL ℝ z (U h)) := by
    funext h
    dsimp [U]
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply,
      real_inner_smul_right, smul_eq_mul]
    rw [real_inner_comm z]
    simp only [real_inner_smul_right]
  rw [heval, (innerSL ℝ z).integral_comp_comm hU, hUint]
  exact real_inner_comm _ _

/-- The E-valued relative score, obtained from the Fréchet derivative by the
Fréchet--Riesz equivalence. -/
def vectorMixtureRelativeScore (a : ℝ) (v : ℝ≥0) (y : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    (fderiv ℝ (fun x ↦ Real.log (vectorMixtureDensity μ a v x)) y) + y

/-- Expanded Fréchet derivative of the joint mixture density. -/
lemma hasFDerivAt_vectorMixtureDensity_expanded (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hid : Integrable (fun h : E ↦ h) μ) (y : E) :
    HasFDerivAt (vectorMixtureDensity μ a v)
      (innerSL ℝ (vectorMixtureDerivativeVector μ a v y)) y := by
  rw [← vectorMixtureDensity_deriv_dual μ a hv hid y]
  exact hasFDerivAt_vectorMixtureDensity μ a hv hid y

@[simp] lemma toDual_symm_innerSL (x : E) :
    (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ x) = x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  simp only [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Exact smooth vector score in terms of the full-output Bayes posterior
mean. No smoothness or absolute continuity of the mixing law is assumed. -/
lemma vectorMixtureRelativeScore_eq (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hid : Integrable (fun h : E ↦ h) μ) (y : E) :
    vectorMixtureRelativeScore μ a v y =
      (a * (v : ℝ)⁻¹) • vectorMixturePosteriorMean μ a v y +
        (1 - (v : ℝ)⁻¹) • y := by
  have hd := hasFDerivAt_vectorMixtureDensity_expanded μ a hv hid y
  have hlog := hd.log (vectorMixtureDensity_pos μ a hv y).ne'
  have hfd : fderiv ℝ (fun x ↦ Real.log (vectorMixtureDensity μ a v x)) y =
      (vectorMixtureDensity μ a v y)⁻¹ •
        innerSL ℝ (vectorMixtureDerivativeVector μ a v y) := hlog.fderiv
  rw [vectorMixtureRelativeScore, hfd, map_smul, toDual_symm_innerSL]
  unfold vectorMixtureDerivativeVector vectorMixturePosteriorMean
  have hc : (vectorMixtureDensity μ a v y)⁻¹ *
      ((v : ℝ)⁻¹ * vectorMixtureDensity μ a v y) = (v : ℝ)⁻¹ := by
    calc
      _ = (vectorMixtureDensity μ a v y)⁻¹ * vectorMixtureDensity μ a v y *
          (v : ℝ)⁻¹ := by ring
      _ = _ := by rw [inv_mul_cancel₀ (vectorMixtureDensity_pos μ a hv y).ne', one_mul]
  simp only [smul_sub, smul_smul]
  rw [hc]
  module

/-- The repository's directional vector MGF premise gives a genuine first
Bochner moment, in every finite-dimensional real inner-product space. -/
lemma integrable_id_of_vector_hasSubgaussianMGF {K : ℝ}
    (h : HasSubgaussianMGF μ K) : Integrable (fun x : E ↦ x) μ := by
  let b := stdOrthonormalBasis ℝ E
  have hb (i) : Integrable (fun x : E ↦ inner ℝ (b i) x) μ := by
    have hpos : Integrable (fun x : E ↦ Real.exp (1 * inner ℝ (b i) x)) μ := by
      simpa using (h (b i)).1
    have hneg : Integrable (fun x : E ↦ Real.exp (-1 * inner ℝ (b i) x)) μ := by
      simpa using (h (-b i)).1
    have hm := integrable_pow_abs_of_integrable_exp_mul
      (μ := μ) (X := fun x : E ↦ inner ℝ (b i) x) (t := (1 : ℝ))
      (by norm_num) hpos hneg 1
    have hnorm : Integrable (fun x : E ↦ ‖inner ℝ (b i) x‖) μ := by
      simpa [Real.norm_eq_abs] using hm
    exact (integrable_norm_iff (by fun_prop)).mp hnorm
  have hrepr : Integrable (fun x : E ↦ b.repr x) μ := by
    apply Integrable.of_eval_piLp
    intro i
    simpa only [OrthonormalBasis.repr_apply_apply] using hb i
  have hback := ContinuousLinearMap.integrable_comp
    b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap hrepr
  simpa using hback

/-- The vector smooth-score theorem under the source's actual MGF interface. -/
lemma vectorMixtureRelativeScore_eq_of_mgf (a : ℝ) {v : ℝ≥0} {K : ℝ}
    (hv : v ≠ 0) (h : HasSubgaussianMGF μ K) (y : E) :
    vectorMixtureRelativeScore μ a v y =
      (a * (v : ℝ)⁻¹) • vectorMixturePosteriorMean μ a v y +
        (1 - (v : ℝ)⁻¹) • y :=
  vectorMixtureRelativeScore_eq μ a hv
    (integrable_id_of_vector_hasSubgaussianMGF μ h) y

/-- Scale of the half Hadamard rotation, kept separate from the scalar file. -/
def vectorHalfScale : ℝ := Real.sqrt (1 / 2)

/-- Noise variance of the half Hadamard rotation. -/
def vectorHalfVariance : ℝ≥0 := (1 / 2 : ℝ).toNNReal

lemma vectorHalfVariance_coe : (vectorHalfVariance : ℝ) = 1 / 2 := by
  rw [vectorHalfVariance, Real.coe_toNNReal]
  norm_num

lemma vectorHalfVariance_ne_zero : vectorHalfVariance ≠ 0 := by
  rw [← pos_iff_ne_zero, vectorHalfVariance]
  exact Real.toNNReal_pos.mpr (by norm_num)

/-- Full-output Bayes mean of the minus Hadamard coordinate. -/
def vectorHalfResidualMean (y : E) : E :=
  (2 * vectorHalfScale) •
    vectorMixturePosteriorMean μ vectorHalfScale vectorHalfVariance y - y

/-- At half rotation, the joint vector relative score is exactly the full
output Bayes mean of the residual coordinate. -/
lemma vectorMixtureRelativeScore_half_of_mgf {K : ℝ}
    (h : HasSubgaussianMGF μ K) (y : E) :
    vectorMixtureRelativeScore μ vectorHalfScale vectorHalfVariance y =
      vectorHalfResidualMean μ y := by
  rw [vectorMixtureRelativeScore_eq_of_mgf μ vectorHalfScale
    vectorHalfVariance_ne_zero h y]
  unfold vectorHalfResidualMean
  rw [vectorHalfVariance_coe]
  norm_num
  module

end
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.hasFDerivAt_vectorGaussianDensity
#print axioms GaussianZ.OUModel.hasFDerivAt_vectorMixtureDensity
#print axioms GaussianZ.OUModel.vectorMixtureDensity_deriv_dual
#print axioms GaussianZ.OUModel.vectorMixtureRelativeScore_eq
#print axioms GaussianZ.OUModel.integrable_id_of_vector_hasSubgaussianMGF
#print axioms GaussianZ.OUModel.vectorMixtureRelativeScore_eq_of_mgf
#print axioms GaussianZ.OUModel.vectorMixtureRelativeScore_half_of_mgf


namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Complex
open scoped ENNReal NNReal RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The explicit joint Gaussian density integrates to one with respect to
Euclidean volume. -/
lemma integral_vectorGaussianDensity {v : ℝ≥0} (hv : v ≠ 0) (m : E) :
    (∫ y, vectorGaussianDensity v m y ∂volume) = 1 := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  let b : ℝ := (2 * (v : ℝ))⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have hgauss := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) hb
  have hshift : (∫ y : E, Real.exp (-b * ‖y - m‖ ^ 2) ∂volume) =
      ∫ z : E, Real.exp (-b * ‖z‖ ^ 2) ∂volume := by
    simpa only [sub_eq_add_neg] using
      (integral_add_right_eq_self (fun z : E ↦ Real.exp (-b * ‖z‖ ^ 2)) (-m))
  change (∫ y : E, vectorGaussianNormalizer (E := E) v *
    Real.exp (-(‖y - m‖ ^ 2) / (2 * (v : ℝ))) ∂volume) = 1
  rw [integral_const_mul]
  have heq : (∫ y : E, Real.exp (-(‖y - m‖ ^ 2) / (2 * (v : ℝ))) ∂volume) =
      ∫ y : E, Real.exp (-b * ‖y - m‖ ^ 2) ∂volume := by
    congr with y
    dsimp [b]
    ring_nf
  rw [heq, hshift, hgauss]
  have hbase : Real.pi / b = 2 * Real.pi * (v : ℝ) := by
    dsimp [b]
    field_simp
  rw [hbase]
  rw [Real.rpow_div_two_eq_sqrt (Module.finrank ℝ E : ℝ)
    (by positivity : 0 ≤ 2 * Real.pi * (v : ℝ)), Real.rpow_natCast]
  rw [vectorGaussianNormalizer, inv_mul_cancel₀]
  positivity

lemma integrable_vectorGaussianDensity_volume {v : ℝ≥0} (hv : v ≠ 0) (m : E) :
    Integrable (vectorGaussianDensity v m) := by
  by_contra h
  have hone := integral_vectorGaussianDensity (E := E) hv m
  rw [integral_undef h] at hone
  norm_num at hone

/-- The explicit normalized joint-Gaussian probability measure. -/
def vectorGaussianMeasure (v : ℝ≥0) (m : E) : Measure E :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (vectorGaussianDensity v m y))

lemma vectorGaussianMeasure_isProbability {v : ℝ≥0} (hv : v ≠ 0) (m : E) :
    IsProbabilityMeasure (vectorGaussianMeasure v m) := by
  refine ⟨?_⟩
  rw [vectorGaussianMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_vectorGaussianDensity_volume hv m)
    (ae_of_all _ fun y ↦ vectorGaussianDensity_nonneg _ _ _),
    integral_vectorGaussianDensity hv m, ENNReal.ofReal_one]

instance (v : ℝ≥0) [NeZero v] (m : E) :
    IsProbabilityMeasure (vectorGaussianMeasure v m) :=
  vectorGaussianMeasure_isProbability (NeZero.ne v) m

end
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.integral_vectorGaussianDensity
#print axioms GaussianZ.OUModel.vectorGaussianMeasure_isProbability


namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Complex
open scoped ENNReal NNReal RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Characteristic function of the explicit normalized joint Gaussian. -/
lemma charFun_vectorGaussianMeasure {v : ℝ≥0} (hv : v ≠ 0) (m t : E) :
    charFun (vectorGaussianMeasure v m) t =
      Complex.exp ((inner ℝ m t : ℂ) * Complex.I -
        ((v : ℝ) * ‖t‖ ^ 2 / 2 : ℝ)) := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  let C : ℝ := vectorGaussianNormalizer (E := E) v
  let b : ℝ := (2 * (v : ℝ))⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have hnormal_real : C * (Real.pi / b) ^ (Module.finrank ℝ E / 2 : ℝ) = 1 := by
    have hbase : Real.pi / b = 2 * Real.pi * (v : ℝ) := by
      dsimp [b]
      field_simp
    rw [hbase, Real.rpow_div_two_eq_sqrt (Module.finrank ℝ E : ℝ)
      (by positivity : 0 ≤ 2 * Real.pi * (v : ℝ)), Real.rpow_natCast]
    dsimp [C, vectorGaussianNormalizer]
    exact inv_mul_cancel₀ (by positivity)
  have hnormal : (C : ℂ) *
      ((Real.pi : ℂ) / (b : ℂ)) ^ (Module.finrank ℝ E / 2 : ℂ) = 1 := by
    rw [show (Module.finrank ℝ E / 2 : ℂ) =
      ((Module.finrank ℝ E / 2 : ℝ) : ℂ) by push_cast; ring]
    rw [show (Real.pi : ℂ) / (b : ℂ) = ((Real.pi / b : ℝ) : ℂ) by norm_cast]
    rw [← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hb.le)]
    norm_cast
  have hfirst : charFun (vectorGaussianMeasure v m) t =
      (C : ℂ) * ∫ y : E, Complex.exp (-(b : ℂ) * ‖y - m‖ ^ 2 +
        Complex.I * (inner ℝ t y : ℂ)) ∂volume := by
    rw [charFun_apply, vectorGaussianMeasure,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_vectorGaussianDensity v m).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    calc
      _ = ∫ y : E, (C : ℂ) * Complex.exp (-(b : ℂ) * ‖y - m‖ ^ 2 +
          Complex.I * (inner ℝ t y : ℂ)) ∂volume := by
        congr with y
        rw [ENNReal.toReal_ofReal (vectorGaussianDensity_nonneg _ _ _),
          Complex.real_smul, vectorGaussianDensity]
        rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
        congr 1
        congr 1
        rw [real_inner_comm y t]
        push_cast
        dsimp [b, C]
        push_cast
        ring
      _ = _ := integral_const_mul _ _
  have hshift : (∫ y : E, Complex.exp (-(b : ℂ) * ‖y - m‖ ^ 2 +
        Complex.I * (inner ℝ t y : ℂ)) ∂volume) =
      ∫ z : E, Complex.exp (-(b : ℂ) * ‖z‖ ^ 2 +
        Complex.I * (inner ℝ t (z + m) : ℂ)) ∂volume := by
    simpa only [sub_eq_add_neg, neg_add_cancel_right] using
      (integral_add_right_eq_self (fun z : E ↦ Complex.exp (-(b : ℂ) * ‖z‖ ^ 2 +
        Complex.I * (inner ℝ t (z + m) : ℂ))) (-m))
  have hsplit : (∫ z : E, Complex.exp (-(b : ℂ) * ‖z‖ ^ 2 +
        Complex.I * (inner ℝ t (z + m) : ℂ)) ∂volume) =
      Complex.exp ((inner ℝ t m : ℂ) * Complex.I) *
        ∫ z : E, Complex.exp (-(b : ℂ) * ‖z‖ ^ 2 +
          Complex.I * (inner ℝ t z : ℂ)) ∂volume := by
    rw [← integral_const_mul]
    congr with z
    rw [← Complex.exp_add]
    congr 1
    rw [inner_add_right]
    push_cast
    ring
  have hgauss := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (V := E) (b := (b : ℂ)) (by exact_mod_cast hb) Complex.I t
  rw [hfirst, hshift, hsplit, hgauss]
  have hmean : (inner ℝ t m : ℂ) = (inner ℝ m t : ℂ) := by
    exact_mod_cast real_inner_comm m t
  rw [hmean]
  calc
    (C : ℂ) * (Complex.exp ((inner ℝ m t : ℂ) * Complex.I) *
        (((Real.pi : ℂ) / (b : ℂ)) ^ (Module.finrank ℝ E / 2 : ℂ) *
          Complex.exp (Complex.I ^ 2 * (‖t‖ : ℂ) ^ 2 / (4 * (b : ℂ))))) =
        ((C : ℂ) * ((Real.pi : ℂ) / (b : ℂ)) ^
          (Module.finrank ℝ E / 2 : ℂ)) *
          Complex.exp ((inner ℝ m t : ℂ) * Complex.I) *
          Complex.exp (Complex.I ^ 2 * (‖t‖ : ℂ) ^ 2 / (4 * (b : ℂ))) := by ring
    _ = Complex.exp ((inner ℝ m t : ℂ) * Complex.I) *
          Complex.exp (Complex.I ^ 2 * (‖t‖ : ℂ) ^ 2 / (4 * (b : ℂ))) := by
      rw [hnormal, one_mul]
    _ = _ := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [b]
      rw [Complex.I_sq]
      push_cast
      field_simp
      ring

/-- The explicit joint density is the law of `√v • G + m` for a genuine
standard Gaussian `G`; no Gaussian-law identity is postulated. -/
lemma vectorGaussianMeasure_eq_map_stdGaussian {v : ℝ≥0} (hv : v ≠ 0) (m : E) :
    vectorGaussianMeasure (E := E) v m =
      (stdGaussian E).map (fun g ↦ Real.sqrt (v : ℝ) • g + m) := by
  letI := vectorGaussianMeasure_isProbability (E := E) hv m
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_vectorGaussianMeasure hv]
  have hmap : (stdGaussian E).map (fun g ↦ Real.sqrt (v : ℝ) • g + m) =
      ((stdGaussian E).map (Real.sqrt (v : ℝ) • ·)).map (· + m) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hmap, charFun_map_add_const, charFun_map_smul, charFun_stdGaussian]
  rw [← Complex.exp_add]
  congr 1
  have hs : ‖Real.sqrt (v : ℝ) • t‖ ^ 2 = (v : ℝ) * ‖t‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (NNReal.zero_le_coe)]
  have hsC : ((‖Real.sqrt (v : ℝ) • t‖ ^ 2 : ℝ) : ℂ) =
      (((v : ℝ) * ‖t‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast hs
  push_cast at hsC ⊢
  rw [hsC]
  ring

lemma stdGaussian_eq_vectorGaussianMeasure :
    stdGaussian E = vectorGaussianMeasure (E := E) 1 0 := by
  rw [vectorGaussianMeasure_eq_map_stdGaussian one_ne_zero]
  simp

end
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.charFun_vectorGaussianMeasure
#print axioms GaussianZ.OUModel.vectorGaussianMeasure_eq_map_stdGaussian
#print axioms GaussianZ.OUModel.stdGaussian_eq_vectorGaussianMeasure


namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (μ : Measure E) [IsProbabilityMeasure μ]

/-- Physical output law of the joint Gaussian mixture. -/
def vectorMixtureLaw (a : ℝ) (v : ℝ≥0) : Measure E :=
  (μ.prod (stdGaussian E)).map (fun p ↦ a • p.1 + Real.sqrt (v : ℝ) • p.2)

/-- Physical joint law with output first and original vector input second. -/
def vectorInputOutputLaw (a : ℝ) (v : ℝ≥0) : Measure (E × E) :=
  (μ.prod (stdGaussian E)).map
    (fun p ↦ (a • p.1 + Real.sqrt (v : ℝ) • p.2, p.1))

instance vectorMixtureLaw_isProbability (a : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (vectorMixtureLaw μ a v) := by
  unfold vectorMixtureLaw
  infer_instance

instance vectorInputOutputLaw_isProbability (a : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (vectorInputOutputLaw μ a v) := by
  unfold vectorInputOutputLaw
  infer_instance

lemma map_affine_stdGaussian_vector (a : ℝ) (v : ℝ≥0) [NeZero v] (h : E) :
    (stdGaussian E).map (fun g ↦ a • h + Real.sqrt (v : ℝ) • g) =
      vectorGaussianMeasure v (a • h) := by
  rw [vectorGaussianMeasure_eq_map_stdGaussian (NeZero.ne v)]
  congr 1
  funext g
  rw [add_comm]

lemma measurable_vectorGaussianDensity_outputInput (a : ℝ) (v : ℝ≥0) :
    Measurable (fun p : E × E ↦ vectorGaussianDensity v (a • p.2) p.1) := by
  unfold vectorGaussianDensity
  fun_prop

lemma measurable_vectorMixtureDensity (a : ℝ) (v : ℝ≥0) :
    Measurable (vectorMixtureDensity μ a v) := by
  unfold vectorMixtureDensity
  apply StronglyMeasurable.measurable
  exact (measurable_vectorGaussianDensity_outputInput a v).stronglyMeasurable.integral_prod_right'
    (ν := μ)

/-- The explicit joint density is the actual density of the output law. -/
lemma vectorMixtureLaw_eq_withDensity (a : ℝ) {v : ℝ≥0} [NeZero v] :
    vectorMixtureLaw μ a v = volume.withDensity
      (fun y ↦ ENNReal.ofReal (vectorMixtureDensity μ a v y)) := by
  have hmap : Measurable (fun p : E × E ↦
      a • p.1 + Real.sqrt (v : ℝ) • p.2) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  unfold vectorMixtureLaw
  rw [lintegral_map hf hmap]
  rw [lintegral_prod (fun p : E × E ↦ f (a • p.1 + Real.sqrt (v : ℝ) • p.2))
    (hf.comp hmap).aemeasurable]
  calc
    (∫⁻ h, ∫⁻ g, f (a • h + Real.sqrt (v : ℝ) • g) ∂stdGaussian E ∂μ) =
        ∫⁻ h, ∫⁻ y, f y ∂vectorGaussianMeasure v (a • h) ∂μ := by
      congr with h
      rw [← map_affine_stdGaussian_vector a v h]
      exact (lintegral_map hf (by fun_prop)).symm
    _ = ∫⁻ h, ∫⁻ y, (ENNReal.ofReal (vectorGaussianDensity v (a • h) y)) * f y
        ∂volume ∂μ := by
      congr with h
      unfold vectorGaussianMeasure
      exact lintegral_withDensity_eq_lintegral_mul _
        (measurable_vectorGaussianDensity v (a • h)).ennreal_ofReal hf
    _ = ∫⁻ y, ∫⁻ h, (ENNReal.ofReal (vectorGaussianDensity v (a • h) y)) * f y
        ∂μ ∂volume := by
      have hq : Measurable (fun p : E × E ↦
          ENNReal.ofReal (vectorGaussianDensity v (a • p.1) p.2)) :=
        ((measurable_vectorGaussianDensity_outputInput a v).comp
          (by fun_prop : Measurable (fun p : E × E ↦ (p.2, p.1)))).ennreal_ofReal
      have hqf : AEMeasurable (fun p : E × E ↦
          ENNReal.ofReal (vectorGaussianDensity v (a • p.1) p.2) * f p.2)
          (μ.prod volume) :=
        (hq.mul (hf.comp measurable_snd)).aemeasurable
      rw [← lintegral_prod _ hqf]
      exact lintegral_prod_symm _ hqf
    _ = ∫⁻ y, (ENNReal.ofReal (vectorMixtureDensity μ a v y)) * f y ∂volume := by
      congr with y
      have hq : Measurable (fun h : E ↦
          ENNReal.ofReal (vectorGaussianDensity v (a • h) y)) :=
        ((measurable_vectorGaussianDensity_left v y).comp
          (by fun_prop : Measurable (fun h : E ↦ a • h))).ennreal_ofReal
      rw [vectorMixtureDensity, ofReal_integral_eq_lintegral_ofReal
        (integrable_vectorMixture_integrand μ a (NeZero.ne v) y)
        (Filter.Eventually.of_forall fun h ↦ vectorGaussianDensity_nonneg _ _ _),
        lintegral_mul_const _ hq]
    _ = ∫⁻ y, f y ∂volume.withDensity
        (fun y ↦ ENNReal.ofReal (vectorMixtureDensity μ a v y)) := by
      symm
      exact lintegral_withDensity_eq_lintegral_mul _
        (measurable_vectorMixtureDensity μ a v).ennreal_ofReal hf

/-- Joint output/input density with respect to `volume.prod μ`. -/
lemma vectorInputOutputLaw_eq_withDensity (a : ℝ) {v : ℝ≥0} [NeZero v] :
    vectorInputOutputLaw μ a v = (volume.prod μ).withDensity
      (fun p ↦ ENNReal.ofReal (vectorGaussianDensity v (a • p.2) p.1)) := by
  have hmap : Measurable (fun p : E × E ↦
      (a • p.1 + Real.sqrt (v : ℝ) • p.2, p.1)) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  unfold vectorInputOutputLaw
  rw [lintegral_map hf hmap]
  rw [lintegral_prod (fun p : E × E ↦
    f (a • p.1 + Real.sqrt (v : ℝ) • p.2, p.1)) (hf.comp hmap).aemeasurable]
  calc
    (∫⁻ h, ∫⁻ g, f (a • h + Real.sqrt (v : ℝ) • g, h) ∂stdGaussian E ∂μ) =
        ∫⁻ h, ∫⁻ y, f (y, h) ∂vectorGaussianMeasure v (a • h) ∂μ := by
      congr with h
      rw [← map_affine_stdGaussian_vector a v h]
      have hfh : Measurable (fun y : E ↦ f (y, h)) := by fun_prop
      exact (lintegral_map hfh (by fun_prop)).symm
    _ = ∫⁻ h, ∫⁻ y, (ENNReal.ofReal (vectorGaussianDensity v (a • h) y)) * f (y, h)
        ∂volume ∂μ := by
      congr with h
      unfold vectorGaussianMeasure
      exact lintegral_withDensity_eq_lintegral_mul _
        (measurable_vectorGaussianDensity v (a • h)).ennreal_ofReal (by fun_prop)
    _ = ∫⁻ p, (ENNReal.ofReal (vectorGaussianDensity v (a • p.2) p.1)) * f p
        ∂volume.prod μ := by
      have hq : Measurable (fun p : E × E ↦
          ENNReal.ofReal (vectorGaussianDensity v (a • p.2) p.1)) :=
        (measurable_vectorGaussianDensity_outputInput a v).ennreal_ofReal
      exact (lintegral_prod_symm _ (hq.mul hf).aemeasurable).symm
    _ = ∫⁻ p, f p ∂(volume.prod μ).withDensity
        (fun p ↦ ENNReal.ofReal (vectorGaussianDensity v (a • p.2) p.1)) := by
      symm
      exact lintegral_withDensity_eq_lintegral_mul _
        (measurable_vectorGaussianDensity_outputInput a v).ennreal_ofReal hf

lemma vectorInputOutputLaw_fst (a : ℝ) (v : ℝ≥0) :
    (vectorInputOutputLaw μ a v).fst = vectorMixtureLaw μ a v := by
  unfold Measure.fst vectorInputOutputLaw vectorMixtureLaw
  rw [Measure.map_map measurable_fst (by fun_prop)]
  rfl

end
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.vectorMixtureLaw_eq_withDensity
#print axioms GaussianZ.OUModel.vectorInputOutputLaw_eq_withDensity


namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (μ : Measure E) [IsProbabilityMeasure μ]

/-- Normalized full-output Bayes density of the original vector input. -/
def vectorMixturePosteriorDensity (a : ℝ) (v : ℝ≥0) (y h : E) : ℝ≥0∞ :=
  ENNReal.ofReal (vectorGaussianDensity v (a • h) y / vectorMixtureDensity μ a v y)

lemma measurable_vectorMixturePosteriorDensity (a : ℝ) (v : ℝ≥0) :
    Measurable (Function.uncurry (vectorMixturePosteriorDensity μ a v)) := by
  apply Measurable.ennreal_ofReal
  exact (measurable_vectorGaussianDensity_outputInput a v).div
    ((measurable_vectorMixtureDensity μ a v).comp measurable_fst)

/-- Normalized Bayes kernel for the original vector input given the whole
output vector. -/
def vectorMixturePosteriorKernel (a : ℝ) (v : ℝ≥0) : Kernel E E :=
  Kernel.withDensity (Kernel.const E μ) (vectorMixturePosteriorDensity μ a v)

lemma vectorMixturePosteriorKernel_apply (a : ℝ) (v : ℝ≥0) (y : E) :
    vectorMixturePosteriorKernel μ a v y = μ.withDensity
      (fun h ↦ ENNReal.ofReal (vectorGaussianDensity v (a • h) y /
        vectorMixtureDensity μ a v y)) := by
  rw [vectorMixturePosteriorKernel, Kernel.withDensity_apply _
    (measurable_vectorMixturePosteriorDensity μ a v), Kernel.const_apply]
  rfl

lemma vectorMixturePosteriorKernel_isMarkov (a : ℝ) {v : ℝ≥0} [NeZero v] :
    IsMarkovKernel (vectorMixturePosteriorKernel μ a v) := by
  refine ⟨fun y ↦ ⟨?_⟩⟩
  rw [vectorMixturePosteriorKernel_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hp := vectorMixtureDensity_pos μ a (NeZero.ne v) y
  have hint : Integrable (fun h ↦ vectorGaussianDensity v (a • h) y /
      vectorMixtureDensity μ a v y) μ :=
    (integrable_vectorMixture_integrand μ a (NeZero.ne v) y).div_const _
  have hnn : 0 ≤ᵐ[μ] (fun h ↦ vectorGaussianDensity v (a • h) y /
      vectorMixtureDensity μ a v y) := Filter.Eventually.of_forall fun h ↦
    div_nonneg (vectorGaussianDensity_nonneg _ _ _) hp.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div]
  change ENNReal.ofReal (vectorMixtureDensity μ a v y /
    vectorMixtureDensity μ a v y) = 1
  rw [div_self hp.ne', ENNReal.ofReal_one]

lemma integrable_id_vectorMixturePosteriorKernel (a : ℝ) {v : ℝ≥0} [NeZero v]
    (hid : Integrable (fun h : E ↦ h) μ) (y : E) :
    Integrable (fun h : E ↦ h) (vectorMixturePosteriorKernel μ a v y) := by
  have hm : Measurable (fun h : E ↦ ENNReal.ofReal
      (vectorGaussianDensity v (a • h) y / vectorMixtureDensity μ a v y)) := by
    apply Measurable.ennreal_ofReal
    exact ((measurable_vectorGaussianDensity_left v y).comp
      (by fun_prop : Measurable (fun h : E ↦ a • h))).div_const _
  rw [vectorMixturePosteriorKernel_apply, integrable_withDensity_iff_integrable_smul'
    hm (Filter.Eventually.of_forall fun h ↦ ENNReal.ofReal_lt_top)]
  have hn := (integrable_vectorMixture_numerator_integrand μ a (NeZero.ne v) y hid).smul
    (vectorMixtureDensity μ a v y)⁻¹
  refine (integrable_congr (Filter.Eventually.of_forall fun h ↦ ?_)).2 hn
  rw [ENNReal.toReal_ofReal (div_nonneg (vectorGaussianDensity_nonneg _ _ _)
    (vectorMixtureDensity_pos μ a (NeZero.ne v) y).le)]
  change (vectorGaussianDensity v (a • h) y / vectorMixtureDensity μ a v y) • h =
    (vectorMixtureDensity μ a v y)⁻¹ • (vectorGaussianDensity v (a • h) y • h)
  module

@[simp] lemma integral_id_vectorMixturePosteriorKernel (a : ℝ) {v : ℝ≥0} [NeZero v]
    (y : E) :
    (∫ h, h ∂vectorMixturePosteriorKernel μ a v y) =
      vectorMixturePosteriorMean μ a v y := by
  have hm : Measurable (fun h : E ↦ ENNReal.ofReal
      (vectorGaussianDensity v (a • h) y / vectorMixtureDensity μ a v y)) := by
    apply Measurable.ennreal_ofReal
    exact ((measurable_vectorGaussianDensity_left v y).comp
      (by fun_prop : Measurable (fun h : E ↦ a • h))).div_const _
  rw [vectorMixturePosteriorKernel_apply,
    integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun h ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun h ↦ (ENNReal.ofReal (vectorGaussianDensity v (a • h) y /
      vectorMixtureDensity μ a v y)).toReal • h) =
      (fun h ↦ (vectorMixtureDensity μ a v y)⁻¹ •
        (vectorGaussianDensity v (a • h) y • h)) := by
    funext h
    rw [ENNReal.toReal_ofReal (div_nonneg (vectorGaussianDensity_nonneg _ _ _)
      (vectorMixtureDensity_pos μ a (NeZero.ne v) y).le)]
    module
  rw [heq, integral_smul]
  rfl

/-- The normalized Bayes kernel genuinely disintegrates the physical joint
vector output/input law. -/
lemma vectorInputOutputLaw_eq_compProd_posterior (a : ℝ) {v : ℝ≥0} [NeZero v] :
    vectorInputOutputLaw μ a v = (vectorInputOutputLaw μ a v).fst ⊗ₘ
      vectorMixturePosteriorKernel μ a v := by
  letI := vectorMixturePosteriorKernel_isMarkov μ a (v := v)
  rw [vectorInputOutputLaw_fst, vectorMixtureLaw_eq_withDensity μ a,
    vectorInputOutputLaw_eq_withDensity μ a]
  unfold vectorMixturePosteriorKernel
  letI : IsSFiniteKernel ((Kernel.const E μ).withDensity
      (vectorMixturePosteriorDensity μ a v)) :=
    Kernel.IsSFiniteKernel.withDensity _ (fun _ _ ↦ ENNReal.ofReal_ne_top)
  rw [Measure.withDensity_compProd_withDensity
    (measurable_vectorMixtureDensity μ a v).ennreal_ofReal
    (measurable_vectorMixturePosteriorDensity μ a v), Measure.compProd_const]
  congr 1
  funext p
  have hp := vectorMixtureDensity_pos μ a (NeZero.ne v) p.1
  change ENNReal.ofReal (vectorGaussianDensity v (a • p.2) p.1) =
    ENNReal.ofReal (vectorMixtureDensity μ a v p.1) *
      ENNReal.ofReal (vectorGaussianDensity v (a • p.2) p.1 /
        vectorMixtureDensity μ a v p.1)
  rw [← ENNReal.ofReal_mul hp.le]
  congr 1
  field_simp

lemma vectorMixturePosteriorKernel_eq_condKernel (a : ℝ) {v : ℝ≥0} [NeZero v] :
    ∀ᵐ y ∂(vectorInputOutputLaw μ a v).fst,
      vectorMixturePosteriorKernel μ a v y =
        (vectorInputOutputLaw μ a v).condKernel y := by
  letI := vectorMixturePosteriorKernel_isMarkov μ a (v := v)
  exact eq_condKernel_of_measure_eq_compProd _
    (vectorInputOutputLaw_eq_compProd_posterior μ a)

lemma integral_id_condKernel_vectorInputOutputLaw (a : ℝ) {v : ℝ≥0} [NeZero v] :
    ∀ᵐ y ∂(vectorInputOutputLaw μ a v).fst,
      (∫ h, h ∂(vectorInputOutputLaw μ a v).condKernel y) =
        vectorMixturePosteriorMean μ a v y := by
  filter_upwards [vectorMixturePosteriorKernel_eq_condKernel μ a (v := v)] with y hy
  rw [← hy, integral_id_vectorMixturePosteriorKernel]

lemma integrable_id_condKernel_vectorInputOutputLaw (a : ℝ) {v : ℝ≥0} [NeZero v]
    (hid : Integrable (fun h : E ↦ h) μ) :
    ∀ᵐ y ∂(vectorInputOutputLaw μ a v).fst,
      Integrable (fun h : E ↦ h) ((vectorInputOutputLaw μ a v).condKernel y) := by
  filter_upwards [vectorMixturePosteriorKernel_eq_condKernel μ a (v := v)] with y hy
  rw [← hy]
  exact integrable_id_vectorMixturePosteriorKernel μ a (v := v) hid y

end
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.vectorInputOutputLaw_eq_compProd_posterior
#print axioms GaussianZ.OUModel.integral_id_vectorMixturePosteriorKernel
#print axioms GaussianZ.OUModel.integral_id_condKernel_vectorInputOutputLaw


namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Transport a composition-product by an output-dependent map of its second
coordinate. -/
lemma vector_map_section_compProd {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (η : Measure α) [SFinite η] (κ : Kernel α β) [IsMarkovKernel κ]
    (f : α × β → γ) (hf : Measurable f) :
    (η ⊗ₘ κ).map (fun p ↦ (p.1, f p)) =
      η ⊗ₘ ((Kernel.id ×ₖ κ).map f) := by
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  have hmap : Measurable (fun p : α × β ↦ (p.1, f p)) := by fun_prop
  rw [lintegral_map hg hmap,
    Measure.lintegral_compProd (f := fun p : α × β ↦ g (p.1, f p)) (hg.comp hmap),
    Measure.lintegral_compProd hg]
  congr with y
  rw [Kernel.lintegral_map _ hf y (by fun_prop),
    Kernel.lintegral_id_prod (by fun_prop) κ y]

/-- Residual coordinate in a vector rotated pair. -/
def vectorResidualFunction (a : ℝ) (p : E × E) : E := (2 * a) • p.2 - p.1

/-- Output-preserving residual transport. -/
def vectorResidualMap (a : ℝ) (p : E × E) : E × E :=
  (p.1, vectorResidualFunction (E := E) a p)

lemma measurable_vectorResidualFunction (a : ℝ) :
    Measurable (vectorResidualFunction (E := E) a) := by
  unfold vectorResidualFunction
  fun_prop

lemma measurable_vectorResidualMap (a : ℝ) :
    Measurable (vectorResidualMap (E := E) a) := by
  unfold vectorResidualMap vectorResidualFunction
  fun_prop

/-- Full-output Bayes kernel of the residual coordinate. -/
def vectorResidualPosteriorKernel (μ : Measure E) [IsProbabilityMeasure μ]
    (a : ℝ) (v : ℝ≥0) : Kernel E E :=
  (Kernel.id ×ₖ vectorMixturePosteriorKernel μ a v).map
    (vectorResidualFunction (E := E) a)

lemma vectorResidualPosteriorKernel_isMarkov (μ : Measure E) [IsProbabilityMeasure μ]
    (a : ℝ) {v : ℝ≥0} [NeZero v] :
    IsMarkovKernel (vectorResidualPosteriorKernel μ a v) := by
  letI := vectorMixturePosteriorKernel_isMarkov μ a (v := v)
  unfold vectorResidualPosteriorKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_vectorResidualFunction (E := E) a)

lemma vectorHalfVariance_sqrt : Real.sqrt (vectorHalfVariance : ℝ) = vectorHalfScale := by
  rw [vectorHalfVariance_coe]
  rfl

lemma vectorMixtureLaw_half_eq_ouLaw (μ : Measure E) [IsProbabilityMeasure μ] :
    vectorMixtureLaw μ vectorHalfScale vectorHalfVariance = ouLaw μ (1 / 2) := by
  unfold vectorMixtureLaw ouLaw
  congr 1
  funext p
  simp only [ouMap, vectorHalfVariance_sqrt, vectorHalfScale]
  norm_num

/-- The Hadamard pair is the residual transport of the physical vector
output/input law. -/
lemma rotatedPairLaw_eq_map_vectorInputOutputLaw (μ : Measure E) [IsProbabilityMeasure μ] :
    rotatedPairLaw μ = (vectorInputOutputLaw μ vectorHalfScale vectorHalfVariance).map
      (vectorResidualMap vectorHalfScale) := by
  unfold rotatedPairLaw vectorInputOutputLaw
  rw [Measure.map_map (measurable_vectorResidualMap vectorHalfScale) (by fun_prop)]
  congr 1
  funext p
  apply Prod.ext
  · simp [vectorResidualMap, hadamardPair, vectorHalfVariance_sqrt,
      vectorHalfScale, smul_add]
  · simp [vectorResidualMap, vectorResidualFunction, hadamardPair,
      vectorHalfVariance_sqrt, vectorHalfScale]
    module

/-- Exact disintegration of the vector Hadamard pair by the normalized
residual Bayes kernel. -/
lemma rotatedPairLaw_eq_compProd_vectorResidualPosterior
    (μ : Measure E) [IsProbabilityMeasure μ] :
    rotatedPairLaw μ = (rotatedPairLaw μ).fst ⊗ₘ
      vectorResidualPosteriorKernel μ vectorHalfScale vectorHalfVariance := by
  letI : NeZero vectorHalfVariance := ⟨vectorHalfVariance_ne_zero⟩
  letI := vectorMixturePosteriorKernel_isMarkov μ vectorHalfScale
    (v := vectorHalfVariance)
  rw [rotatedPairLaw_fst]
  calc
    rotatedPairLaw μ = (vectorInputOutputLaw μ vectorHalfScale vectorHalfVariance).map
        (vectorResidualMap vectorHalfScale) := rotatedPairLaw_eq_map_vectorInputOutputLaw μ
    _ = ((vectorInputOutputLaw μ vectorHalfScale vectorHalfVariance).fst ⊗ₘ
        vectorMixturePosteriorKernel μ vectorHalfScale vectorHalfVariance).map
        (vectorResidualMap vectorHalfScale) := by
      rw [← vectorInputOutputLaw_eq_compProd_posterior μ vectorHalfScale]
    _ = (vectorInputOutputLaw μ vectorHalfScale vectorHalfVariance).fst ⊗ₘ
        vectorResidualPosteriorKernel μ vectorHalfScale vectorHalfVariance := by
      unfold vectorResidualMap vectorResidualPosteriorKernel
      exact vector_map_section_compProd _ _ _ (measurable_vectorResidualFunction vectorHalfScale)
    _ = ouLaw μ (1 / 2) ⊗ₘ
        vectorResidualPosteriorKernel μ vectorHalfScale vectorHalfVariance := by
      rw [vectorInputOutputLaw_fst, vectorMixtureLaw_half_eq_ouLaw]

lemma vectorResidualPosteriorKernel_eq_condKernel
    (μ : Measure E) [IsProbabilityMeasure μ] :
    ∀ᵐ y ∂(rotatedPairLaw μ).fst,
      vectorResidualPosteriorKernel μ vectorHalfScale vectorHalfVariance y =
        (rotatedPairLaw μ).condKernel y := by
  letI : NeZero vectorHalfVariance := ⟨vectorHalfVariance_ne_zero⟩
  letI := vectorResidualPosteriorKernel_isMarkov μ vectorHalfScale
    (v := vectorHalfVariance)
  exact eq_condKernel_of_measure_eq_compProd _
    (rotatedPairLaw_eq_compProd_vectorResidualPosterior μ)

variable (μ : Measure E) [IsProbabilityMeasure μ]

lemma integrable_vectorResidual_posterior (a : ℝ) {v : ℝ≥0} [NeZero v]
    (hid : Integrable (fun h : E ↦ h) μ) (y : E) :
    Integrable (fun r : E ↦ r) (vectorResidualPosteriorKernel μ a v y) := by
  letI := vectorMixturePosteriorKernel_isMarkov μ a (v := v)
  have hp := integrable_id_vectorMixturePosteriorKernel μ a (v := v) hid y
  have hprod : Integrable (vectorResidualFunction a)
      ((Measure.dirac y).prod (vectorMixturePosteriorKernel μ a v y)) := by
    have hfst : Integrable (fun p : E × E ↦ p.1)
        ((Measure.dirac y).prod (vectorMixturePosteriorKernel μ a v y)) :=
      (integrable_dirac (by simp : ‖(id : E → E) y‖ₑ < ∞)).comp_fst _
    have hsnd : Integrable (fun p : E × E ↦ p.2)
        ((Measure.dirac y).prod (vectorMixturePosteriorKernel μ a v y)) :=
      hp.comp_snd _
    have heq : vectorResidualFunction a =
        (fun p : E × E ↦ (2 * a) • p.2) - (fun p ↦ p.1) := by
      funext p
      rfl
    rw [heq]
    exact (hsnd.smul (2 * a)).sub hfst
  rw [vectorResidualPosteriorKernel, Kernel.map_apply _ (measurable_vectorResidualFunction a),
    Kernel.prod_apply, Kernel.id_apply]
  exact (integrable_map_measure (f := vectorResidualFunction a) (g := fun r : E ↦ r)
    (by fun_prop) (measurable_vectorResidualFunction a).aemeasurable).2 (by
      simpa only [Function.comp_def] using hprod)

lemma integral_id_vectorResidualPosteriorKernel (a : ℝ) {v : ℝ≥0} [NeZero v]
    (hid : Integrable (fun h : E ↦ h) μ) (y : E) :
    (∫ r, r ∂vectorResidualPosteriorKernel μ a v y) =
      (2 * a) • vectorMixturePosteriorMean μ a v y - y := by
  letI := vectorMixturePosteriorKernel_isMarkov μ a (v := v)
  have hp := integrable_id_vectorMixturePosteriorKernel μ a (v := v) hid y
  have hprod : Integrable (vectorResidualFunction a)
      ((Measure.dirac y).prod (vectorMixturePosteriorKernel μ a v y)) := by
    have hfst : Integrable (fun p : E × E ↦ p.1)
        ((Measure.dirac y).prod (vectorMixturePosteriorKernel μ a v y)) :=
      (integrable_dirac (by simp : ‖(id : E → E) y‖ₑ < ∞)).comp_fst _
    have hsnd : Integrable (fun p : E × E ↦ p.2)
        ((Measure.dirac y).prod (vectorMixturePosteriorKernel μ a v y)) :=
      hp.comp_snd _
    have heq : vectorResidualFunction a =
        (fun p : E × E ↦ (2 * a) • p.2) - (fun p ↦ p.1) := by
      funext p
      rfl
    rw [heq]
    exact (hsnd.smul (2 * a)).sub hfst
  rw [vectorResidualPosteriorKernel, Kernel.map_apply _ (measurable_vectorResidualFunction a),
    integral_map (measurable_vectorResidualFunction a).aemeasurable (by fun_prop),
    Kernel.prod_apply, Kernel.id_apply, integral_prod _ hprod, integral_dirac]
  have hi : Integrable (fun h : E ↦ (2 * a) • h) (vectorMixturePosteriorKernel μ a v y) :=
    hp.smul _
  change (∫ h, (2 * a) • h - y ∂vectorMixturePosteriorKernel μ a v y) =
    (2 * a) • vectorMixturePosteriorMean μ a v y - y
  rw [integral_sub hi (integrable_const _), integral_smul, integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, sub_eq_add_neg]
  rw [integral_id_vectorMixturePosteriorKernel]

/-- The actual vector regular-conditional residual mean is the full-output
Bayes ratio almost surely, with first-moment integrability on the same fibers. -/
lemma vector_rotationMean_eq_halfResidualMean (hid : Integrable (fun h : E ↦ h) μ) :
    ∀ᵐ y ∂(rotatedPairLaw μ).fst,
      rotationMean μ y = vectorHalfResidualMean μ y := by
  letI : NeZero vectorHalfVariance := ⟨vectorHalfVariance_ne_zero⟩
  filter_upwards [vectorResidualPosteriorKernel_eq_condKernel μ] with y hy
  unfold rotationMean
  rw [← hy, integral_id_vectorResidualPosteriorKernel μ vectorHalfScale hid y]
  rfl

/-- **Full finite-dimensional vector rotated-score identity.** -/
lemma vector_rotationMean_eq_mixtureRelativeScore_of_mgf {K : ℝ}
    (h : HasSubgaussianMGF μ K) :
    ∀ᵐ y ∂ouLaw μ (1 / 2),
      rotationMean μ y =
        vectorMixtureRelativeScore μ vectorHalfScale vectorHalfVariance y := by
  rw [← rotatedPairLaw_fst]
  have hid := integrable_id_of_vector_hasSubgaussianMGF μ h
  filter_upwards [vector_rotationMean_eq_halfResidualMean μ hid] with y hy
  rw [hy, vectorMixtureRelativeScore_half_of_mgf μ h]

lemma vector_integrable_id_condKernel_rotatedPairLaw_of_mgf {K : ℝ}
    (h : HasSubgaussianMGF μ K) :
    ∀ᵐ y ∂(rotatedPairLaw μ).fst,
      Integrable (fun r : E ↦ r) ((rotatedPairLaw μ).condKernel y) := by
  letI : NeZero vectorHalfVariance := ⟨vectorHalfVariance_ne_zero⟩
  have hid := integrable_id_of_vector_hasSubgaussianMGF μ h
  filter_upwards [vectorResidualPosteriorKernel_eq_condKernel μ] with y hy
  rw [← hy]
  exact integrable_vectorResidual_posterior μ vectorHalfScale hid y

end
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.rotatedPairLaw_eq_compProd_vectorResidualPosterior
#print axioms GaussianZ.OUModel.vector_rotationMean_eq_halfResidualMean
#print axioms GaussianZ.OUModel.vector_rotationMean_eq_mixtureRelativeScore_of_mgf
#print axioms GaussianZ.OUModel.vector_integrable_id_condKernel_rotatedPairLaw_of_mgf


namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter InformationTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Finite genuine rotated joint information gives a.e. conditional absolute
continuity and conditional LLR integrability. This is separate from the MGF
hypothesis and does not assert either property from MGF alone. -/
theorem vector_conditional_regular_of_rotationInformation_ne_top
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hfin : rotationInformation μ ≠ ∞) :
    ∀ᵐ y ∂ouLaw μ (1 / 2),
      ((rotatedPairLaw μ).condKernel y ≪ ouLaw μ (1 / 2)) ∧
      Integrable (llr ((rotatedPairLaw μ).condKernel y) (ouLaw μ (1 / 2)))
        ((rotatedPairLaw μ).condKernel y) := by
  letI : NeZero vectorHalfVariance := ⟨vectorHalfVariance_ne_zero⟩
  letI := vectorResidualPosteriorKernel_isMarkov μ vectorHalfScale
    (v := vectorHalfVariance)
  letI : IsProbabilityMeasure (ouLaw μ (1 / 2)) := by
    rw [← vectorMixtureLaw_half_eq_ouLaw μ]
    infer_instance
  let κ := vectorResidualPosteriorKernel μ vectorHalfScale vectorHalfVariance
  let η := Kernel.const E (ouLaw μ (1 / 2))
  let ρ := rotatedPairLaw μ
  have hkl : klDiv ρ (ρ.fst.prod ρ.snd) ≠ ∞ := by
    simpa only [rotationInformation, GaussianZ.jointMutualInformation, ρ,
      Measure.fst, Measure.snd] using hfin
  have hcomp : ouLaw μ (1 / 2) ⊗ₘ κ = ρ := by
    dsimp only [κ, ρ]
    rw [← rotatedPairLaw_fst]
    exact (rotatedPairLaw_eq_compProd_vectorResidualPosterior μ).symm
  have hprod : ouLaw μ (1 / 2) ⊗ₘ η = ρ.fst.prod ρ.snd := by
    dsimp only [η, ρ]
    rw [Measure.compProd_const, rotatedPairLaw_fst, rotatedPairLaw_snd]
  have hfin' : klDiv (ouLaw μ (1 / 2) ⊗ₘ κ)
      (ouLaw μ (1 / 2) ⊗ₘ η) ≠ ∞ := by
    rw [hcomp, hprod]
    exact hkl
  obtain ⟨hmeas, hfin_ae, hint⟩ := RD.Forward.kernel_kl_regular_of_compProd_ne_top
    (ouLaw μ (1 / 2)) κ η hfin'
  have hr : ∀ᵐ y ∂ouLaw μ (1 / 2),
      (κ y ≪ ouLaw μ (1 / 2)) ∧
      Integrable (llr (κ y) (ouLaw μ (1 / 2))) (κ y) := by
    filter_upwards [hfin_ae] with y hy
    have hy' : klDiv (κ y) (ouLaw μ (1 / 2)) ≠ ∞ := by
      simpa only [η, Kernel.const_apply] using hy
    exact klDiv_ne_top_iff.mp hy'
  rw [← rotatedPairLaw_fst] at hr ⊢
  filter_upwards [hr, vectorResidualPosteriorKernel_eq_condKernel μ] with y hy heq
  rw [← heq]
  exact hy

#print axioms GaussianZ.OUModel.vector_conditional_regular_of_rotationInformation_ne_top

end
end GaussianZ.OUModel


namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter InformationTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual residual conditional-mean estimate from the source MGF hypothesis
and finite rotated joint information. No separate AC/LLR premises remain. -/
theorem vector_rotationMean_sq_le_conditional_kl_of_mgf_and_finite_information
    (μ : Measure E) [IsProbabilityMeasure μ] {K : ℝ}
    (hK : 1 ≤ K) (hmgf : HasSubgaussianMGF μ K)
    (hfin : rotationInformation μ ≠ ∞) :
    ∀ᵐ y ∂ouLaw μ (1 / 2),
      ‖rotationMean μ y‖ ^ 2 / (K + 1) ≤
        (klDiv ((rotatedPairLaw μ).condKernel y) (ouLaw μ (1 / 2))).toReal := by
  have hreg := vector_conditional_regular_of_rotationInformation_ne_top μ hfin
  have hid := vector_integrable_id_condKernel_rotatedPairLaw_of_mgf μ hmgf
  rw [rotatedPairLaw_fst] at hid
  filter_upwards [hreg, hid] with y hy hid
  exact rotationMean_sq_div_add_one_le_conditional_kl hK hmgf y hy.1 hy.2 hid

/-- The same estimate written directly with the smooth joint vector score. -/
theorem vector_score_sq_le_conditional_kl_of_mgf_and_finite_information
    (μ : Measure E) [IsProbabilityMeasure μ] {K : ℝ}
    (hK : 1 ≤ K) (hmgf : HasSubgaussianMGF μ K)
    (hfin : rotationInformation μ ≠ ∞) :
    ∀ᵐ y ∂ouLaw μ (1 / 2),
      ‖vectorMixtureRelativeScore μ vectorHalfScale vectorHalfVariance y‖ ^ 2 /
        (K + 1) ≤
        (klDiv ((rotatedPairLaw μ).condKernel y) (ouLaw μ (1 / 2))).toReal := by
  filter_upwards [vector_rotationMean_sq_le_conditional_kl_of_mgf_and_finite_information
    μ hK hmgf hfin, vector_rotationMean_eq_mixtureRelativeScore_of_mgf μ hmgf] with y hbound heq
  rw [← heq]
  exact hbound

#print axioms GaussianZ.OUModel.vector_rotationMean_sq_le_conditional_kl_of_mgf_and_finite_information
#print axioms GaussianZ.OUModel.vector_score_sq_le_conditional_kl_of_mgf_and_finite_information

end
end GaussianZ.OUModel


#check GaussianZ.OUModel.vectorMixtureRelativeScore_eq_of_mgf
#check GaussianZ.OUModel.vectorMixtureLaw_eq_withDensity
#check GaussianZ.OUModel.vectorInputOutputLaw_eq_compProd_posterior
#check GaussianZ.OUModel.rotatedPairLaw_eq_compProd_vectorResidualPosterior
#check GaussianZ.OUModel.vector_rotationMean_eq_mixtureRelativeScore_of_mgf
#check GaussianZ.OUModel.vector_conditional_regular_of_rotationInformation_ne_top
#check GaussianZ.OUModel.vector_rotationMean_sq_le_conditional_kl_of_mgf_and_finite_information
#check GaussianZ.OUModel.vector_score_sq_le_conditional_kl_of_mgf_and_finite_information
