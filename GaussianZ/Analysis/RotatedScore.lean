import GaussianZ.Analysis.OUResidualBoundary

/-!
# Smooth scalar Gaussian-mixture score

This file develops the actual output-density derivative for a Gaussian
mixture.  The only moment assumption on the mixing law is integrability of
the identity.  No smoothness or absolute continuity of the mixing law is
assumed: positive Gaussian smoothing supplies both.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Density of `a * H + Z`, with `H` distributed as `μ` and an independent
centered Gaussian `Z` of variance `v`, evaluated at `y`. -/
def mixtureDensity (a : ℝ) (v : ℝ≥0) (y : ℝ) : ℝ :=
  ∫ h, gaussianPDFReal (a * h) v y ∂μ

/-- The unnormalised posterior first moment associated with
`mixtureDensity`. -/
def mixtureNumerator (a : ℝ) (v : ℝ≥0) (y : ℝ) : ℝ :=
  ∫ h, h * gaussianPDFReal (a * h) v y ∂μ

/-- The actual posterior mean represented as the Bayes numerator/denominator
ratio. -/
def mixturePosteriorMean (a : ℝ) (v : ℝ≥0) (y : ℝ) : ℝ :=
  mixtureNumerator μ a v y / mixtureDensity μ a v y

/-- Relative score of the smoothed law with respect to the standard scalar
Gaussian. -/
def mixtureRelativeScore (a : ℝ) (v : ℝ≥0) (y : ℝ) : ℝ :=
  deriv (fun x ↦ Real.log (mixtureDensity μ a v x)) y + y

lemma gaussianPDFReal_le_inv_sqrt (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal m v x ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
  rw [gaussianPDFReal]
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hexp : Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hc : 0 ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by positivity
  simpa using mul_le_mul_of_nonneg_left hexp hc

lemma gaussianPDFReal_abs_le_inv_sqrt (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    |gaussianPDFReal m v x| ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
  rw [abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  exact gaussianPDFReal_le_inv_sqrt m hv x

lemma measurable_mixture_integrand (a : ℝ) (v : ℝ≥0) (y : ℝ) :
    Measurable (fun h ↦ gaussianPDFReal (a * h) v y) := by
  fun_prop

lemma measurable_mixture_numerator_integrand (a : ℝ) (v : ℝ≥0) (y : ℝ) :
    Measurable (fun h ↦ h * gaussianPDFReal (a * h) v y) := by
  fun_prop

lemma integrable_mixture_integrand (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    Integrable (fun h ↦ gaussianPDFReal (a * h) v y) μ := by
  apply Integrable.of_bound (measurable_mixture_integrand a v y).aestronglyMeasurable
    (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  filter_upwards with h
  rw [Real.norm_eq_abs]
  exact gaussianPDFReal_abs_le_inv_sqrt _ hv _

lemma integrable_mixture_numerator_integrand (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (y : ℝ) (hid : Integrable (fun h : ℝ ↦ h) μ) :
    Integrable (fun h ↦ h * gaussianPDFReal (a * h) v y) μ := by
  apply Integrable.mono' (hid.abs.const_mul (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹)
    (measurable_mixture_numerator_integrand a v y).aestronglyMeasurable
  filter_upwards with h
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |h| * |gaussianPDFReal (a * h) v y| ≤
        |h| * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ :=
      mul_le_mul_of_nonneg_left (gaussianPDFReal_abs_le_inv_sqrt _ hv _) (abs_nonneg _)
    _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * |h| := by ring

lemma hasDerivAt_gaussianPDFReal_output (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (fun y ↦ gaussianPDFReal m v y)
      (((m - x) / (v : ℝ)) * gaussianPDFReal m v x) x := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hq : HasDerivAt (fun y : ℝ ↦ -(y - m) ^ 2 / (2 * (v : ℝ)))
      ((m - x) / (v : ℝ)) x := by
    convert (((hasDerivAt_id x).sub_const m).pow 2).neg.div_const (2 * (v : ℝ)) using 1
    · funext y
      simp only [Pi.pow_apply, Pi.neg_apply, id_eq]
    · simp only [id_eq]
      field_simp
      ring
  rw [show (fun y ↦ gaussianPDFReal m v y) = fun y ↦
    (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
      Real.exp (-(y - m) ^ 2 / (2 * (v : ℝ))) from rfl]
  convert hq.exp.const_mul (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ using 1 <;>
    simp only [gaussianPDFReal] <;> ring

/-- Output differentiation under the mixing integral.  The dominating bound
is valid on the unit interval around the output and uses only `Integrable id`. -/
lemma hasDerivAt_mixtureDensity (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hid : Integrable (fun h : ℝ ↦ h) μ) (y : ℝ) :
    HasDerivAt (mixtureDensity μ a v)
      (∫ h, ((a * h - y) / (v : ℝ)) * gaussianPDFReal (a * h) v y ∂μ) y := by
  let C : ℝ := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  let B : ℝ → ℝ := fun h ↦ (((|a| * |h| + |y| + 1) / (v : ℝ)) * C)
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hBint : Integrable B μ := by
    simpa only [B, Pi.add_apply, ← add_assoc] using (((hid.abs.const_mul |a|).add
      (integrable_const (|y| + 1))).div_const (v : ℝ)).mul_const C
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ)
    (F := fun x h ↦ gaussianPDFReal (a * h) v x)
    (F' := fun x h ↦ ((a * h - x) / (v : ℝ)) * gaussianPDFReal (a * h) v x)
    (bound := B) (x₀ := y) (s := Set.Ioo (y - 1) (y + 1))
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun x ↦
      (measurable_mixture_integrand a v x).aestronglyMeasurable)
    (integrable_mixture_integrand μ a hv y)
    (by fun_prop) (Filter.Eventually.of_forall fun h x hx ↦ ?_)
    hBint (Filter.Eventually.of_forall fun h x _ ↦
      hasDerivAt_gaussianPDFReal_output (a * h) hv x)
  · exact hderiv.2
  · dsimp [B]
    rw [abs_mul, abs_div]
    have hq := gaussianPDFReal_abs_le_inv_sqrt (a * h) hv x
    have hx_abs : |x| ≤ |y| + 1 := by
      have hxl : y - 1 < x := hx.1
      have hxu : x < y + 1 := hx.2
      rw [abs_le] at *
      constructor <;> linarith [neg_abs_le y, le_abs_self y]
    have hfactor : |a * h - x| ≤ |a| * |h| + |y| + 1 := by
      calc
        |a * h - x| ≤ |a * h| + |x| := abs_sub _ _
        _ ≤ |a| * |h| + |y| + 1 := by rw [abs_mul]; linarith
    have hden : |(v : ℝ)| = (v : ℝ) := abs_of_pos hvpos
    rw [hden]
    calc
      |a * h - x| / (v : ℝ) * |gaussianPDFReal (a * h) v x| ≤
          ((|a| * |h| + |y| + 1) / (v : ℝ)) * C := by
        apply mul_le_mul _ hq (abs_nonneg _) (by positivity)
        exact div_le_div_of_nonneg_right hfactor hvpos.le

lemma mixtureDensity_pos (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    0 < mixtureDensity μ a v y := by
  rw [mixtureDensity, integral_pos_iff_support_of_nonneg
    (fun h ↦ (gaussianPDFReal_pos (a * h) v y hv).le)
    (integrable_mixture_integrand μ a hv y)]
  have hs : Function.support (fun h ↦ gaussianPDFReal (a * h) v y) = Set.univ := by
    ext h
    simp [Function.support, (gaussianPDFReal_pos (a * h) v y hv).ne']
  rw [hs]
  simp

lemma integral_mixture_derivative (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ)
    (hid : Integrable (fun h : ℝ ↦ h) μ) :
    (∫ h, ((a * h - y) / (v : ℝ)) * gaussianPDFReal (a * h) v y ∂μ) =
      (a * mixtureNumerator μ a v y - y * mixtureDensity μ a v y) / (v : ℝ) := by
  have hp := integrable_mixture_integrand μ a hv y
  have hn := integrable_mixture_numerator_integrand μ a hv y hid
  have heq : (fun h ↦ ((a * h - y) / (v : ℝ)) * gaussianPDFReal (a * h) v y) =
      (fun h ↦ (a / (v : ℝ)) * (h * gaussianPDFReal (a * h) v y) -
        (y / (v : ℝ)) * gaussianPDFReal (a * h) v y) := by
    funext h
    ring
  rw [heq, integral_sub (hn.const_mul _) (hp.const_mul _),
    integral_const_mul, integral_const_mul]
  unfold mixtureNumerator mixtureDensity
  ring

lemma hasDerivAt_mixtureDensity_expanded (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hid : Integrable (fun h : ℝ ↦ h) μ) (y : ℝ) :
    HasDerivAt (mixtureDensity μ a v)
      ((a * mixtureNumerator μ a v y - y * mixtureDensity μ a v y) / (v : ℝ)) y := by
  rw [← integral_mixture_derivative μ a hv y hid]
  exact hasDerivAt_mixtureDensity μ a hv hid y

/-- Exact smooth-score identity in terms of the Bayes posterior mean. -/
lemma mixtureRelativeScore_eq (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hid : Integrable (fun h : ℝ ↦ h) μ) (y : ℝ) :
    mixtureRelativeScore μ a v y =
      (a / (v : ℝ)) * mixturePosteriorMean μ a v y +
        (1 - (v : ℝ)⁻¹) * y := by
  have hp := (mixtureDensity_pos μ a hv y).ne'
  have hvreal : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hd := (hasDerivAt_mixtureDensity_expanded μ a hv hid y).log hp
  rw [mixtureRelativeScore, hd.deriv]
  unfold mixturePosteriorMean
  field_simp
  ring

/-- The two-dimensional parameter choice in the half Hadamard rotation. -/
def halfScale : ℝ := Real.sqrt (1 / 2)

/-- Its Gaussian noise variance as a nonnegative real. -/
def halfVariance : ℝ≥0 := (1 / 2 : ℝ).toNNReal

lemma halfScale_sq : halfScale ^ 2 = 1 / 2 := by
  rw [halfScale, Real.sq_sqrt]
  norm_num

lemma halfVariance_coe : (halfVariance : ℝ) = 1 / 2 := by
  rw [halfVariance, Real.coe_toNNReal]
  norm_num

lemma halfVariance_ne_zero : halfVariance ≠ 0 := by
  rw [← pos_iff_ne_zero, halfVariance]
  exact Real.toNNReal_pos.mpr (by norm_num)

/-- Posterior mean of the original input `H` given the plus output. -/
def halfInputPosteriorMean (y : ℝ) : ℝ :=
  mixturePosteriorMean μ halfScale halfVariance y

/-- Bayes posterior mean of the minus output, using `H₋ = 2aH - H₊`. -/
def halfResidualMean (y : ℝ) : ℝ :=
  2 * halfScale * halfInputPosteriorMean μ y - y

lemma halfResidualMean_eq_sqrtTwo (y : ℝ) :
    halfResidualMean μ y = Real.sqrt 2 * halfInputPosteriorMean μ y - y := by
  unfold halfResidualMean
  congr 2
  have ha0 : 0 ≤ halfScale := Real.sqrt_nonneg _
  have hb0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have ha2 : halfScale ^ 2 = 1 / 2 := by
    rw [halfScale, Real.sq_sqrt]
    norm_num
  have hb2 : (Real.sqrt 2) ^ 2 = 2 := by
    rw [Real.sq_sqrt]
    norm_num
  apply (sq_eq_sq₀ (by positivity : 0 ≤ 2 * halfScale) hb0).mp
  nlinarith

/-- At half rotation, the relative score is exactly the Bayes posterior mean
of `H₋`, with the source's sign and unit coefficient. -/
lemma mixtureRelativeScore_half (hid : Integrable (fun h : ℝ ↦ h) μ) (y : ℝ) :
    mixtureRelativeScore μ halfScale halfVariance y = halfResidualMean μ y := by
  rw [mixtureRelativeScore_eq μ halfScale halfVariance_ne_zero hid y,
    halfResidualMean, halfInputPosteriorMean, halfVariance_coe]
  have hs : halfScale ^ 2 = 1 / 2 := by
    rw [halfScale, Real.sq_sqrt]
    norm_num
  have hsnz : halfScale ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  field_simp
  nlinarith

@[simp] lemma mixtureDensity_zero_variance (a : ℝ) (y : ℝ) :
    mixtureDensity μ a 0 y = 0 := by
  simp [mixtureDensity]

@[simp] lemma mixtureNumerator_zero_variance (a : ℝ) (y : ℝ) :
    mixtureNumerator μ a 0 y = 0 := by
  simp [mixtureNumerator]

@[simp] lemma mixturePosteriorMean_zero_variance (a : ℝ) (y : ℝ) :
    mixturePosteriorMean μ a 0 y = 0 := by
  simp [mixturePosteriorMean]

end
end GaussianZ.OUModel


namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-- The one-dimensional specialisation of `stdGaussian` is precisely
`gaussianReal 0 1`, proved from the characteristic functions. -/
lemma stdGaussian_real_eq : stdGaussian ℝ = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_stdGaussian, charFun_gaussianReal]
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, zero_sub,
    Complex.ofReal_one, NNReal.coe_one, one_mul]
  congr 1
  norm_cast
  simp [Real.norm_eq_abs, sq_abs]
  ring

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Law of `aH + √v G` with independent `H ∼ μ` and `G ∼ stdGaussian ℝ`. -/
def mixtureLaw (a : ℝ) (v : ℝ≥0) : Measure ℝ :=
  (μ.prod (stdGaussian ℝ)).map (fun p ↦ a * p.1 + Real.sqrt (v : ℝ) * p.2)

/-- Joint law of `(aH + √v G, H)`, with output in the first coordinate. -/
def inputOutputLaw (a : ℝ) (v : ℝ≥0) : Measure (ℝ × ℝ) :=
  (μ.prod (stdGaussian ℝ)).map
    (fun p ↦ (a * p.1 + Real.sqrt (v : ℝ) * p.2, p.1))

instance mixtureLaw_isProbability (a : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (mixtureLaw μ a v) := by
  unfold mixtureLaw
  infer_instance

instance inputOutputLaw_isProbability (a : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (inputOutputLaw μ a v) := by
  unfold inputOutputLaw
  infer_instance

lemma measurable_mixtureDensity (a : ℝ) (v : ℝ≥0) :
    Measurable (mixtureDensity μ a v) := by
  unfold mixtureDensity
  apply StronglyMeasurable.measurable
  exact (show StronglyMeasurable (fun p : ℝ × ℝ ↦ gaussianPDFReal (a * p.2) v p.1)
    by fun_prop).integral_prod_right' (ν := μ)

lemma measurable_mixtureNumerator (a : ℝ) (v : ℝ≥0) :
    Measurable (mixtureNumerator μ a v) := by
  unfold mixtureNumerator
  apply StronglyMeasurable.measurable
  exact (show StronglyMeasurable (fun p : ℝ × ℝ ↦
    p.2 * gaussianPDFReal (a * p.2) v p.1) by fun_prop).integral_prod_right' (ν := μ)

lemma map_add_scaled_stdGaussian (a : ℝ) (v : ℝ≥0) (h : ℝ) :
    (stdGaussian ℝ).map (fun g ↦ a * h + Real.sqrt (v : ℝ) * g) =
      gaussianReal (a * h) v := by
  rw [stdGaussian_real_eq]
  have hmul : Measurable (fun g : ℝ ↦ Real.sqrt (v : ℝ) * g) := by fun_prop
  have hadd : Measurable (fun x : ℝ ↦ a * h + x) := by fun_prop
  rw [show (fun g : ℝ ↦ a * h + Real.sqrt (v : ℝ) * g) =
      (fun x : ℝ ↦ a * h + x) ∘ (fun g : ℝ ↦ Real.sqrt (v : ℝ) * g) from rfl,
    ← Measure.map_map hadd hmul, gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  congr 2
  · simp
  · apply NNReal.coe_injective
    simp [Real.sq_sqrt (NNReal.zero_le_coe)]

/-- The Gaussian-mixture formula is the actual density of `mixtureLaw`, not
merely an abstract convolution symbol. -/
lemma mixtureLaw_eq_withDensity (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    mixtureLaw μ a v = volume.withDensity
      (fun y ↦ ENNReal.ofReal (mixtureDensity μ a v y)) := by
  have hmap : Measurable (fun p : ℝ × ℝ ↦
      a * p.1 + Real.sqrt (v : ℝ) * p.2) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  unfold mixtureLaw
  rw [lintegral_map hf hmap]
  rw [lintegral_prod (fun p : ℝ × ℝ ↦ f (a * p.1 + Real.sqrt (v : ℝ) * p.2))
    (hf.comp hmap).aemeasurable]
  calc
    (∫⁻ h, ∫⁻ g, f (a * h + Real.sqrt (v : ℝ) * g) ∂stdGaussian ℝ ∂μ) =
        ∫⁻ h, ∫⁻ y, f y ∂gaussianReal (a * h) v ∂μ := by
      congr with h
      rw [← map_add_scaled_stdGaussian a v h]
      have hm : Measurable (fun g : ℝ ↦ a * h + Real.sqrt (v : ℝ) * g) := by fun_prop
      exact (lintegral_map hf hm).symm
    _ = ∫⁻ h, ∫⁻ y, (gaussianPDF (a * h) v y) * f y ∂volume ∂μ := by
      congr with h
      rw [gaussianReal_of_var_ne_zero _ hv]
      exact lintegral_withDensity_eq_lintegral_mul _
        (measurable_gaussianPDF _ _) hf
    _ = ∫⁻ y, ∫⁻ h, (gaussianPDF (a * h) v y) * f y ∂μ ∂volume := by
      have hq : Measurable (fun p : ℝ × ℝ ↦ gaussianPDF (a * p.1) v p.2) := by
        exact measurable_uncurry_gaussianPDF.comp
          (by fun_prop : Measurable (fun p : ℝ × ℝ ↦ (a * p.1, v, p.2)))
      have hqf : AEMeasurable
          (fun p : ℝ × ℝ ↦ gaussianPDF (a * p.1) v p.2 * f p.2)
          (μ.prod volume) :=
        (hq.mul (hf.comp measurable_snd)).aemeasurable
      rw [← lintegral_prod _ hqf]
      exact lintegral_prod_symm _ hqf
    _ = ∫⁻ y, (ENNReal.ofReal (mixtureDensity μ a v y)) * f y ∂volume := by
      congr with y
      have hq : Measurable (fun h : ℝ ↦ gaussianPDF (a * h) v y) := by fun_prop
      rw [mixtureDensity, ofReal_integral_eq_lintegral_ofReal
        (integrable_mixture_integrand μ a hv y)
        (Filter.Eventually.of_forall fun h ↦ (gaussianPDFReal_nonneg _ _ _)),
        lintegral_mul_const _ hq]
      rfl
    _ = ∫⁻ y, f y ∂volume.withDensity
        (fun y ↦ ENNReal.ofReal (mixtureDensity μ a v y)) := by
      symm
      exact lintegral_withDensity_eq_lintegral_mul _
        (measurable_mixtureDensity μ a v).ennreal_ofReal hf

lemma mixtureLaw_half_eq_ouLaw :
    mixtureLaw μ halfScale halfVariance = ouLaw μ (1 / 2) := by
  unfold mixtureLaw ouLaw
  congr 1
  funext p
  simp only [ouMap, smul_eq_mul, halfScale, halfVariance_coe]
  norm_num

end
end GaussianZ.OUModel


namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

lemma inputOutputLaw_fst (a : ℝ) (v : ℝ≥0) :
    (inputOutputLaw μ a v).fst = mixtureLaw μ a v := by
  unfold Measure.fst inputOutputLaw mixtureLaw
  rw [Measure.map_map measurable_fst (by fun_prop)]
  rfl

/-- Joint output/input density with respect to `volume.prod μ`, in output first
coordinate order. -/
lemma inputOutputLaw_eq_withDensity (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    inputOutputLaw μ a v = (volume.prod μ).withDensity
      (fun p ↦ gaussianPDF (a * p.2) v p.1) := by
  have hmap : Measurable (fun p : ℝ × ℝ ↦
      (a * p.1 + Real.sqrt (v : ℝ) * p.2, p.1)) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  unfold inputOutputLaw
  rw [lintegral_map hf hmap]
  rw [lintegral_prod
    (fun p : ℝ × ℝ ↦ f (a * p.1 + Real.sqrt (v : ℝ) * p.2, p.1))
    (hf.comp hmap).aemeasurable]
  calc
    (∫⁻ h, ∫⁻ g, f (a * h + Real.sqrt (v : ℝ) * g, h) ∂stdGaussian ℝ ∂μ) =
        ∫⁻ h, ∫⁻ y, f (y, h) ∂gaussianReal (a * h) v ∂μ := by
      congr with h
      rw [← map_add_scaled_stdGaussian a v h]
      have hm : Measurable (fun g : ℝ ↦ a * h + Real.sqrt (v : ℝ) * g) := by fun_prop
      have hfh : Measurable (fun y : ℝ ↦ f (y, h)) := by fun_prop
      exact (lintegral_map hfh hm).symm
    _ = ∫⁻ h, ∫⁻ y, (gaussianPDF (a * h) v y) * f (y, h) ∂volume ∂μ := by
      congr with h
      rw [gaussianReal_of_var_ne_zero _ hv]
      exact lintegral_withDensity_eq_lintegral_mul _
        (measurable_gaussianPDF _ _) (by fun_prop)
    _ = ∫⁻ p, (gaussianPDF (a * p.2) v p.1) * f p ∂volume.prod μ := by
      have hq : Measurable (fun p : ℝ × ℝ ↦ gaussianPDF (a * p.2) v p.1) := by fun_prop
      exact (lintegral_prod_symm _ (hq.mul hf).aemeasurable).symm
    _ = ∫⁻ p, f p ∂(volume.prod μ).withDensity
        (fun p ↦ gaussianPDF (a * p.2) v p.1) := by
      symm
      exact lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf

/-- Bayes posterior density of the original input, normalized by the actual
mixture density. -/
def mixturePosteriorDensity (a : ℝ) (v : ℝ≥0) (y h : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussianPDFReal (a * h) v y / mixtureDensity μ a v y)

lemma measurable_mixturePosteriorDensity (a : ℝ) (v : ℝ≥0) :
    Measurable (Function.uncurry (mixturePosteriorDensity μ a v)) := by
  apply Measurable.ennreal_ofReal
  exact (show Measurable (fun p : ℝ × ℝ ↦ gaussianPDFReal (a * p.2) v p.1)
    by fun_prop).div ((measurable_mixtureDensity μ a v).comp measurable_fst)

/-- The normalized Bayes kernel for the input given the output. -/
def mixturePosteriorKernel (a : ℝ) (v : ℝ≥0) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ μ) (mixturePosteriorDensity μ a v)

lemma mixturePosteriorKernel_apply (a : ℝ) (v : ℝ≥0) (y : ℝ) :
    mixturePosteriorKernel μ a v y = μ.withDensity
      (fun h ↦ ENNReal.ofReal (gaussianPDFReal (a * h) v y /
        mixtureDensity μ a v y)) := by
  rw [mixturePosteriorKernel, Kernel.withDensity_apply _
    (measurable_mixturePosteriorDensity μ a v), Kernel.const_apply]
  rfl

lemma mixturePosteriorKernel_isMarkov (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsMarkovKernel (mixturePosteriorKernel μ a v) := by
  refine ⟨fun y ↦ ⟨?_⟩⟩
  rw [mixturePosteriorKernel_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hp := mixtureDensity_pos μ a hv y
  have hint : Integrable (fun h ↦ gaussianPDFReal (a * h) v y /
      mixtureDensity μ a v y) μ :=
    (integrable_mixture_integrand μ a hv y).div_const _
  have hnn : 0 ≤ᵐ[μ] (fun h ↦ gaussianPDFReal (a * h) v y /
      mixtureDensity μ a v y) := Filter.Eventually.of_forall fun h ↦
    div_nonneg (gaussianPDFReal_nonneg _ _ _) hp.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div]
  change ENNReal.ofReal (mixtureDensity μ a v y / mixtureDensity μ a v y) = 1
  rw [div_self hp.ne', ENNReal.ofReal_one]

lemma integrable_id_mixturePosteriorKernel (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hid : Integrable (fun h : ℝ ↦ h) μ) (y : ℝ) :
    Integrable (fun h : ℝ ↦ h) (mixturePosteriorKernel μ a v y) := by
  rw [mixturePosteriorKernel_apply, integrable_withDensity_iff
    (by fun_prop : Measurable (fun h ↦ ENNReal.ofReal
      (gaussianPDFReal (a * h) v y / mixtureDensity μ a v y)))
    (Filter.Eventually.of_forall fun h ↦ ENNReal.ofReal_lt_top)]
  have hn := (integrable_mixture_numerator_integrand μ a hv y hid).div_const
    (mixtureDensity μ a v y)
  convert hn using 1
  ext h
  rw [ENNReal.toReal_ofReal (div_nonneg (gaussianPDFReal_nonneg _ _ _)
    (mixtureDensity_pos μ a hv y).le)]
  ring

@[simp] lemma integral_id_mixturePosteriorKernel (a : ℝ) (v : ℝ≥0) (y : ℝ) :
    (∫ h, h ∂mixturePosteriorKernel μ a v y) = mixturePosteriorMean μ a v y := by
  rw [mixturePosteriorKernel_apply,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun h ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun h ↦ (ENNReal.ofReal (gaussianPDFReal (a * h) v y /
      mixtureDensity μ a v y)).toReal • h) =
      (fun h ↦ (mixtureDensity μ a v y)⁻¹ *
        (h * gaussianPDFReal (a * h) v y)) := by
    funext h
    have hnon : 0 ≤ gaussianPDFReal (a * h) v y / mixtureDensity μ a v y :=
      div_nonneg (gaussianPDFReal_nonneg _ _ _)
        (integral_nonneg fun h ↦ gaussianPDFReal_nonneg _ _ _)
    rw [ENNReal.toReal_ofReal hnon, smul_eq_mul]
    ring
  rw [heq, integral_const_mul]
  unfold mixturePosteriorMean mixtureNumerator
  ring

/-- The normalized Bayes kernel genuinely disintegrates the physical joint
output/input law. -/
lemma inputOutputLaw_eq_compProd_posterior (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    inputOutputLaw μ a v = (inputOutputLaw μ a v).fst ⊗ₘ
      mixturePosteriorKernel μ a v := by
  letI := mixturePosteriorKernel_isMarkov μ a hv
  rw [inputOutputLaw_fst, mixtureLaw_eq_withDensity μ a hv,
    inputOutputLaw_eq_withDensity μ a hv]
  unfold mixturePosteriorKernel
  letI : IsSFiniteKernel ((Kernel.const ℝ μ).withDensity
      (mixturePosteriorDensity μ a v)) :=
    Kernel.IsSFiniteKernel.withDensity _ (fun _ _ ↦ ENNReal.ofReal_ne_top)
  rw [Measure.withDensity_compProd_withDensity
    (measurable_mixtureDensity μ a v).ennreal_ofReal
    (measurable_mixturePosteriorDensity μ a v), Measure.compProd_const]
  congr 1
  funext p
  have hp := mixtureDensity_pos μ a hv p.1
  change ENNReal.ofReal (gaussianPDFReal (a * p.2) v p.1) =
    ENNReal.ofReal (mixtureDensity μ a v p.1) *
      ENNReal.ofReal (gaussianPDFReal (a * p.2) v p.1 / mixtureDensity μ a v p.1)
  rw [← ENNReal.ofReal_mul hp.le]
  congr 1
  change gaussianPDFReal (a * p.2) v p.1 =
    mixtureDensity μ a v p.1 *
      (gaussianPDFReal (a * p.2) v p.1 / mixtureDensity μ a v p.1)
  field_simp

lemma mixturePosteriorKernel_eq_condKernel (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ᵐ y ∂(inputOutputLaw μ a v).fst,
      mixturePosteriorKernel μ a v y = (inputOutputLaw μ a v).condKernel y := by
  letI := mixturePosteriorKernel_isMarkov μ a hv
  exact eq_condKernel_of_measure_eq_compProd _
    (inputOutputLaw_eq_compProd_posterior μ a hv)

/-- The Bayes ratio is the actual regular-conditional input mean almost surely
under the output law. -/
lemma integral_id_condKernel_inputOutputLaw (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ᵐ y ∂(inputOutputLaw μ a v).fst,
      (∫ h, h ∂(inputOutputLaw μ a v).condKernel y) =
        mixturePosteriorMean μ a v y := by
  filter_upwards [mixturePosteriorKernel_eq_condKernel μ a hv] with y hy
  rw [← hy, integral_id_mixturePosteriorKernel]

lemma integrable_id_condKernel_inputOutputLaw (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hid : Integrable (fun h : ℝ ↦ h) μ) :
    ∀ᵐ y ∂(inputOutputLaw μ a v).fst,
      Integrable (fun h : ℝ ↦ h) ((inputOutputLaw μ a v).condKernel y) := by
  filter_upwards [mixturePosteriorKernel_eq_condKernel μ a hv] with y hy
  rw [← hy]
  exact integrable_id_mixturePosteriorKernel μ a hv hid y

end
end GaussianZ.OUModel


namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-- Transport of a composition-product by a map of the second coordinate
which may depend on the first coordinate. -/
lemma map_section_compProd {α β γ : Type*}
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

/-- Residual coordinate in a rotated pair, written in terms of the output and
original input. -/
def residualFunction (a : ℝ) (p : ℝ × ℝ) : ℝ := 2 * a * p.2 - p.1

/-- The corresponding first-coordinate-preserving map. -/
def residualMap (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, residualFunction a p)

lemma measurable_residualFunction (a : ℝ) : Measurable (residualFunction a) := by
  unfold residualFunction
  fun_prop

lemma measurable_residualMap (a : ℝ) : Measurable (residualMap a) := by
  unfold residualMap
  simpa only [id_eq] using measurable_fst.prodMk (measurable_residualFunction a)

/-- Bayes kernel for the residual `2aH-y`, conditional on the output `y`. -/
def residualPosteriorKernel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℝ) (v : ℝ≥0) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ mixturePosteriorKernel μ a v).map (residualFunction a)

lemma residualPosteriorKernel_isMarkov (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsMarkovKernel (residualPosteriorKernel μ a v) := by
  letI := mixturePosteriorKernel_isMarkov μ a hv
  unfold residualPosteriorKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_residualFunction a)

lemma halfVariance_sqrt : Real.sqrt (halfVariance : ℝ) = halfScale := by
  rw [halfVariance_coe]
  rfl

/-- The Hadamard pair is the residual transport of the joint output/input law. -/
lemma rotatedPairLaw_eq_map_inputOutputLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    rotatedPairLaw μ = (inputOutputLaw μ halfScale halfVariance).map
      (residualMap halfScale) := by
  unfold rotatedPairLaw inputOutputLaw
  rw [Measure.map_map (measurable_residualMap halfScale) (by fun_prop)]
  congr 1
  funext p
  apply Prod.ext
  · simp [residualMap, hadamardPair, halfVariance_sqrt, halfScale, smul_eq_mul, mul_add]
  · simp [residualMap, residualFunction, hadamardPair, halfVariance_sqrt,
      halfScale, smul_eq_mul]
    ring

/-- Exact disintegration of the actual scalar Hadamard pair by the normalized
residual Bayes kernel. -/
lemma rotatedPairLaw_eq_compProd_residualPosterior
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    rotatedPairLaw μ = (rotatedPairLaw μ).fst ⊗ₘ
      residualPosteriorKernel μ halfScale halfVariance := by
  letI := mixturePosteriorKernel_isMarkov μ halfScale halfVariance_ne_zero
  rw [rotatedPairLaw_fst]
  calc
    rotatedPairLaw μ = (inputOutputLaw μ halfScale halfVariance).map
        (residualMap halfScale) := rotatedPairLaw_eq_map_inputOutputLaw μ
    _ = ((inputOutputLaw μ halfScale halfVariance).fst ⊗ₘ
        mixturePosteriorKernel μ halfScale halfVariance).map
        (residualMap halfScale) := by
      rw [← inputOutputLaw_eq_compProd_posterior μ halfScale halfVariance_ne_zero]
    _ = (inputOutputLaw μ halfScale halfVariance).fst ⊗ₘ
        residualPosteriorKernel μ halfScale halfVariance := by
      unfold residualMap residualPosteriorKernel
      exact map_section_compProd _ _ _ (measurable_residualFunction halfScale)
    _ = ouLaw μ (1 / 2) ⊗ₘ residualPosteriorKernel μ halfScale halfVariance := by
      rw [inputOutputLaw_fst, mixtureLaw_half_eq_ouLaw]

lemma residualPosteriorKernel_eq_condKernel
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᵐ y ∂(rotatedPairLaw μ).fst,
      residualPosteriorKernel μ halfScale halfVariance y =
        (rotatedPairLaw μ).condKernel y := by
  letI := residualPosteriorKernel_isMarkov μ halfScale halfVariance_ne_zero
  exact eq_condKernel_of_measure_eq_compProd _
    (rotatedPairLaw_eq_compProd_residualPosterior μ)

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

lemma integrable_residual_posterior (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hid : Integrable (fun h : ℝ ↦ h) μ) (y : ℝ) :
    Integrable (fun r : ℝ ↦ r) (residualPosteriorKernel μ a v y) := by
  letI := mixturePosteriorKernel_isMarkov μ a hv
  have hp := integrable_id_mixturePosteriorKernel μ a hv hid y
  have hprod : Integrable (residualFunction a)
      ((Measure.dirac y).prod (mixturePosteriorKernel μ a v y)) := by
    have hfst : Integrable (fun p : ℝ × ℝ ↦ p.1)
        ((Measure.dirac y).prod (mixturePosteriorKernel μ a v y)) :=
      (integrable_dirac (by simp : ‖(id : ℝ → ℝ) y‖ₑ < ∞)).comp_fst _
    have hsnd : Integrable (fun p : ℝ × ℝ ↦ p.2)
        ((Measure.dirac y).prod (mixturePosteriorKernel μ a v y)) :=
      hp.comp_snd _
    have heq : residualFunction a =
        (fun p : ℝ × ℝ ↦ 2 * a * p.2) - (fun p ↦ p.1) := by
      funext p
      rfl
    rw [heq]
    exact (hsnd.const_mul (2 * a)).sub hfst
  rw [residualPosteriorKernel, Kernel.map_apply _ (measurable_residualFunction a),
    Kernel.prod_apply, Kernel.id_apply]
  exact (integrable_map_measure (f := residualFunction a) (g := fun r : ℝ ↦ r)
    (by fun_prop) (measurable_residualFunction a).aemeasurable).2 (by
      simpa only [Function.comp_def] using hprod)

lemma integral_id_residualPosteriorKernel (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hid : Integrable (fun h : ℝ ↦ h) μ) (y : ℝ) :
    (∫ r, r ∂residualPosteriorKernel μ a v y) =
      2 * a * mixturePosteriorMean μ a v y - y := by
  letI := mixturePosteriorKernel_isMarkov μ a hv
  have hp := integrable_id_mixturePosteriorKernel μ a hv hid y
  have hprod : Integrable (residualFunction a)
      ((Measure.dirac y).prod (mixturePosteriorKernel μ a v y)) := by
    have hfst : Integrable (fun p : ℝ × ℝ ↦ p.1)
        ((Measure.dirac y).prod (mixturePosteriorKernel μ a v y)) :=
      (integrable_dirac (by simp : ‖(id : ℝ → ℝ) y‖ₑ < ∞)).comp_fst _
    have hsnd : Integrable (fun p : ℝ × ℝ ↦ p.2)
        ((Measure.dirac y).prod (mixturePosteriorKernel μ a v y)) :=
      hp.comp_snd _
    have heq : residualFunction a =
        (fun p : ℝ × ℝ ↦ 2 * a * p.2) - (fun p ↦ p.1) := by
      funext p
      rfl
    rw [heq]
    exact (hsnd.const_mul (2 * a)).sub hfst
  rw [residualPosteriorKernel, Kernel.map_apply _ (measurable_residualFunction a),
    integral_map (measurable_residualFunction a).aemeasurable (by fun_prop),
    Kernel.prod_apply, Kernel.id_apply, integral_prod _ hprod, integral_dirac]
  have hi : Integrable (fun h : ℝ ↦ 2 * a * h) (mixturePosteriorKernel μ a v y) :=
    hp.const_mul _
  change (∫ h, 2 * a * h - y ∂mixturePosteriorKernel μ a v y) =
    2 * a * mixturePosteriorMean μ a v y - y
  rw [integral_sub hi (integrable_const _), integral_const_mul, integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, sub_eq_add_neg]
  rw [integral_id_mixturePosteriorKernel]

lemma integral_id_halfResidualPosteriorKernel
    (hid : Integrable (fun h : ℝ ↦ h) μ) (y : ℝ) :
    (∫ r, r ∂residualPosteriorKernel μ halfScale halfVariance y) =
      halfResidualMean μ y := by
  rw [integral_id_residualPosteriorKernel μ halfScale halfVariance_ne_zero hid y]
  rfl

/-- The actual regular conditional `H₋` mean is the residual Bayes ratio almost
surely, with first-moment integrability on the same fibers. -/
lemma rotationMean_eq_halfResidualMean (hid : Integrable (fun h : ℝ ↦ h) μ) :
    ∀ᵐ y ∂(rotatedPairLaw μ).fst, rotationMean μ y = halfResidualMean μ y := by
  filter_upwards [residualPosteriorKernel_eq_condKernel μ] with y hy
  unfold rotationMean
  rw [← hy, integral_id_halfResidualPosteriorKernel μ hid]

lemma rotationMean_eq_mixtureRelativeScore (hid : Integrable (fun h : ℝ ↦ h) μ) :
    ∀ᵐ y ∂ouLaw μ (1 / 2),
      rotationMean μ y = mixtureRelativeScore μ halfScale halfVariance y := by
  rw [← rotatedPairLaw_fst]
  filter_upwards [rotationMean_eq_halfResidualMean μ hid] with y hy
  rw [hy, mixtureRelativeScore_half μ hid]

lemma integrable_id_condKernel_rotatedPairLaw (hid : Integrable (fun h : ℝ ↦ h) μ) :
    ∀ᵐ y ∂(rotatedPairLaw μ).fst,
      Integrable (fun r : ℝ ↦ r) ((rotatedPairLaw μ).condKernel y) := by
  filter_upwards [residualPosteriorKernel_eq_condKernel μ] with y hy
  rw [← hy]
  exact integrable_residual_posterior μ halfScale halfVariance_ne_zero hid y

/-- Degenerate zero-input check: conditioning on the noisy output still gives
zero posterior input mean, so the residual conditional mean is exactly `-y`. -/
lemma halfResidualMean_dirac_zero (y : ℝ) :
    halfResidualMean (Measure.dirac (0 : ℝ)) y = -y := by
  simp [halfResidualMean, halfInputPosteriorMean, mixturePosteriorMean,
    mixtureNumerator]

end
end GaussianZ.OUModel


namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- The repository's vector MGF predicate implies finite first moment in the
scalar case.  Both signs are used; no centering or bound on `K` is needed. -/
lemma integrable_id_of_hasSubgaussianMGF {K : ℝ}
    (h : HasSubgaussianMGF μ K) : Integrable (fun x : ℝ ↦ x) μ := by
  have hpos : Integrable (fun x : ℝ ↦ Real.exp (1 * x)) μ := by
    simpa using (h (1 : ℝ)).1
  have hneg : Integrable (fun x : ℝ ↦ Real.exp (-1 * x)) μ := by
    simpa using (h (-1 : ℝ)).1
  have hm := integrable_pow_abs_of_integrable_exp_mul
    (μ := μ) (X := fun x : ℝ ↦ x) (t := (1 : ℝ)) (by norm_num) hpos hneg 1
  have hnorm : Integrable (fun x : ℝ ↦ ‖x‖) μ := by
    simpa [Real.norm_eq_abs] using hm
  exact (integrable_norm_iff (by fun_prop)).mp hnorm

/-- Main rotated-score identity under the source's actual MGF interface. -/
lemma rotationMean_eq_mixtureRelativeScore_of_mgf {K : ℝ}
    (h : HasSubgaussianMGF μ K) :
    ∀ᵐ y ∂ouLaw μ (1 / 2),
      rotationMean μ y = mixtureRelativeScore μ halfScale halfVariance y :=
  rotationMean_eq_mixtureRelativeScore μ (integrable_id_of_hasSubgaussianMGF μ h)

lemma integrable_id_condKernel_rotatedPairLaw_of_mgf {K : ℝ}
    (h : HasSubgaussianMGF μ K) :
    ∀ᵐ y ∂(rotatedPairLaw μ).fst,
      Integrable (fun r : ℝ ↦ r) ((rotatedPairLaw μ).condKernel y) :=
  integrable_id_condKernel_rotatedPairLaw μ (integrable_id_of_hasSubgaussianMGF μ h)

end
end GaussianZ.OUModel


namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-- An atom in the input law remains an atom in its Bayes posterior. -/
@[simp] lemma mixturePosteriorKernel_dirac_zero (a : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (y : ℝ) :
    mixturePosteriorKernel (Measure.dirac (0 : ℝ)) a v y = Measure.dirac (0 : ℝ) := by
  rw [mixturePosteriorKernel_apply, dirac_withDensity]
  have hp : gaussianPDFReal 0 v y ≠ 0 := (gaussianPDFReal_pos 0 v y hv).ne'
  simp [mixtureDensity, hp]

/-- In particular, a deterministic zero input has deterministic residual
posterior `-y` on the output fiber `y`. -/
@[simp] lemma residualPosteriorKernel_dirac_zero (y : ℝ) :
    residualPosteriorKernel (Measure.dirac (0 : ℝ)) halfScale halfVariance y =
      Measure.dirac (-y) := by
  letI := mixturePosteriorKernel_isMarkov (Measure.dirac (0 : ℝ)) halfScale
    halfVariance_ne_zero
  rw [residualPosteriorKernel, Kernel.map_apply _ (measurable_residualFunction halfScale),
    Kernel.prod_apply, Kernel.id_apply, mixturePosteriorKernel_dirac_zero _ halfVariance_ne_zero,
    Measure.dirac_prod_dirac, Measure.map_dirac]
  simp [residualFunction]

lemma nullSingleton_ouLaw_dirac_zero :
    NullSingletonClass (ouLaw (Measure.dirac (0 : ℝ)) (1 / 2)) := by
  rw [← mixtureLaw_half_eq_ouLaw,
    mixtureLaw_eq_withDensity (Measure.dirac (0 : ℝ)) halfScale halfVariance_ne_zero]
  infer_instance

/-- The actual conditional residual fibers for deterministic zero input are
singular to the actual nondegenerate half-OU marginal almost everywhere. -/
lemma condKernel_dirac_zero_mutuallySingular :
    ∀ᵐ y ∂(rotatedPairLaw (Measure.dirac (0 : ℝ))).fst,
      (rotatedPairLaw (Measure.dirac (0 : ℝ))).condKernel y ⟂ₘ
        ouLaw (Measure.dirac (0 : ℝ)) (1 / 2) := by
  letI := nullSingleton_ouLaw_dirac_zero
  filter_upwards [residualPosteriorKernel_eq_condKernel (Measure.dirac (0 : ℝ))] with y hy
  rw [← hy, residualPosteriorKernel_dirac_zero]
  exact mutuallySingular_dirac _ _

/-- Consequently, the absolute-continuity premise required by the generic
conditional Gibbs theorem is genuinely false in this degenerate MGF/finite-
moment case; positive output smoothing alone does not supply it. -/
lemma condKernel_dirac_zero_not_absolutelyContinuous :
    ∀ᵐ y ∂(rotatedPairLaw (Measure.dirac (0 : ℝ))).fst,
      ¬ (rotatedPairLaw (Measure.dirac (0 : ℝ))).condKernel y ≪
        ouLaw (Measure.dirac (0 : ℝ)) (1 / 2) := by
  filter_upwards [condKernel_dirac_zero_mutuallySingular] with y hy hac
  have hzero := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac hy
  have huniv := congrArg (fun ν : Measure ℝ ↦ ν Set.univ) hzero
  simpa using huniv

end
end GaussianZ.OUModel


namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-- The singular example nevertheless satisfies the exact vector MGF predicate
used by the source, for every nonnegative subgaussian constant. -/
lemma hasSubgaussianMGF_dirac_zero {K : ℝ} (hK : 0 ≤ K) :
    HasSubgaussianMGF (Measure.dirac (0 : ℝ)) K := by
  intro t
  refine ⟨integrable_dirac (by simp), ?_⟩
  simp only [integral_dirac, inner_zero_right, Real.exp_zero]
  exact Real.one_le_exp (by positivity)

end
end GaussianZ.OUModel
