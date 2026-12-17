import GaussianZ.Analysis.OUHalfRegularity
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

set_option maxHeartbeats 800000

/-!
# Smoothness of arbitrary positive-variance Gaussian mixtures

The proof uses the exact Fourier transform of a shifted Gaussian.  The mixing
integral enters the Fourier integrand only through a unit-modulus phase, so
all polynomial moments are integrable without any moment assumption on the
source law.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology Complex FourierTransform ContDiff

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma integrable_exp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E ↦ Real.exp (-b * ‖x‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := E) (b := (b : ℂ)) (by exact_mod_cast hb) 0 0).norm
  convert h using 1
  ext x
  simp [Complex.norm_exp, Complex.mul_re]
  norm_cast
  exact Or.inl rfl

lemma integrable_norm_two_mul_pow_mul_exp_neg_mul_norm_sq {b : ℝ}
    (hb : 0 < b) (n : ℕ) :
    Integrable (fun x : E ↦ ‖x‖ ^ (2 * n) * Real.exp (-b * ‖x‖ ^ 2)) := by
  let c : ℝ := b / 2
  have hc : 0 < c := by dsimp [c]; positivity
  refine Integrable.mono'
    ((integrable_exp_neg_mul_norm_sq (E := E) hc).const_mul
      ((n.factorial : ℝ) / c ^ n)) (by fun_prop) ?_
  filter_upwards with x
  have hfac := pow_div_factorial_le_exp (c * ‖x‖ ^ 2) (by positivity) n
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hfac' : (c * ‖x‖ ^ 2) ^ n ≤ n.factorial * Real.exp (c * ‖x‖ ^ 2) := by
    have := (div_le_iff₀ hn).mp hfac
    nlinarith [this]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    ‖x‖ ^ (2 * n) * Real.exp (-b * ‖x‖ ^ 2) =
        (c ^ n)⁻¹ * ((c * ‖x‖ ^ 2) ^ n * Real.exp (-b * ‖x‖ ^ 2)) := by
      rw [mul_pow, pow_mul]
      field_simp
    _ ≤ (c ^ n)⁻¹ * ((n.factorial * Real.exp (c * ‖x‖ ^ 2)) *
        Real.exp (-b * ‖x‖ ^ 2)) := by
      gcongr
    _ = (n.factorial : ℝ) / c ^ n *
        (Real.exp (c * ‖x‖ ^ 2) * Real.exp (-b * ‖x‖ ^ 2)) := by
      field_simp
    _ = (n.factorial : ℝ) / c ^ n * Real.exp (-c * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]
      congr 2
      dsimp [c]
      ring

namespace FourierMixture

noncomputable section

variable (μ : Measure E) [IsProbabilityMeasure μ]

/-- The Fourier-space Gaussian kernel, before mixing over the source.  The
positive parameter `b` is the decay parameter of the real-space Gaussian. -/
def kernel (a b : ℝ) (h z : E) : ℂ :=
  Complex.exp (-(Real.pi ^ 2 / b : ℂ) * (‖z‖ : ℂ) ^ 2 +
    2 * Real.pi * Complex.I * (inner ℝ (a • h) z : ℂ))

/-- The mixed Fourier-space integrand.  No differentiability in `z` is
assumed here; it follows after taking the Fourier transform. -/
def source (a b : ℝ) (z : E) : ℂ :=
  ∫ h, kernel a b h z ∂μ

lemma kernel_eq_exp_mul (a b : ℝ) (h z : E) :
    kernel a b h z =
      Complex.exp (-(Real.pi ^ 2 / b : ℂ) * (‖z‖ : ℂ) ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (a • h) z : ℂ)) := by
  rw [kernel, ← Complex.exp_add]

lemma source_eq_exp_mul_integral (a b : ℝ) (z : E) :
    source μ a b z =
      Complex.exp (-(Real.pi ^ 2 / b : ℂ) * (‖z‖ : ℂ) ^ 2) *
        ∫ h, Complex.exp (2 * Real.pi * Complex.I *
          (inner ℝ (a • h) z : ℂ)) ∂μ := by
  rw [source]
  simp_rw [kernel_eq_exp_mul]
  rw [integral_const_mul]

lemma kernel_continuous (a b : ℝ) :
    Continuous (fun p : E × E ↦ kernel a b p.1 p.2) := by
  unfold kernel
  fun_prop

lemma source_aesStronglyMeasurable (a b : ℝ) :
    AEStronglyMeasurable (source μ a b) := by
  exact ((kernel_continuous a b).comp continuous_swap).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

lemma norm_phase_integral_le_one (a : ℝ) (z : E) :
    ‖∫ h, Complex.exp (2 * Real.pi * Complex.I *
      (inner ℝ (a • h) z : ℂ)) ∂μ‖ ≤ 1 := by
  calc
    _ ≤ ∫ h, ‖Complex.exp (2 * Real.pi * Complex.I *
        (inner ℝ (a • h) z : ℂ))‖ ∂μ := norm_integral_le_integral_norm _
    _ = 1 := by
      simp [Complex.norm_exp, Complex.mul_re]

lemma norm_source_le (a : ℝ) {b : ℝ} (hb : 0 < b) (z : E) :
    ‖source μ a b z‖ ≤ Real.exp (-(Real.pi ^ 2 / b) * ‖z‖ ^ 2) := by
  rw [source_eq_exp_mul_integral, norm_mul]
  have hgauss : ‖Complex.exp (-(Real.pi ^ 2 / b : ℂ) * (‖z‖ : ℂ) ^ 2)‖ =
      Real.exp (-(Real.pi ^ 2 / b) * ‖z‖ ^ 2) := by
    simp only [Complex.norm_exp]
    congr 1
    norm_cast
  rw [hgauss]
  calc
    _ ≤ Real.exp (-(Real.pi ^ 2 / b) * ‖z‖ ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left (norm_phase_integral_le_one μ a z)
        (Real.exp_pos _).le
    _ = _ := mul_one _

lemma integrable_norm_pow_mul_exp_neg_mul_norm_sq {b : ℝ}
    (hb : 0 < b) (n : ℕ) :
    Integrable (fun x : E ↦ ‖x‖ ^ n * Real.exp (-b * ‖x‖ ^ 2)) := by
  refine Integrable.mono'
    ((integrable_exp_neg_mul_norm_sq (E := E) hb).add
      (integrable_norm_two_mul_pow_mul_exp_neg_mul_norm_sq (E := E) hb n))
    (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hx : ‖x‖ ≤ 1
  · have hpow : ‖x‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
    calc
      _ ≤ Real.exp (-b * ‖x‖ ^ 2) :=
        mul_le_of_le_one_left (Real.exp_pos _).le hpow
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hx' : 1 ≤ ‖x‖ := le_of_not_ge hx
    have hn : n ≤ 2 * n := by omega
    have hpow : ‖x‖ ^ n ≤ ‖x‖ ^ (2 * n) := pow_le_pow_right₀ hx' hn
    calc
      _ ≤ ‖x‖ ^ (2 * n) * Real.exp (-b * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ ≤ _ := le_add_of_nonneg_left (Real.exp_pos _).le

lemma integrable_norm_pow_mul_norm_source (a : ℝ) {b : ℝ}
    (hb : 0 < b) (n : ℕ) :
    Integrable (fun z : E ↦ ‖z‖ ^ n * ‖source μ a b z‖) := by
  refine Integrable.mono'
    (integrable_norm_pow_mul_exp_neg_mul_norm_sq (E := E)
      (div_pos (sq_pos_of_pos Real.pi_pos) hb) n)
    ((measurable_id.norm.pow_const n).aestronglyMeasurable.mul
      (source_aesStronglyMeasurable μ a b).norm) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_source_le μ a hb z) (by positivity)

lemma contDiff_fourier_source (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ContDiff ℝ ∞ (𝓕 (source μ a b)) := by
  apply Real.contDiff_fourier
  intro n hn
  exact integrable_norm_pow_mul_norm_source μ a hb n

lemma integrable_kernel_right (a : ℝ) {b : ℝ} (hb : 0 < b) (h z : E) :
    Integrable (fun w : E ↦ kernel a b h w) := by
  unfold kernel
  exact GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (by exact_mod_cast div_pos (sq_pos_of_pos Real.pi_pos) hb)
    (2 * Real.pi * Complex.I) (a • h)

lemma norm_kernel (a b : ℝ) (h z : E) :
    ‖kernel a b h z‖ = Real.exp (-(Real.pi ^ 2 / b) * ‖z‖ ^ 2) := by
  rw [kernel, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]
  norm_cast
  ring

lemma integrable_kernel_left (a : ℝ) {b : ℝ} (hb : 0 < b) (z : E) :
    Integrable (fun h : E ↦ kernel a b h z) μ := by
  apply Integrable.of_bound ((kernel_continuous a b).comp
      (Continuous.prodMk_left z)).aestronglyMeasurable
    (Real.exp (-(Real.pi ^ 2 / b) * ‖z‖ ^ 2))
  filter_upwards with h
  exact (norm_kernel a b h z).le

lemma integrable_phase_kernel_prod (a : ℝ) {b : ℝ} (hb : 0 < b) (y : E) :
    Integrable (Function.uncurry (fun z h ↦
      Complex.exp (((-2 * Real.pi * inner ℝ z y : ℝ) : ℂ) * Complex.I) *
        kernel a b h z)) (volume.prod μ) := by
  refine Integrable.mono'
    ((integrable_exp_neg_mul_norm_sq (E := E)
      (div_pos (sq_pos_of_pos Real.pi_pos) hb)).mul_prod
      (integrable_const (1 : ℝ)))
    (Continuous.aestronglyMeasurable (by
      unfold kernel
      fun_prop)) ?_
  filter_upwards with p
  rcases p with ⟨z, h⟩
  change ‖Complex.exp (((-2 * Real.pi * inner ℝ z y : ℝ) : ℂ) * Complex.I) *
    kernel a b h z‖ ≤ Real.exp (-(Real.pi ^ 2 / b) * ‖z‖ ^ 2) * 1
  rw [norm_mul, norm_kernel]
  have hphase : ‖Complex.exp (((-2 * Real.pi * inner ℝ z y : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  rw [hphase, one_mul, mul_one]

lemma fourier_source_eq_integral (a : ℝ) {b : ℝ} (hb : 0 < b) (y : E) :
    𝓕 (source μ a b) y = ∫ h, 𝓕 (kernel a b h) y ∂μ := by
  rw [Real.fourier_eq']
  unfold source
  simp_rw [smul_eq_mul, ← integral_const_mul]
  rw [integral_integral_swap (integrable_phase_kernel_prod μ a hb y)]
  simp_rw [Real.fourier_eq', smul_eq_mul]

end
end FourierMixture

open FourierMixture

private def mixtureFourierDecay (v : ℝ≥0) : ℝ := (2 * (v : ℝ))⁻¹

private def mixtureFourierAmplitude (v : ℝ≥0) : ℝ :=
  vectorGaussianNormalizer (E := E) v *
    (Real.pi / mixtureFourierDecay v) ^ (Module.finrank ℝ E / 2 : ℝ)

lemma fourier_scaled_kernel_eq_vectorGaussianDensity
    (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (h y : E) :
    (mixtureFourierAmplitude (E := E) v : ℂ) *
      𝓕 (kernel a (mixtureFourierDecay v) h) y =
    (vectorGaussianDensity v (a • h) y : ℂ) := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  let b : ℝ := mixtureFourierDecay v
  let C : ℝ := vectorGaussianNormalizer (E := E) v
  let A : ℝ := mixtureFourierAmplitude (E := E) v
  change (A : ℂ) * 𝓕 (kernel a b h) y = _
  have hAdef : A = C * (Real.pi / b) ^ (Module.finrank ℝ E / 2 : ℝ) := rfl
  have hbdef : b = (2 * (v : ℝ))⁻¹ := rfl
  have hb : 0 < b := by dsimp [b, mixtureFourierDecay]; positivity
  have hB : (0 : ℝ) < (Real.pi ^ 2 / b : ℂ).re := by
    exact_mod_cast div_pos (sq_pos_of_pos Real.pi_pos) hb
  have hfour := fourier_gaussian_innerProductSpace'
    (V := E) (b := (Real.pi ^ 2 / b : ℂ)) hB (a • h) y
  have hbase : Real.pi / (Real.pi ^ 2 / b) = (Real.pi / b)⁻¹ := by
    field_simp [ne_of_gt Real.pi_pos, ne_of_gt hb]
  have hbaseC : (Real.pi : ℂ) / (Real.pi ^ 2 / b : ℂ) =
      (((Real.pi / b)⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast hbase
  have hA : (A : ℂ) * ((Real.pi : ℂ) / (Real.pi ^ 2 / b : ℂ)) ^
      (Module.finrank ℝ E / 2 : ℂ) = (C : ℂ) := by
    rw [hbaseC, show (Module.finrank ℝ E / 2 : ℂ) =
      ((Module.finrank ℝ E / 2 : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_cpow (inv_nonneg.mpr (div_nonneg Real.pi_pos.le hb.le))]
    change ((C * (Real.pi / b) ^ (Module.finrank ℝ E / 2 : ℝ) : ℝ) : ℂ) *
      (((Real.pi / b)⁻¹ ^ (Module.finrank ℝ E / 2 : ℝ) : ℝ) : ℂ) = (C : ℂ)
    rw [← Complex.ofReal_mul, Real.inv_rpow
      (div_nonneg Real.pi_pos.le hb.le)]
    norm_cast
    rw [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos
      (div_pos Real.pi_pos hb) _).ne', mul_one]
  change (A : ℂ) * 𝓕 (kernel a b h) y = _
  rw [show 𝓕 (kernel a b h) y =
    ((Real.pi : ℂ) / (Real.pi ^ 2 / b : ℂ)) ^ (Module.finrank ℝ E / 2 : ℂ) *
      Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖a • h - y‖ : ℂ) ^ 2 /
        (Real.pi ^ 2 / b : ℂ)) by
    unfold kernel
    convert hfour using 1 <;> norm_cast]
  rw [← mul_assoc, hA]
  unfold vectorGaussianDensity
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  dsimp [C, b, mixtureFourierDecay]
  rw [norm_sub_rev]
  push_cast
  field_simp

variable (μ : Measure E) [IsProbabilityMeasure μ]

lemma amplitude_mul_fourier_source (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : E) :
    (mixtureFourierAmplitude (E := E) v : ℂ) *
        𝓕 (source μ a (mixtureFourierDecay v)) y =
      (vectorMixtureDensity μ a v y : ℂ) := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hb : 0 < mixtureFourierDecay v := by
    unfold mixtureFourierDecay
    positivity
  calc
    (mixtureFourierAmplitude (E := E) v : ℂ) *
        𝓕 (source μ a (mixtureFourierDecay v)) y =
        ∫ h, (mixtureFourierAmplitude (E := E) v : ℂ) *
          𝓕 (kernel a (mixtureFourierDecay v) h) y ∂μ := by
      rw [fourier_source_eq_integral μ a hb y, integral_const_mul]
    _ = ∫ h, (vectorGaussianDensity v (a • h) y : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards with h
      exact fourier_scaled_kernel_eq_vectorGaussianDensity (E := E) a hv h y
    _ = (vectorMixtureDensity μ a v y : ℂ) := integral_ofReal

/-- An arbitrary Gaussian mixture with strictly positive noise is smooth.
The source measure is only required to be a probability measure: no moments,
support restrictions, smoothness, or finite relative entropy are assumed. -/
theorem contDiff_vectorMixtureDensity (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ContDiff ℝ ∞ (vectorMixtureDensity μ a v) := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hb : 0 < mixtureFourierDecay v := by
    unfold mixtureFourierDecay
    positivity
  have heq : vectorMixtureDensity μ a v = fun y ↦
      mixtureFourierAmplitude (E := E) v *
        (𝓕 (source μ a (mixtureFourierDecay v)) y).re := by
    funext y
    have h := (amplitude_mul_fourier_source μ a hv y).symm
    calc
      vectorMixtureDensity μ a v y = (vectorMixtureDensity μ a v y : ℂ).re := rfl
      _ = ((mixtureFourierAmplitude (E := E) v : ℂ) *
          𝓕 (source μ a (mixtureFourierDecay v)) y).re := congrArg Complex.re h
      _ = mixtureFourierAmplitude (E := E) v *
          (𝓕 (source μ a (mixtureFourierDecay v)) y).re := by simp
  rw [heq]
  exact contDiff_const.mul
    (Complex.reCLM.contDiff.comp (contDiff_fourier_source μ a hb))

/-- The canonical positive-noise OU mixture is smooth for every source law,
including in dimension zero. -/
theorem contDiff_vectorMixtureDensity_ou (z : ℝ) (hz1 : z < 1) :
    ContDiff ℝ ∞
      (vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z)) :=
  contDiff_vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance_ne_zero hz1)

/-- Smoothness of the exact half-time OU mixture, without moment or entropy
assumptions on its source. -/
theorem contDiff_vectorMixtureDensity_half :
    ContDiff ℝ ∞
      (vectorMixtureDensity μ vectorHalfScale vectorHalfVariance) :=
  contDiff_vectorMixtureDensity μ vectorHalfScale vectorHalfVariance_ne_zero

#print axioms GaussianZ.OUModel.contDiff_vectorMixtureDensity
#print axioms GaussianZ.OUModel.contDiff_vectorMixtureDensity_ou
#print axioms GaussianZ.OUModel.contDiff_vectorMixtureDensity_half

end
end GaussianZ.OUModel
