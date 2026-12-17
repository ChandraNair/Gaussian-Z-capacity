import GaussianZ.RD.GaussianCloud

/-!
# Normalization of the finite-dimensional Gaussian cloud weight

The exponential weight is identified with a product of Mathlib's scalar Gaussian
PDFs.  This proves that it is a genuine density, not merely an algebraic weight
with a Gaussian-looking exponent.
-/

namespace GaussianZ.RD

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set WithLp
open scoped ENNReal NNReal InnerProductSpace

variable {ι : Type*} [Fintype ι]

lemma gaussian_exp_normalizer_eq {ell : ℝ} (hell : 0 < ell) :
    Real.exp (-(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * ell)) =
      ((Real.sqrt (2 * Real.pi * ell))⁻¹) ^ Fintype.card ι := by
  have hc : 0 < 2 * Real.pi * ell := by positivity
  have hs : 0 < Real.sqrt (2 * Real.pi * ell) := Real.sqrt_pos.mpr hc
  calc
    Real.exp (-(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * ell)) =
        Real.exp (-Real.log ((Real.sqrt (2 * Real.pi * ell)) ^ Fintype.card ι)) := by
      apply congrArg Real.exp
      rw [Real.log_pow, Real.log_sqrt hc.le]
      ring
    _ = ((Real.sqrt (2 * Real.pi * ell)) ^ Fintype.card ι)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (pow_pos hs _)]
    _ = ((Real.sqrt (2 * Real.pi * ell))⁻¹) ^ Fintype.card ι := by rw [inv_pow]

lemma gaussian_exp_logDensity_eq_prod {ell : ℝ} (hell : 0 < ell)
    (y : EuclideanSpace ℝ ι) (x : ι → ℝ) :
    Real.exp (gaussianLogDensity ell (y - toLp 2 x)) =
      ∏ i, gaussianPDFReal (y i) ⟨ell, hell.le⟩ (x i) := by
  have hnorm := gaussian_exp_normalizer_eq (ι := ι) hell
  have hs : (∑ i, (x i - y i) ^ 2) = ∑ i, (y i - x i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [gaussianLogDensity, gaussianPDFReal, EuclideanSpace.real_norm_sq_eq,
    PiLp.sub_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  change Real.exp (-(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * ell) -
      (∑ i, (y i - x i) ^ 2) / (2 * ell)) =
    ((Real.sqrt (2 * Real.pi * ell))⁻¹) ^ Fintype.card ι *
      ∏ i, Real.exp (-(x i - y i) ^ 2 / (2 * ell))
  rw [← hnorm, ← Real.exp_sum]
  simp_rw [neg_div]
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, hs, ← Real.exp_add]
  congr 1

lemma integrable_and_integral_gaussianLogDensity_exp {ell : ℝ} (hell : 0 < ell)
    (y : EuclideanSpace ℝ ι) :
    Integrable (fun q : EuclideanSpace ℝ ι ↦ Real.exp (gaussianLogDensity ell (y - q))) ∧
      ∫ q, Real.exp (gaussianLogDensity ell (y - q)) = 1 := by
  let v : ℝ≥0 := ⟨ell, hell.le⟩
  have hv : v ≠ 0 := by
    intro h
    have hc := congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) h
    change ell = 0 at hc
    exact hell.ne' hc
  have hIntProd : Integrable (fun x : ι → ℝ ↦
      ∏ i, gaussianPDFReal (y i) v (x i)) (Measure.pi fun _ ↦ volume) := by
    exact Integrable.fintype_prod (fun i ↦ integrable_gaussianPDFReal _ _)
  have hIntComp : Integrable (fun x : ι → ℝ ↦
      Real.exp (gaussianLogDensity ell (y - toLp 2 x))) (Measure.pi fun _ ↦ volume) := by
    apply hIntProd.congr
    exact ae_of_all _ fun x ↦ by
      symm
      simpa only [v] using gaussian_exp_logDensity_eq_prod hell y x
  have hm : MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ)) := by
    simpa only [MeasurableEquiv.coe_toLp] using PiLp.volume_preserving_toLp ι
  have hgm : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ ι ↦ Real.exp (gaussianLogDensity ell (y - q))) volume := by
    unfold gaussianLogDensity
    fun_prop
  have hIntTarget : Integrable
      (fun q : EuclideanSpace ℝ ι ↦ Real.exp (gaussianLogDensity ell (y - q))) := by
    have hiff := hm.integrable_comp hgm
    apply hiff.mp
    simpa only [Function.comp_def, MeasurableEquiv.coe_toLp, volume_pi] using hIntComp
  refine ⟨hIntTarget, ?_⟩
  have hTransport := hm.integral_comp'
    (fun q : EuclideanSpace ℝ ι ↦ Real.exp (gaussianLogDensity ell (y - q)))
  calc
    (∫ q, Real.exp (gaussianLogDensity ell (y - q))) =
        ∫ x : ι → ℝ, Real.exp (gaussianLogDensity ell (y - toLp 2 x)) := by
      simpa only [MeasurableEquiv.coe_toLp] using hTransport.symm
    _ = ∫ x : ι → ℝ, ∏ i, gaussianPDFReal (y i) v (x i) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by simpa only [v] using gaussian_exp_logDensity_eq_prod hell y x
    _ = 1 := by
      rw [volume_pi, integral_fintype_prod_eq_prod]
      simp [integral_gaussianPDFReal_eq_one _ hv]

lemma integrable_gaussianLogDensity_exp {ell : ℝ} (hell : 0 < ell)
    (y : EuclideanSpace ℝ ι) :
    Integrable (fun q : EuclideanSpace ℝ ι ↦ Real.exp (gaussianLogDensity ell (y - q))) :=
  (integrable_and_integral_gaussianLogDensity_exp hell y).1

lemma integral_gaussianLogDensity_exp_eq_one {ell : ℝ} (hell : 0 < ell)
    (y : EuclideanSpace ℝ ι) :
    ∫ q, Real.exp (gaussianLogDensity ell (y - q)) = 1 :=
  (integrable_and_integral_gaussianLogDensity_exp hell y).2

/-- The isotropic Gaussian weight integrates to one over the finite-dimensional
volume measure, for every center and every coordinate type, including empty `ι`. -/
theorem lintegral_gaussianWeight_volume {ell : ℝ} (hell : 0 < ell)
    (y : EuclideanSpace ℝ ι) : ∫⁻ q, gaussianWeight ell y q ∂volume = 1 := by
  change (∫⁻ q, ENNReal.ofReal (Real.exp (gaussianLogDensity ell (y - q))) ∂volume) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianLogDensity_exp hell y)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), integral_gaussianLogDensity_exp_eq_one hell]
  exact ENNReal.ofReal_one

end
end GaussianZ.RD
