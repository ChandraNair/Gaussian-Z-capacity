import Mathlib

/-!
# Gaussian differential entropy and cross entropy

Independent measure-level verification of the scalar special case of the
standard identity used four times in frozen `prop:deficit`.  No project Lean
file is imported.  `differentialEntropy` is defined from the actual Radon--
Nikodym derivative with respect to Lebesgue measure and KL is Mathlib's
`InformationTheory.klDiv`, not a scalar alias.
-/
namespace GaussianZ.GaussianCrossEntropy

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

/-- Differential entropy in nats of a law with a Lebesgue density. -/
def differentialEntropy (μ : Measure ℝ) : ℝ := -∫ x, llr μ volume x ∂μ

/-- `h(γ_{m,v})`, with the mean omitted because it does not affect entropy. -/
def gaussianEntropyReal (v : ℝ≥0) : ℝ :=
  (1 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1 + Real.log (v : ℝ))

lemma log_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    Real.log (gaussianPDFReal m v x) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) -
        (x - m) ^ 2 / (2 * (v : ℝ)) := by
  have hvR : (0 : ℝ) < (v : ℝ) := by
    exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hsqrt : √(2 * Real.pi * (v : ℝ)) ≠ 0 := by positivity
  rw [gaussianPDFReal, Real.log_mul (inv_ne_zero hsqrt) (Real.exp_ne_zero _),
    Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
  ring

lemma integrable_centered_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x => (x - m) ^ 2) (gaussianReal m v) := by
  have hmem : MemLp (fun x : ℝ => x - m) 2 (gaussianReal m v) := by
    convert (memLp_id_gaussianReal (μ := m) (v := v) 2).sub (memLp_const m) using 1 <;>
      norm_num
    ext x
    rfl
  exact hmem.integrable_sq

/-- Expectation of the negative Gaussian log-density, up to its sign. -/
theorem integral_log_gaussianPDFReal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hint : Integrable (fun x => (x - m) ^ 2) μ) :
    ∫ x, Real.log (gaussianPDFReal m v x) ∂μ =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) -
        (∫ x, (x - m) ^ 2 ∂μ) / (2 * (v : ℝ)) := by
  simp_rw [log_gaussianPDFReal m hv]
  rw [integral_sub (integrable_const _) (hint.div_const _), integral_const,
    integral_div]
  simp

/-- Entropy evaluation for the actual scalar Gaussian measure. -/
theorem differentialEntropy_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    differentialEntropy (gaussianReal m v) = gaussianEntropyReal v := by
  have hvn : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hlogprod : Real.log (2 * Real.pi * (v : ℝ)) =
      Real.log (2 * Real.pi) + Real.log (v : ℝ) := Real.log_mul h2pi hvn
  have hint := integrable_centered_sq_gaussianReal m v
  have hgaussInt := integral_log_gaussianPDFReal (μ := gaussianReal m v) m hv hint
  have hvar : ∫ x, (x - m) ^ 2 ∂(gaussianReal m v) = (v : ℝ) := by
    rw [← variance_fun_id_gaussianReal (μ := m) (v := v),
      variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal]
  have hlog : llr (gaussianReal m v) volume =ᵐ[gaussianReal m v]
      fun x => Real.log (gaussianPDFReal m v x) := by
    filter_upwards [(gaussianReal_absolutelyContinuous m hv).ae_le
      (rnDeriv_gaussianReal m v)] with x hx
    simp [llr, hx]
  unfold differentialEntropy gaussianEntropyReal
  rw [integral_congr_ae hlog, hgaussInt, hvar, hlogprod]
  field_simp [hvn]
  ring

/-- Log-likelihood decomposition through the common Lebesgue reference. -/
lemma llr_volume_eq_llr_gaussian_add_log_pdf
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hμvol : μ ≪ volume) (hμγ : μ ≪ gaussianReal m v) :
    llr μ volume =ᵐ[μ] fun x =>
      llr μ (gaussianReal m v) x + Real.log (gaussianPDFReal m v x) := by
  have hγvol : gaussianReal m v ≪ volume := gaussianReal_absolutelyContinuous m hv
  filter_upwards [hμγ.ae_le (Measure.rnDeriv_mul_rnDeriv'
      (μ := μ) (ν := gaussianReal m v) (κ := volume) hγvol),
    hμvol.ae_le (rnDeriv_gaussianReal m v),
    Measure.rnDeriv_pos hμγ,
    hμγ.ae_le (Measure.rnDeriv_lt_top μ (gaussianReal m v))] with x hchain hgpdf hpos htop
  have hf0 : (μ.rnDeriv (gaussianReal m v) x).toReal ≠ 0 := by
    rw [ENNReal.toReal_ne_zero]
    exact ⟨hpos.ne', htop.ne⟩
  have hg0 : (gaussianPDF m v x).toReal ≠ 0 := by
    simp only [toReal_gaussianPDF]
    exact (gaussianPDFReal_pos m v x hv).ne'
  rw [Pi.mul_apply, hgpdf] at hchain
  simp only [llr, toReal_gaussianPDF]
  rw [← hchain, ENNReal.toReal_mul, Real.log_mul hf0 hg0, toReal_gaussianPDF]

/-- Actual scalar Gaussian cross-entropy identity.  In particular, the KL term
is subtracted, with no sign reversal or replacement by a product-marginal KL. -/
theorem differentialEntropy_sub_gaussianEntropy
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hμvol : μ ≪ volume) (hμγ : μ ≪ gaussianReal m v)
    (hllr : Integrable (llr μ (gaussianReal m v)) μ)
    (hint : Integrable (fun x => (x - m) ^ 2) μ) :
    differentialEntropy μ - gaussianEntropyReal v =
      ((∫ x, (x - m) ^ 2 ∂μ) - (v : ℝ)) / (2 * (v : ℝ)) -
        (InformationTheory.klDiv μ (gaussianReal m v)).toReal := by
  have hvn : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hlogprod : Real.log (2 * Real.pi * (v : ℝ)) =
      Real.log (2 * Real.pi) + Real.log (v : ℝ) := Real.log_mul h2pi hvn
  have hlog : llr μ volume =ᵐ[μ] fun x =>
      llr μ (gaussianReal m v) x + Real.log (gaussianPDFReal m v x) :=
    llr_volume_eq_llr_gaussian_add_log_pdf m hv hμvol hμγ
  have hgint : Integrable (fun x => Real.log (gaussianPDFReal m v x)) μ := by
    simp_rw [log_gaussianPDFReal m hv]
    exact (integrable_const _).sub (hint.div_const _)
  have hgaussInt := integral_log_gaussianPDFReal (μ := μ) m hv hint
  have hown : ∫ x, llr μ volume x ∂μ =
      (InformationTheory.klDiv μ (gaussianReal m v)).toReal +
        ∫ x, Real.log (gaussianPDFReal m v x) ∂μ := by
    rw [integral_congr_ae hlog, integral_add hllr hgint,
      InformationTheory.toReal_klDiv_of_measure_eq hμγ (by simp)]
  unfold differentialEntropy gaussianEntropyReal
  rw [hown, hgaussInt, hlogprod]
  field_simp [hvn]
  ring


/-- Sign check and the scalar Gaussian maximum-entropy consequence when the
reference mean and centered second moment match the trial law. -/
theorem differentialEntropy_le_gaussianEntropy_of_moments
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hμvol : μ ≪ volume) (hμγ : μ ≪ gaussianReal m v)
    (hllr : Integrable (llr μ (gaussianReal m v)) μ)
    (hint : Integrable (fun x => (x - m) ^ 2) μ)
    (hmoment : ∫ x, (x - m) ^ 2 ∂μ = (v : ℝ)) :
    differentialEntropy μ ≤ gaussianEntropyReal v := by
  have h := differentialEntropy_sub_gaussianEntropy m hv hμvol hμγ hllr hint
  rw [hmoment, sub_self, zero_div, zero_sub] at h
  have hD : 0 ≤ (InformationTheory.klDiv μ (gaussianReal m v)).toReal :=
    ENNReal.toReal_nonneg
  linarith

#print axioms GaussianZ.GaussianCrossEntropy.log_gaussianPDFReal
#print axioms GaussianZ.GaussianCrossEntropy.differentialEntropy_gaussianReal
#print axioms GaussianZ.GaussianCrossEntropy.llr_volume_eq_llr_gaussian_add_log_pdf
#print axioms GaussianZ.GaussianCrossEntropy.differentialEntropy_sub_gaussianEntropy
#print axioms GaussianZ.GaussianCrossEntropy.differentialEntropy_le_gaussianEntropy_of_moments

end
end GaussianZ.GaussianCrossEntropy
