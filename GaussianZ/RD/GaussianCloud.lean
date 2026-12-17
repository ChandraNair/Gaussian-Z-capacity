import GaussianZ.RD.NormalizedCloud

/-!
# Finite-dimensional Gaussian cloud posteriors

The isotropic Gaussian weight is defined on every `EuclideanSpace ℝ ι`, including
`ι` empty.  It is an RN weight against an arbitrary reference law `ξ`; atoms of
`ξ` require no special case.  The main identity is the pointwise cloud identity

`D(K_ξ(y) || ξ) + (2ℓ)⁻¹ ∫ ‖y-q‖² K_ξ(y,dq)
 = -log cloud_ξ(y) - card(ι)/2 * log(2πℓ)`.

Only posterior quadratic integrability is assumed for that identity.  RD
attainment, optimality of `ξ`, and differential-entropy regularity are not
assumed.
-/

namespace GaussianZ.RD

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- Logarithm of the isotropic Gaussian density, with its exact dimension-dependent
normalization.  The argument is the displacement `y-q`. -/
def gaussianLogDensity (ell : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * ell) - ‖x‖ ^ 2 / (2 * ell)

/-- The Gaussian weight entering the RN cloud posterior. -/
def gaussianWeight (ell : ℝ) (y q : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (gaussianLogDensity ell (y - q)))

lemma gaussianLogDensity_sub (ell : ℝ) (y q : EuclideanSpace ℝ ι) :
    gaussianLogDensity ell (y - q) =
      -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * ell) -
        ‖y - q‖ ^ 2 / (2 * ell) := rfl

lemma measurable_gaussianWeight (ell : ℝ) :
    Measurable (Function.uncurry (gaussianWeight (ι := ι) ell)) := by
  unfold gaussianWeight gaussianLogDensity Function.uncurry
  fun_prop

lemma gaussianWeight_pos (ell : ℝ) (y q : EuclideanSpace ℝ ι) :
    0 < gaussianWeight (ι := ι) ell y q := by
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

lemma gaussianWeight_le_normalizer {ell : ℝ} (hell : 0 < ell)
    (y q : EuclideanSpace ℝ ι) :
    gaussianWeight (ι := ι) ell y q ≤
      ENNReal.ofReal (Real.exp (-(Fintype.card ι : ℝ) / 2 *
        Real.log (2 * Real.pi * ell))) := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ ‖y - q‖ ^ 2 / (2 * ell) := by positivity
  rw [gaussianLogDensity_sub]
  linarith

lemma gaussianWeight_bounded {ell : ℝ} (hell : 0 < ell) :
    ∃ B : ℝ≥0, ∀ y q : EuclideanSpace ℝ ι, gaussianWeight ell y q ≤ B := by
  let B : ℝ≥0 := ⟨Real.exp (-(Fintype.card ι : ℝ) / 2 *
    Real.log (2 * Real.pi * ell)), (Real.exp_pos _).le⟩
  refine ⟨B, fun y q ↦ (gaussianWeight_le_normalizer hell y q).trans_eq ?_⟩
  rw [ENNReal.ofReal_eq_coe_nnreal]
  congr
  positivity

lemma gaussianCloudMass_pos (ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ξ]
    (ell : ℝ) (y : EuclideanSpace ℝ ι) : 0 < cloudMass ξ (gaussianWeight ell) y := by
  exact cloudMass_pos ξ (measurable_gaussianWeight ell) (gaussianWeight_pos ell) y

lemma gaussianCloudMass_lt_top (ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) (y : EuclideanSpace ℝ ι) :
    cloudMass ξ (gaussianWeight ell) y < ∞ := by
  obtain ⟨B, hB⟩ := gaussianWeight_bounded (ι := ι) hell
  exact cloudMass_lt_top_of_bounded ξ hB y

/-- Every nondegenerate Gaussian cloud is a genuine Markov kernel. -/
lemma isMarkovKernel_gaussianCloud (ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ξ] {ell : ℝ} (hell : 0 < ell) :
    IsMarkovKernel (cloudKernel ξ (gaussianWeight ell)) := by
  apply isMarkovKernel_cloudKernel ξ (measurable_gaussianWeight ell)
  · exact fun y ↦ (gaussianCloudMass_pos ξ ell y).ne'
  · exact fun y ↦ (gaussianCloudMass_lt_top ξ hell y).ne

/-- The real cloud normalizer used in logarithmic identities. -/
def gaussianCloud (ξ : Measure (EuclideanSpace ℝ ι)) (ell : ℝ)
    (y : EuclideanSpace ℝ ι) : ℝ := (cloudMass ξ (gaussianWeight ell) y).toReal

lemma gaussianCloud_eq_integral (ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ξ] (ell : ℝ) (y : EuclideanSpace ℝ ι) :
    gaussianCloud ξ ell y =
      ∫ q, Real.exp (gaussianLogDensity ell (y - q)) ∂ξ := by
  change (∫⁻ q, ENNReal.ofReal (Real.exp (gaussianLogDensity ell (y - q))) ∂ξ).toReal = _
  rw [← integral_toReal]
  · apply integral_congr_ae
    exact ae_of_all _ fun q ↦ ENNReal.toReal_ofReal (Real.exp_pos _).le
  · exact (measurable_gaussianWeight ell).of_uncurry_left.aemeasurable
  · exact ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top

lemma gaussianCloud_pos (ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) (y : EuclideanSpace ℝ ι) : 0 < gaussianCloud ξ ell y := by
  exact ENNReal.toReal_pos (gaussianCloudMass_pos ξ ell y).ne'
    (gaussianCloudMass_lt_top ξ hell y).ne

/-- On each posterior fiber, the log likelihood ratio is the Gaussian exponent
minus the cloud log-normalizer. -/
lemma llr_gaussianCloud_ae (ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) (y : EuclideanSpace ℝ ι) :
    (fun q ↦ llr (cloudKernel ξ (gaussianWeight ell) y) ξ q) =ᵐ[cloudKernel ξ
      (gaussianWeight ell) y] fun q ↦
        -Real.log (gaussianCloud ξ ell y) + gaussianLogDensity ell (y - q) := by
  letI := isMarkovKernel_gaussianCloud ξ hell
  have hac := cloudKernel_absolutelyContinuous ξ (gaussianWeight ell) y
  have hrn := hac (rnDeriv_cloudKernel ξ (measurable_gaussianWeight ell) y)
  have hc : gaussianCloud ξ ell y ≠ 0 := (gaussianCloud_pos ξ hell y).ne'
  filter_upwards [hrn] with q hq
  change Real.log (((cloudKernel ξ (gaussianWeight ell) y).rnDeriv ξ q).toReal) = _
  rw [hq, normalizedCloudDensity, gaussianWeight, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  change Real.log ((gaussianCloud ξ ell y)⁻¹ *
    Real.exp (gaussianLogDensity ell (y - q))) = _
  rw [Real.log_mul (inv_ne_zero hc) (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]

lemma integrable_llr_gaussianCloud (ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ξ] {ell : ℝ} (hell : 0 < ell) (y : EuclideanSpace ℝ ι)
    (hdist : Integrable (fun q ↦ ‖y - q‖ ^ 2 / (2 * ell))
      (cloudKernel ξ (gaussianWeight ell) y)) :
    Integrable (llr (cloudKernel ξ (gaussianWeight ell) y) ξ)
      (cloudKernel ξ (gaussianWeight ell) y) := by
  letI := isMarkovKernel_gaussianCloud ξ hell
  rw [integrable_congr (llr_gaussianCloud_ae ξ hell y)]
  have hi : Integrable (fun q : EuclideanSpace ℝ ι ↦
      (-Real.log (gaussianCloud ξ ell y) - (Fintype.card ι : ℝ) / 2 *
        Real.log (2 * Real.pi * ell)) - ‖y - q‖ ^ 2 / (2 * ell))
      (cloudKernel ξ (gaussianWeight ell) y) := (integrable_const _).sub hdist
  apply hi.congr
  exact ae_of_all _ fun q ↦ by
    simp only [gaussianLogDensity]
    ring

lemma klDiv_gaussianCloud_ne_top (ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ξ] {ell : ℝ} (hell : 0 < ell) (y : EuclideanSpace ℝ ι)
    (hdist : Integrable (fun q ↦ ‖y - q‖ ^ 2 / (2 * ell))
      (cloudKernel ξ (gaussianWeight ell) y)) :
    klDiv (cloudKernel ξ (gaussianWeight ell) y) ξ ≠ ∞ := by
  letI := isMarkovKernel_gaussianCloud ξ hell
  exact klDiv_ne_top (cloudKernel_absolutelyContinuous ξ (gaussianWeight ell) y)
    (integrable_llr_gaussianCloud ξ hell y hdist)

/-- The source's pointwise `K_xi` identity, with actual measures and KL divergence.
No optimality of the reference and no RD attainment statement is needed. -/
theorem gaussianCloud_kl_add_distortion (ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ξ] {ell : ℝ} (hell : 0 < ell) (y : EuclideanSpace ℝ ι)
    (hdist : Integrable (fun q ↦ ‖y - q‖ ^ 2 / (2 * ell))
      (cloudKernel ξ (gaussianWeight ell) y)) :
    (klDiv (cloudKernel ξ (gaussianWeight ell) y) ξ).toReal +
        ∫ q, ‖y - q‖ ^ 2 / (2 * ell) ∂(cloudKernel ξ (gaussianWeight ell) y) =
      -Real.log (gaussianCloud ξ ell y) - (Fintype.card ι : ℝ) / 2 *
        Real.log (2 * Real.pi * ell) := by
  letI := isMarkovKernel_gaussianCloud ξ hell
  have hac := cloudKernel_absolutelyContinuous ξ (gaussianWeight ell) y
  have hlog := llr_gaussianCloud_ae ξ hell y
  have hlog_int := integrable_llr_gaussianCloud ξ hell y hdist
  calc
    (klDiv (cloudKernel ξ (gaussianWeight ell) y) ξ).toReal +
        ∫ q, ‖y - q‖ ^ 2 / (2 * ell) ∂(cloudKernel ξ (gaussianWeight ell) y) =
      (∫ q, llr (cloudKernel ξ (gaussianWeight ell) y) ξ q
          ∂(cloudKernel ξ (gaussianWeight ell) y)) +
        ∫ q, ‖y - q‖ ^ 2 / (2 * ell) ∂(cloudKernel ξ (gaussianWeight ell) y) := by
      rw [toReal_klDiv hac hlog_int]
      simp [measureReal_def]
    _ = ∫ q, (llr (cloudKernel ξ (gaussianWeight ell) y) ξ q +
          ‖y - q‖ ^ 2 / (2 * ell)) ∂(cloudKernel ξ (gaussianWeight ell) y) := by
      rw [integral_add hlog_int hdist]
    _ = ∫ _q, (-Real.log (gaussianCloud ξ ell y) - (Fintype.card ι : ℝ) / 2 *
          Real.log (2 * Real.pi * ell)) ∂(cloudKernel ξ (gaussianWeight ell) y) := by
      apply integral_congr_ae
      filter_upwards [hlog] with q hq
      rw [hq, gaussianLogDensity_sub]
      ring
    _ = _ := by simp

/-- Exact normalized-Gaussian exponent change used by the posterior MGF comparison. -/
lemma gaussian_shift_exponent {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y q t : E) {ell : ℝ} (hell : 0 < ell) :
    -‖y - q - ell • t‖ ^ 2 / (2 * ell) + ‖y - q‖ ^ 2 / (2 * ell) =
      ⟪t, y - q⟫_ℝ - ell * ‖t‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos hell]
  simp only [real_inner_comm]
  field_simp
  ring

lemma gaussianLogDensity_shift {ell : ℝ} (hell : 0 < ell)
    (y q t : EuclideanSpace ℝ ι) :
    gaussianLogDensity ell (y - (q + ell • t)) =
      gaussianLogDensity ell (y - q) +
        (⟪t, y - q⟫_ℝ - ell * ‖t‖ ^ 2 / 2) := by
  have h := gaussian_shift_exponent y q t hell
  rw [show y - (q + ell • t) = y - q - ell • t by abel]
  dsimp only [gaussianLogDensity]
  linear_combination h

/-- Exact pointwise shift law for the normalized cloud weight.  The cloud factor
cancels; no self-consistency or non-atomicity of `ξ` is needed. -/
lemma normalizedGaussianWeight_shift (ξ : Measure (EuclideanSpace ℝ ι))
    {ell : ℝ} (hell : 0 < ell) (y q t : EuclideanSpace ℝ ι) :
    normalizedCloudDensity ξ (gaussianWeight ell) y (q + ell • t) =
      normalizedCloudDensity ξ (gaussianWeight ell) y q *
        ENNReal.ofReal (Real.exp (⟪t, y - q⟫_ℝ - ell * ‖t‖ ^ 2 / 2)) := by
  have hexp : Real.exp (gaussianLogDensity ell (y - (q + ell • t))) =
      Real.exp (gaussianLogDensity ell (y - q)) *
        Real.exp (⟪t, y - q⟫_ℝ - ell * ‖t‖ ^ 2 / 2) := by
    rw [← Real.exp_add, gaussianLogDensity_shift hell]
  simp only [normalizedCloudDensity, gaussianWeight, hexp,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

lemma norm_sub_sq_le_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y q : E) : ‖y - q‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖q‖ ^ 2 := by
  have htri : ‖y - q‖ ≤ ‖y‖ + ‖q‖ := norm_sub_le _ _
  have hsq := (sq_le_sq₀ (norm_nonneg (y - q))
    (add_nonneg (norm_nonneg y) (norm_nonneg q))).2 htri
  nlinarith [sq_nonneg (‖y‖ - ‖q‖)]

lemma integrable_shifted_sq_of_secondMoment (ξ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure ξ] (hsecond : Integrable (fun q ↦ ‖q‖ ^ 2) ξ)
    (y : EuclideanSpace ℝ ι) : Integrable (fun q ↦ ‖y - q‖ ^ 2) ξ := by
  have hdom : Integrable (fun q : EuclideanSpace ℝ ι ↦
      2 * ‖y‖ ^ 2 + 2 * ‖q‖ ^ 2) ξ := (integrable_const _).add (hsecond.const_mul 2)
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_sub_sq_le_two y q

/-- Finite second moment of the arbitrary reference gives the posterior distortion
integrability used by the cloud KL identity. -/
lemma gaussianCloud_distortion_integrable_of_secondMoment
    (ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) (y : EuclideanSpace ℝ ι)
    (hsecond : Integrable (fun q ↦ ‖q‖ ^ 2) ξ) :
    Integrable (fun q ↦ ‖y - q‖ ^ 2 / (2 * ell))
      (cloudKernel ξ (gaussianWeight ell) y) := by
  let A : ℝ := -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * ell)
  have hexp : ∀ q : EuclideanSpace ℝ ι,
      Real.exp (gaussianLogDensity ell (y - q)) ≤ Real.exp A := by
    intro q
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ ‖y - q‖ ^ 2 / (2 * ell) := by positivity
    dsimp [A]
    rw [gaussianLogDensity_sub]
    linarith
  have hbound : ∀ q, (normalizedCloudDensity ξ (gaussianWeight ell) y q).toReal ≤
      (gaussianCloud ξ ell y)⁻¹ * Real.exp A := by
    intro q
    rw [normalizedCloudDensity, gaussianWeight, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    change (gaussianCloud ξ ell y)⁻¹ * Real.exp (gaussianLogDensity ell (y - q)) ≤ _
    exact mul_le_mul_of_nonneg_left (hexp q)
      (inv_nonneg.mpr (gaussianCloud_pos ξ hell y).le)
  have hfinite : ∀ᵐ q ∂ξ, normalizedCloudDensity ξ (gaussianWeight ell) y q < ∞ := by
    exact ae_of_all _ fun q ↦ by
      change (cloudMass ξ (gaussianWeight ell) y)⁻¹ *
        ENNReal.ofReal (Real.exp (gaussianLogDensity ell (y - q))) < ∞
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (gaussianCloudMass_pos ξ ell y))
        ENNReal.ofReal_lt_top
  apply integrable_cloudKernel_of_bound ξ (measurable_gaussianWeight ell) y
    ((integrable_shifted_sq_of_secondMoment ξ hsecond y).div_const (2 * ell)) hbound hfinite

lemma klDiv_gaussianCloud_ne_top_of_secondMoment
    (ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) (y : EuclideanSpace ℝ ι)
    (hsecond : Integrable (fun q ↦ ‖q‖ ^ 2) ξ) :
    klDiv (cloudKernel ξ (gaussianWeight ell) y) ξ ≠ ∞ :=
  klDiv_gaussianCloud_ne_top ξ hell y
    (gaussianCloud_distortion_integrable_of_secondMoment ξ hell y hsecond)

/-- The cloud identity with exactly the finite-second-moment hypothesis used for a
general reference in the frozen RD section. -/
theorem gaussianCloud_kl_add_distortion_of_secondMoment
    (ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) (y : EuclideanSpace ℝ ι)
    (hsecond : Integrable (fun q ↦ ‖q‖ ^ 2) ξ) :
    (klDiv (cloudKernel ξ (gaussianWeight ell) y) ξ).toReal +
        ∫ q, ‖y - q‖ ^ 2 / (2 * ell) ∂(cloudKernel ξ (gaussianWeight ell) y) =
      -Real.log (gaussianCloud ξ ell y) - (Fintype.card ι : ℝ) / 2 *
        Real.log (2 * Real.pi * ell) :=
  gaussianCloud_kl_add_distortion ξ hell y
    (gaussianCloud_distortion_integrable_of_secondMoment ξ hell y hsecond)

end
end GaussianZ.RD
