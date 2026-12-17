import GaussianZ.Analysis.OUDeBruijn
import GaussianZ.Analysis.Intermediate.CloudBounds
import GaussianZ.Analysis.FiniteKLEntropyBridge
import GaussianZ.Analysis.GlobalSobolevEntropy

namespace GaussianZ.OUModel.DeBruijn
noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The genuine OU relative score is integrable, not merely square-integrable,
against its output density. -/
theorem integrable_volume_ouScore (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    Integrable (fun y : E ↦
      vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z) y *
        ‖vectorMixtureRelativeScore μ (Real.sqrt z) (ouNoiseVariance z) y‖) volume := by
  letI : NeZero (ouNoiseVariance z) := ⟨ouNoiseVariance_ne_zero hz1⟩
  let S : E → E := vectorMixtureRelativeScore μ (Real.sqrt z) (ouNoiseVariance z)
  have hSmeas : Measurable S := by
    change Measurable (fun y ↦ (InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ (fun x ↦ Real.log (vectorMixtureDensity μ (Real.sqrt z)
        (ouNoiseVariance z) x)) y) + y)
    exact ((InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp
      (measurable_fderiv ℝ _)).add measurable_id
  have hSsq : Integrable (fun y ↦ ‖S y‖ ^ 2)
      (vectorMixtureLaw μ (Real.sqrt z) (ouNoiseVariance z)) := by
    have h := (ouConditionalSourceScoreSq_integrable_and_vectorOURelativeFisher
      μ s hz0 hz1).2.1
    rwa [← vectorMixtureLaw_sqrt_eq_ouLaw μ hz1.le] at h
  have hmem : MemLp S 2 (vectorMixtureLaw μ (Real.sqrt z) (ouNoiseVariance z)) :=
    (memLp_two_iff_integrable_sq_norm hSmeas.aestronglyMeasurable).mpr hSsq
  have hSint : Integrable S (vectorMixtureLaw μ (Real.sqrt z) (ouNoiseVariance z)) :=
    hmem.integrable (by norm_num)
  have hnorm := hSint.norm
  rw [vectorMixtureLaw_eq_withDensity, integrable_withDensity_iff
    ((measurable_vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z)).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hnorm
  apply hnorm.congr
  filter_upwards with y
  rw [ENNReal.toReal_ofReal
    (vectorMixtureDensity_pos μ _ (ouNoiseVariance_ne_zero hz1) y).le]
  exact mul_comm _ _

/-- Exact logarithm of a nondegenerate vector-Gaussian density. -/
theorem log_vectorGaussianDensity' {v : ℝ≥0} (hv : v ≠ 0) (m y : E) :
    Real.log (vectorGaussianDensity v m y) =
      Real.log (vectorGaussianNormalizer (E := E) v) -
        ‖y - m‖ ^ 2 / (2 * (v : ℝ)) := by
  rw [vectorGaussianDensity, Real.log_mul, Real.log_exp]
  · ring
  · exact (vectorGaussianNormalizer_pos hv).ne'
  · exact (Real.exp_pos _).ne'

/-- A second source moment gives an explicit quadratic majorant for the
noncompact OU log-likelihood ratio. -/
theorem exists_quadratic_bound_ouLogRatio (μ : Measure E) [IsProbabilityMeasure μ]
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) :
    ∃ C : ℝ, ∀ y : E, |ouLogRatio μ z y| ≤ C * (1 + ‖y‖ ^ 2) := by
  let a : ℝ := Real.sqrt z
  let v : ℝ≥0 := ouNoiseVariance z
  let q : E → ℝ := vectorMixtureDensity μ a v
  let N : ℝ := vectorGaussianNormalizer (E := E) v
  let N₁ : ℝ := vectorGaussianNormalizer (E := E) 1
  let M : ℝ := ∫ h : E, ‖h‖ ^ 2 ∂μ
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hv : v ≠ 0 := ouNoiseVariance_ne_zero hz1
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hvreal : (v : ℝ) = 1 - z := ouNoiseVariance_coe hz1.le
  have hM : 0 ≤ M := integral_nonneg fun h ↦ sq_nonneg ‖h‖
  have hscaled : Integrable (fun h : E ↦ ‖a • h‖ ^ 2) μ := by
    apply (hsecond.const_mul (a ^ 2)).congr
    filter_upwards with h
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hresInt (y : E) : Integrable (fun h : E ↦ ‖y - a • h‖ ^ 2) μ := by
    have hb : Integrable (fun h : E ↦ 2 * ‖y‖ ^ 2 + 2 * ‖a • h‖ ^ 2) μ :=
      (integrable_const _).add (hscaled.const_mul 2)
    apply hb.mono' (by fun_prop)
    filter_upwards with h
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact GaussianZ.Analysis.Intermediate.norm_sub_sq_le_two_mul y (a • h)
  have hlog_upper (y : E) : Real.log (q y) ≤ Real.log N := by
    apply Real.log_le_log (vectorMixtureDensity_pos μ a hv y)
    calc
      q y ≤ ∫ _h : E, N ∂μ := by
        apply integral_mono (integrable_vectorMixture_integrand μ a hv y) (integrable_const N)
        exact fun h ↦ vectorGaussianDensity_le_normalizer hv _ _
      _ = N := by simp
  have hJensen (y : E) : (∫ h : E, Real.log
      (vectorGaussianDensity v (a • h) y) ∂μ) ≤ Real.log (q y) := by
    apply GaussianZ.Analysis.Intermediate.integral_log_le_log_integral
    · exact fun h ↦ vectorGaussianDensity_pos hv _ _
    · exact integrable_vectorMixture_integrand μ a hv y
    · apply ((integrable_const (Real.log N)).sub
        ((hresInt y).div_const (2 * (v : ℝ)))).congr
      filter_upwards with h
      exact (log_vectorGaussianDensity' hv (a • h) y).symm
    · exact vectorMixtureDensity_pos μ a hv y
  have hres (y : E) : (∫ h : E, ‖y - a • h‖ ^ 2 ∂μ) ≤
      2 * ‖y‖ ^ 2 + 2 * a ^ 2 * M := by
    have hr := hresInt y
    have hb : Integrable (fun h : E ↦ 2 * ‖y‖ ^ 2 + 2 * ‖a • h‖ ^ 2) μ :=
      (integrable_const _).add (hscaled.const_mul 2)
    calc
      _ ≤ ∫ h : E, (2 * ‖y‖ ^ 2 + 2 * ‖a • h‖ ^ 2) ∂μ := by
        apply integral_mono hr hb
        exact fun h ↦ GaussianZ.Analysis.Intermediate.norm_sub_sq_le_two_mul y (a • h)
      _ = _ := by
        rw [integral_add (integrable_const _) (hscaled.const_mul 2), integral_const,
          integral_const_mul]
        have heq : (∫ h : E, ‖a • h‖ ^ 2 ∂μ) = a ^ 2 * M := by
          have hc : (fun h : E ↦ ‖a • h‖ ^ 2) = fun h ↦ a ^ 2 * ‖h‖ ^ 2 := by
            funext h
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          rw [hc, integral_const_mul]
        rw [heq]
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        dsimp [M]
        ring
  have hlower (y : E) : Real.log N - Real.log N₁ -
      (‖y‖ ^ 2 + a ^ 2 * M) / (v : ℝ) ≤ ouLogRatio μ z y := by
    have hi := hJensen y
    have heq : (∫ h : E, Real.log (vectorGaussianDensity v (a • h) y) ∂μ) =
        Real.log N - (∫ h : E, ‖y - a • h‖ ^ 2 ∂μ) / (2 * (v : ℝ)) := by
      have hr := hresInt y
      simp_rw [log_vectorGaussianDensity' hv]
      rw [integral_sub (integrable_const _) (hr.div_const _), integral_const,
        integral_div]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      rfl
    rw [heq] at hi
    have hr := hres y
    have hrdiv : (∫ h : E, ‖y - a • h‖ ^ 2 ∂μ) / (2 * (v : ℝ)) ≤
        (‖y‖ ^ 2 + a ^ 2 * M) / (v : ℝ) := by
      calc
        _ ≤ (2 * ‖y‖ ^ 2 + 2 * a ^ 2 * M) / (2 * (v : ℝ)) :=
          div_le_div_of_nonneg_right hr (by positivity)
        _ = _ := by ring
    rw [ouLogRatio, log_vectorGaussianDensity_unit_zero]
    change Real.log N - Real.log N₁ - (‖y‖ ^ 2 + a ^ 2 * M) / (v : ℝ) ≤
      Real.log (q y) - (Real.log N₁ - ‖y‖ ^ 2 / 2)
    have hy2 : 0 ≤ ‖y‖ ^ 2 / 2 := by positivity
    linarith
  have hupper (y : E) : ouLogRatio μ z y ≤
      Real.log N - Real.log N₁ + ‖y‖ ^ 2 / 2 := by
    have hi := hlog_upper y
    rw [ouLogRatio, log_vectorGaussianDensity_unit_zero]
    change Real.log (q y) - (Real.log N₁ - ‖y‖ ^ 2 / 2) ≤ _
    linarith
  let A : ℝ := 1 / 2 + (1 + a ^ 2 * M) / (v : ℝ)
  refine ⟨|Real.log N - Real.log N₁| + A, fun y ↦ ?_⟩
  rw [abs_le]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD := abs_nonneg (Real.log N - Real.log N₁)
  have hDlow : -|Real.log N - Real.log N₁| ≤ Real.log N - Real.log N₁ := neg_abs_le _
  have hDup : Real.log N - Real.log N₁ ≤ |Real.log N - Real.log N₁| := le_abs_self _
  have hy : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
  have hcoef : (1 + a ^ 2 * M) / (v : ℝ) ≥ 0 := by positivity
  have hcalc : (‖y‖ ^ 2 + a ^ 2 * M) / (v : ℝ) ≤
      ((1 + a ^ 2 * M) / (v : ℝ)) * (1 + ‖y‖ ^ 2) := by
    calc
      _ ≤ ((1 + a ^ 2 * M) * (1 + ‖y‖ ^ 2)) / (v : ℝ) := by
        apply div_le_div_of_nonneg_right _ hvpos.le
        have hAM : 0 ≤ a ^ 2 * M := mul_nonneg (sq_nonneg _) hM
        nlinarith [mul_nonneg hAM hy]
      _ = _ := by ring
  constructor
  · have h := hlower y
    dsimp [A]
    nlinarith [sq_nonneg a]
  · have h := hupper y
    dsimp [A]
    nlinarith [sq_nonneg a]

/-- Product integrability permitting the source/output swap in the compact
weak de Bruijn identity. -/
theorem integrable_prod_ouDensityTimeDeriv_mul_compact
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Integrable (Function.uncurry (fun h y : E ↦ ouDensityTimeDeriv z h y * f y))
      (μ.prod volume) := by
  let a : ℝ := z / 2
  let b : ℝ := (z + 1) / 2
  let C : ℝ := vectorGaussianNormalizer (E := E) (ouNoiseVariance b) *
    ((Module.finrank ℝ E : ℝ) / (2 * (1 - b)) +
      1 / (2 * Real.sqrt a * (1 - b)) + 1 / (2 * (1 - b) ^ 2))
  let H : E → ℝ := fun h ↦ 1 + ‖h‖ ^ 2
  let G : E → ℝ := fun y ↦ (1 + ‖y‖) ^ 2 * |f y|
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : b < 1 := by dsimp [b]; linarith
  have hz : z ∈ Set.Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hH : Integrable H μ := (integrable_const 1).add hsecond
  have hGc : HasCompactSupport G := by
    exact hfc.norm.mul_left
  have hGcont : Continuous G := by
    exact (continuous_const.add continuous_id.norm).pow 2 |>.mul hf.continuous.abs
  have hG : Integrable G volume := hGcont.integrable_of_hasCompactSupport hGc
  have hprod : Integrable (fun p : E × E ↦ C * (H p.1 * G p.2))
      (μ.prod volume) := (hH.mul_prod hG).const_mul C
  apply hprod.mono'
  · apply AEStronglyMeasurable.mul
    · apply Continuous.aestronglyMeasurable
      unfold ouDensityTimeDeriv GaussianZ.OUModel.ouGaussianDensityDeriv
        GaussianZ.OUModel.ouGaussianDensity vectorGaussianDensity
      fun_prop
    · exact (hf.continuous.comp continuous_snd).aestronglyMeasurable
  filter_upwards with p
  have hbound := norm_ouGaussianDensityDeriv_le ha hb hz p.1 p.2
  change ‖ouDensityTimeDeriv z p.1 p.2 * f p.2‖ ≤ C * (H p.1 * G p.2)
  rw [norm_mul, Real.norm_eq_abs]
  change |ouGaussianDensityDeriv z p.1 p.2| * |f p.2| ≤ _
  have hfabs : 0 ≤ |f p.2| := abs_nonneg _
  calc
    _ ≤ ouLocalDerivativeBound a b p.2 p.1 * |f p.2| :=
      mul_le_mul_of_nonneg_right hbound hfabs
    _ = C * (H p.1 * G p.2) := by
      rw [ouLocalDerivativeBound]
      dsimp [C, H, G]
      ring

/-- Output-first product integrability for the score side of the same weak
identity, again with only a second source moment. -/
theorem integrable_prod_ouKernelScore_mul_gradient_compact
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Integrable (Function.uncurry (fun h y : E ↦
      vectorGaussianDensity (ouNoiseVariance z) (Real.sqrt z • h) y *
        inner ℝ (ouKernelRelativeScore z h y) (gradient f y))) (μ.prod volume) := by
  let v : ℝ≥0 := ouNoiseVariance z
  let N : ℝ := vectorGaussianNormalizer (E := E) v
  let C : ℝ := N * (1 + (v : ℝ)⁻¹ + (v : ℝ)⁻¹ * Real.sqrt z)
  let H : E → ℝ := fun h ↦ 1 + ‖h‖
  let G : E → ℝ := fun y ↦ (1 + ‖y‖) * ‖gradient f y‖
  have hv : v ≠ 0 := ouNoiseVariance_ne_zero hz1
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hvreal : (v : ℝ) = 1 - z := ouNoiseVariance_coe hz1.le
  have hH : Integrable H μ := by
    apply ((integrable_const (2 : ℝ)).add hsecond).mono' (by fun_prop)
    filter_upwards with h
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1 : ℝ) + ‖h‖)]
    have hs : ‖h‖ ≤ 1 + ‖h‖ ^ 2 := by nlinarith [sq_nonneg (‖h‖ - 1)]
    dsimp [H]
    linarith
  have hgradcont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv (by simp))
  have hgradc : HasCompactSupport (gradient f) := by
    change HasCompactSupport
      (fun y ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y))
    exact (hfc.fderiv ℝ).comp_left
      (g := fun L : E →L[ℝ] ℝ ↦ (InnerProductSpace.toDual ℝ E).symm L) (map_zero _)
  have hGcont : Continuous G :=
    (continuous_const.add continuous_id.norm).mul hgradcont.norm
  have hGc : HasCompactSupport G := hgradc.norm.mul_left
  have hG : Integrable G volume := hGcont.integrable_of_hasCompactSupport hGc
  have hprod : Integrable (fun p : E × E ↦ C * (H p.1 * G p.2))
      (μ.prod volume) := (hH.mul_prod hG).const_mul C
  apply hprod.mono'
  · apply AEStronglyMeasurable.mul
    · apply Continuous.aestronglyMeasurable
      unfold vectorGaussianDensity
      fun_prop
    · apply Continuous.aestronglyMeasurable
      unfold ouKernelRelativeScore
      exact Continuous.inner (by fun_prop) (hgradcont.comp continuous_snd)
  filter_upwards with p
  have hscore : ‖ouKernelRelativeScore z p.1 p.2‖ ≤
      (1 + (v : ℝ)⁻¹ + (v : ℝ)⁻¹ * Real.sqrt z) * H p.1 * (1 + ‖p.2‖) := by
    have hnorm : ‖ouKernelRelativeScore z p.1 p.2‖ ≤
        ‖p.2‖ + (v : ℝ)⁻¹ * (‖p.2‖ + Real.sqrt z * ‖p.1‖) := by
      rw [ouKernelRelativeScore, ← hvreal]
      calc
        _ ≤ ‖p.2‖ + ‖((v : ℝ)⁻¹ : ℝ) • (p.2 - Real.sqrt z • p.1)‖ := norm_sub_le _ _
        _ = ‖p.2‖ + (v : ℝ)⁻¹ * ‖p.2 - Real.sqrt z • p.1‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le)]
        _ ≤ _ := by
          gcongr
          exact (norm_sub_le p.2 (Real.sqrt z • p.1)).trans_eq (by
            rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)])
    have hvi : 0 ≤ (v : ℝ)⁻¹ := inv_nonneg.mpr hvpos.le
    have hH1 : 1 ≤ H p.1 := by dsimp [H]; linarith [norm_nonneg p.1]
    have hY1 : 1 ≤ 1 + ‖p.2‖ := by linarith [norm_nonneg p.2]
    calc
      _ ≤ ‖p.2‖ + (v : ℝ)⁻¹ * (‖p.2‖ + Real.sqrt z * ‖p.1‖) := hnorm
      _ ≤ (1 + (v : ℝ)⁻¹) * (1 + ‖p.2‖) +
          ((v : ℝ)⁻¹ * Real.sqrt z) * H p.1 := by
        dsimp [H]
        have hs : 0 ≤ (v : ℝ)⁻¹ * Real.sqrt z := mul_nonneg hvi (Real.sqrt_nonneg _)
        nlinarith
      _ ≤ (1 + (v : ℝ)⁻¹) * H p.1 * (1 + ‖p.2‖) +
          ((v : ℝ)⁻¹ * Real.sqrt z) * H p.1 * (1 + ‖p.2‖) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (by positivity) hH1) (by positivity)
        · exact le_mul_of_one_le_right (by positivity) hY1
      _ = _ := by ring
  change ‖vectorGaussianDensity v (Real.sqrt z • p.1) p.2 *
    inner ℝ (ouKernelRelativeScore z p.1 p.2) (gradient f p.2)‖ ≤ C * (H p.1 * G p.2)
  rw [norm_mul, Real.norm_of_nonneg (vectorGaussianDensity_nonneg _ _ _),
    Real.norm_eq_abs]
  calc
    _ ≤ vectorGaussianDensity v (Real.sqrt z • p.1) p.2 *
        (‖ouKernelRelativeScore z p.1 p.2‖ * ‖gradient f p.2‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
        (vectorGaussianDensity_nonneg _ _ _)
    _ ≤ N * (((1 + (v : ℝ)⁻¹ + (v : ℝ)⁻¹ * Real.sqrt z) * H p.1 *
        (1 + ‖p.2‖)) * ‖gradient f p.2‖) := by
      apply mul_le_mul
      · exact vectorGaussianDensity_le_normalizer hv _ _
      · exact mul_le_mul_of_nonneg_right hscore (norm_nonneg _)
      · positivity
      · exact (vectorGaussianNormalizer_pos hv).le
    _ = C * (H p.1 * G p.2) := by dsimp [C, G]; ring

/-- The compact weak OU de Bruijn identity after integration against the
actual source law. -/
theorem integral_ouDensityTimeDeriv_mul_compact_mixture
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (2 * z) * (∫ y : E, (∫ h : E, ouDensityTimeDeriv z h y ∂μ) * f y ∂volume) =
      ∫ y : E, vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z) y *
        inner ℝ (vectorMixtureRelativeScore μ (Real.sqrt z) (ouNoiseVariance z) y)
          (gradient f y) ∂volume := by
  let L : E → E → ℝ := fun h y ↦ ouDensityTimeDeriv z h y * f y
  let R : E → E → ℝ := fun h y ↦
    vectorGaussianDensity (ouNoiseVariance z) (Real.sqrt z • h) y *
      inner ℝ (ouKernelRelativeScore z h y) (gradient f y)
  have hL : Integrable (Function.uncurry L) (μ.prod volume) :=
    integrable_prod_ouDensityTimeDeriv_mul_compact μ hsecond hz0 hz1 f hf hfc
  have hR : Integrable (Function.uncurry R) (μ.prod volume) :=
    integrable_prod_ouKernelScore_mul_gradient_compact μ hsecond hz0 hz1 f hf hfc
  have hswapL : (∫ h : E, ∫ y : E, L h y ∂volume ∂μ) =
      ∫ y : E, ∫ h : E, L h y ∂μ ∂volume := by
    have hs := integral_integral_symm hL
    have ht := integral_integral (f := fun y h : E ↦ L h y) hL.swap
    simpa [Function.uncurry, Function.comp_def] using hs.trans ht.symm
  have hswapR : (∫ h : E, ∫ y : E, R h y ∂volume ∂μ) =
      ∫ y : E, ∫ h : E, R h y ∂μ ∂volume := by
    have hs := integral_integral_symm hR
    have ht := integral_integral (f := fun y h : E ↦ R h y) hR.swap
    simpa [Function.uncurry, Function.comp_def] using hs.trans ht.symm
  have hi : (2 * z) * (∫ h : E, ∫ y : E, L h y ∂volume ∂μ) =
      ∫ h : E, ∫ y : E, R h y ∂volume ∂μ := by
    have heq : (fun h : E ↦ (2 * z) * (∫ y : E, L h y ∂volume)) =
        (fun h : E ↦ ∫ y : E, R h y ∂volume) := by
      funext h
      exact integral_ouDensityTimeDeriv_mul_compact hz0 hz1 h f hf hfc
    have hi := congrArg (fun g : E → ℝ ↦ ∫ h : E, g h ∂μ) heq
    simpa only [integral_const_mul] using hi
  have hmix (y : E) : (∫ h : E, R h y ∂μ) =
      vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z) y *
        inner ℝ (vectorMixtureRelativeScore μ (Real.sqrt z) (ouNoiseVariance z) y)
          (gradient f y) := by
    let a : ℝ := Real.sqrt z
    let v : ℝ≥0 := ouNoiseVariance z
    let K : E → ℝ := fun h ↦ vectorGaussianDensity v (a • h) y
    have ha : a ≠ 0 := (Real.sqrt_pos.mpr hz0).ne'
    have hv : v ≠ 0 := ouNoiseVariance_ne_zero hz1
    have hvreal : (v : ℝ) = 1 - z := ouNoiseVariance_coe hz1.le
    have hKint : Integrable K μ := integrable_vectorMixture_integrand μ a hv y
    have hHint : Integrable (fun h : E ↦ K h • h) μ :=
      integrable_gaussianDensity_input_smul_id μ hv ha y
    have heq : (fun h : E ↦ K h • ouKernelRelativeScore z h y) = fun h ↦
        (1 - (v : ℝ)⁻¹) • (K h • y) + ((v : ℝ)⁻¹ * a) • (K h • h) := by
      funext h
      rw [ouKernelRelativeScore, ← hvreal]
      dsimp [K, a, v]
      module
    have hi1 : Integrable (fun h : E ↦ (1 - (v : ℝ)⁻¹) • (K h • y)) μ :=
      (hKint.smul_const y).smul _
    have hi2 : Integrable (fun h : E ↦ ((v : ℝ)⁻¹ * a) • (K h • h)) μ := hHint.smul _
    have hvec : Integrable (fun h : E ↦ K h • ouKernelRelativeScore z h y) μ := by
      rw [heq]
      exact hi1.add hi2
    calc
      (∫ h : E, R h y ∂μ) = ∫ h : E, inner ℝ (gradient f y)
          (K h • ouKernelRelativeScore z h y) ∂μ := by
        apply integral_congr_ae
        filter_upwards with h
        dsimp [R, K, a, v]
        rw [real_inner_smul_right, real_inner_comm (gradient f y)]
      _ = inner ℝ (gradient f y) (∫ h : E, K h • ouKernelRelativeScore z h y ∂μ) :=
        integral_inner hvec _
      _ = _ := by
        rw [integral_ouKernelRelativeScore μ hz0 hz1]
        rw [real_inner_smul_right, real_inner_comm (gradient f y)]
  rw [hswapL, hswapR] at hi
  have hleft : (∫ y : E, ∫ h : E, L h y ∂μ ∂volume) =
      ∫ y : E, (∫ h : E, ouDensityTimeDeriv z h y ∂μ) * f y ∂volume := by
    apply integral_congr_ae
    filter_upwards with y
    exact integral_mul_const _ _
  have hright : (∫ y : E, ∫ h : E, R h y ∂μ ∂volume) =
      ∫ y : E, vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z) y *
        inner ℝ (vectorMixtureRelativeScore μ (Real.sqrt z) (ouNoiseVariance z) y)
          (gradient f y) ∂volume := by
    apply integral_congr_ae
    filter_upwards with y
    exact hmix y
  rw [hleft, hright] at hi
  exact hi

lemma sobolevCutoff_contDiff_infty (n : ℕ) : ContDiff ℝ ∞ (sobolevCutoff (E := E) n) := by
  exact (default : ContDiffBump (0 : E)).contDiff.comp (contDiff_const.smul contDiff_id)

/-- Sharp inverse-scale derivative bound for the public smooth cutoff. -/
lemma sobolevCutoff_exists_deriv_bound_inv :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n x, ‖fderiv ℝ (sobolevCutoff (E := E) n) x‖ ≤
      B * ((n : ℝ) + 1)⁻¹ := by
  let b : ContDiffBump (0 : E) := default
  have hbdd : BddAbove (Set.range fun x : E ↦ ‖fderiv ℝ b x‖) := by
    apply ((b.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
    exact HasCompactSupport.comp_left (b.hasCompactSupport.fderiv ℝ) norm_zero
  rcases hbdd with ⟨B, hB⟩
  have hBval : ∀ x, ‖fderiv ℝ b x‖ ≤ B := fun x ↦ hB (Set.mem_range_self x)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hBval 0)
  refine ⟨B, hB0, fun n x ↦ ?_⟩
  change ‖fderiv ℝ (fun x : E ↦ b (((n : ℝ) + 1)⁻¹ • x)) x‖ ≤ _
  rw [fderiv_comp_smul, norm_smul]
  calc
    ‖((n : ℝ) + 1)⁻¹‖ * ‖fderiv ℝ b (((n : ℝ) + 1)⁻¹ • x)‖ ≤
        ‖((n : ℝ) + 1)⁻¹‖ * B := mul_le_mul_of_nonneg_left (hBval _) (norm_nonneg _)
    _ = B * ((n : ℝ) + 1)⁻¹ := by
      rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
      ring

/-- Smooth amplitude truncation: identity on `[-n,n]`, with no growth added. -/
def ouAmpCutoff (n : ℕ) (r : ℝ) : ℝ := r * sobolevCutoff (E := ℝ) n r

lemma ouAmpCutoff_contDiff (n : ℕ) : ContDiff ℝ ∞ (ouAmpCutoff n) :=
  contDiff_id.mul (sobolevCutoff_contDiff_infty n)

lemma abs_ouAmpCutoff_le_abs (n : ℕ) (r : ℝ) : |ouAmpCutoff n r| ≤ |r| := by
  rw [ouAmpCutoff, abs_mul, abs_of_nonneg (sobolevCutoff_nonneg n r)]
  exact mul_le_of_le_one_right (abs_nonneg _) (sobolevCutoff_le_one n r)

lemma ouAmpCutoff_eq_self (n : ℕ) {r : ℝ} (hr : |r| ≤ (n : ℝ)) :
    ouAmpCutoff n r = r := by
  rw [ouAmpCutoff, sobolevCutoff_eq_one_of_mem_closedBall n, mul_one]
  simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hr

lemma abs_ouAmpCutoff_le_two_mul (n : ℕ) (r : ℝ) :
    |ouAmpCutoff n r| ≤ 2 * ((n : ℝ) + 1) := by
  by_cases hr : |r| ≤ 2 * ((n : ℝ) + 1)
  · calc
      |ouAmpCutoff n r| ≤ |r| := abs_ouAmpCutoff_le_abs n r
      _ ≤ _ := hr
  · have hzero : sobolevCutoff (E := ℝ) n r = 0 := by
      apply (default : ContDiffBump (0 : ℝ)).zero_of_le_dist
      change 2 ≤ dist (((n : ℝ) + 1)⁻¹ • r) 0
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (by positivity : 0 < (n : ℝ) + 1), inv_mul_eq_div,
        le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
      exact le_of_not_ge hr
    simp only [ouAmpCutoff, hzero, mul_zero, abs_zero]
    positivity

lemma abs_mul_fderiv_sobolevCutoff_real_le_three (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ n x, ‖fderiv ℝ (sobolevCutoff (E := ℝ) n) x‖ ≤
      B * ((n : ℝ) + 1)⁻¹) (n : ℕ) (r : ℝ) :
    |r| * ‖fderiv ℝ (sobolevCutoff (E := ℝ) n) r‖ ≤ 3 * B := by
  by_cases hr : |r| ≤ 3 * ((n : ℝ) + 1)
  · calc
      _ ≤ (3 * ((n : ℝ) + 1)) * (B * ((n : ℝ) + 1)⁻¹) := by
        gcongr
        exact hB n r
      _ = 3 * B := by field_simp
  · have hev : sobolevCutoff (E := ℝ) n =ᶠ[𝓝 r] (fun _ : ℝ ↦ 0) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show r ∈ Metric.ball r 1 by simp)]
      intro x hx
      apply (default : ContDiffBump (0 : ℝ)).zero_of_le_dist
      change 2 ≤ dist (((n : ℝ) + 1)⁻¹ • x) 0
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (by positivity : 0 < (n : ℝ) + 1), inv_mul_eq_div,
        le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
      have hxr : |x| ≥ |r| - 1 := by
        have ht := abs_sub_abs_le_abs_sub r x
        have hd : |x - r| < 1 := by simpa [Real.dist_eq] using hx
        rw [abs_sub_comm] at hd
        linarith
      have hrr := le_of_not_ge hr
      have hN0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hN : 1 ≤ (n : ℝ) + 1 := by linarith
      dsimp at hxr ⊢
      nlinarith
    have hderivzero : fderiv ℝ (sobolevCutoff (E := ℝ) n) r = 0 := by
      calc
        _ = fderiv ℝ (fun _ : ℝ ↦ 0) r := hev.fderiv_eq
        _ = 0 := by simp
    simp [hderivzero, hB0]

lemma ouAmpCutoff_exists_fderiv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n r, ‖fderiv ℝ (ouAmpCutoff n) r‖ ≤ C := by
  obtain ⟨B, hB0, hB⟩ := sobolevCutoff_exists_deriv_bound_inv (E := ℝ)
  refine ⟨1 + 3 * B, by positivity, fun n r ↦ ?_⟩
  change ‖fderiv ℝ ((id : ℝ → ℝ) * sobolevCutoff (E := ℝ) n) r‖ ≤ 1 + 3 * B
  rw [fderiv_mul ((contDiff_id (𝕜 := ℝ) (E := ℝ) (n := ∞)).differentiable (by simp) r)
    ((sobolevCutoff_contDiff_infty n).differentiable (by simp) r), fderiv_id]
  calc
    ‖r • fderiv ℝ (sobolevCutoff (E := ℝ) n) r +
        sobolevCutoff (E := ℝ) n r • ContinuousLinearMap.id ℝ ℝ‖ ≤
        ‖r • fderiv ℝ (sobolevCutoff (E := ℝ) n) r‖ +
          ‖sobolevCutoff (E := ℝ) n r • ContinuousLinearMap.id ℝ ℝ‖ := norm_add_le _ _
    _ = |r| * ‖fderiv ℝ (sobolevCutoff (E := ℝ) n) r‖ +
        |sobolevCutoff (E := ℝ) n r| := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      simp
    _ ≤ 3 * B + 1 :=
      add_le_add (abs_mul_fderiv_sobolevCutoff_real_le_three B hB0 hB n r)
        ((abs_of_nonneg (sobolevCutoff_nonneg n r)).trans_le (sobolevCutoff_le_one n r))
    _ = 1 + 3 * B := by ring

/-- The exact compact approximation used for the noncompact OU log ratio. -/
def ouNoncompactTest (L : E → ℝ) (n : ℕ) (y : E) : ℝ :=
  sobolevCutoff (E := E) n y * ouAmpCutoff n (L y)

lemma ouNoncompactTest_contDiff {L : E → ℝ} (hL : ContDiff ℝ ∞ L) (n : ℕ) :
    ContDiff ℝ ∞ (ouNoncompactTest L n) :=
  (sobolevCutoff_contDiff_infty n).mul ((ouAmpCutoff_contDiff n).comp hL)

lemma ouNoncompactTest_hasCompactSupport (L : E → ℝ) (n : ℕ) :
    HasCompactSupport (ouNoncompactTest L n) :=
  (sobolevCutoff_hasCompactSupport n).mul_right

lemma ouNoncompactTest_eq_self {L : E → ℝ} (n : ℕ) (y : E)
    (hy : ‖y‖ ≤ (n : ℝ)) (hLy : |L y| ≤ (n : ℝ)) : ouNoncompactTest L n y = L y := by
  rw [ouNoncompactTest, sobolevCutoff_eq_one_of_mem_closedBall n
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hy),
    ouAmpCutoff_eq_self n hLy, one_mul]

lemma abs_ouNoncompactTest_le (L : E → ℝ) (n : ℕ) (y : E) :
    |ouNoncompactTest L n y| ≤ |L y| := by
  rw [ouNoncompactTest, abs_mul, abs_of_nonneg (sobolevCutoff_nonneg n y)]
  exact (mul_le_mul_of_nonneg_left (abs_ouAmpCutoff_le_abs n (L y))
    (sobolevCutoff_nonneg n y)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (sobolevCutoff_le_one n y))

lemma tendsto_ouNoncompactTest (L : E → ℝ) (y : E) :
    Tendsto (fun n ↦ ouNoncompactTest L n y) atTop (𝓝 (L y)) := by
  apply tendsto_const_nhds.congr'
  have htop := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (max ‖y‖ |L y|))
  filter_upwards [htop] with n hn
  exact (ouNoncompactTest_eq_self n y ((le_max_left _ _).trans hn)
    ((le_max_right _ _).trans hn)).symm

end
end GaussianZ.OUModel.DeBruijn

#print axioms GaussianZ.OUModel.DeBruijn.integrable_volume_ouScore
#print axioms GaussianZ.OUModel.DeBruijn.exists_quadratic_bound_ouLogRatio
#print axioms GaussianZ.OUModel.DeBruijn.integrable_prod_ouDensityTimeDeriv_mul_compact
#print axioms GaussianZ.OUModel.DeBruijn.integrable_prod_ouKernelScore_mul_gradient_compact
#print axioms GaussianZ.OUModel.DeBruijn.integral_ouDensityTimeDeriv_mul_compact_mixture
