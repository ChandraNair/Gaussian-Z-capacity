import GaussianZ.Analysis.OriginalOUScore

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The OU Gaussian normalizer as a fixed negative real power. -/
lemma vectorGaussianNormalizer_ou_eq_rpow {z : ℝ} (hz : z < 1) :
    vectorGaussianNormalizer (E := E) (ouNoiseVariance z) =
      (2 * Real.pi * (1 - z)) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  rw [vectorGaussianNormalizer, ouNoiseVariance_coe hz.le]
  rw [show -(Module.finrank ℝ E : ℝ) / 2 = -((Module.finrank ℝ E : ℝ) / 2) by ring,
    Real.rpow_neg (by positivity : 0 ≤ 2 * Real.pi * (1 - z)),
    Real.rpow_div_two_eq_sqrt _ (by positivity : 0 ≤ 2 * Real.pi * (1 - z)),
    Real.rpow_natCast]

/-- Exact `z`-derivative of the positive-noise OU normalizer. -/
lemma hasDerivAt_vectorGaussianNormalizer_ou {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (fun w : ℝ ↦ vectorGaussianNormalizer (E := E) (ouNoiseVariance w))
      ((Module.finrank ℝ E : ℝ) / (2 * (1 - z)) *
        vectorGaussianNormalizer (E := E) (ouNoiseVariance z)) z := by
  have hv : 0 < 1 - z := sub_pos.mpr hz1
  have hc : HasDerivAt (fun w : ℝ ↦ 2 * Real.pi * (1 - w)) (-2 * Real.pi) z := by
    convert (hasDerivAt_const z (2 * Real.pi)).mul ((hasDerivAt_id z).const_sub 1) using 1
    · funext w
      rfl
    · ring
  have hp := hc.rpow_const (p := -(Module.finrank ℝ E : ℝ) / 2)
    (Or.inl (by positivity : 2 * Real.pi * (1 - z) ≠ 0))
  have heq : (fun w : ℝ ↦ vectorGaussianNormalizer (E := E) (ouNoiseVariance w)) =ᶠ[𝓝 z]
      (fun w : ℝ ↦ (2 * Real.pi * (1 - w)) ^ (-(Module.finrank ℝ E : ℝ) / 2)) := by
    filter_upwards [Iio_mem_nhds hz1] with w hw
    exact vectorGaussianNormalizer_ou_eq_rpow hw
  rw [vectorGaussianNormalizer_ou_eq_rpow hz1]
  apply hp.congr_of_eventuallyEq heq |>.congr_deriv
  rw [Real.rpow_sub_one (by positivity : 2 * Real.pi * (1 - z) ≠ 0)]
  field_simp

end
end GaussianZ.OUModel

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian integrand in the actual OU mixture, before integration over the source. -/
def ouGaussianDensity (z : ℝ) (h y : E) : ℝ :=
  vectorGaussianDensity (ouNoiseVariance z) (Real.sqrt z • h) y

/-- Its explicit interior time derivative. -/
def ouGaussianDensityDeriv (z : ℝ) (h y : E) : ℝ :=
  ouGaussianDensity z h y *
    ((Module.finrank ℝ E : ℝ) / (2 * (1 - z)) +
      inner ℝ (y - Real.sqrt z • h) h / (2 * Real.sqrt z * (1 - z)) -
      ‖y - Real.sqrt z • h‖ ^ 2 / (2 * (1 - z) ^ 2))

lemma hasDerivAt_ouGaussianDensity {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (h y : E) :
    HasDerivAt (fun w ↦ ouGaussianDensity w h y) (ouGaussianDensityDeriv z h y) z := by
  have hv : 0 < 1 - z := sub_pos.mpr hz1
  have ha : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have hm := (Real.hasDerivAt_sqrt hz0.ne').smul_const h
  have hR := (hasDerivAt_const z y).sub hm
  have hden := ((hasDerivAt_id z).const_sub (1 : ℝ)).const_mul 2
  have he := hR.norm_sq.neg.div hden (by positivity : 2 * (1 - z) ≠ 0)
  have hN := hasDerivAt_vectorGaussianNormalizer_ou (E := E) hz0 hz1
  have hp := hN.mul he.exp
  have heq : (fun w ↦ ouGaussianDensity w h y) =ᶠ[𝓝 z]
      (fun w ↦ vectorGaussianNormalizer (E := E) (ouNoiseVariance w) *
        Real.exp (-(‖y - Real.sqrt w • h‖ ^ 2) / (2 * (1 - w)))) := by
    filter_upwards [Iio_mem_nhds hz1] with w hw
    rw [ouGaussianDensity, vectorGaussianDensity, ouNoiseVariance_coe hw.le]
  apply hp.congr_of_eventuallyEq heq |>.congr_deriv
  rw [ouGaussianDensityDeriv, ouGaussianDensity, vectorGaussianDensity,
    ouNoiseVariance_coe hz1.le]
  simp only [Pi.mul_apply, Pi.div_apply, Pi.neg_apply, Pi.sub_apply, id_eq,
    zero_sub, inner_neg_right, real_inner_smul_right, smul_eq_mul]
  field_simp
  ring


/-- On an interval bounded away from one, the OU normalizer is largest at the
right endpoint. -/
lemma vectorGaussianNormalizer_ou_le_of_le {z b : ℝ} (hz : z < 1) (hb : b < 1)
    (hzb : z ≤ b) :
    vectorGaussianNormalizer (E := E) (ouNoiseVariance z) ≤
      vectorGaussianNormalizer (E := E) (ouNoiseVariance b) := by
  rw [vectorGaussianNormalizer_ou_eq_rpow hz, vectorGaussianNormalizer_ou_eq_rpow hb]
  apply Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 2 * Real.pi * (1 - b))
  · nlinarith [Real.pi_pos]
  · have hd : 0 ≤ (Module.finrank ℝ E : ℝ) := by positivity
    linarith

lemma norm_ou_remainder_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (h y : E) :
    ‖y - Real.sqrt z • h‖ ≤ ‖y‖ + ‖h‖ := by
  calc
    ‖y - Real.sqrt z • h‖ ≤ ‖y‖ + ‖Real.sqrt z • h‖ := norm_sub_le _ _
    _ = ‖y‖ + Real.sqrt z * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ ‖y‖ + ‖h‖ := by
      simpa only [one_mul] using add_le_add (le_refl ‖y‖)
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hz1) (norm_nonneg h))

lemma sq_norm_ou_remainder_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (h y : E) :
    ‖y - Real.sqrt z • h‖ ^ 2 ≤ (1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2) := by
  have hr := norm_ou_remainder_le hz0 hz1 h y
  apply (pow_le_pow_left₀ (norm_nonneg _) hr 2).trans
  have hcauchy : (‖y‖ + ‖h‖) ^ 2 ≤ (‖y‖ ^ 2 + 1) * (1 + ‖h‖ ^ 2) := by
    nlinarith [sq_nonneg (‖y‖ * ‖h‖ - 1)]
  have hy : ‖y‖ ^ 2 + 1 ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]
  exact hcauchy.trans (mul_le_mul_of_nonneg_right hy (by positivity))

lemma norm_ou_remainder_mul_norm_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (h y : E) :
    ‖y - Real.sqrt z • h‖ * ‖h‖ ≤ (1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2) := by
  let F : ℝ := (1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)
  have hr := sq_norm_ou_remainder_le hz0 hz1 h y
  have hh : ‖h‖ ^ 2 ≤ F := by
    dsimp [F]
    have hy : 1 ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y, sq_nonneg ‖y‖]
    nlinarith [sq_nonneg ‖h‖]
  have hyoung : ‖y - Real.sqrt z • h‖ * ‖h‖ ≤
      (‖y - Real.sqrt z • h‖ ^ 2 + ‖h‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖y - Real.sqrt z • h‖ - ‖h‖)]
  exact hyoung.trans (by dsimp [F] at hr hh ⊢; linarith)

/-- Explicit integrable majorant on `Set.Icc a b`, with `0 < a` and `b < 1`.
The only source dependence is the quadratic polynomial. -/
def ouLocalDerivativeBound (a b : ℝ) (y h : E) : ℝ :=
  vectorGaussianNormalizer (E := E) (ouNoiseVariance b) *
    ((Module.finrank ℝ E : ℝ) / (2 * (1 - b)) +
      1 / (2 * Real.sqrt a * (1 - b)) + 1 / (2 * (1 - b) ^ 2)) *
    ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2))

lemma norm_ouGaussianDensityDeriv_le {a b z : ℝ} (ha : 0 < a) (hb : b < 1)
    (hz : z ∈ Set.Icc a b) (h y : E) :
    ‖ouGaussianDensityDeriv z h y‖ ≤ ouLocalDerivativeBound a b y h := by
  have hz0 : 0 < z := ha.trans_le hz.1
  have hz1 : z < 1 := hz.2.trans_lt hb
  have hv : 0 < 1 - z := sub_pos.mpr hz1
  have hV : 0 < 1 - b := sub_pos.mpr hb
  have haS : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hzS : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have haSz : Real.sqrt a ≤ Real.sqrt z := Real.sqrt_le_sqrt hz.1
  have hVz : 1 - b ≤ 1 - z := sub_le_sub_left hz.2 1
  let F : ℝ := (1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)
  have hF : 1 ≤ F := by
    dsimp [F]
    nlinarith [norm_nonneg y, norm_nonneg h, sq_nonneg ‖y‖, sq_nonneg ‖h‖,
      mul_nonneg (sq_nonneg ‖y‖) (sq_nonneg ‖h‖)]
  have hD : |(Module.finrank ℝ E : ℝ) / (2 * (1 - z))| ≤
      ((Module.finrank ℝ E : ℝ) / (2 * (1 - b))) * F := by
    rw [abs_of_nonneg (by positivity)]
    calc
      (Module.finrank ℝ E : ℝ) / (2 * (1 - z)) ≤
          (Module.finrank ℝ E : ℝ) / (2 * (1 - b)) := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hF
  have hI : |inner ℝ (y - Real.sqrt z • h) h / (2 * Real.sqrt z * (1 - z))| ≤
      (1 / (2 * Real.sqrt a * (1 - b))) * F := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt z * (1 - z))]
    calc
      |inner ℝ (y - Real.sqrt z • h) h| / (2 * Real.sqrt z * (1 - z)) ≤
          (‖y - Real.sqrt z • h‖ * ‖h‖) / (2 * Real.sqrt z * (1 - z)) := by
            gcongr
            exact abs_real_inner_le_norm _ _
      _ ≤ F / (2 * Real.sqrt z * (1 - z)) := by
        gcongr
        exact norm_ou_remainder_mul_norm_le hz0.le hz1.le h y
      _ ≤ F / (2 * Real.sqrt a * (1 - b)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        gcongr
      _ = _ := by ring
  have hQ : |‖y - Real.sqrt z • h‖ ^ 2 / (2 * (1 - z) ^ 2)| ≤
      (1 / (2 * (1 - b) ^ 2)) * F := by
    rw [abs_of_nonneg (by positivity)]
    calc
      ‖y - Real.sqrt z • h‖ ^ 2 / (2 * (1 - z) ^ 2) ≤
          F / (2 * (1 - z) ^ 2) := by
        gcongr
        exact sq_norm_ou_remainder_le hz0.le hz1.le h y
      _ ≤ F / (2 * (1 - b) ^ 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        gcongr
      _ = _ := by ring
  have hB : |(Module.finrank ℝ E : ℝ) / (2 * (1 - z)) +
      inner ℝ (y - Real.sqrt z • h) h / (2 * Real.sqrt z * (1 - z)) -
      ‖y - Real.sqrt z • h‖ ^ 2 / (2 * (1 - z) ^ 2)| ≤
      ((Module.finrank ℝ E : ℝ) / (2 * (1 - b)) +
        1 / (2 * Real.sqrt a * (1 - b)) + 1 / (2 * (1 - b) ^ 2)) * F := by
    calc
      _ ≤ |(Module.finrank ℝ E : ℝ) / (2 * (1 - z)) +
          inner ℝ (y - Real.sqrt z • h) h / (2 * Real.sqrt z * (1 - z))| +
          |‖y - Real.sqrt z • h‖ ^ 2 / (2 * (1 - z) ^ 2)| := abs_sub _ _
      _ ≤ (|(Module.finrank ℝ E : ℝ) / (2 * (1 - z))| +
          |inner ℝ (y - Real.sqrt z • h) h / (2 * Real.sqrt z * (1 - z))|) +
          |‖y - Real.sqrt z • h‖ ^ 2 / (2 * (1 - z) ^ 2)| := by
        gcongr
        exact abs_add_le _ _
      _ ≤ _ := by
        rw [show ((Module.finrank ℝ E : ℝ) / (2 * (1 - b)) +
          1 / (2 * Real.sqrt a * (1 - b)) + 1 / (2 * (1 - b) ^ 2)) * F =
          ((Module.finrank ℝ E : ℝ) / (2 * (1 - b))) * F +
          (1 / (2 * Real.sqrt a * (1 - b))) * F +
          (1 / (2 * (1 - b) ^ 2)) * F by ring]
        exact add_le_add (add_le_add hD hI) hQ
  have hq : ouGaussianDensity z h y ≤
      vectorGaussianNormalizer (E := E) (ouNoiseVariance b) := by
    exact (vectorGaussianDensity_le_normalizer (ouNoiseVariance_ne_zero hz1) _ _).trans
      (vectorGaussianNormalizer_ou_le_of_le hz1 hb hz.2)
  change |ouGaussianDensity z h y *
    ((Module.finrank ℝ E : ℝ) / (2 * (1 - z)) +
      inner ℝ (y - Real.sqrt z • h) h / (2 * Real.sqrt z * (1 - z)) -
      ‖y - Real.sqrt z • h‖ ^ 2 / (2 * (1 - z) ^ 2))| ≤ _
  rw [abs_mul, abs_of_nonneg (show 0 ≤ ouGaussianDensity z h y from
    vectorGaussianDensity_nonneg _ _ _)]
  calc
    _ ≤ vectorGaussianNormalizer (E := E) (ouNoiseVariance b) *
        (((Module.finrank ℝ E : ℝ) / (2 * (1 - b)) +
          1 / (2 * Real.sqrt a * (1 - b)) + 1 / (2 * (1 - b) ^ 2)) * F) :=
      mul_le_mul hq hB (abs_nonneg _)
        (vectorGaussianNormalizer_pos (E := E) (ouNoiseVariance_ne_zero hb)).le
    _ = _ := by rw [ouLocalDerivativeBound]; dsimp [F]; ring


/-- Differentiation under the actual source mixture integral. The interval is
explicit, compact, and bounded away from both endpoints. -/
lemma integrable_ouGaussianDensityDeriv_and_hasDerivAt_vectorMixtureDensity
    (μ : Measure E) [IsProbabilityMeasure μ] {a b z : ℝ}
    (ha : 0 < a) (hb : b < 1) (hz : z ∈ Set.Ioo a b)
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) (y : E) :
    Integrable (fun h ↦ ouGaussianDensityDeriv z h y) μ ∧
      HasDerivAt (fun w ↦ vectorMixtureDensity μ (Real.sqrt w) (ouNoiseVariance w) y)
        (∫ h, ouGaussianDensityDeriv z h y ∂μ) z := by
  have hz0 : 0 < z := ha.trans hz.1
  have hz1 : z < 1 := hz.2.trans hb
  have hbound_int : Integrable (ouLocalDerivativeBound a b y) μ := by
    have hp : Integrable (fun h : E ↦ 1 + ‖h‖ ^ 2) μ :=
      (integrable_const 1).add hsecond
    unfold ouLocalDerivativeBound
    apply (hp.const_mul (vectorGaussianNormalizer (E := E) (ouNoiseVariance b) *
      ((Module.finrank ℝ E : ℝ) / (2 * (1 - b)) +
        1 / (2 * Real.sqrt a * (1 - b)) + 1 / (2 * (1 - b) ^ 2)) *
      (1 + ‖y‖) ^ 2)).congr
    filter_upwards with h
    ring
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun w h ↦ ouGaussianDensity w h y)
    (F' := fun w h ↦ ouGaussianDensityDeriv w h y)
    (bound := ouLocalDerivativeBound a b y) (s := Set.Icc a b)
    (Icc_mem_nhds hz.1 hz.2)
    (Filter.Eventually.of_forall fun w ↦ by
      exact (((measurable_vectorGaussianDensity_left (ouNoiseVariance w) y).comp
        (by fun_prop : Measurable (fun h : E ↦ Real.sqrt w • h))).aestronglyMeasurable))
    (by simpa only [ouGaussianDensity] using
      integrable_vectorMixture_integrand μ (Real.sqrt z) (ouNoiseVariance_ne_zero hz1) y)
    (by
      unfold ouGaussianDensityDeriv ouGaussianDensity vectorGaussianDensity
      fun_prop)
    (Filter.Eventually.of_forall fun h w hw ↦
      norm_ouGaussianDensityDeriv_le ha hb hw h y)
    hbound_int
    (Filter.Eventually.of_forall fun h w hw ↦
      hasDerivAt_ouGaussianDensity (ha.trans_le hw.1) (hw.2.trans_lt hb) h y)
  refine ⟨hdiff.1, ?_⟩
  simpa only [vectorMixtureDensity, ouGaussianDensity] using hdiff.2

/-- The same interior derivative for the actual OU log-density. -/
lemma hasDerivAt_log_vectorMixtureDensity_ou
    (μ : Measure E) [IsProbabilityMeasure μ] {a b z : ℝ}
    (ha : 0 < a) (hb : b < 1) (hz : z ∈ Set.Ioo a b)
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) (y : E) :
    HasDerivAt
      (fun w ↦ Real.log (vectorMixtureDensity μ (Real.sqrt w) (ouNoiseVariance w) y))
      ((∫ h, ouGaussianDensityDeriv z h y ∂μ) /
        vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z) y) z := by
  exact ((integrable_ouGaussianDensityDeriv_and_hasDerivAt_vectorMixtureDensity
    μ ha hb hz hsecond y).2.log
      (vectorMixtureDensity_pos μ (Real.sqrt z) (ouNoiseVariance_ne_zero
        (hz.2.trans hb)) y).ne')

/-- Finite relative Fisher supplies exactly the second moment used by the
interior density derivative; no extra source hypothesis is needed. -/
lemma hasDerivAt_vectorMixtureDensity_ou_of_smoothFiniteRelativeFisher
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {a b z : ℝ}
    (ha : 0 < a) (hb : b < 1) (hz : z ∈ Set.Ioo a b) (y : E) :
    HasDerivAt (fun w ↦ vectorMixtureDensity μ (Real.sqrt w) (ouNoiseVariance w) y)
      (∫ h, ouGaussianDensityDeriv z h y ∂μ) z :=
  (integrable_ouGaussianDensityDeriv_and_hasDerivAt_vectorMixtureDensity μ ha hb hz
    (integrable_norm_sq_of_smoothFiniteRelativeFisherSetting μ s) y).2


/-- Direct interior form, with the canonical compact interval
`[z/2, (z+1)/2]` used only inside the proof. -/
theorem integrable_ouGaussianDensityDeriv_and_hasDerivAt_vectorMixtureDensity_of_interior
    (μ : Measure E) [IsProbabilityMeasure μ] {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1)
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) (y : E) :
    Integrable (fun h ↦ ouGaussianDensityDeriv z h y) μ ∧
      HasDerivAt (fun w ↦ vectorMixtureDensity μ (Real.sqrt w) (ouNoiseVariance w) y)
        (∫ h, ouGaussianDensityDeriv z h y ∂μ) z := by
  apply integrable_ouGaussianDensityDeriv_and_hasDerivAt_vectorMixtureDensity
    μ (a := z / 2) (b := (z + 1) / 2) (by positivity) (by linarith)
    ⟨by linarith, by linarith⟩ hsecond y

/-- Public finite-Fisher interior interface: no additional source moment or
subgaussian hypothesis occurs. -/
theorem integrable_ouGaussianDensityDeriv_and_hasDerivAt_vectorMixtureDensity_of_smoothFiniteRelativeFisher
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (y : E) :
    Integrable (fun h ↦ ouGaussianDensityDeriv z h y) μ ∧
      HasDerivAt (fun w ↦ vectorMixtureDensity μ (Real.sqrt w) (ouNoiseVariance w) y)
        (∫ h, ouGaussianDensityDeriv z h y ∂μ) z :=
  integrable_ouGaussianDensityDeriv_and_hasDerivAt_vectorMixtureDensity_of_interior
    μ hz0 hz1 (integrable_norm_sq_of_smoothFiniteRelativeFisherSetting μ s) y

/-- Direct finite-Fisher derivative of the actual OU log-density. -/
theorem hasDerivAt_log_vectorMixtureDensity_ou_of_smoothFiniteRelativeFisher
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (y : E) :
    HasDerivAt
      (fun w ↦ Real.log (vectorMixtureDensity μ (Real.sqrt w) (ouNoiseVariance w) y))
      ((∫ h, ouGaussianDensityDeriv z h y ∂μ) /
        vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z) y) z :=
  (integrable_ouGaussianDensityDeriv_and_hasDerivAt_vectorMixtureDensity_of_smoothFiniteRelativeFisher
    μ s hz0 hz1 y).2.log
      (vectorMixtureDensity_pos μ (Real.sqrt z) (ouNoiseVariance_ne_zero hz1) y).ne'

end
end GaussianZ.OUModel


#print axioms GaussianZ.OUModel.hasDerivAt_ouGaussianDensity
#print axioms GaussianZ.OUModel.norm_ouGaussianDensityDeriv_le
#print axioms GaussianZ.OUModel.integrable_ouGaussianDensityDeriv_and_hasDerivAt_vectorMixtureDensity_of_interior
#print axioms GaussianZ.OUModel.integrable_ouGaussianDensityDeriv_and_hasDerivAt_vectorMixtureDensity_of_smoothFiniteRelativeFisher
#print axioms GaussianZ.OUModel.hasDerivAt_log_vectorMixtureDensity_ou_of_smoothFiniteRelativeFisher
