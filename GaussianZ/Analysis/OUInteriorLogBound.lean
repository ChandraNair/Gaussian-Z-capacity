import GaussianZ.Analysis.OUDissipation
import GaussianZ.Analysis.OUNoncompact

namespace GaussianZ.OUModel.Dissipation
noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
open GaussianZ.OUModel GaussianZ.OUModel.DeBruijn
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The second-moment log-ratio estimate with its multiplying constant made
explicit.  In particular no compact-support or higher-moment hypothesis is used. -/
theorem abs_ouLogRatio_le_explicit (μ : Measure E) [IsProbabilityMeasure μ]
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (y : E) :
    |ouLogRatio μ z y| ≤
      (|Real.log (vectorGaussianNormalizer (E := E) (ouNoiseVariance z)) -
          Real.log (vectorGaussianNormalizer (E := E) 1)| + 1 / 2 +
        (1 + z * (∫ h : E, ‖h‖ ^ 2 ∂μ)) / (1 - z)) *
        (1 + ‖y‖ ^ 2) := by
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
  have hmain : |ouLogRatio μ z y| ≤ (|Real.log N - Real.log N₁| + A) *
      (1 + ‖y‖ ^ 2) := by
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
  have ha2 : a ^ 2 = z := Real.sq_sqrt hz0.le
  dsimp [A] at hmain
  rw [ha2, hvreal] at hmain
  dsimp [N, N₁, M, v] at hmain ⊢
  convert hmain using 1 <;> ring

/-- One constant works on the full interior time interval.  The bound is still
pointwise in the output and uses only the source second moment. -/
theorem exists_abs_ouLogRatio_le_interior (μ : Measure E) [IsProbabilityMeasure μ]
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) :
    ∃ C : ℝ, ∀ w ∈ Set.Icc a b, ∀ y : E,
      |ouLogRatio μ w y| ≤ C * (1 + ‖y‖ ^ 2) := by
  let M : ℝ := ∫ h : E, ‖h‖ ^ 2 ∂μ
  let Na : ℝ := vectorGaussianNormalizer (E := E) (ouNoiseVariance a)
  let Nb : ℝ := vectorGaussianNormalizer (E := E) (ouNoiseVariance b)
  let N₁ : ℝ := vectorGaussianNormalizer (E := E) 1
  let C : ℝ := |Real.log Na - Real.log N₁| + |Real.log Nb - Real.log N₁| +
    1 / 2 + (1 + b * M) / (1 - b)
  refine ⟨C, fun w hw y ↦ ?_⟩
  have hw0 : 0 < w := ha.trans_le hw.1
  have hw1 : w < 1 := hw.2.trans_lt hb
  have ha1 : a < 1 := hw.1.trans_lt hw1
  have hb0 : 0 < b := hw0.trans_le hw.2
  let Nw : ℝ := vectorGaussianNormalizer (E := E) (ouNoiseVariance w)
  have hNa : Na ≤ Nw := vectorGaussianNormalizer_ou_le_of_le ha1 hw1 hw.1
  have hNb : Nw ≤ Nb := vectorGaussianNormalizer_ou_le_of_le hw1 hb hw.2
  have hlogNa : Real.log Na ≤ Real.log Nw :=
    Real.log_le_log (vectorGaussianNormalizer_pos (ouNoiseVariance_ne_zero ha1)) hNa
  have hlogNb : Real.log Nw ≤ Real.log Nb :=
    Real.log_le_log (vectorGaussianNormalizer_pos (ouNoiseVariance_ne_zero hw1)) hNb
  have hD : |Real.log Nw - Real.log N₁| ≤
      |Real.log Na - Real.log N₁| + |Real.log Nb - Real.log N₁| := by
    rw [abs_le]
    constructor
    · have h := neg_abs_le (Real.log Na - Real.log N₁)
      have h' := abs_nonneg (Real.log Nb - Real.log N₁)
      linarith
    · have h := le_abs_self (Real.log Nb - Real.log N₁)
      have h' := abs_nonneg (Real.log Na - Real.log N₁)
      linarith
  have hM : 0 ≤ M := integral_nonneg fun h ↦ sq_nonneg ‖h‖
  have hnum : 1 + w * M ≤ 1 + b * M := by
    nlinarith [mul_le_mul_of_nonneg_right hw.2 hM]
  have hden : 1 - b ≤ 1 - w := sub_le_sub_left hw.2 1
  have hA : (1 + w * M) / (1 - w) ≤ (1 + b * M) / (1 - b) :=
    div_le_div₀ (by positivity) hnum (sub_pos.mpr hb) hden
  have hexp := abs_ouLogRatio_le_explicit μ hsecond hw0 hw1 y
  change |ouLogRatio μ w y| ≤ C * (1 + ‖y‖ ^ 2)
  calc
    _ ≤ (|Real.log Nw - Real.log N₁| + 1 / 2 + (1 + w * M) / (1 - w)) *
        (1 + ‖y‖ ^ 2) := by simpa [Nw, N₁, M] using hexp
    _ ≤ C * (1 + ‖y‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [C]
      linarith

/-- The product rule expression simplifies exactly, since the mixture density
is strictly positive.  This also shows which weighted time derivative must be
controlled for the requested interior majorant. -/
lemma ouVolumeCrossEntropyDeriv_eq_timeDeriv_mul_add_one
    (μ : Measure E) [IsProbabilityMeasure μ] {z : ℝ} (hz1 : z < 1) (y : E) :
    ouVolumeCrossEntropyDeriv μ z y =
      ouVolumeTimeDeriv μ z y * (ouLogRatio μ z y + 1) := by
  unfold ouVolumeCrossEntropyDeriv
  have hq : ouVolumeDensity μ z y ≠ 0 := (ouVolumeDensity_pos μ hz1 y).ne'
  field_simp

/-- Consequently, interior domination of the cross-entropy derivative is exactly
reduced to a weighted majorant for the genuine mixed time derivative. -/
theorem exists_interior_crossEntropyDeriv_pointwise_bound
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) :
    ∃ C : ℝ, ∀ w ∈ Set.Icc a b, ∀ y : E,
      ‖ouVolumeCrossEntropyDeriv μ w y‖ ≤
        |ouVolumeTimeDeriv μ w y| * (C * (1 + ‖y‖ ^ 2) + 1) := by
  obtain ⟨C, hC⟩ := exists_abs_ouLogRatio_le_interior μ hsecond ha hb
  refine ⟨C, fun w hw y ↦ ?_⟩
  have hw1 : w < 1 := hw.2.trans_lt hb
  rw [ouVolumeCrossEntropyDeriv_eq_timeDeriv_mul_add_one μ hw1]
  calc
    ‖ouVolumeTimeDeriv μ w y * (ouLogRatio μ w y + 1)‖ =
        |ouVolumeTimeDeriv μ w y| * |ouLogRatio μ w y + 1| := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |ouVolumeTimeDeriv μ w y| * (|ouLogRatio μ w y| + 1) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [abs_one] using abs_add_le (ouLogRatio μ w y) (1 : ℝ)
    _ ≤ |ouVolumeTimeDeriv μ w y| * (C * (1 + ‖y‖ ^ 2) + 1) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact add_le_add (hC w hw y) (le_refl 1)

#print axioms GaussianZ.OUModel.Dissipation.abs_ouLogRatio_le_explicit
#print axioms GaussianZ.OUModel.Dissipation.exists_abs_ouLogRatio_le_interior
#print axioms GaussianZ.OUModel.Dissipation.ouVolumeCrossEntropyDeriv_eq_timeDeriv_mul_add_one
#print axioms GaussianZ.OUModel.Dissipation.exists_interior_crossEntropyDeriv_pointwise_bound

end
end GaussianZ.OUModel.Dissipation
