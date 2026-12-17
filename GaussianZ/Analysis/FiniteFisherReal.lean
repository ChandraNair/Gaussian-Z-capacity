import GaussianZ.Analysis.FisherInterface

/-!
# A no-tail second-moment bound from finite relative Fisher information

In one dimension, finite Gaussian-relative Fisher information controls the
second moment of a smooth positive probability density.  The proof truncates
on symmetric intervals.  Integration by parts produces a nonpositive boundary
term, so no decay hypothesis is used.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff

lemma densityRelativeScore_real_eq_deriv (p : ℝ → ℝ) (x : ℝ) :
    densityRelativeScore p x = deriv (fun y ↦ Real.log (p y)) x + x := by
  unfold densityRelativeScore
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
    (y := fderiv ℝ (fun y ↦ Real.log (p y)) x) (x := (1 : ℝ))
  simp only [RCLike.inner_apply, conj_trivial, one_mul, fderiv_apply_one_eq_deriv] at h
  rw [← h]

lemma densityRelativeScore_real_eq_div_add {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hppos : ∀ x, 0 < p x) (x : ℝ) :
    densityRelativeScore p x = deriv p x / p x + x := by
  rw [densityRelativeScore_real_eq_deriv]
  have hlog := ((contDiff_infty_iff_deriv.mp hp).1 x).hasDerivAt.log (hppos x).ne'
  rw [hlog.deriv]

lemma continuous_densityRelativeScore_real {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hppos : ∀ x, 0 < p x) : Continuous (densityRelativeScore p) := by
  have hc : Continuous (fun x ↦ deriv p x / p x + x) :=
    ((contDiff_infty_iff_deriv.mp hp).2.continuous.div hp.continuous
      (fun x ↦ (hppos x).ne')).add continuous_id
  exact hc.congr (fun x ↦ (densityRelativeScore_real_eq_div_add hp hppos x).symm)

/-- Integrating against the law of a smooth positive density is integration
against its volume density, with no integrability prerequisite. -/
lemma integral_smoothPositiveDensity_real {μ : Measure ℝ}
    (h : SmoothPositiveDensity μ) (g : ℝ → ℝ) :
    (∫ x, g x ∂μ) = ∫ x, h.density x * g x := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (h.density x)) :=
    h.density_contDiff.continuous.measurable.ennreal_ofReal
  conv_lhs => rw [h.density_law]
  rw [integral_withDensity_eq_integral_toReal_smul hm (by simp) g]
  apply integral_congr_ae
  filter_upwards with x
  simp [ENNReal.toReal_ofReal (h.density_positive x).le, smul_eq_mul]

lemma integrable_smoothPositiveDensity_real_iff {μ : Measure ℝ}
    (h : SmoothPositiveDensity μ) (g : ℝ → ℝ) :
    Integrable g μ ↔ Integrable (fun x ↦ h.density x * g x) := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (h.density x)) :=
    h.density_contDiff.continuous.measurable.ennreal_ofReal
  have heq : (fun x ↦ (ENNReal.ofReal (h.density x)).toReal • g x) =
      fun x ↦ h.density x * g x := by
    funext x
    simp [ENNReal.toReal_ofReal (h.density_positive x).le, smul_eq_mul]
  conv_lhs => rw [h.density_law]
  rw [integrable_withDensity_iff_integrable_smul₀'
    hm.aemeasurable (by simp), heq]

lemma integral_smoothPositiveDensity_real_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : SmoothPositiveDensity μ) : (∫ x, h.density x) = 1 := by
  have hi := integral_smoothPositiveDensity_real h (fun _ ↦ 1)
  simpa using hi.symm

def SmoothFiniteRelativeFisherSetting.toSmoothPositiveDensityReal {μ : Measure ℝ}
    (h : SmoothFiniteRelativeFisherSetting μ) : SmoothPositiveDensity μ where
  density := h.density
  density_law := h.density_law
  density_positive := h.density_positive
  density_contDiff := h.density_contDiff

/-- The sharp truncated inequality.  The last term is nonpositive when
`0 ≤ R`; it is retained here to make the boundary treatment explicit. -/
lemma interval_second_moment_le_real {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hppos : ∀ x, 0 < p x) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in (-R)..R, x ^ 2 * p x) ≤
      (∫ x in (-R)..R, ‖densityRelativeScore p x‖ ^ 2 * p x) -
        2 * R * (p R + p (-R)) + 2 * (∫ x in (-R)..R, p x) := by
  have hpd : Differentiable ℝ p := (contDiff_infty_iff_deriv.mp hp).1
  have hpdc : Continuous (deriv p) := (contDiff_infty_iff_deriv.mp hp).2.continuous
  have hpc : Continuous p := hp.continuous
  have hsc : Continuous (densityRelativeScore p) :=
    continuous_densityRelativeScore_real hp hppos
  have hpoint (x : ℝ) : x ^ 2 * p x ≤
      ‖densityRelativeScore p x‖ ^ 2 * p x - 2 * (x * deriv p x) := by
    have hid : ‖densityRelativeScore p x‖ ^ 2 * p x - 2 * (x * deriv p x) -
        x ^ 2 * p x = deriv p x ^ 2 / p x := by
      rw [densityRelativeScore_real_eq_div_add hp hppos, Real.norm_eq_abs, sq_abs]
      field_simp [(hppos x).ne']
      <;> ring
    have hn : 0 ≤ deriv p x ^ 2 / p x := div_nonneg (sq_nonneg _) (hppos x).le
    nlinarith
  have hleft : IntervalIntegrable (fun x ↦ x ^ 2 * p x) volume (-R) R :=
    (continuous_id.pow 2).mul hpc |>.intervalIntegrable _ _
  have hscore : IntervalIntegrable
      (fun x ↦ ‖densityRelativeScore p x‖ ^ 2 * p x) volume (-R) R :=
    ((hsc.norm.pow 2).mul hpc).intervalIntegrable _ _
  have hcross : IntervalIntegrable (fun x ↦ 2 * (x * deriv p x)) volume (-R) R :=
    (continuous_const.mul (continuous_id.mul hpdc)).intervalIntegrable _ _
  have hright : IntervalIntegrable
      (fun x ↦ ‖densityRelativeScore p x‖ ^ 2 * p x - 2 * (x * deriv p x))
      volume (-R) R := hscore.sub hcross
  have hmono := intervalIntegral.integral_mono_on (by linarith) hleft hright
    (fun x _ ↦ hpoint x)
  have hibp : (∫ x in (-R)..R, x * deriv p x) =
      R * (p R + p (-R)) - ∫ x in (-R)..R, p x := by
    change (∫ x in (-R)..R, id x * deriv p x) = _
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := id) (u' := fun _ ↦ 1) (v := p) (v' := deriv p)
      (fun x _ ↦ hasDerivAt_id x)
      (fun x _ ↦ (hpd x).hasDerivAt)
      (intervalIntegrable_const) (hpdc.intervalIntegrable _ _)]
    simp only [one_mul, id_eq]
    ring
  rw [intervalIntegral.integral_sub hscore hcross,
    intervalIntegral.integral_const_mul, hibp] at hmono
  nlinarith

end
end GaussianZ.OUModel

namespace GaussianZ.OUModel
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff

/-- **Finite relative Fisher information controls the second moment in one
 dimension.**  No moment, decay, entropy, or finite-KL assumption is added.
The proof uses symmetric compact truncations and discards only a nonpositive
boundary term. -/
theorem integrable_sq_and_integral_sq_le_two_add_relativeFisher_real
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : SmoothFiniteRelativeFisherSetting μ) :
    Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) μ ∧
      (∫ x : ℝ, ‖x‖ ^ 2 ∂μ) ≤ relativeFisher μ h.density + 2 := by
  let hsp : SmoothPositiveDensity μ := {
    density := h.density
    density_law := h.density_law
    density_positive := h.density_positive
    density_contDiff := h.density_contDiff }
  let p : ℝ → ℝ := hsp.density
  have hp : ContDiff ℝ ∞ p := hsp.density_contDiff
  have hppos : ∀ x, 0 < p x := hsp.density_positive
  have hpc : Continuous p := hp.continuous
  have hpint : (∫ x, p x) = 1 := integral_smoothPositiveDensity_real_one hsp
  have hpvol : Integrable p := by
    have hi := (integrable_smoothPositiveDensity_real_iff hsp 1).mp (integrable_const 1)
    simpa only [Pi.one_apply, mul_one] using hi
  have hFvol : Integrable
      (fun x ↦ ‖densityRelativeScore p x‖ ^ 2 * p x) := by
    have hi := (integrable_smoothPositiveDensity_real_iff hsp
      (fun x ↦ ‖densityRelativeScore p x‖ ^ 2)).mp h.finiteRelativeFisher
    simpa only [mul_comm] using hi
  let I : ℝ := ∫ x, ‖densityRelativeScore p x‖ ^ 2 * p x
  have hple (R : ℝ) (hR : 0 ≤ R) : (∫ x in (-R)..R, p x) ≤ 1 := by
    rw [intervalIntegral.integral_of_le (by linarith), ← hpint]
    exact setIntegral_le_integral hpvol (ae_of_all _ fun x ↦ (hppos x).le)
  have hFle (R : ℝ) (hR : 0 ≤ R) :
      (∫ x in (-R)..R, ‖densityRelativeScore p x‖ ^ 2 * p x) ≤ I := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hFvol
      (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (hppos x).le)
  have htrunc (R : ℝ) (hR : 0 ≤ R) :
      (∫ x in (-R)..R, x ^ 2 * p x) ≤ I + 2 := by
    have ht := interval_second_moment_le_real hp hppos hR
    have hs := hFle R hR
    have hpR := hple R hR
    have hb : 0 ≤ R * (p R + p (-R)) :=
      mul_nonneg hR (add_nonneg (hppos R).le (hppos (-R)).le)
    dsimp only [I] at hs ⊢
    nlinarith
  have hx2loc (R : ℝ) : IntervalIntegrable (fun x ↦ x ^ 2 * p x) volume (-R) R :=
    ((continuous_id.pow 2).mul hpc).intervalIntegrable _ _
  have hx2vol : Integrable (fun x ↦ x ^ 2 * p x) := by
    apply integrable_of_intervalIntegral_norm_bounded (I + 2)
      (fun R ↦ (hx2loc R).1) tendsto_neg_atTop_atBot tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hnonneg : ∀ x : ℝ, 0 ≤ x ^ 2 * p x :=
      fun x ↦ mul_nonneg (sq_nonneg _) (hppos x).le
    simp_rw [Real.norm_of_nonneg (hnonneg _)]
    exact htrunc R hR
  have hcover : AECover volume atTop (fun R : ℝ ↦ Set.Ioc (-R) R) :=
    aecover_Ioc tendsto_neg_atTop_atBot tendsto_id
  have htend := hcover.integral_tendsto_of_countably_generated hx2vol
  have hglobalvol : (∫ x, x ^ 2 * p x) ≤ I + 2 := by
    apply le_of_tendsto htend
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    exact htrunc R hR
  have hx2μ : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) μ := by
    apply (integrable_smoothPositiveDensity_real_iff hsp
      (fun x : ℝ ↦ ‖x‖ ^ 2)).mpr
    simpa only [Real.norm_eq_abs, sq_abs, mul_comm] using hx2vol
  refine ⟨hx2μ, ?_⟩
  have hmoment : (∫ x : ℝ, ‖x‖ ^ 2 ∂μ) = ∫ x, x ^ 2 * p x := by
    rw [integral_smoothPositiveDensity_real hsp]
    apply integral_congr_ae
    filter_upwards with x
    simp only [p, Real.norm_eq_abs, sq_abs, mul_comm]
  have hI : I = relativeFisher μ h.density := by
    dsimp only [I]
    rw [relativeFisher, integral_smoothPositiveDensity_real hsp]
    apply integral_congr_ae
    filter_upwards with x
    exact mul_comm _ _
  rw [hmoment, ← hI]
  exact hglobalvol

#print axioms GaussianZ.OUModel.interval_second_moment_le_real
#print axioms GaussianZ.OUModel.integrable_sq_and_integral_sq_le_two_add_relativeFisher_real

end
end GaussianZ.OUModel
