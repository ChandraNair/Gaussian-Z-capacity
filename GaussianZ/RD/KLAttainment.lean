import GaussianZ.RD.KLYoungObjective

/-!
# Varying-reference KL lower semicontinuity and RD attainment

The endpoint variational formula is proved by monotone convergence of explicit
truncated log-likelihood tests.  The only tests passed to weak convergence are
bounded continuous functions.
-/

namespace GaussianZ.RD.Attainment

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- The one-sided exponential estimate with the larger endpoint as slope. -/
lemma exp_sub_exp_le_exp_right_mul_sub {x y : ℝ} (hxy : x ≤ y) :
    Real.exp y - Real.exp x ≤ Real.exp y * (y - x) := by
  have hd : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hbase := Real.add_one_le_exp (-(y - x))
  have hmul := mul_le_mul_of_nonneg_left hbase (Real.exp_pos (y - x)).le
  have hmul' : Real.exp (y - x) * (-(y - x) + 1) ≤ 1 := by
    calc
      Real.exp (y - x) * (-(y - x) + 1) ≤
          Real.exp (y - x) * Real.exp (-(y - x)) := hmul
      _ = 1 := by rw [← Real.exp_add]; simp
  have hEy : Real.exp y = Real.exp x * Real.exp (y - x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he : 0 < Real.exp (y - x) := Real.exp_pos _
  have hmul2 := mul_le_mul_of_nonneg_left hmul' (Real.exp_pos x).le
  rw [hEy]
  nlinarith

/-- The other one-sided exponential estimate, with the smaller endpoint as
slope. -/
lemma exp_left_mul_sub_le_exp_sub_exp {x y : ℝ} (hxy : x ≤ y) :
    Real.exp x * (y - x) ≤ Real.exp y - Real.exp x := by
  have hbase := Real.add_one_le_exp (y - x)
  have hmul := mul_le_mul_of_nonneg_left hbase (Real.exp_pos x).le
  have hEy : Real.exp y = Real.exp x * Real.exp (y - x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hEy]
  nlinarith

/-- Integrand in the Young/Fenchel representation of `klFun`. -/
def youngIntegrand (r t : ℝ) : ℝ := 1 + r * t - Real.exp t

lemma youngIntegrand_at_log {r : ℝ} (hr : 0 < r) :
    youngIntegrand r (Real.log r) = klFun r := by
  rw [youngIntegrand, Real.exp_log hr, klFun]
  ring

@[simp] lemma youngIntegrand_at_zero (r : ℝ) : youngIntegrand r 0 = 0 := by
  simp [youngIntegrand]

lemma youngIntegrand_le_of_le_le_log {r t s : ℝ} (hr : 0 < r)
    (hts : t ≤ s) (hslog : s ≤ Real.log r) :
    youngIntegrand r t ≤ youngIntegrand r s := by
  have hexp : Real.exp s ≤ r := by
    rw [← Real.exp_log hr]
    exact Real.exp_le_exp.mpr hslog
  have h1 := exp_sub_exp_le_exp_right_mul_sub hts
  have h2 : Real.exp s * (s - t) ≤ r * (s - t) :=
    mul_le_mul_of_nonneg_right hexp (sub_nonneg.mpr hts)
  unfold youngIntegrand
  nlinarith

lemma youngIntegrand_le_of_log_le_le {r t s : ℝ} (hr : 0 < r)
    (hlogs : Real.log r ≤ s) (hst : s ≤ t) :
    youngIntegrand r t ≤ youngIntegrand r s := by
  have hr_exp : r ≤ Real.exp s := by
    rw [← Real.exp_log hr]
    exact Real.exp_le_exp.mpr hlogs
  have h1 := exp_left_mul_sub_le_exp_sub_exp hst
  have h2 : r * (t - s) ≤ Real.exp s * (t - s) :=
    mul_le_mul_of_nonneg_right hr_exp (sub_nonneg.mpr hst)
  unfold youngIntegrand
  nlinarith

/-- Symmetric truncation of the log density, with the density-zero branch sent
to `-N` rather than to Lean's conventional `log 0 = 0`. -/
def truncatedLog (N : ℕ) (r : ℝ) : ℝ :=
  if r = 0 then -(N : ℝ) else clampReal N (Real.log r)

@[simp] lemma truncatedLog_zero (N : ℕ) : truncatedLog N 0 = -(N : ℝ) := by
  simp [truncatedLog]

lemma truncatedLog_of_pos {r : ℝ} (hr : 0 < r) (N : ℕ) :
    truncatedLog N r = clampReal N (Real.log r) := by
  simp [truncatedLog, hr.ne']

lemma clampReal_nat_of_nonneg {r : ℝ} (N : ℕ) (hr : 0 ≤ r) :
    clampReal N r = min (N : ℝ) r := by
  rw [clampReal, max_eq_right]
  exact le_min
    ((neg_nonpos.mpr (Nat.cast_nonneg N)).trans (Nat.cast_nonneg N))
    ((neg_nonpos.mpr (Nat.cast_nonneg N)).trans hr)

lemma clampReal_nat_of_nonpos {r : ℝ} (N : ℕ) (hr : r ≤ 0) :
    clampReal N r = max (-(N : ℝ)) r := by
  rw [clampReal, min_eq_right (hr.trans (Nat.cast_nonneg N))]

lemma youngIntegrand_truncated_zero_le {r : ℝ} (hr : 0 < r) (N : ℕ) :
    0 ≤ youngIntegrand r (truncatedLog N r) := by
  have hN0 : youngIntegrand r (truncatedLog 0 r) = 0 := by
    rw [truncatedLog_of_pos hr]
    simp [clampReal, youngIntegrand]
  rw [← hN0]
  by_cases hlog : 0 ≤ Real.log r
  · apply youngIntegrand_le_of_le_le_log hr
    · rw [truncatedLog_of_pos hr, truncatedLog_of_pos hr,
        clampReal_nat_of_nonneg _ hlog, clampReal_nat_of_nonneg _ hlog]
      exact min_le_min (by exact_mod_cast (Nat.zero_le N)) le_rfl
    · rw [truncatedLog_of_pos hr, clampReal_nat_of_nonneg _ hlog]
      exact min_le_right _ _
  · have hlog' : Real.log r ≤ 0 := le_of_not_ge hlog
    apply youngIntegrand_le_of_log_le_le hr
    · rw [truncatedLog_of_pos hr, clampReal_nat_of_nonpos _ hlog']
      exact le_max_right _ _
    · rw [truncatedLog_of_pos hr, truncatedLog_of_pos hr,
        clampReal_nat_of_nonpos _ hlog', clampReal_nat_of_nonpos _ hlog']
      exact max_le_max (neg_le_neg (by exact_mod_cast (Nat.zero_le N))) le_rfl

lemma youngIntegrand_truncated_le_klFun {r : ℝ} (hr : 0 < r) (N : ℕ) :
    youngIntegrand r (truncatedLog N r) ≤ klFun r := by
  rw [← youngIntegrand_at_log hr]
  by_cases hlog : 0 ≤ Real.log r
  · apply youngIntegrand_le_of_le_le_log hr
    · rw [truncatedLog_of_pos hr, clampReal_nat_of_nonneg _ hlog]
      exact min_le_right _ _
    · exact le_rfl
  · have hlog' : Real.log r ≤ 0 := le_of_not_ge hlog
    apply youngIntegrand_le_of_log_le_le hr le_rfl
    rw [truncatedLog_of_pos hr, clampReal_nat_of_nonpos _ hlog']
    exact le_max_right _ _

lemma youngIntegrand_truncated_mono {r : ℝ} (hr : 0 < r) :
    Monotone (fun N ↦ youngIntegrand r (truncatedLog N r)) := by
  intro m n hmn
  by_cases hlog : 0 ≤ Real.log r
  · apply youngIntegrand_le_of_le_le_log hr
    · rw [truncatedLog_of_pos hr, truncatedLog_of_pos hr,
        clampReal_nat_of_nonneg _ hlog, clampReal_nat_of_nonneg _ hlog]
      exact min_le_min (by exact_mod_cast hmn) le_rfl
    · rw [truncatedLog_of_pos hr, clampReal_nat_of_nonneg _ hlog]
      exact min_le_right _ _
  · have hlog' : Real.log r ≤ 0 := le_of_not_ge hlog
    apply youngIntegrand_le_of_log_le_le hr
    · rw [truncatedLog_of_pos hr, clampReal_nat_of_nonpos _ hlog']
      exact le_max_right _ _
    · rw [truncatedLog_of_pos hr, truncatedLog_of_pos hr,
        clampReal_nat_of_nonpos _ hlog', clampReal_nat_of_nonpos _ hlog']
      exact max_le_max (neg_le_neg (by exact_mod_cast hmn)) le_rfl

lemma youngIntegrand_truncated_mono_zero :
    Monotone (fun N ↦ youngIntegrand 0 (truncatedLog N 0)) := by
  intro m n hmn
  simp only [truncatedLog_zero, youngIntegrand, zero_mul, add_zero]
  exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hmn))) 1

lemma tendsto_youngIntegrand_truncated {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun N ↦ youngIntegrand r (truncatedLog N r)) atTop
      (𝓝 (klFun r)) := by
  rcases hr.eq_or_lt with rfl | hr
  · have hexp : Tendsto (fun N : ℕ ↦ Real.exp (-(N : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    simpa only [truncatedLog_zero, youngIntegrand, zero_mul, add_zero,
      klFun_zero, sub_zero] using (tendsto_const_nhds.sub hexp :
      Tendsto (fun N : ℕ ↦ 1 - Real.exp (-(N : ℝ))) atTop (𝓝 (1 - 0)))
  · have hev : ∀ᶠ N : ℕ in atTop, truncatedLog N r = Real.log r := by
      filter_upwards [eventually_ge_atTop ⌈|Real.log r|⌉₊] with N hN
      rw [truncatedLog_of_pos hr, clampReal_of_mem_Icc]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hN)
    apply tendsto_congr' (hev.mono fun N hN ↦ ?_) |>.mpr tendsto_const_nhds
    rw [hN, youngIntegrand_at_log hr]

section Measures

variable {X : Type*} [MeasurableSpace X]

/-- The actual truncated log Radon--Nikodym derivative. -/
def truncatedLLR (μ ν : Measure X) (N : ℕ) : X → ℝ :=
  fun x ↦ truncatedLog N ((μ.rnDeriv ν x).toReal)

lemma abs_truncatedLog_le (N : ℕ) (r : ℝ) : |truncatedLog N r| ≤ N := by
  by_cases hr : r = 0
  · simp [truncatedLog, hr]
  · rw [truncatedLog, if_neg hr]
    exact abs_clampReal_le _ _ (Nat.cast_nonneg _)

lemma abs_truncatedLLR_le (μ ν : Measure X) (N : ℕ) (x : X) :
    |truncatedLLR μ ν N x| ≤ N :=
  abs_truncatedLog_le _ _

lemma measurable_truncatedLLR (μ ν : Measure X) (N : ℕ) :
    Measurable (truncatedLLR μ ν N) := by
  have hr : Measurable (fun x ↦ (μ.rnDeriv ν x).toReal) :=
    (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hc : Continuous (fun t : ℝ ↦ clampReal (N : ℝ) t) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact Measurable.ite (hr (measurableSet_singleton 0)) measurable_const
    (hc.measurable.comp hr.log)

lemma measurable_youngIntegrand_truncatedLLR (μ ν : Measure X) (N : ℕ) :
    Measurable (fun x ↦ youngIntegrand (μ.rnDeriv ν x).toReal
      (truncatedLLR μ ν N x)) := by
  have hr : Measurable (fun x ↦ (μ.rnDeriv ν x).toReal) :=
    (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hf := measurable_truncatedLLR μ ν N
  exact (measurable_const.add (hr.mul hf)).sub (Real.measurable_exp.comp hf)

lemma youngIntegrand_truncated_nonneg {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    0 ≤ youngIntegrand r (truncatedLog N r) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [truncatedLog_zero, youngIntegrand, zero_mul, add_zero]
    have he : Real.exp (-(N : ℝ)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
    linarith
  · exact youngIntegrand_truncated_zero_le hr N

lemma youngObjective_truncatedLLR_eq_integral
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) (N : ℕ) :
    youngObjective μ ν (truncatedLLR μ ν N) =
      ∫ x, youngIntegrand (μ.rnDeriv ν x).toReal (truncatedLLR μ ν N x) ∂ν := by
  have hfint : Integrable (truncatedLLR μ ν N) μ := by
    apply Integrable.of_bound (measurable_truncatedLLR μ ν N).aestronglyMeasurable (N : ℝ)
    exact ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using abs_truncatedLLR_le μ ν N x
  have hfexp : Integrable (fun x ↦ Real.exp (truncatedLLR μ ν N x)) ν := by
    apply Integrable.of_bound (Real.measurable_exp.comp
      (measurable_truncatedLLR μ ν N)).aestronglyMeasurable (Real.exp (N : ℝ))
    filter_upwards [] with x
    change ‖Real.exp (truncatedLLR μ ν N x)‖ ≤ Real.exp (N : ℝ)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_truncatedLLR_le μ ν N x))
  have hrf : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * truncatedLLR μ ν N x) ν :=
    (integrable_toReal_rnDeriv_mul_iff hμν).mpr hfint
  unfold youngObjective
  symm
  calc
    (∫ x, youngIntegrand (μ.rnDeriv ν x).toReal (truncatedLLR μ ν N x) ∂ν) =
        ∫ x, (1 + (μ.rnDeriv ν x).toReal * truncatedLLR μ ν N x) -
          Real.exp (truncatedLLR μ ν N x) ∂ν := rfl
    _ = (∫ x, 1 + (μ.rnDeriv ν x).toReal * truncatedLLR μ ν N x ∂ν) -
        ∫ x, Real.exp (truncatedLLR μ ν N x) ∂ν :=
      integral_sub ((integrable_const 1).add hrf) hfexp
    _ = ((∫ _ : X, (1 : ℝ) ∂ν) +
        ∫ x, (μ.rnDeriv ν x).toReal * truncatedLLR μ ν N x ∂ν) -
        ∫ x, Real.exp (truncatedLLR μ ν N x) ∂ν := by
      rw [integral_add (integrable_const 1) hrf]
    _ = (∫ x, truncatedLLR μ ν N x ∂μ) + 1 -
        ∫ x, Real.exp (truncatedLLR μ ν N x) ∂ν := by
      rw [integral_toReal_rnDeriv_mul hμν, integral_const]
      simp [measureReal_def, add_comm]

lemma ofReal_youngObjective_truncatedLLR_eq_lintegral
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) (N : ℕ) :
    ENNReal.ofReal (youngObjective μ ν (truncatedLLR μ ν N)) =
      ∫⁻ x, ENNReal.ofReal (youngIntegrand (μ.rnDeriv ν x).toReal
        (truncatedLLR μ ν N x)) ∂ν := by
  rw [youngObjective_truncatedLLR_eq_integral μ ν hμν]
  apply ofReal_integral_eq_lintegral_ofReal
  · have hfint : Integrable (truncatedLLR μ ν N) μ := by
      apply Integrable.of_bound (measurable_truncatedLLR μ ν N).aestronglyMeasurable (N : ℝ)
      exact ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using abs_truncatedLLR_le μ ν N x
    have hfexp : Integrable (fun x ↦ Real.exp (truncatedLLR μ ν N x)) ν := by
      apply Integrable.of_bound (Real.measurable_exp.comp
        (measurable_truncatedLLR μ ν N)).aestronglyMeasurable (Real.exp (N : ℝ))
      filter_upwards [] with x
      change ‖Real.exp (truncatedLLR μ ν N x)‖ ≤ Real.exp (N : ℝ)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_truncatedLLR_le μ ν N x))
    have hrf : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * truncatedLLR μ ν N x) ν :=
      (integrable_toReal_rnDeriv_mul_iff hμν).mpr hfint
    exact ((integrable_const 1).add hrf).sub hfexp
  · exact ae_of_all _ fun x ↦ youngIntegrand_truncated_nonneg ENNReal.toReal_nonneg N

/-- The explicit truncated tests realize the actual KL divergence by monotone
convergence, including when it is infinite or the endpoint LLR is not
integrable. -/
lemma tendsto_ofReal_youngObjective_truncatedLLR
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) :
    Tendsto (fun N ↦ ENNReal.ofReal (youngObjective μ ν (truncatedLLR μ ν N))) atTop
      (𝓝 (klDiv μ ν)) := by
  have hmeas (N : ℕ) := (measurable_youngIntegrand_truncatedLLR μ ν N).ennreal_ofReal
  have hlim : Tendsto (fun N ↦ ∫⁻ x, ENNReal.ofReal (youngIntegrand
      (μ.rnDeriv ν x).toReal (truncatedLLR μ ν N x)) ∂ν) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun N ↦ hmeas N |>.aemeasurable
    · filter_upwards [] with x
      intro m n hmn
      apply ENNReal.ofReal_le_ofReal
      rcases ENNReal.toReal_nonneg (a := μ.rnDeriv ν x).eq_or_lt with hr | hr
      · simpa only [truncatedLLR, ← hr] using youngIntegrand_truncated_mono_zero hmn
      · exact youngIntegrand_truncated_mono hr hmn
    · filter_upwards [] with x
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_youngIntegrand_truncated ENNReal.toReal_nonneg)
  have heq : (fun N ↦ ENNReal.ofReal (youngObjective μ ν (truncatedLLR μ ν N))) =
      (fun N ↦ ∫⁻ x, ENNReal.ofReal (youngIntegrand (μ.rnDeriv ν x).toReal
        (truncatedLLR μ ν N x)) ∂ν) := by
    funext N
    exact ofReal_youngObjective_truncatedLLR_eq_lintegral μ ν hμν N
  rw [heq, klDiv_eq_lintegral_klFun_of_ac hμν]
  exact hlim

/-- A bounded test concentrated on a measurable null set. -/
def singularTest (s : Set X) (N : ℕ) : X → ℝ :=
  fun x ↦ (N : ℝ) * s.indicator (fun _ ↦ 1) x

lemma measurable_singularTest {s : Set X} (hs : MeasurableSet s) (N : ℕ) :
    Measurable (singularTest s N) :=
  measurable_const.mul (measurable_const.indicator hs)

lemma abs_singularTest_le {s : Set X} (N : ℕ) (x : X) :
    |singularTest s N x| ≤ N := by
  by_cases hx : x ∈ s
  · simp [singularTest, Set.indicator_of_mem hx]
  · simp [singularTest, Set.indicator_of_notMem hx]

lemma youngObjective_singularTest
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set X} (hs : MeasurableSet s) (hνs : ν s = 0) (N : ℕ) :
    youngObjective μ ν (singularTest s N) = (N : ℝ) * μ.real s := by
  have hexp : (fun x ↦ Real.exp (singularTest s N x)) =ᵐ[ν] fun _ ↦ 1 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hνs] with x hx
    simp [singularTest, Set.indicator_of_notMem hx]
  have hf : (∫ x, singularTest s N x ∂μ) = (N : ℝ) * μ.real s := by
    unfold singularTest
    rw [integral_const_mul, integral_indicator_const (1 : ℝ) hs]
    simp [smul_eq_mul]
  have he : (∫ x, Real.exp (singularTest s N x) ∂ν) = 1 := by
    rw [integral_congr_ae hexp, integral_const]
    simp [measureReal_def]
  unfold youngObjective
  rw [hf, he]
  ring

lemma exists_measurable_nulL_positive_of_not_ac
    (μ ν : Measure X) (hμν : ¬ μ ≪ ν) :
    ∃ s : Set X, MeasurableSet s ∧ ν s = 0 ∧ μ s ≠ 0 := by
  classical
  by_contra! h
  apply hμν
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hνs
  by_contra hμs
  exact hμs (h s hs hνs)

/-- Explicit bounded measurable Young tests approximate arbitrary endpoint KL,
with no absolute-continuity or finite-information side condition. -/
lemma exists_tendsto_ofReal_youngObjective_boundedMeasurable
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ f : ℕ → X → ℝ,
      (∀ N, Measurable (f N)) ∧
      (∀ N x, |f N x| ≤ N) ∧
      Tendsto (fun N ↦ ENNReal.ofReal (youngObjective μ ν (f N))) atTop
        (𝓝 (klDiv μ ν)) := by
  by_cases hμν : μ ≪ ν
  · exact ⟨truncatedLLR μ ν, measurable_truncatedLLR μ ν,
      abs_truncatedLLR_le μ ν, tendsto_ofReal_youngObjective_truncatedLLR μ ν hμν⟩
  · obtain ⟨s, hs, hνs, hμs⟩ := exists_measurable_nulL_positive_of_not_ac μ ν hμν
    refine ⟨singularTest s, measurable_singularTest hs,
      fun N ↦ abs_singularTest_le N, ?_⟩
    have hreal : 0 < μ.real s := ENNReal.toReal_pos hμs (measure_ne_top μ s)
    have hmul : Tendsto (fun N : ℕ ↦ (N : ℝ) * μ.real s) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hreal
    have htop : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((N : ℝ) * μ.real s)) atTop (𝓝 ∞) :=
      ENNReal.tendsto_ofReal_atTop.comp hmul
    simpa only [youngObjective_singularTest μ ν hs hνs, klDiv_of_not_ac hμν] using htop

/-- Every value strictly below KL is majorized by the Young objective of a
bounded continuous test. -/
lemma exists_bcf_youngObjective_gt_of_lt_klDiv
    [TopologicalSpace X] [OpensMeasurableSpace X] [BorelSpace X]
    [NormalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a : ℝ≥0∞} (ha : a < klDiv μ ν) :
    ∃ g : X →ᵇ ℝ, a < ENNReal.ofReal (youngObjective μ ν g) := by
  obtain ⟨f, hfm, hfbound, hlim⟩ := exists_tendsto_ofReal_youngObjective_boundedMeasurable μ ν
  obtain ⟨N, hN⟩ := ((tendsto_order.1 hlim).1 a ha).exists
  have hreal : a.toReal < youngObjective μ ν (f N) := ENNReal.toReal_lt_of_lt_ofReal hN
  let ε : ℝ := (youngObjective μ ν (f N) - a.toReal) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨g, hgbound, hg⟩ := exists_bcf_youngObjective_sub_le μ ν (f N) (hfm N)
    (Nat.cast_nonneg N) (hfbound N) hε
  refine ⟨g, ?_⟩
  have hrealg : a.toReal < youngObjective μ ν g := by
    dsimp [ε] at hg
    linarith
  rw [← ENNReal.ofReal_toReal ha.ne_top]
  exact ENNReal.ofReal_lt_ofReal_iff'.mpr
    ⟨hrealg, lt_of_le_of_lt ENNReal.toReal_nonneg hrealg⟩

end Measures

section WeakLowerSemicontinuity

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X]
  [BorelSpace X]

/-- **Joint weak lower semicontinuity of KL.** Both the first measure and the
reference measure may vary. -/
theorem klDiv_le_liminf_klDiv_of_tendsto
    {μ ν : ℕ → ProbabilityMeasure X} {μ₀ ν₀ : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) (hν : Tendsto ν atTop (𝓝 ν₀)) :
    klDiv (μ₀ : Measure X) (ν₀ : Measure X) ≤
      liminf (fun n ↦ klDiv (μ n : Measure X) (ν n : Measure X)) atTop := by
  apply le_of_forall_lt
  intro a ha
  obtain ⟨f, hf⟩ := exists_bcf_youngObjective_gt_of_lt_klDiv
    (μ₀ : Measure X) (ν₀ : Measure X) ha
  have ht := tendsto_youngObjective hμ hν f
  have hof : Tendsto (fun n ↦ ENNReal.ofReal (youngObjective
      (μ n : Measure X) (ν n : Measure X) f)) atTop
      (𝓝 (ENNReal.ofReal (youngObjective (μ₀ : Measure X) (ν₀ : Measure X) f))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ht
  calc
    a < ENNReal.ofReal (youngObjective (μ₀ : Measure X) (ν₀ : Measure X) f) := hf
    _ = liminf (fun n ↦ ENNReal.ofReal (youngObjective
        (μ n : Measure X) (ν n : Measure X) f)) atTop := hof.liminf_eq.symm
    _ ≤ liminf (fun n ↦ klDiv (μ n : Measure X) (ν n : Measure X)) atTop := by
      exact liminf_le_liminf
        (Filter.Eventually.of_forall fun n ↦ ofReal_youngObjective_le_klDiv
          (μ n : Measure X) (ν n : Measure X) f)
        hof.isBoundedUnder_ge
        (isCoboundedUnder_ge_of_le atTop (fun _ ↦ le_top))

/-- Varying-reference KL lower semicontinuity on an arbitrary countably based
filter, which is the form used for product-of-marginals references. -/
theorem klDiv_le_liminf_klDiv_of_tendsto_filter
    {ι : Type*} {L : Filter ι} [L.NeBot]
    {μ ν : ι → ProbabilityMeasure X} {μ₀ ν₀ : ProbabilityMeasure X}
    (hμ : Tendsto μ L (𝓝 μ₀)) (hν : Tendsto ν L (𝓝 ν₀)) :
    klDiv (μ₀ : Measure X) (ν₀ : Measure X) ≤
      liminf (fun i ↦ klDiv (μ i : Measure X) (ν i : Measure X)) L := by
  apply le_of_forall_lt
  intro a ha
  obtain ⟨f, hf⟩ := exists_bcf_youngObjective_gt_of_lt_klDiv
    (μ₀ : Measure X) (ν₀ : Measure X) ha
  have ht := tendsto_youngObjective hμ hν f
  have hof : Tendsto (fun i ↦ ENNReal.ofReal (youngObjective
      (μ i : Measure X) (ν i : Measure X) f)) L
      (𝓝 (ENNReal.ofReal (youngObjective (μ₀ : Measure X) (ν₀ : Measure X) f))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ht
  calc
    a < ENNReal.ofReal (youngObjective (μ₀ : Measure X) (ν₀ : Measure X) f) := hf
    _ = liminf (fun i ↦ ENNReal.ofReal (youngObjective
        (μ i : Measure X) (ν i : Measure X) f)) L := hof.liminf_eq.symm
    _ ≤ liminf (fun i ↦ klDiv (μ i : Measure X) (ν i : Measure X)) L := by
      exact liminf_le_liminf
        (Filter.Eventually.of_forall fun i ↦ ofReal_youngObjective_le_klDiv
          (μ i : Measure X) (ν i : Measure X) f)
        hof.isBoundedUnder_ge
        (isCoboundedUnder_ge_of_le L (fun _ ↦ le_top))

end WeakLowerSemicontinuity

end
end GaussianZ.RD.Attainment

#print axioms GaussianZ.RD.Attainment.exp_sub_exp_le_exp_right_mul_sub
#print axioms GaussianZ.RD.Attainment.youngIntegrand_truncated_mono
#print axioms GaussianZ.RD.Attainment.tendsto_youngIntegrand_truncated
