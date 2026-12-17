import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# First variation of the rate-distortion reproduction distribution

This is the measure-theoretic step from (5) to (6) in the Gaussian-Z proof.
The starting assumption is the actual optimality inequality for every
mixture perturbation.  We do not assume integrability of the likelihood
ratio `r`: the conclusion proves its nonnegative integral is bounded by one.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace GaussianZ.V11.Posterior

/-- A nonnegative rational lower bound for the shifted log secant. Its
limit at ε = 0 is r. -/
theorem likelihoodRatio_le_logSecant (r ε : ℝ)
    (hr : 0 ≤ r) (hε : 0 < ε) (hε' : ε < 1) :
    r / ((1 - ε) * (1 + ε * (r - 1))) ≤
      Real.log (1 + ε * (r - 1)) / ε + 1 / (1 - ε) := by
  have hA : 0 < 1 + ε * (r - 1) := by nlinarith [mul_nonneg hε.le hr]
  have hB : 0 < 1 - ε := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hA
  have hsec : (1 - (1 + ε * (r - 1))⁻¹) / ε ≤
      Real.log (1 + ε * (r - 1)) / ε := div_le_div_of_nonneg_right hlog hε.le
  have heq : r / ((1 - ε) * (1 + ε * (r - 1))) =
      (1 - (1 + ε * (r - 1))⁻¹) / ε + 1 / (1 - ε) := by
    field_simp [ne_of_gt hA, ne_of_gt hB, ne_of_gt hε]
    ring
  rw [heq]
  linarith

/-- First variation at an optimum of the logarithmic normalization
functional.  This is (6), with the probability expectation initially
expressed as a nonnegative extended-real integral.  The proof uses Fatou
on nonnegative rational minorants; no unproved exchange of derivative
and integral is used. -/
theorem firstVariation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r : Ω → ℝ) (hr : Measurable r)
    (hr₀ : ∀ x, 0 ≤ r x)
    (hInt : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Integrable (fun x => Real.log (1 + ε * (r x - 1))) μ)
    (hOpt : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∫ x, Real.log (1 + ε * (r x - 1)) ∂μ) ≤ 0) :
    (∫⁻ x, ENNReal.ofReal (r x) ∂μ) ≤ 1 := by
  let ε : ℕ → ℝ := fun n => (1 / 2) * (1 / ((n : ℝ) + 1))
  have hε₀ (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₁ (n : ℕ) : ε n < 1 := by
    have h : 1 / ((n : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    dsimp [ε]
    linarith
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h := ht.const_mul (1 / 2 : ℝ)
    change Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0)
    simpa only [mul_zero] using h
  let f : ℕ → Ω → ℝ≥0∞ := fun n x =>
    ENNReal.ofReal (r x / ((1 - ε n) * (1 + ε n * (r x - 1))))
  have hf (n : ℕ) : Measurable (f n) := by
    unfold f
    fun_prop
  have hA (n : ℕ) (x : Ω) : 0 < 1 + ε n * (r x - 1) := by
    nlinarith [mul_nonneg (hε₀ n).le (hr₀ x), hε₁ n]
  have hBound (n : ℕ) : (∫⁻ x, f n x ∂μ) ≤ ENNReal.ofReal (1 / (1 - ε n)) := by
    let g : Ω → ℝ := fun x => Real.log (1 + ε n * (r x - 1)) / ε n + 1 / (1 - ε n)
    have hgInt : Integrable g μ := by
      exact ((hInt _ (hε₀ n) (hε₁ n)).div_const _).add (integrable_const _)
    have hfg (x : Ω) : r x / ((1 - ε n) * (1 + ε n * (r x - 1))) ≤ g x :=
      likelihoodRatio_le_logSecant _ _ (hr₀ x) (hε₀ n) (hε₁ n)
    have hg₀ (x : Ω) : 0 ≤ g x := by
      refine le_trans ?_ (hfg x)
      exact div_nonneg (hr₀ x) (mul_nonneg (by linarith [hε₁ n]) (hA n x).le)
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hfg x)
      _ = ENNReal.ofReal (∫ x, g x ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hgInt (ae_of_all μ hg₀)).symm
      _ ≤ ENNReal.ofReal (1 / (1 - ε n)) := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [g]
        rw [integral_add ((hInt _ (hε₀ n) (hε₁ n)).div_const _) (integrable_const _), integral_div]
        simp only [integral_const, probReal_univ, one_smul]
        have hh := div_nonpos_of_nonpos_of_nonneg (hOpt _ (hε₀ n) (hε₁ n)) (hε₀ n).le
        linarith
  have hfLim (x : Ω) : Tendsto (fun n => f n x) atTop (𝓝 (ENNReal.ofReal (r x))) := by
    have hcont : ContinuousAt (fun t : ℝ => r x / ((1-t) * (1+t*(r x-1)))) 0 := by
      fun_prop (disch := norm_num)
    have hh := (ENNReal.continuous_ofReal.continuousAt.comp hcont).tendsto.comp hεlim
    simpa [f, Function.comp_def] using hh
  have hLimB : Tendsto (fun n => ENNReal.ofReal (1 / (1 - ε n))) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ => 1 / (1-t)) 0 := by
      fun_prop (disch := norm_num)
    have hh := (ENNReal.continuous_ofReal.continuousAt.comp hcont).tendsto.comp hεlim
    simpa [Function.comp_def] using hh
  calc
    _ = ∫⁻ x, liminf (fun n => f n x) atTop ∂μ := by simp_rw [(hfLim _).liminf_eq]
    _ ≤ liminf (fun n => ∫⁻ x, f n x ∂μ) atTop := lintegral_liminf_le hf
    _ ≤ liminf (fun n => ENNReal.ofReal (1 / (1 - ε n))) atTop :=
      Filter.liminf_le_liminf (Eventually.of_forall hBound)
    _ = 1 := hLimB.liminf_eq

/-- Real-valued version of (6), including proof that the likelihood ratio is
integrable. This prevents a spurious zero from a nonintegrable Bochner integral. -/
theorem firstVariation_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r : Ω → ℝ) (hr : Measurable r)
    (hr₀ : ∀ x, 0 ≤ r x)
    (hInt : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Integrable (fun x => Real.log (1 + ε * (r x - 1))) μ)
    (hOpt : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∫ x, Real.log (1 + ε * (r x - 1)) ∂μ) ≤ 0) :
    Integrable r μ ∧ (∫ x, r x ∂μ) ≤ 1 := by
  have h := firstVariation μ r hr hr₀ hInt hOpt
  have hAE : 0 ≤ᵐ[μ] r := ae_of_all μ hr₀
  have hi : Integrable r μ := ⟨hr.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hAE).2 (lt_of_le_of_lt h (by simp))⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hAE] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).1 (by simpa using h)

end GaussianZ.V11.Posterior
