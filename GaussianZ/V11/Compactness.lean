import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tightness for the rate-distortion minimization

A fixed first marginal and a uniform squared-distortion bound give a uniformly
bounded second moment of the joint measures, hence tightness and compact weak
closure by Prokhorov. This is the compactness ingredient in Part 2. Lower
semicontinuity of mutual information and closedness of the required sublevel
sets are separate ingredients for the actual minimizing reproduction.
-/
open MeasureTheory Set
open scoped ENNReal

namespace GaussianZ.V11.Compactness

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [ProperSpace E]

/-- The uniform-second-moment criterion for tightness, including measures
without an a priori real Bochner integral. -/
theorem tight_of_secondMoment_bound (S : Set (Measure E)) (M : ℝ≥0∞)
    (hM : M ≠ ⊤) (h : ∀ μ ∈ S, (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ) ≤ M) :
    IsTightMeasureSet S := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases htop : ε = ⊤
  · exact ⟨Metric.closedBall 0 0, isCompact_closedBall _ _, fun μ hμ => by simp [htop]⟩
  let A := (M + 1) / ε
  have hA₀ : A ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by simp, htop⟩
  have hA_top : A ≠ ⊤ := ENNReal.div_ne_top (by simp [hM]) (ne_of_gt hε)
  let r := Real.sqrt A.toReal
  have hA : ENNReal.ofReal (r ^ 2) = A := by
    rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hA_top]
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  refine ⟨Metric.closedBall 0 r, isCompact_closedBall _ _, ?_⟩
  intro μ hμ
  have hsubset : (Metric.closedBall (0 : E) r)ᶜ ⊆
      {x : E | A ≤ ENNReal.ofReal (‖x‖ ^ 2)} := by
    intro x hx
    have hx' : r < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    change A ≤ ENNReal.ofReal (‖x‖ ^ 2)
    rw [← hA]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg x])
  calc
    μ (Metric.closedBall 0 r)ᶜ ≤ μ {x : E | A ≤ ENNReal.ofReal (‖x‖ ^ 2)} := measure_mono hsubset
    _ ≤ (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ) / A :=
      meas_ge_le_lintegral_div (by fun_prop) hA₀ hA_top
    _ ≤ M / A := by gcongr; exact h μ hμ
    _ ≤ ε := by
      apply (ENNReal.div_le_iff_le_mul (Or.inl hA₀) (Or.inl hA_top)).2
      rw [show ε * A = M + 1 by exact ENNReal.mul_div_cancel (ne_of_gt hε) htop]
      exact le_self_add

/-- A joint second-moment bound from the first marginal and distortion.
The product norm is the max norm; compactness is unchanged. -/
theorem joint_moment_bound (P : Measure (E × E)) (M L : ℝ≥0∞)
    (hM : (∫⁻ p, ENNReal.ofReal (‖p.1‖ ^ 2) ∂P) ≤ M)
    (hL : (∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂P) ≤ L) :
    (∫⁻ p, ENNReal.ofReal (‖p‖ ^ 2) ∂P) ≤ 2 * (M + L) := by
  have hp (p : E × E) : ‖p‖ ^ 2 ≤ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.1 - p.2‖ ^ 2 := by
    have h₂ : ‖p.2‖ ≤ ‖p.1‖ + ‖p.1 - p.2‖ := by
      calc
        ‖p.2‖ = ‖p.1 - (p.1 - p.2)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    have hnorm : ‖p‖ ≤ ‖p.1‖ + ‖p.1 - p.2‖ := by
      rw [Prod.norm_def]; exact max_le (by linarith [norm_nonneg (p.1 - p.2)]) h₂
    nlinarith [norm_nonneg p, norm_nonneg p.1, norm_nonneg (p.1 - p.2),
      sq_nonneg (‖p.1‖ - ‖p.1 - p.2‖), mul_nonneg (sub_nonneg.mpr hnorm) (show 0 ≤ ‖p‖ + ‖p.1‖ + ‖p.1-p.2‖ by positivity)]
  calc
    _ ≤ ∫⁻ p, 2 * ENNReal.ofReal (‖p.1‖ ^ 2) + 2 * ENNReal.ofReal (‖p.1-p.2‖ ^ 2) ∂P := by
      apply lintegral_mono
      intro p
      have hh := ENNReal.ofReal_le_ofReal (hp p)
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_mul (by norm_num)] at hh
      simpa using hh
    _ = 2 * (∫⁻ p, ENNReal.ofReal (‖p.1‖ ^ 2) ∂P) +
          2 * (∫⁻ p, ENNReal.ofReal (‖p.1-p.2‖ ^ 2) ∂P) := by
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
    _ ≤ 2 * M + 2 * L := by gcongr
    _ = 2 * (M+L) := by rw [mul_add]

/-- A fixed finite-second-moment source marginal and uniformly bounded
quadratic distortion give a compact weak closure of joint probability
measures. -/
theorem compact_closure_of_distortion_bound (S : Set (ProbabilityMeasure (E × E)))
    (P_Y1 : Measure E) (M L : ℝ≥0∞) (hM : M ≠ ⊤) (hL : L ≠ ⊤)
    (hsource : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂P_Y1) ≤ M)
    (hmarginal : ∀ P ∈ S, (P : Measure (E × E)).map Prod.fst = P_Y1)
    (hdistortion : ∀ P ∈ S, (∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂(P : Measure (E × E))) ≤ L) :
    IsCompact (closure S) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply tight_of_secondMoment_bound _ (2 * (M + L)) (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hM, hL⟩))
  rintro P ⟨P', hP', rfl⟩
  apply joint_moment_bound _ M L _ (hdistortion P' hP')
  rw [← lintegral_map (by fun_prop : Measurable (fun x : E => ENNReal.ofReal (‖x‖ ^ 2))) measurable_fst,
    hmarginal P' hP']
  exact hsource

end GaussianZ.V11.Compactness
