import GaussianZ.V11.FisherContraction
import GaussianZ.V11.OUFisherBridge
import Mathlib.Tactic

/-! # Actual weighted score integration for smooth OU inputs

A positive-time OU output has finite relative Fisher information by the
conditional Jensen inequality and its explicit posterior-mean score.
This supplies each weighted integrability premise for the score projection
identity at a subsequent smoothing step.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace GaussianZ.V11

/-- The explicit posterior-mean score is measurable. -/
theorem ouRelativeScore_measurable {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (z : ℝ) (hz : z < 1)
    (hMoment : Integrable (id : Block n → Block n) P) :
    Measurable (Score.ouRelativeScore P z) := by
  have hM : Measurable (Score.posteriorMean P (1-z) (Real.sqrt z)) := by
    have hEq : Score.posteriorMean P (1-z) (Real.sqrt z) =
        fun y => ∫ x, x ∂Score.posteriorKernel P (1-z) (Real.sqrt z) y := by
      funext y
      exact (Score.posteriorMean_eq_integral P _ _ (sub_pos.mpr hz) hMoment y).symm
    rw [hEq]
    exact measurable_id.stronglyMeasurable.integral_kernel.measurable
  unfold Score.ouRelativeScore
  fun_prop

/-- Finite second moment of the source suffices for finite relative Fisher
information at every strictly positive smoothing time. -/
theorem ouRelativeScore_sq_integrable {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (hP : HasFiniteSecondMoment P)
    (z : ℝ) (hz : z < 1) :
    Integrable (fun y => ‖Score.ouRelativeScore P z y‖^2) (ouSmoothing P z) := by
  let Q := ouSmoothing P z
  have : IsProbabilityMeasure Q := by
    dsimp [Q, ouSmoothing]
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  have hMoment := integrable_id_of_finiteMoment P hP
  have hOut := ouSmoothing_finiteMoment P hP z
  obtain ⟨hPostSq, _⟩ := FisherContraction.ou_conditionalScore_sq_le P z hz hMoment
    (id : Block n → Block n) measurable_id hP
  let M := Score.posteriorMean P (1-z) (Real.sqrt z)
  have hM : Measurable M := by
    have hEq : M = fun y => ∫ x, x ∂Score.posteriorKernel P (1-z) (Real.sqrt z) y := by
      funext y
      exact (Score.posteriorMean_eq_integral P _ _ (sub_pos.mpr hz) hMoment y).symm
    rw [hEq]
    exact measurable_id.stronglyMeasurable.integral_kernel.measurable
  have hMSq : Integrable (fun y => ‖M y‖^2) Q := by
    apply hPostSq.congr
    filter_upwards [] with y
    change ‖∫ x, x ∂Score.posteriorKernel P (1-z) (Real.sqrt z) y‖^2 = ‖M y‖^2
    rw [Score.posteriorMean_eq_integral P _ _ (sub_pos.mpr hz) hMoment y]
  have hXLp : MemLp (id : Block n → Block n) 2 Q :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hOut
  have hMLp : MemLp M 2 Q :=
    (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).2 hMSq
  have hScore : MemLp (Score.ouRelativeScore P z) 2 Q :=
    hXLp.sub ((hXLp.sub (hMLp.const_smul (Real.sqrt z))).const_smul (1/(1-z)))
  exact hScore.integrable_norm_pow' (p := 2)

/-- The ordinary directional derivative of an OU density is Lebesgue
integrable, because the relative score and the position are integrable
under that density. -/
theorem ouDensity_fderiv_integrable {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (hP : HasFiniteSecondMoment P)
    (z : ℝ) (hz : z < 1) (e : Block n) :
    Integrable (fun y => fderiv ℝ (Score.ouDensity P z) y e) volume := by
  let Q := ouSmoothing P z
  let p := Score.ouDensity P z
  let S := Score.ouRelativeScore P z
  have : IsProbabilityMeasure Q := by
    dsimp [Q, ouSmoothing]
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  have hMoment := integrable_id_of_finiteMoment P hP
  have hX := integrable_id_of_finiteMoment Q (ouSmoothing_finiteMoment P hP z)
  have hSMeas : Measurable S := ouRelativeScore_measurable P z hz hMoment
  have hS : Integrable S Q :=
    ((memLp_two_iff_integrable_sq_norm hSMeas.aestronglyMeasurable).2
      (ouRelativeScore_sq_integrable P hP z hz)).integrable (by norm_num)
  have hInner : Integrable (fun y => ⟪S y,e⟫ - ⟪y,e⟫) Q :=
    (hS.inner_const e).sub (hX.inner_const e)
  have hPos : ∀ y, 0 < p y := Score.ouDensity_pos P z hz
  have hpCont : Continuous p :=
    continuous_const.mul (Score.partition_continuous P (1-z) _ (sub_pos.mpr hz) hMoment)
  have hpDiff : Differentiable ℝ p := by
    intro y
    exact ((Score.hasFDerivAt_partition P (1-z) _ (sub_pos.mpr hz) hMoment y).const_mul _).differentiableAt
  have hEq : Q = volume.withDensity (fun y => ENNReal.ofReal (p y)) :=
    Score.ouSmoothing_eq_density P z hz hMoment
  have hDensMeas : Measurable (fun y => ENNReal.ofReal (p y)) :=
    ENNReal.measurable_ofReal.comp hpCont.measurable
  rw [hEq, integrable_withDensity_iff_integrable_smul' hDensMeas
    (ae_of_all volume fun _ => ENNReal.ofReal_lt_top)] at hInner
  apply hInner.congr
  filter_upwards [] with y
  rw [ENNReal.toReal_ofReal (hPos y).le, smul_eq_mul]
  have hR := Score.relativeScore_ouDensity P z hz hMoment 0 e y
  change Dissipation.relativeScore p 0 e y = ⟪S y,e⟫ at hR
  rw [Dissipation.relativeScore_apply p 0 e y (hpDiff y) (hPos y)] at hR
  rw [← hR]
  field_simp [(hPos y).ne']
  change _ = fderiv ℝ p y e
  ring

/-- Every directional Fisher integrand required by the entropy
integration-by-parts theorem is Lebesgue integrable. -/
theorem ouDirectionalFisher_integrable {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (hP : HasFiniteSecondMoment P)
    (z : ℝ) (hz : z < 1) (c : ℝ) (e : Block n) :
    Integrable (fun y => Score.ouDensity P z y *
      (Dissipation.relativeScore (Score.ouDensity P z) c e y)^2) volume := by
  let Q := ouSmoothing P z
  let p := Score.ouDensity P z
  let S := Score.ouRelativeScore P z
  have hMoment := integrable_id_of_finiteMoment P hP
  have hSMeas : Measurable S := ouRelativeScore_measurable P z hz hMoment
  have hSq := ouRelativeScore_sq_integrable P hP z hz
  have hInner : Integrable (fun y => ⟪S y,e⟫ ^ 2) Q := by
    refine (hSq.mul_const (‖e‖^2)).mono' ?_ ?_
    · fun_prop
    · filter_upwards [] with y
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
      have h := pow_le_pow_left₀ (norm_nonneg ⟪S y,e⟫) (norm_inner_le_norm _ _) 2
      simpa only [Real.norm_eq_abs, sq_abs] using h
  have hEq : Q = volume.withDensity (fun y => ENNReal.ofReal (p y)) :=
    Score.ouSmoothing_eq_density P z hz hMoment
  have hpCont : Continuous p :=
    continuous_const.mul (Score.partition_continuous P (1-z) _ (sub_pos.mpr hz) hMoment)
  have hDensMeas : Measurable (fun y => ENNReal.ofReal (p y)) :=
    ENNReal.measurable_ofReal.comp hpCont.measurable
  rw [hEq, integrable_withDensity_iff_integrable_smul' hDensMeas
    (ae_of_all volume fun _ => ENNReal.ofReal_lt_top)] at hInner
  apply hInner.congr
  filter_upwards [] with y
  rw [ENNReal.toReal_ofReal (Score.ouDensity_pos P z hz y).le, smul_eq_mul,
    Score.relativeScore_ouDensity P z hz hMoment c e y]

end GaussianZ.V11
