import GaussianZ.V11.SmoothedScore
import GaussianZ.V11.ScoreProjection
import Mathlib.Tactic

/-! # Monotonicity of actual OU relative Fisher information

At positive smoothing times the input has smooth positive density and finite
relative Fisher information. Its ordinary density derivatives are integrable.
Consequently the weighted integration-by-parts score projection identity is
valid at each subsequent smoothing step. Conditional Jensen yields the
monotonicity of I(z)/z required by the strengthened Gaussian contraction.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace GaussianZ.V11

/-- All three weighted integration-by-parts hypotheses for score projection
hold when the input density is itself a positive-time OU density. -/
theorem smoothed_weighted_IBP_integrability {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (hP : HasFiniteSecondMoment P)
    (w : ℝ) (hw : w < 1) (v s : ℝ) (hv : 0 < v) (y e : Block n) :
    Integrable (fun x => Score.weight v s y x * fderiv ℝ (Score.ouDensity P w) x e) volume ∧
    Integrable (fun x => fderiv ℝ (Score.weight v s y) x e * Score.ouDensity P w x) volume ∧
    Integrable (fun x => Score.weight v s y x * Score.ouDensity P w x) volume := by
  let Q := ouSmoothing P w
  let p := Score.ouDensity P w
  have : IsProbabilityMeasure Q := by
    dsimp [Q, ouSmoothing]
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  have hMoment := integrable_id_of_finiteMoment P hP
  have hMomentQ := integrable_id_of_finiteMoment Q (ouSmoothing_finiteMoment P hP w)
  have hPos : ∀ x, 0 < p x := Score.ouDensity_pos P w hw
  have hpCont : Continuous p :=
    continuous_const.mul (Score.partition_continuous P (1-w) _ (sub_pos.mpr hw) hMoment)
  have hDensMeas : Measurable (fun x => ENNReal.ofReal (p x)) :=
    ENNReal.measurable_ofReal.comp hpCont.measurable
  have hDens : Q = volume.withDensity (fun x => ENNReal.ofReal (p x)) :=
    Score.ouSmoothing_eq_density P w hw hMoment
  have hWMeas : AEStronglyMeasurable (Score.weight v s y) volume := by
    unfold Score.weight
    fun_prop
  have hWBound : ∀ᵐ x ∂(volume : Measure (Block n)), ‖Score.weight v s y x‖ ≤ 1 :=
    ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Score.weight_pos v s y x).le]
      exact Score.weight_le_one v s hv y x
  have hFirst := (ouDensity_fderiv_integrable P hP w hw e).bdd_mul hWMeas hWBound
  have hCLM := Score.integrable_weightDeriv Q v s hv hMomentQ y
  have hEval : Integrable (fun x => Score.weightDeriv v s y x e) Q := by
    refine (hCLM.norm.mul_const ‖e‖).mono' ?_ ?_
    · unfold Score.weightDeriv Score.weight
      simp_rw [smul_apply, innerSL_apply_apply, smul_eq_mul]
      fun_prop
    · exact ae_of_all _ fun x => (Score.weightDeriv v s y x).le_opNorm e
  have hInputDeriv : Integrable (fun x => fderiv ℝ (Score.weight v s y) x e) Q := by
    apply (hEval.const_mul (-s)).congr
    exact ae_of_all _ fun x => (Score.fderiv_weight_input v s y x e).symm
  have hWeightInt := Score.integrable_weight Q v s hv y
  rw [hDens, integrable_withDensity_iff_integrable_smul' hDensMeas
    (ae_of_all volume fun _ => ENNReal.ofReal_lt_top)] at hInputDeriv hWeightInt
  have hSecond : Integrable (fun x => fderiv ℝ (Score.weight v s y) x e * p x) volume := by
    apply hInputDeriv.congr
    filter_upwards [] with x
    rw [ENNReal.toReal_ofReal (hPos x).le, smul_eq_mul, mul_comm]
  have hThird : Integrable (fun x => Score.weight v s y x * p x) volume := by
    apply hWeightInt.congr
    filter_upwards [] with x
    rw [ENNReal.toReal_ofReal (hPos x).le, smul_eq_mul, mul_comm]
  exact ⟨hFirst,hSecond,hThird⟩

/-- The actual smooth-input score projection, in vector form, for the OU
transition at a subsequent attenuation z. -/
theorem smoothed_score_projection {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (hP : HasFiniteSecondMoment P)
    (w : ℝ) (hw : w < 1) (z : ℝ) (hz₀ : 0 ≤ z) (hz : z < 1) :
    ∀ᵐ y ∂ouSmoothing (ouSmoothing P w) z,
      Score.ouRelativeScore (ouSmoothing P w) z y =
        Real.sqrt z • (∫ x, Score.ouRelativeScore P w x
          ∂Score.posteriorKernel (ouSmoothing P w) (1-z) (Real.sqrt z) y) := by
  let Q := ouSmoothing P w
  let p := Score.ouDensity P w
  let S := Score.ouRelativeScore P w
  let κ := Score.posteriorKernel Q (1-z) (Real.sqrt z)
  have : IsProbabilityMeasure Q := by
    dsimp [Q, ouSmoothing]
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  have : IsProbabilityMeasure (ouSmoothing Q z) := by
    unfold ouSmoothing
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  have hMoment := integrable_id_of_finiteMoment P hP
  have hMomentQ := integrable_id_of_finiteMoment Q (ouSmoothing_finiteMoment P hP w)
  have hPos : ∀ x, 0 < p x := Score.ouDensity_pos P w hw
  have hpDiff : Differentiable ℝ p := by
    intro y
    exact ((Score.hasFDerivAt_partition P (1-w) _ (sub_pos.mpr hw) hMoment y).const_mul _).differentiableAt
  have hDens : Q = volume.withDensity (fun x => ENNReal.ofReal (p x)) :=
    Score.ouSmoothing_eq_density P w hw hMoment
  have hSMeas : Measurable S := ouRelativeScore_measurable P w hw hMoment
  have hSq := ouRelativeScore_sq_integrable P hP w hw
  have hSInt : Integrable S Q :=
    ((memLp_two_iff_integrable_sq_norm hSMeas.aestronglyMeasurable).2 hSq).integrable (by norm_num)
  have : IsMarkovKernel κ :=
    Score.isMarkovKernel_posterior Q _ _ (sub_pos.mpr hz) hMomentQ
  have hMarg : (ouSmoothing Q z).bind ⇑κ = Q :=
    FisherContraction.ou_posterior_marginal Q z hz hMomentQ
  have hSInt' : Integrable S ((ouSmoothing Q z).bind ⇑κ) := by rwa [hMarg]
  have hAE := Measure.ae_integrable_of_integrable_comp hSInt'
  filter_upwards [hAE] with y hy
  have hsv : (Real.sqrt z)^2 + (1-z) = 1 := by rw [Real.sq_sqrt hz₀]; ring
  have hDirectional (e : Block n) :
      ⟪Real.sqrt z • (∫ x, S x ∂κ y), e⟫ = ⟪Score.ouRelativeScore Q z y,e⟫ := by
    obtain ⟨h₁,h₂,h₃⟩ := smoothed_weighted_IBP_integrability P hP w hw (1-z) (Real.sqrt z)
      (sub_pos.mpr hz) y e
    have hdir := Score.posterior_relativeScore_eq Q p hDens hpDiff hPos
      (1-z) (Real.sqrt z) 0 (sub_pos.mpr hz) hsv y e hMomentQ h₁ h₂ h₃
    have hRel (x : Block n) : Dissipation.relativeScore p 0 e x = ⟪S x,e⟫ :=
      Score.relativeScore_ouDensity P w hw hMoment 0 e x
    have hIntEq : (∫ x, ⟪S x,e⟫ ∂κ y) = ⟪∫ x, S x ∂κ y,e⟫ := by
      calc
        _ = ∫ x, ⟪e,S x⟫ ∂κ y := integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
        _ = ⟪e,∫ x, S x ∂κ y⟫ := integral_inner hy e
        _ = _ := real_inner_comm _ _
    simp_rw [hRel] at hdir
    change Real.sqrt z * (∫ x, ⟪S x,e⟫ ∂κ y) = _ at hdir
    rw [hIntEq, (Score.hasFDerivAt_log_partition Q (1-z) _ (sub_pos.mpr hz) hMomentQ y).fderiv] at hdir
    rw [real_inner_smul_left]
    unfold Score.ouRelativeScore
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_left, real_inner_smul_left] at hdir ⊢
    rw [hdir]
    ring
  change Score.ouRelativeScore Q z y = Real.sqrt z • (∫ x, S x ∂κ y)
  let d := Score.ouRelativeScore Q z y - Real.sqrt z • (∫ x, S x ∂κ y)
  have hzero : ⟪d,d⟫ = 0 := by
    dsimp only [d] at *
    rw [inner_sub_left, ← hDirectional, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Actual Fisher information I(z)/z is increasing in attenuation z on the
open interval (0,1). The result uses the OU semigroup and conditional Jensen,
with the genuine score projection justified for positive-time inputs. -/
theorem ouFisher_div_mono {n : ℕ} (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) (z w : ℝ) (hz : 0 < z) (hzw : z ≤ w)
    (hw : w < 1) :
    ouFisher P z / z ≤ ouFisher P w / w := by
  rcases hzw.eq_or_lt with rfl | hzw'
  · exact le_rfl
  have hw₀ := hz.trans hzw'
  let Q := ouSmoothing P w
  let t := z/w
  have : IsProbabilityMeasure Q := by
    dsimp [Q, ouSmoothing]
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  have ht₀ : 0 ≤ t := div_nonneg hz.le hw₀.le
  have ht₁ : t < 1 := (div_lt_one hw₀).2 hzw'
  have hMomentQ := integrable_id_of_finiteMoment Q (ouSmoothing_finiteMoment P hP w)
  have hMoment := integrable_id_of_finiteMoment P hP
  have hB := (FisherContraction.ou_relativeFisher_contraction Q t ht₀ ht₁ hMomentQ
    (Score.ouRelativeScore P w) (ouRelativeScore_measurable P w hw hMoment)
    (ouRelativeScore_sq_integrable P hP w hw)
    (smoothed_score_projection P hP w hw t ht₀ ht₁)).2
  change ouFisher Q t ≤ t * ouFisher P w at hB
  rw [show ouFisher Q t = ouFisher P (w*t) from
    ouFisher_semigroup P hP w t hw₀.le hw.le ht₀ ht₁] at hB
  have hwt : w*t = z := by dsimp [t]; field_simp [hw₀.ne']
  rw [hwt] at hB
  apply (div_le_div_iff₀ hz hw₀).2
  have h := mul_le_mul_of_nonneg_right hB hw₀.le
  dsimp [t] at h
  have he : z / w * ouFisher P w * w = ouFisher P w * z := by field_simp [hw₀.ne']
  rw [he] at h
  exact h

end GaussianZ.V11
