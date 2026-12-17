import GaussianZ.V11.Centering

/-! # The exact trace identities used in the Gaussian divergence argument -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace GaussianZ.V11
variable {n : ℕ} {U : Type} [MeasurableSpace U]

theorem mean_isotropicGaussian (m : Block n) (v : ℝ) : mean (isotropicGaussian m v) = m := by
  unfold mean isotropicGaussian
  exact integral_id_multivariateGaussian

theorem varianceTrace_isotropicGaussian_zero (v : ℝ) (hv : 0 ≤ v) :
    varianceTrace (isotropicGaussian (0 : Block n) v) = (n : ℝ) * v := by
  rw [varianceTrace_eq_secondMoment_sub _ (isotropicGaussian_finiteSecondMoment 0 v),
    mean_isotropicGaussian, secondMoment_isotropicGaussian_zero hv]
  simp

theorem varianceTrace_nonneg (P : Measure (Block n)) : 0 ≤ varianceTrace P :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem secondMoment_kernel_integrable (μ : Measure U) (κ : Kernel U (Block n))
    [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (h : HasFiniteSecondMoment (μ.bind ⇑κ)) : Integrable (fun u => secondMoment (κ u)) μ := by
  have h' := Measure.integrable_integral_norm_of_integrable_comp h
  convert h' using 1
  funext u
  unfold secondMoment
  apply integral_congr_ae
  exact ae_of_all _ fun x => by change ‖x‖ ^ 2 = ‖(‖x‖ ^ 2 : ℝ)‖; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

theorem varianceTrace_kernel_integrable (μ : Measure U) (κ : Kernel U (Block n))
    [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (h : HasFiniteSecondMoment (μ.bind ⇑κ)) : Integrable (fun u => varianceTrace (κ u)) μ := by
  have hmean : StronglyMeasurable (fun u => mean (κ u)) :=
    StronglyMeasurable.integral_kernel (κ := κ) (by fun_prop : StronglyMeasurable (fun x : Block n => x))
  have hpow : StronglyMeasurable (fun u => secondMoment (κ u)) :=
    StronglyMeasurable.integral_kernel (κ := κ) (by fun_prop : StronglyMeasurable (fun x : Block n => ‖x‖ ^ 2))
  have hm := secondMoment_kernel_integrable μ κ h
  have hfinite : ∀ᵐ u ∂μ, HasFiniteSecondMoment (κ u) := Measure.ae_integrable_of_integrable_comp h
  have hEq : (fun u => varianceTrace (κ u)) =ᵐ[μ] fun u => secondMoment (κ u) - ‖mean (κ u)‖ ^ 2 := by
    filter_upwards [hfinite] with u hu
    exact varianceTrace_eq_secondMoment_sub (κ u) hu
  have hmeas : AEStronglyMeasurable (fun u => varianceTrace (κ u)) μ :=
    (hpow.sub (hmean.norm.pow 2)).aestronglyMeasurable.congr hEq.symm
  refine hm.mono_nonneg hmeas (ae_of_all _ fun u => varianceTrace_nonneg _) ?_
  filter_upwards [hEq] with u hu
  change varianceTrace (κ u) = _ at hu
  rw [hu]
  exact sub_le_self _ (sq_nonneg _)

theorem Trial.finiteMoment_X1_given_U_ae (t : Trial n U) :
    ∀ᵐ u ∂t.P_U, HasFiniteSecondMoment (t.P_X1_given_U u) :=
  Measure.ae_integrable_of_integrable_comp t.finitePower_X1

/-- Unconditional Y₂ power for centered inputs: independence eliminates cross terms. -/
theorem Trial.Y2_secondMoment (t : Trial n U) (hc : Centered t) (N₂ : ℝ) (hN : 0 ≤ N₂) :
    secondMoment (t.P_Y2 N₂) = secondMoment t.P_X1 + secondMoment t.P_X2 + (n : ℝ) * (1 + N₂) := by
  have hY1 : secondMoment t.P_Y1 = secondMoment t.P_X1 + (n : ℝ) := by
    unfold Trial.P_Y1 Trial.P_Y1_given_U
    rw [bind_addIndependent]
    change secondMoment (independentSum t.P_X1 (isotropicGaussian 0 1)) = _
    rw [secondMoment_independentSum t.P_X1 _ t.finitePower_X1
      (isotropicGaussian_finiteSecondMoment 0 1), mean_isotropicGaussian,
      secondMoment_isotropicGaussian_zero (by norm_num)]
    simp
  have hT : secondMoment (t.P_T N₂) = secondMoment t.P_X1 + (n : ℝ) * (1 + N₂) := by
    unfold Trial.P_T Trial.P_T_given_U
    rw [bind_addIndependent]
    change secondMoment (independentSum t.P_Y1 (isotropicGaussian 0 N₂)) = _
    rw [secondMoment_independentSum _ _ t.finiteMoment_Y1 (isotropicGaussian_finiteSecondMoment 0 N₂),
      mean_isotropicGaussian, secondMoment_isotropicGaussian_zero hN, hY1]
    simp
    ring
  unfold Trial.P_Y2 Trial.P_Y2_given_U
  rw [bind_addIndependent]
  change secondMoment (independentSum (t.P_T N₂) t.P_X2) = _
  rw [secondMoment_independentSum _ _ (t.finiteMoment_T N₂) t.finitePower_X2, hc.2, hT]
  simp
  ring

/-- Y₁ and T retain the conditional X₁ mean; with centered X₂, Y₂ retains it too. -/
theorem Trial.conditional_output_means (t : Trial n U) (hc : Centered t) (N₂ : ℝ) :
    ∀ᵐ u ∂t.P_U,
      mean (t.P_Y1_given_U u) = mean (t.P_X1_given_U u) ∧
      mean (t.P_T_given_U N₂ u) = mean (t.P_X1_given_U u) ∧
      mean (t.P_Y2_given_U N₂ u) = mean (t.P_X1_given_U u) := by
  filter_upwards [t.finiteMoment_X1_given_U_ae, t.finiteMoment_Y1_given_U_ae, t.finiteMoment_T_given_U_ae N₂]
    with u hu h₁ hT
  have hmean₁ : mean (t.P_Y1_given_U u) = mean (t.P_X1_given_U u) := by
    rw [Trial.P_Y1_given_U, addIndependent_apply, mean_independentSum _ _ hu (isotropicGaussian_finiteSecondMoment 0 1), mean_isotropicGaussian, add_zero]
  have hmeanT : mean (t.P_T_given_U N₂ u) = mean (t.P_X1_given_U u) := by
    rw [Trial.P_T_given_U, addIndependent_apply, mean_independentSum _ _ h₁ (isotropicGaussian_finiteSecondMoment 0 N₂), mean_isotropicGaussian, add_zero,hmean₁]
  refine ⟨hmean₁,hmeanT,?_⟩
  rw [Trial.P_Y2_given_U, addIndependent_apply, mean_independentSum _ _ hT t.finitePower_X2, hc.2, add_zero,hmeanT]

/-- Conditional trace variance formulas. -/
theorem Trial.conditional_output_variances (t : Trial n U) (hc : Centered t) (N₂ : ℝ) (hN : 0 ≤ N₂) :
    ∀ᵐ u ∂t.P_U,
      varianceTrace (t.P_Y1_given_U u) = varianceTrace (t.P_X1_given_U u) + (n : ℝ) ∧
      varianceTrace (t.P_T_given_U N₂ u) = varianceTrace (t.P_X1_given_U u) + (n : ℝ) * (1+N₂) ∧
      varianceTrace (t.P_Y2_given_U N₂ u) = varianceTrace (t.P_X1_given_U u) + (n : ℝ) * (1+N₂) + secondMoment t.P_X2 := by
  filter_upwards [t.finiteMoment_X1_given_U_ae, t.finiteMoment_Y1_given_U_ae, t.finiteMoment_T_given_U_ae N₂]
    with u hu h₁ hT
  have hv₁ : varianceTrace (t.P_Y1_given_U u) = varianceTrace (t.P_X1_given_U u) + (n : ℝ) := by
    rw [Trial.P_Y1_given_U, addIndependent_apply, varianceTrace_independentSum _ _ hu (isotropicGaussian_finiteSecondMoment 0 1), varianceTrace_isotropicGaussian_zero 1 (by norm_num)]
    ring
  have hvT : varianceTrace (t.P_T_given_U N₂ u) = varianceTrace (t.P_X1_given_U u) + (n : ℝ) * (1+N₂) := by
    rw [Trial.P_T_given_U, addIndependent_apply, varianceTrace_independentSum _ _ h₁ (isotropicGaussian_finiteSecondMoment 0 N₂), varianceTrace_isotropicGaussian_zero N₂ hN, hv₁]
    ring
  refine ⟨hv₁,hvT,?_⟩
  rw [Trial.P_Y2_given_U, addIndependent_apply, varianceTrace_independentSum _ _ hT t.finitePower_X2, hvT, varianceTrace_eq_secondMoment_sub _ t.finitePower_X2, hc.2]
  simp

end GaussianZ.V11
