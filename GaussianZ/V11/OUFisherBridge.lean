import GaussianZ.V11.OUEndpoints
import GaussianZ.V11.RotationMGF
import GaussianZ.V11.ScoreChannel
import GaussianZ.V11.Moments
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Actual OU Fisher functional and semigroup compatibility -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal
namespace GaussianZ.V11
variable {n : ℕ}

def ouFisher (P : Measure (Block n)) (z : ℝ) : ℝ :=
  ∫ y, ‖Score.ouRelativeScore P z y‖ ^ 2 ∂ouSmoothing P z

theorem directionalSubgaussian_finiteMoment (P : Measure (Block n)) (K : ℝ) (hK : 0 ≤ K)
    (h : DirectionalSubgaussian K P) : HasFiniteSecondMoment P := by
  have hh : Rotation.HasDirectionalSubgaussianMGF (id : Block n → Block n) (Real.toNNReal K) P := by
    apply Rotation.HasDirectionalSubgaussianMGF.of_exp_bound
    · exact fun t => (h t).1
    · intro t
      rw [Real.coe_toNNReal _ hK]
      exact (h t).2
  exact hh.integrable_norm_sq

theorem map_smul_finiteMoment (P : Measure (Block n)) (hP : HasFiniteSecondMoment P) (c : ℝ) :
    HasFiniteSecondMoment (P.map (fun x => c • x)) := by
  have hLp : MemLp (fun x : Block n => x) 2 P := (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 hP
  apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).1
  exact (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 (hLp.const_smul c)

theorem ouSmoothing_finiteMoment (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) (z : ℝ) : HasFiniteSecondMoment (ouSmoothing P z) := by
  rw [OUEndpoints.ouSmoothing_eq_independentSum_maps]
  have hG : HasFiniteSecondMoment (stdGaussian (Block n)) := by
    rw [← multivariateGaussian_zero_one (ι:=Fin n)]
    simpa [isotropicGaussian] using (isotropicGaussian_finiteSecondMoment (0 : Block n) 1)
  have hPprob : IsProbabilityMeasure (P.map (fun x => Real.sqrt z • x)) := Measure.isProbabilityMeasure_map (by fun_prop)
  have hGprob : IsProbabilityMeasure ((stdGaussian (Block n)).map (fun x => Real.sqrt (1-z) • x)) := Measure.isProbabilityMeasure_map (by fun_prop)
  exact independentSum_finiteSecondMoment _ _ (map_smul_finiteMoment P hP _) (map_smul_finiteMoment _ hG _)

/-- The actual OU-smoothed distribution remains directionally 8-subgaussian. -/
theorem ouSmoothing_subgaussian8 (P : Measure (Block n)) [IsProbabilityMeasure P]
    (h : DirectionalSubgaussian 8 P) (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    DirectionalSubgaussian 8 (ouSmoothing P z) := by
  let γ := stdGaussian (Block n)
  let μ := P.prod γ
  let f : Block n × Block n → Block n := Prod.fst
  let g : Block n × Block n → Block n := Prod.snd
  have hfmap : μ.map f = P := by simp [μ,f]
  have hgmap : μ.map g = γ := by simp [μ,g]
  have hbase : Rotation.HasDirectionalSubgaussianMGF (id : Block n → Block n) 8 P := by
    apply Rotation.HasDirectionalSubgaussianMGF.of_exp_bound
    · exact fun t => (h t).1
    · intro t; simpa using (h t).2
  have hf : Rotation.HasDirectionalSubgaussianMGF f 8 μ := by
    intro t
    apply HasSubgaussianMGF.of_map (by fun_prop : AEMeasurable f μ)
    rw [hfmap]
    exact hbase t
  have hg : Rotation.HasDirectionalSubgaussianMGF g 1 μ :=
    Rotation.HasDirectionalSubgaussianMGF.of_stdGaussian (by fun_prop) hgmap
  have hind : f ⟂ᵢ[μ] g := indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hs := hf.ou_smoothed hg hind (by norm_num : (1:ℝ≥0) ≤ 8) z hz₀ hz₁
  intro t
  let Y : Block n × Block n → Block n := fun p => Real.sqrt z • p.1 + Real.sqrt (1-z) • p.2
  have hmap : ouSmoothing P z = μ.map Y := rfl
  have hExp : Measurable (fun y : Block n => Real.exp ⟪t,y⟫) := by fun_prop
  rw [hmap]
  refine ⟨?_,?_⟩
  · apply (integrable_map_measure hExp.aestronglyMeasurable (by fun_prop)).2
    simpa [Y,f,g,Function.comp_def] using (hs t).integrable_exp_mul 1
  · rw [integral_map (by fun_prop) hExp.aestronglyMeasurable]
    simpa [Y,f,g] using hs.exp_bound t

/-- Equality of smoothed distributions implies equality of their everywhere
continuous positive density representatives. -/
theorem ouDensity_eq_of_measure_eq (P Q : Measure (Block n)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : HasFiniteSecondMoment P) (hQ : HasFiniteSecondMoment Q) (z w : ℝ)
    (hz : z < 1) (hw : w < 1) (heq : ouSmoothing P z = ouSmoothing Q w) :
    Score.ouDensity P z = Score.ouDensity Q w := by
  have hp := integrable_id_of_finiteMoment P hP
  have hq := integrable_id_of_finiteMoment Q hQ
  have hPc : Continuous (Score.ouDensity P z) :=
    continuous_const.mul (Score.partition_continuous P (1-z) (Real.sqrt z) (sub_pos.mpr hz) hp)
  have hQc : Continuous (Score.ouDensity Q w) :=
    continuous_const.mul (Score.partition_continuous Q (1-w) (Real.sqrt w) (sub_pos.mpr hw) hq)
  have hPdens : ouSmoothing P z = volume.withDensity (fun x => ENNReal.ofReal (Score.ouDensity P z x)) :=
    Score.ouSmoothing_eq_density P z hz hp
  have hQdens : ouSmoothing Q w = volume.withDensity (fun x => ENNReal.ofReal (Score.ouDensity Q w x)) :=
    Score.ouSmoothing_eq_density Q w hw hq
  have hPae := Measure.rnDeriv_withDensity (volume : Measure (Block n)) (ENNReal.measurable_ofReal.comp hPc.measurable)
  have hQae := Measure.rnDeriv_withDensity (volume : Measure (Block n)) (ENNReal.measurable_ofReal.comp hQc.measurable)
  change (volume.withDensity (fun x => ENNReal.ofReal (Score.ouDensity P z x))).rnDeriv volume =ᵐ[volume]
      (fun x => ENNReal.ofReal (Score.ouDensity P z x)) at hPae
  change (volume.withDensity (fun x => ENNReal.ofReal (Score.ouDensity Q w x))).rnDeriv volume =ᵐ[volume]
      (fun x => ENNReal.ofReal (Score.ouDensity Q w x)) at hQae
  rw [← hPdens,heq,hQdens] at hPae
  have hae := hPae.symm.trans hQae
  apply Measure.eq_of_ae_eq (μ := volume) ?_ hPc hQc
  filter_upwards [hae] with y hy
  change ENNReal.ofReal (Score.ouDensity P z y) = ENNReal.ofReal (Score.ouDensity Q w y) at hy
  exact ENNReal.ofReal_eq_ofReal_iff (Score.ouDensity_pos P z hz y).le (Score.ouDensity_pos Q w hw y).le |>.1 hy

/-- The score depends only on the output distribution at positive smoothing. -/
theorem ouRelativeScore_eq_of_measure_eq (P Q : Measure (Block n)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : HasFiniteSecondMoment P) (hQ : HasFiniteSecondMoment Q) (z w : ℝ)
    (hz : z < 1) (hw : w < 1) (heq : ouSmoothing P z = ouSmoothing Q w) :
    Score.ouRelativeScore P z = Score.ouRelativeScore Q w := by
  have h := ouDensity_eq_of_measure_eq P Q hP hQ z w hz hw heq
  funext y
  have he (e : Block n) : ⟪Score.ouRelativeScore P z y,e⟫ = ⟪Score.ouRelativeScore Q w y,e⟫ := by
    rw [← Score.relativeScore_ouDensity P z hz (integrable_id_of_finiteMoment P hP) 0 e y,
      ← Score.relativeScore_ouDensity Q w hw (integrable_id_of_finiteMoment Q hQ) 0 e y, h]
  have hh := he (Score.ouRelativeScore P z y - Score.ouRelativeScore Q w y)
  have hz' : ⟪Score.ouRelativeScore P z y - Score.ouRelativeScore Q w y,
      Score.ouRelativeScore P z y - Score.ouRelativeScore Q w y⟫ = 0 := by
    rw [inner_sub_left,hh,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz')

theorem ouFisher_semigroup (P : Measure (Block n)) [IsProbabilityMeasure P] (hP : HasFiniteSecondMoment P)
    (z w : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) (hw₀ : 0 ≤ w) (hw₁ : w < 1) :
    ouFisher (ouSmoothing P z) w = ouFisher P (z*w) := by
  have hzw : z*w < 1 := (mul_le_mul_of_nonneg_right hz₁ hw₀).trans_lt (by simpa using hw₁)
  have he := OUEndpoints.ouSmoothing_semigroup P z w hz₀ hz₁ hw₀ hw₁.le
  have hs := ouRelativeScore_eq_of_measure_eq (ouSmoothing P z) P (ouSmoothing_finiteMoment P hP z) hP w (z*w) hw₁ hzw he
  unfold ouFisher
  rw [he,hs]

end GaussianZ.V11
