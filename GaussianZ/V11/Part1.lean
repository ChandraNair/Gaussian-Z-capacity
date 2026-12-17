import GaussianZ.V11.ChannelMoments
import GaussianZ.V11.CrossEntropy
import GaussianZ.V11.Smoothing

/-! # Part 1: actual divergence identity and centering
All entropy and KL finiteness, all moments, and the algebra in the identity
are now proved for every finite-power trial. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace GaussianZ.V11
variable {n : ℕ} {U : Type} [MeasurableSpace U]

namespace Reference
theorem V_pos (R : Reference) : 0 < R.V := by
  unfold V
  linarith [R.P₁_pos, R.P₂_pos, R.N₂_pos]
theorem lambda₁_nonneg (R : Reference) : 0 ≤ R.lambda₁ := by
  unfold lambda₁
  positivity [R.V_pos]
theorem lambda₂_nonneg (R : Reference) : 0 ≤ R.lambda₂ := by
  unfold lambda₂
  have h₁ := R.V_pos
  have h₂ := R.C_pos
  have h₃ := R.beta_ge_one
  positivity

theorem supporting_prices₁ (R : Reference) : 2 * R.lambda₁ = 1 / R.V := by
  unfold lambda₁
  ring
theorem supporting_prices₂ (R : Reference) : 2 * R.lambda₂ = 1 / R.V + (R.β-1) / R.C := by
  unfold lambda₂; ring
end Reference

/-- Actual conditional quadratic-reference integration, with the average cost
expressed as the integrated input variance plus the fixed added noise/power. -/
theorem conditional_crossEntropy_of_variance (μ : Measure U) [IsProbabilityMeasure μ]
    (κ : Kernel U (Block n)) [IsMarkovKernel κ]
    (κ₀ : Kernel U (Block n)) [IsMarkovKernel κ₀]
    (v c : ℝ) (hv : 0 < v)
    (hEntropy : HasFiniteConditionalDifferentialEntropy μ κ)
    (hMoment : HasFiniteSecondMoment (μ.bind ⇑κ))
    (hMoment₀ : HasFiniteSecondMoment (μ.bind ⇑κ₀))
    (hMean : ∀ᵐ u ∂μ, mean (κ u) = mean (κ₀ u))
    (hVar : ∀ᵐ u ∂μ, varianceTrace (κ u) = varianceTrace (κ₀ u) + c) :
    (∀ᵐ u ∂μ, KL (κ u) (isotropicGaussian (mean (κ₀ u)) v) ≠ ⊤) ∧
    Integrable (fun u => KLReal (κ u) (isotropicGaussian (mean (κ₀ u)) v)) μ ∧
    conditionalDifferentialEntropy μ κ - gaussianEntropy n v =
      (((∫ u, varianceTrace (κ₀ u) ∂μ) + c) - (n : ℝ)*v) / (2*v) -
      ∫ u, KLReal (κ u) (isotropicGaussian (mean (κ₀ u)) v) ∂μ := by
  have hCost : ∀ᵐ u ∂μ, Integrable (fun x => ‖x - mean (κ₀ u)‖^2) (κ u) := by
    filter_upwards [Measure.ae_integrable_of_integrable_comp hMoment] with u hu
    exact varianceTrace_integrable_cost (κ u) hu (mean (κ₀ u))
  have hCostEq : (fun u => ∫ x, ‖x - mean (κ₀ u)‖^2 ∂κ u) =ᵐ[μ]
      fun u => varianceTrace (κ₀ u) + c := by
    filter_upwards [hMean,hVar] with u hm hvar
    rw [← hm]
    exact hvar
  have hVarInt := varianceTrace_kernel_integrable μ κ₀ hMoment₀
  have hIntCost : Integrable (fun u => ∫ x, ‖x - mean (κ₀ u)‖^2 ∂κ u) μ :=
    (hVarInt.add (integrable_const c)).congr hCostEq.symm
  obtain ⟨hFin,hInt,hEq⟩ := conditional_entropy_sub_isotropicGaussian μ κ
    (fun u => mean (κ₀ u)) hv hEntropy hCost hIntCost
  refine ⟨hFin,hInt,?_⟩
  rw [integral_congr_ae hCostEq, integral_add hVarInt (integrable_const c), integral_const] at hEq
  simpa using hEq

/-- Equation (2), proved for all centered admissible trials. -/
theorem Trial.part1 (R : Reference) (t : Trial n U) (hc : Centered t) :
    t.OutputsFinite R.N₂ ∧
      (KL (t.P_Y2 R.N₂) (isotropicGaussian 0 R.V) ≠ ⊤ ∧
        (∀ᵐ u ∂t.P_U,
          KL (t.P_Y1_given_U u) (isotropicGaussian (mean (t.P_X1_given_U u)) R.a) ≠ ⊤ ∧
          KL (t.P_T_given_U R.N₂ u) (isotropicGaussian (mean (t.P_X1_given_U u)) R.b) ≠ ⊤ ∧
          KL (t.P_Y2_given_U R.N₂ u) (isotropicGaussian (mean (t.P_X1_given_U u)) R.C) ≠ ⊤)) ∧
      Integrable (D₁ R t) t.P_U ∧ Integrable (D_T R t) t.P_U ∧ Integrable (D₂ R t) t.P_U ∧
      trialF R t - R.FG n = -D₂₀ R t + R.β * (∫ u, D_T R t u ∂t.P_U) -
        (∫ u, D₁ R t u ∂t.P_U) - (R.β-1) * (∫ u, D₂ R t u ∂t.P_U) := by
  have hOut := Smoothing.trial_outputsFinite t R.N₂ R.N₂_pos
  have hMom := t.conditional_output_means hc R.N₂
  have hVar := t.conditional_output_variances hc R.N₂ R.N₂_pos.le
  let μ := t.P_U
  let κ₀ := t.P_X1_given_U
  let p₁ := secondMoment t.P_X1
  let p₂ := secondMoment t.P_X2
  let v := ∫ u, varianceTrace (κ₀ u) ∂μ
  obtain ⟨hFin₀,hEq₀⟩ := entropy_sub_isotropicGaussian (t.P_Y2 R.N₂) 0 R.V_pos hOut.1
    (varianceTrace_integrable_cost _ (t.finiteMoment_Y2 R.N₂) 0)
  have h0 : differentialEntropy (t.P_Y2 R.N₂) - gaussianEntropy n R.V =
      ((p₁ - (n:ℝ)*R.P₁) + (p₂ - (n:ℝ)*R.P₂)) / (2*R.V) - D₂₀ R t := by
    simp only [sub_zero] at hEq₀
    change differentialEntropy (t.P_Y2 R.N₂) - gaussianEntropy n R.V =
      (secondMoment (t.P_Y2 R.N₂) - (n:ℝ)*R.V) / (2*R.V) - D₂₀ R t at hEq₀
    rw [t.Y2_secondMoment hc R.N₂ R.N₂_pos.le] at hEq₀
    unfold Reference.V at hEq₀ ⊢
    dsimp [p₁,p₂]
    rw [hEq₀]
    ring
  obtain ⟨hf₁,hi₁,he₁⟩ := conditional_crossEntropy_of_variance t.P_U t.P_Y1_given_U κ₀ R.a (n:ℝ) R.a_pos
    hOut.2.2.1 t.finiteMoment_Y1 t.finitePower_X1 (hMom.mono (fun u h => h.1)) (hVar.mono (fun u h => h.1))
  obtain ⟨hfT,hiT,heT⟩ := conditional_crossEntropy_of_variance t.P_U (t.P_T_given_U R.N₂) κ₀ R.b
    ((n:ℝ)*(1+R.N₂)) R.b_pos hOut.2.2.2 (t.finiteMoment_T R.N₂) t.finitePower_X1
    (hMom.mono (fun u h => h.2.1)) (hVar.mono (fun u h => h.2.1))
  obtain ⟨hf₂,hi₂,he₂⟩ := conditional_crossEntropy_of_variance t.P_U (t.P_Y2_given_U R.N₂) κ₀ R.C
    ((n:ℝ)*(1+R.N₂)+p₂) R.C_pos hOut.2.1 (t.finiteMoment_Y2 R.N₂) t.finitePower_X1
    (hMom.mono (fun u h => h.2.2)) (hVar.mono (fun u h => by simpa [p₂, κ₀, add_assoc] using h.2.2))
  have h1 : conditionalDifferentialEntropy t.P_U t.P_Y1_given_U - gaussianEntropy n R.a =
      (v - (n:ℝ)*R.P₁P_star) / (2*R.a) - ∫ u, D₁ R t u ∂t.P_U := by
    change _ = ((v+(n:ℝ))-(n:ℝ)*R.a)/(2*R.a) - ∫ u, D₁ R t u ∂t.P_U at he₁
    rw [he₁]
    unfold Reference.a
    ring
  have hT : conditionalDifferentialEntropy t.P_U (t.P_T_given_U R.N₂) - gaussianEntropy n R.b =
      (v - (n:ℝ)*R.P₁P_star) / (2*R.b) - ∫ u, D_T R t u ∂t.P_U := by
    change _ = ((v+(n:ℝ)*(1+R.N₂))-(n:ℝ)*R.b)/(2*R.b) - ∫ u, D_T R t u ∂t.P_U at heT
    rw [heT]
    unfold Reference.b Reference.a
    ring
  have h2 : conditionalDifferentialEntropy t.P_U (t.P_Y2_given_U R.N₂) - gaussianEntropy n R.C =
      ((v - (n:ℝ)*R.P₁P_star)+(p₂-(n:ℝ)*R.P₂))/(2*R.C) - ∫ u, D₂ R t u ∂t.P_U := by
    change _ = ((v+((n:ℝ)*(1+R.N₂)+p₂))-(n:ℝ)*R.C)/(2*R.C) - ∫ u, D₂ R t u ∂t.P_U at he₂
    rw [he₂]
    unfold Reference.C Reference.b Reference.a
    ring
  refine ⟨hOut, ⟨hFin₀, ?_⟩, hi₁, hiT, hi₂, ?_⟩
  · filter_upwards [hf₁,hfT,hf₂] with u h₁ hT h₂ using ⟨h₁,hT,h₂⟩
  have h := Algebra.divergence_identity R.β R.lambda₁ R.lambda₂ R.a R.b R.C R.V
    p₁ ((n:ℝ)*R.P₁) p₂ ((n:ℝ)*R.P₂) v ((n:ℝ)*R.P₁P_star)
    (differentialEntropy (t.P_Y2 R.N₂))
    (conditionalDifferentialEntropy t.P_U (t.P_Y2_given_U R.N₂))
    (conditionalDifferentialEntropy t.P_U t.P_Y1_given_U)
    (conditionalDifferentialEntropy t.P_U (t.P_T_given_U R.N₂))
    (gaussianEntropy n R.V) (gaussianEntropy n R.C) (gaussianEntropy n R.a) (gaussianEntropy n R.b)
    (D₂₀ R t) (∫ u, D₁ R t u ∂t.P_U) (∫ u, D_T R t u ∂t.P_U) (∫ u, D₂ R t u ∂t.P_U)
    R.a_pos R.b_pos R.C_pos R.V_pos R.supporting_prices₁ R.supporting_prices₂ R.supporting_weight h0 h2 h1 hT
  unfold trialF Reference.FG F_G F Algebra.F at *
  unfold Reference.V Reference.C Reference.b Reference.a at h
  rw [add_comm 1 R.P₁P_star] at h
  dsimp [p₁,p₂] at h
  convert h using 1 <;> ring

/-- Part 1 and the Gaussian entropy formula are now discharged; only the
existence of a complete reproduction certificate remains for the main theorem. -/
theorem analyticObligations_of_reproduction (R : Reference) (n : ℕ)
    (hRepr : ∀ {U : Type} [MeasurableSpace U] (trial : Trial n U), Centered trial →
      ∀ᵐ u ∂trial.P_U, ∃ Q : Reproduction n, ReproductionCertificate R trial u Q) :
    AnalyticObligations R n where
  outputs_finite := fun t => Smoothing.trial_outputsFinite t R.N₂ R.N₂_pos
  divergences_finite := fun t hc => (t.part1 R hc).2.1
  center := fun _ _ t => ⟨t.centeredTrial, t.centeredTrial_centered,
    t.F_le_centeredTrial R.β R.N₂ R.lambda₁ R.lambda₂ R.lambda₁_nonneg R.lambda₂_nonneg
      (Smoothing.trial_outputsFinite t R.N₂ R.N₂_pos)⟩
  divergence := fun t hc => by
    obtain ⟨ho,_,h₁,hT,h₂,heq⟩ := t.part1 R hc
    exact ⟨ho,h₁,hT,h₂,heq⟩
  reproduction := hRepr
  gaussian_entropy_formula := gaussianEntropyFormula n

theorem gaussianOptimality_of_reproduction (R : Reference) (n : ℕ)
    (hRepr : ∀ {U : Type} [MeasurableSpace U] (trial : Trial n U), Centered trial →
      ∀ᵐ u ∂trial.P_U, ∃ Q : Reproduction n, ReproductionCertificate R trial u Q) :
    GaussianOptimality R n :=
  gaussianOptimality_of_analyticObligations R n (analyticObligations_of_reproduction R n hRepr)

end GaussianZ.V11
