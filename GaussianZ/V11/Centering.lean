import GaussianZ.V11.Moments

/-! # Centering a general admissible trial
Translation preserves every output entropy and subtracts the squared input means
from the two power charges. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace GaussianZ.V11
variable {n : ℕ} {U : Type} [MeasurableSpace U]

theorem independentSum_translate (P Q : Measure (Block n)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (c d : Block n) : independentSum (translate P c) (translate Q d) = translate (independentSum P Q) (c+d) := by
  unfold independentSum translate
  rw [Measure.map_prod_map P Q (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  change c + p.1 + (d + p.2) = c + d + (p.1 + p.2)
  abel

theorem translate_zero (P : Measure (Block n)) : translate P 0 = P := by
  simp [translate]

theorem bind_translateKernel (μ : Measure U) (κ : Kernel U (Block n)) (c : Block n) :
    μ.bind ⇑(κ.map (fun x => c+x)) = translate (μ.bind ⇑κ) c := by
  exact (Measure.map_comp μ κ (by fun_prop : Measurable (fun x : Block n => c+x))).symm

/-- Center both input distributions by translating each by its overall mean. -/
def Trial.centeredTrial (t : Trial n U) : Trial n U where
  standardBorel := t.standardBorel
  P_U := t.P_U
  probability_U := t.probability_U
  P_X1_given_U := t.P_X1_given_U.map (fun x => -mean t.P_X1 + x)
  markov_X1 := Kernel.IsMarkovKernel.map _ (by fun_prop)
  P_X2 := translate t.P_X2 (-mean t.P_X2)
  probability_X2 := translate_probability _ _
  finitePower_X1 := by
    rw [bind_translateKernel]
    exact translate_finiteMoment t.P_X1 t.finitePower_X1 _
  finitePower_X2 := translate_finiteMoment _ t.finitePower_X2 _

@[simp] theorem Trial.centeredTrial_P_U (t : Trial n U) : t.centeredTrial.P_U = t.P_U := rfl
@[simp] theorem Trial.centeredTrial_P_X1 (t : Trial n U) :
    t.centeredTrial.P_X1 = translate t.P_X1 (-mean t.P_X1) := by
  apply bind_translateKernel
@[simp] theorem Trial.centeredTrial_P_X2 (t : Trial n U) :
    t.centeredTrial.P_X2 = translate t.P_X2 (-mean t.P_X2) := rfl

theorem Trial.centeredTrial_P_X1_given_U (t : Trial n U) (u : U) :
    t.centeredTrial.P_X1_given_U u = translate (t.P_X1_given_U u) (-mean t.P_X1) := by
  exact Kernel.map_apply _ (by fun_prop) _

theorem Trial.centeredTrial_P_Y1_given_U (t : Trial n U) (u : U) :
    t.centeredTrial.P_Y1_given_U u = translate (t.P_Y1_given_U u) (-mean t.P_X1) := by
  unfold Trial.P_Y1_given_U
  rw [addIndependent_apply, addIndependent_apply, t.centeredTrial_P_X1_given_U]
  nth_rw 1 [← translate_zero (isotropicGaussian (0 : Block n) 1)]
  rw [independentSum_translate, add_zero]

theorem Trial.centeredTrial_P_T_given_U (t : Trial n U) (N₂ : ℝ) (u : U) :
    t.centeredTrial.P_T_given_U N₂ u = translate (t.P_T_given_U N₂ u) (-mean t.P_X1) := by
  unfold Trial.P_T_given_U
  rw [addIndependent_apply, addIndependent_apply, t.centeredTrial_P_Y1_given_U]
  nth_rw 1 [← translate_zero (isotropicGaussian (0 : Block n) N₂)]
  rw [independentSum_translate, add_zero]

theorem Trial.centeredTrial_P_Y2_given_U (t : Trial n U) (N₂ : ℝ) (u : U) :
    t.centeredTrial.P_Y2_given_U N₂ u = translate (t.P_Y2_given_U N₂ u) (-mean t.P_X1 + -mean t.P_X2) := by
  unfold Trial.P_Y2_given_U
  rw [addIndependent_apply, addIndependent_apply, t.centeredTrial_P_T_given_U,
    t.centeredTrial_P_X2, independentSum_translate]

theorem Trial.centeredTrial_P_Y2 (t : Trial n U) (N₂ : ℝ) :
    t.centeredTrial.P_Y2 N₂ = translate (t.P_Y2 N₂) (-mean t.P_X1 + -mean t.P_X2) := by
  unfold Trial.P_Y2
  rw [← bind_translateKernel]
  congr 1
  funext u
  rw [Kernel.map_apply _ (by fun_prop)]
  exact t.centeredTrial_P_Y2_given_U N₂ u

theorem Trial.centeredTrial_centered (t : Trial n U) : Centered t.centeredTrial := by
  constructor
  · rw [Trial.centeredTrial_P_X1, mean_translate t.P_X1 t.finitePower_X1, neg_add_cancel]
  · rw [Trial.centeredTrial_P_X2, mean_translate _ t.finitePower_X2, neg_add_cancel]

theorem Trial.centeredTrial_X1_power (t : Trial n U) :
    secondMoment t.centeredTrial.P_X1 = secondMoment t.P_X1 - ‖mean t.P_X1‖^2 := by
  rw [t.centeredTrial_P_X1, ← varianceTrace_eq_centered_secondMoment, varianceTrace_eq_secondMoment_sub t.P_X1 t.finitePower_X1]

theorem Trial.centeredTrial_X2_power (t : Trial n U) :
    secondMoment t.centeredTrial.P_X2 = secondMoment t.P_X2 - ‖mean t.P_X2‖^2 := by
  rw [t.centeredTrial_P_X2, ← varianceTrace_eq_centered_secondMoment, varianceTrace_eq_secondMoment_sub _ t.finitePower_X2]

/-- Centering preserves the conditional entropies as well as the total entropy.
Absolute continuity of the outputs is the only required entropy hypothesis. -/
theorem Trial.centering_entropy_equalities (t : Trial n U) (N₂ : ℝ)
    (hOut : t.OutputsFinite N₂) :
    differentialEntropy (t.centeredTrial.P_Y2 N₂) = differentialEntropy (t.P_Y2 N₂) ∧
    conditionalDifferentialEntropy t.centeredTrial.P_U (t.centeredTrial.P_Y2_given_U N₂) =
      conditionalDifferentialEntropy t.P_U (t.P_Y2_given_U N₂) ∧
    conditionalDifferentialEntropy t.centeredTrial.P_U t.centeredTrial.P_Y1_given_U =
      conditionalDifferentialEntropy t.P_U t.P_Y1_given_U ∧
    conditionalDifferentialEntropy t.centeredTrial.P_U (t.centeredTrial.P_T_given_U N₂) =
      conditionalDifferentialEntropy t.P_U (t.P_T_given_U N₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [t.centeredTrial_P_Y2, differentialEntropy_translate _ hOut.1.1]
  · unfold conditionalDifferentialEntropy
    rw [t.centeredTrial_P_U]
    apply integral_congr_ae
    filter_upwards [hOut.2.1.1] with u hu
    rw [t.centeredTrial_P_Y2_given_U, differentialEntropy_translate _ hu.1]
  · unfold conditionalDifferentialEntropy
    rw [t.centeredTrial_P_U]
    apply integral_congr_ae
    filter_upwards [hOut.2.2.1.1] with u hu
    rw [t.centeredTrial_P_Y1_given_U, differentialEntropy_translate _ hu.1]
  · unfold conditionalDifferentialEntropy
    rw [t.centeredTrial_P_U]
    apply integral_congr_ae
    filter_upwards [hOut.2.2.2.1] with u hu
    rw [t.centeredTrial_P_T_given_U, differentialEntropy_translate _ hu.1]

/-- Actual centering comparison for the priced objective. -/
theorem Trial.F_le_centeredTrial (t : Trial n U) (β N₂ lambda₁ lambda₂ : ℝ)
    (hl₁ : 0 ≤ lambda₁) (hl₂ : 0 ≤ lambda₂) (hOut : t.OutputsFinite N₂) :
    F β N₂ lambda₁ lambda₂ t ≤ F β N₂ lambda₁ lambda₂ t.centeredTrial := by
  obtain ⟨h₀,h₂,h₁,hT⟩ := t.centering_entropy_equalities N₂ hOut
  unfold F
  rw [h₀,h₂,h₁,hT, t.centeredTrial_X1_power,t.centeredTrial_X2_power]
  nlinarith [mul_nonneg hl₁ (sq_nonneg ‖mean t.P_X1‖), mul_nonneg hl₂ (sq_nonneg ‖mean t.P_X2‖)]

end GaussianZ.V11
