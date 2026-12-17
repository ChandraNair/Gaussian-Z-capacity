import GaussianZ.ReplicaAssemblyComplete
import GaussianZ.V11.Part1

/-! # Enlarged-contact Gaussian optimality

Integration of the generic centered-trial divergence identity with the actual
RD-attained posterior-receiver comparison. No legacy `contact_power`,
reproduction-certificate, F/L/C, or scalar-feasibility hypothesis occurs.
-/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

namespace GaussianZ.V11
variable {n : ℕ} {U : Type} [MeasurableSpace U]

/-- Equation (2), proved for all centered admissible trials. -/
theorem GeneralReference.part1 (G : GeneralReference) (t : Trial n U) (hc : Centered t) :
    t.OutputsFinite G.N₂ ∧
      (KL (t.P_Y2 G.N₂) (isotropicGaussian 0 G.V) ≠ ⊤ ∧
        (∀ᵐ u ∂t.P_U,
          KL (t.P_Y1_given_U u) (isotropicGaussian (mean (t.P_X1_given_U u)) G.a) ≠ ⊤ ∧
          KL (t.P_T_given_U G.N₂ u) (isotropicGaussian (mean (t.P_X1_given_U u)) G.b) ≠ ⊤ ∧
          KL (t.P_Y2_given_U G.N₂ u) (isotropicGaussian (mean (t.P_X1_given_U u)) G.C) ≠ ⊤)) ∧
      Integrable (G.D₁ t) t.P_U ∧ Integrable (G.D_T t) t.P_U ∧ Integrable (G.D₂ t) t.P_U ∧
      G.trialF t - G.FG n = -G.D₂₀ t + G.β * (∫ u, G.D_T t u ∂t.P_U) -
        (∫ u, G.D₁ t u ∂t.P_U) - (G.β-1) * (∫ u, G.D₂ t u ∂t.P_U) := by
  have hOut := Smoothing.trial_outputsFinite t G.N₂ G.N₂_pos
  have hMom := t.conditional_output_means hc G.N₂
  have hVar := t.conditional_output_variances hc G.N₂ G.N₂_pos.le
  let μ := t.P_U
  let κ₀ := t.P_X1_given_U
  let p₁ := secondMoment t.P_X1
  let p₂ := secondMoment t.P_X2
  let v := ∫ u, varianceTrace (κ₀ u) ∂μ
  obtain ⟨hFin₀,hEq₀⟩ := entropy_sub_isotropicGaussian (t.P_Y2 G.N₂) 0 G.V_pos hOut.1
    (varianceTrace_integrable_cost _ (t.finiteMoment_Y2 G.N₂) 0)
  have h0 : differentialEntropy (t.P_Y2 G.N₂) - gaussianEntropy n G.V =
      ((p₁ - (n:ℝ)*G.P₁) + (p₂ - (n:ℝ)*G.P₂)) / (2*G.V) - G.D₂₀ t := by
    simp only [sub_zero] at hEq₀
    change differentialEntropy (t.P_Y2 G.N₂) - gaussianEntropy n G.V =
      (secondMoment (t.P_Y2 G.N₂) - (n:ℝ)*G.V) / (2*G.V) - G.D₂₀ t at hEq₀
    rw [t.Y2_secondMoment hc G.N₂ G.N₂_pos.le] at hEq₀
    unfold GeneralReference.V at hEq₀ ⊢
    dsimp [p₁,p₂]
    rw [hEq₀]
    ring
  obtain ⟨hf₁,hi₁,he₁⟩ := conditional_crossEntropy_of_variance t.P_U t.P_Y1_given_U κ₀ G.a (n:ℝ) G.a_pos
    hOut.2.2.1 t.finiteMoment_Y1 t.finitePower_X1 (hMom.mono (fun u h => h.1)) (hVar.mono (fun u h => h.1))
  obtain ⟨hfT,hiT,heT⟩ := conditional_crossEntropy_of_variance t.P_U (t.P_T_given_U G.N₂) κ₀ G.b
    ((n:ℝ)*(1+G.N₂)) G.b_pos hOut.2.2.2 (t.finiteMoment_T G.N₂) t.finitePower_X1
    (hMom.mono (fun u h => h.2.1)) (hVar.mono (fun u h => h.2.1))
  obtain ⟨hf₂,hi₂,he₂⟩ := conditional_crossEntropy_of_variance t.P_U (t.P_Y2_given_U G.N₂) κ₀ G.C
    ((n:ℝ)*(1+G.N₂)+p₂) G.C_pos hOut.2.1 (t.finiteMoment_Y2 G.N₂) t.finitePower_X1
    (hMom.mono (fun u h => h.2.2)) (hVar.mono (fun u h => by simpa [p₂, κ₀, add_assoc] using h.2.2))
  have h1 : conditionalDifferentialEntropy t.P_U t.P_Y1_given_U - gaussianEntropy n G.a =
      (v - (n:ℝ)*G.P₁P_star) / (2*G.a) - ∫ u, G.D₁ t u ∂t.P_U := by
    change _ = ((v+(n:ℝ))-(n:ℝ)*G.a)/(2*G.a) - ∫ u, G.D₁ t u ∂t.P_U at he₁
    rw [he₁]
    unfold GeneralReference.a
    ring
  have hT : conditionalDifferentialEntropy t.P_U (t.P_T_given_U G.N₂) - gaussianEntropy n G.b =
      (v - (n:ℝ)*G.P₁P_star) / (2*G.b) - ∫ u, G.D_T t u ∂t.P_U := by
    change _ = ((v+(n:ℝ)*(1+G.N₂))-(n:ℝ)*G.b)/(2*G.b) - ∫ u, G.D_T t u ∂t.P_U at heT
    rw [heT]
    unfold GeneralReference.b GeneralReference.a
    ring
  have h2 : conditionalDifferentialEntropy t.P_U (t.P_Y2_given_U G.N₂) - gaussianEntropy n G.C =
      ((v - (n:ℝ)*G.P₁P_star)+(p₂-(n:ℝ)*G.P₂))/(2*G.C) - ∫ u, G.D₂ t u ∂t.P_U := by
    change _ = ((v+((n:ℝ)*(1+G.N₂)+p₂))-(n:ℝ)*G.C)/(2*G.C) - ∫ u, G.D₂ t u ∂t.P_U at he₂
    rw [he₂]
    unfold GeneralReference.C GeneralReference.b GeneralReference.a
    ring
  refine ⟨hOut, ⟨hFin₀, ?_⟩, hi₁, hiT, hi₂, ?_⟩
  · filter_upwards [hf₁,hfT,hf₂] with u h₁ hT h₂ using ⟨h₁,hT,h₂⟩
  have h := Algebra.divergence_identity G.β G.lambda₁ G.lambda₂ G.a G.b G.C G.V
    p₁ ((n:ℝ)*G.P₁) p₂ ((n:ℝ)*G.P₂) v ((n:ℝ)*G.P₁P_star)
    (differentialEntropy (t.P_Y2 G.N₂))
    (conditionalDifferentialEntropy t.P_U (t.P_Y2_given_U G.N₂))
    (conditionalDifferentialEntropy t.P_U t.P_Y1_given_U)
    (conditionalDifferentialEntropy t.P_U (t.P_T_given_U G.N₂))
    (gaussianEntropy n G.V) (gaussianEntropy n G.C) (gaussianEntropy n G.a) (gaussianEntropy n G.b)
    (G.D₂₀ t) (∫ u, G.D₁ t u ∂t.P_U) (∫ u, G.D_T t u ∂t.P_U) (∫ u, G.D₂ t u ∂t.P_U)
    G.a_pos G.b_pos G.C_pos G.V_pos G.two_mul_lambda₁ G.two_mul_lambda₂ G.supporting_weight h0 h2 h1 hT
  unfold GeneralReference.trialF GeneralReference.FG F_G F Algebra.F at *
  unfold GeneralReference.V GeneralReference.C GeneralReference.b GeneralReference.a at h
  rw [add_comm 1 G.P₁P_star] at h
  dsimp [p₁,p₂] at h
  convert h using 1
  ring


/-- The weighted local comparison integrates over every centered trial's
standard-Borel auxiliary. All output moment, entropy and mean obligations are
obtained from the trial itself; no reproduction certificate is a premise. -/
theorem GeneralReference.centered_trialUpper (G : GeneralReference)
    (t : Trial n U) (hc : Centered t) : G.trialF t ≤ G.FG n := by
  obtain ⟨hOut, _, hD₁, hDT, hD₂, hdiv⟩ := G.part1 t hc
  have hpoint : ∀ᵐ u ∂t.P_U,
      G.β * G.D_T t u ≤ G.D₁ t u + (G.β - 1) * G.D₂ t u := by
    filter_upwards [t.finiteMoment_Y1_given_U_ae,
      t.finiteMoment_T_given_U_ae G.N₂, t.finiteMoment_Y2_given_U_ae G.N₂,
      hOut.2.2.1.1, hOut.2.2.2.1, hOut.2.1.1,
      t.conditional_output_means hc G.N₂] with u hM₁ hMT hM₂ hE₁ hET hE₂ hMean
    exact G.localComparison_of_actual_outputs t u hc hM₁ hMT hM₂ hE₁ hET hE₂
      hMean.1 hMean.2.1 hMean.2.2
  have havg := Algebra.averaged_weighted_divergence_le t.P_U G.β
    (G.D₁ t) (G.D_T t) (G.D₂ t) hD₁ hDT hD₂ hpoint
  exact Algebra.priced_objective_le (G.trialF t) (G.FG n) G.β
    (G.D₂₀ t) (∫ u, G.D₁ t u ∂t.P_U) (∫ u, G.D_T t u ∂t.P_U)
    (∫ u, G.D₂ t u ∂t.P_U) hdiv ENNReal.toReal_nonneg havg

/-- Arbitrary finite-power trials are bounded by the Gaussian contact value.
Centering only increases the priced objective, and centered trials are bounded
by `centered_trialUpper`. -/
theorem GeneralReference.trialUpper (G : GeneralReference) (t : Trial n U) :
    G.trialF t ≤ G.FG n := by
  have hOut := Smoothing.trial_outputsFinite t G.N₂ G.N₂_pos
  have hcenter : G.trialF t ≤ G.trialF t.centeredTrial :=
    t.F_le_centeredTrial G.β G.N₂ G.lambda₁ G.lambda₂
      G.lambda₁_pos.le G.lambda₂_pos.le hOut
  exact hcenter.trans (G.centered_trialUpper t.centeredTrial t.centeredTrial_centered)

/-- Equality of the unrestricted and Gaussian duals at an enlarged contact. -/
def GeneralReference.GaussianOptimality (G : GeneralReference) (n : ℕ) : Prop :=
  D n G.β G.N₂ G.lambda₁ G.lambda₂ = G.FG n ∧
    D_G n G.β G.N₂ G.lambda₁ G.lambda₂ = G.FG n

/-- Unconditional enlarged generalized Gaussian optimality at every blocklength.
The Gaussian member is the actual superposition trial at the contact powers;
the reverse inclusion uses the verified vector Gaussian entropy formula. -/
theorem GeneralReference.gaussianOptimality (G : GeneralReference) (n : ℕ) :
    G.GaussianOptimality n := by
  have hmem : G.FG n ∈ gaussianValues n G.β G.N₂ G.lambda₁ G.lambda₂ := by
    exact ⟨G.P₁, G.P₂, G.P₁P_star,
      ⟨G.P₁_pos.le, G.P₂_pos.le, G.private_nonneg, G.private_le⟩, rfl⟩
  have hupper : ∀ x ∈ trialValues n G.β G.N₂ G.lambda₁ G.lambda₂, x ≤ G.FG n := by
    intro x hx
    obtain ⟨U, mU, trial, rfl⟩ := hx
    exact G.trialUpper trial
  exact Algebra.dual_eq_of_maximum _ _ _ hmem
    (gaussianValues_subset_trialValues_of_entropyFormula n (gaussianEntropyFormula n)
      G.β G.N₂ G.lambda₁ G.lambda₂ G.N₂_pos) hupper

end GaussianZ.V11

#print axioms GaussianZ.V11.GeneralReference.part1
#print axioms GaussianZ.V11.GeneralReference.centered_trialUpper
#print axioms GaussianZ.V11.GeneralReference.trialUpper
#print axioms GaussianZ.V11.GeneralReference.gaussianOptimality
