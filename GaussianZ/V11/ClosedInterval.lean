import GaussianZ.V11.OUProof

/-! # Explicit closed Sato–Costa interval statement -/
noncomputable section
namespace GaussianZ.V11

/-- Form of the Gaussian optimality result at any prescribed weight in the
closed Sato–Costa interval, with its actual supporting prices. -/
theorem gaussianOptimality_exact_interval_of_OUSmoothCalculus
    (n : ℕ) (hOU : OUSmoothCalculus n) (P₁ P₂ N₂ β : ℝ)
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₂ : 0 < N₂)
    (hExact : ExactBoundary.T (1+P₁) N₂ ≤ P₂)
    (hβlo : Parameters.betaOfPrivatePower N₂ P₂ P₁ ≤ β)
    (hβhi : β ≤ Parameters.betaOfPrivatePower N₂ P₂ 0) :
    ∃ P₁P_star : ℝ, 0 ≤ P₁P_star ∧ P₁P_star ≤ P₁ ∧
      β = Parameters.betaOfPrivatePower N₂ P₂ P₁P_star ∧
      let V := P₁+1+N₂+P₂
      let C := 1+P₁P_star+N₂+P₂
      let lambda₁ := 1/(2*V)
      let lambda₂ := (1/V+(β-1)/C)/2
      D n β N₂ lambda₁ lambda₂ = F_G n β N₂ lambda₁ lambda₂ P₁ P₂ P₁P_star ∧
      D_G n β N₂ lambda₁ lambda₂ = F_G n β N₂ lambda₁ lambda₂ P₁ P₂ P₁P_star := by
  obtain ⟨k,hk₀,hkP,hβ⟩ := Parameters.betaOfPrivatePower_interval_surj P₁ P₂ N₂ β hP₁.le hP₂ hN₂ hβlo hβhi
  let R : Reference := ⟨P₁,P₂,N₂,k,hP₁,hP₂,hN₂,hk₀,hkP,
    ExactBoundary.threshold_le_of_contact P₁ k N₂ P₂ hk₀ hkP hN₂ hExact⟩
  have h := gaussianOptimality_of_OUSmoothCalculus R n hOU
  have hβR : R.β = β := hβ.symm
  refine ⟨k,hk₀,hkP,hβ,?_⟩
  unfold GaussianOptimality Reference.FG Reference.lambda₁ Reference.lambda₂ at h
  rw [hβR] at h
  exact h

/-- Backward-compatible version with the original conservative threshold. -/
theorem gaussianOptimality_closed_interval_of_OUSmoothCalculus
    (n : ℕ) (hOU : OUSmoothCalculus n) (P₁ P₂ N₂ β : ℝ)
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₂ : 0 < N₂)
    (hLarge : 63*(P₁+1)+7*N₂ ≤ P₂)
    (hβlo : Parameters.betaOfPrivatePower N₂ P₂ P₁ ≤ β)
    (hβhi : β ≤ Parameters.betaOfPrivatePower N₂ P₂ 0) :
    ∃ P₁P_star : ℝ, 0 ≤ P₁P_star ∧ P₁P_star ≤ P₁ ∧
      β = Parameters.betaOfPrivatePower N₂ P₂ P₁P_star ∧
      let V := P₁+1+N₂+P₂
      let C := 1+P₁P_star+N₂+P₂
      let lambda₁ := 1/(2*V)
      let lambda₂ := (1/V+(β-1)/C)/2
      D n β N₂ lambda₁ lambda₂ = F_G n β N₂ lambda₁ lambda₂ P₁ P₂ P₁P_star ∧
      D_G n β N₂ lambda₁ lambda₂ = F_G n β N₂ lambda₁ lambda₂ P₁ P₂ P₁P_star := by
  apply gaussianOptimality_exact_interval_of_OUSmoothCalculus n hOU P₁ P₂ N₂ β hP₁ hP₂ hN₂
  · exact (ExactBoundary.threshold_lt_simple (1+P₁) N₂ (by linarith) hN₂).le.trans (by linarith)
  · exact hβlo
  · exact hβhi

end GaussianZ.V11
