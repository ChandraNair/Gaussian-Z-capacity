import GaussianZ.V11.ClosedInterval
import GaussianZ.V11.ActualDissipation
import GaussianZ.V11.SmoothedProjection

/-!
# Unconditional Gaussian-Z Gaussian optimality

The final declarations discharge both smooth-time analytic facts with
kernel calculus, genuine entropy integration by parts, and conditional
score projection. No additional assumptions on trial distributions occur.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal
namespace GaussianZ.V11

/-- The two previously isolated smooth-time facts for the actual OU channel. -/
theorem ouSmoothCalculus (n : ℕ) : OUSmoothCalculus n where
  derivative := by
    intro P hprob hSub z hz
    have hS : Rotation.HasDirectionalSubgaussianMGF (id : Block n → Block n) 8 P := by
      apply Rotation.HasDirectionalSubgaussianMGF.of_exp_bound
      · exact fun t => (hSub t).1
      · intro t; simpa using (hSub t).2
    apply ouD_derivative_of_time P _ z hz
    intro t ht
    have h := Dissipation.actual_ou_dissipation P 8 hS t ht
    have hgain (s : ℝ) : OUKernelTime.gain s ^ 2 = Real.exp (-2*s) := by
      unfold OUKernelTime.gain
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    simp_rw [hgain] at h
    exact h
  fisher_monotone := by
    intro P hprob hSub z w hz hzw hw
    exact ouFisher_div_mono P (directionalSubgaussian_finiteMoment P 8 (by norm_num) hSub) z w hz hzw hw

/-- Strengthened OU divergence contraction with exponent 11/10, for every
centered directionally 8-subgaussian finite-KL distribution. -/
theorem ouContraction (n : ℕ) : OUContraction n :=
  ouContraction_of_smoothCalculus n (ouSmoothCalculus n)

/-- Main theorem: the unrestricted priced dual is attained by Gaussian
superposition, at every blocklength and on the whole parameterized
closed Sato–Costa interval wherever the exact fixed-contact threshold holds. -/
theorem gaussianOptimality (R : Reference) (n : ℕ) : GaussianOptimality R n :=
  gaussianOptimality_of_OUContraction R n (ouContraction n)

/-- Section 3 at one contact: the exact condition depends on the private
power, not the total first-user power. -/
theorem gaussianOptimality_exact_contact
    (n : ℕ) (P₁ P₂ N₂ P₁P_star : ℝ)
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₂ : 0 < N₂)
    (hk₀ : 0 ≤ P₁P_star) (hkP : P₁P_star ≤ P₁)
    (hContact : ExactBoundary.T (1+P₁P_star) N₂ ≤ P₂) :
    let β := Parameters.betaOfPrivatePower N₂ P₂ P₁P_star
    let V := P₁+1+N₂+P₂
    let C := 1+P₁P_star+N₂+P₂
    let lambda₁ := 1/(2*V)
    let lambda₂ := (1/V+(β-1)/C)/2
    D n β N₂ lambda₁ lambda₂ = F_G n β N₂ lambda₁ lambda₂ P₁ P₂ P₁P_star ∧
    D_G n β N₂ lambda₁ lambda₂ = F_G n β N₂ lambda₁ lambda₂ P₁ P₂ P₁P_star := by
  let R : Reference := ⟨P₁,P₂,N₂,P₁P_star,hP₁,hP₂,hN₂,hk₀,hkP,hContact⟩
  exact gaussianOptimality R n

/-- Explicit version with a prescribed physical weight β in the entire
closed interval and the corresponding supporting prices. -/
theorem gaussianOptimality_closed_interval
    (n : ℕ) (P₁ P₂ N₂ β : ℝ)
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
      D_G n β N₂ lambda₁ lambda₂ = F_G n β N₂ lambda₁ lambda₂ P₁ P₂ P₁P_star :=
  gaussianOptimality_closed_interval_of_OUSmoothCalculus n (ouSmoothCalculus n) P₁ P₂ N₂ β
    hP₁ hP₂ hN₂ hLarge hβlo hβhi

/-- Section 3: every weight in the closed Sato–Costa interval under the
exact quadratic threshold, at every blocklength. -/
theorem gaussianOptimality_exact_interval
    (n : ℕ) (P₁ P₂ N₂ β : ℝ)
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
      D_G n β N₂ lambda₁ lambda₂ = F_G n β N₂ lambda₁ lambda₂ P₁ P₂ P₁P_star :=
  gaussianOptimality_exact_interval_of_OUSmoothCalculus n (ouSmoothCalculus n) P₁ P₂ N₂ β
    hP₁ hP₂ hN₂ hExact hβlo hβhi

/-- Section 3: the simpler sufficient normalized line. -/
theorem gaussianOptimality_simple_interval
    (n : ℕ) (P₁ P₂ N₂ β : ℝ)
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₂ : 0 < N₂)
    (hSimple : 62*(1+P₁)+6*N₂ ≤ P₂)
    (hβlo : Parameters.betaOfPrivatePower N₂ P₂ P₁ ≤ β)
    (hβhi : β ≤ Parameters.betaOfPrivatePower N₂ P₂ 0) :
    ∃ P₁P_star : ℝ, 0 ≤ P₁P_star ∧ P₁P_star ≤ P₁ ∧
      β = Parameters.betaOfPrivatePower N₂ P₂ P₁P_star ∧
      let V := P₁+1+N₂+P₂
      let C := 1+P₁P_star+N₂+P₂
      let lambda₁ := 1/(2*V)
      let lambda₂ := (1/V+(β-1)/C)/2
      D n β N₂ lambda₁ lambda₂ = F_G n β N₂ lambda₁ lambda₂ P₁ P₂ P₁P_star ∧
      D_G n β N₂ lambda₁ lambda₂ = F_G n β N₂ lambda₁ lambda₂ P₁ P₂ P₁P_star :=
  gaussianOptimality_exact_interval n P₁ P₂ N₂ β hP₁ hP₂ hN₂
    (ExactBoundary.sufficient_simple (1+P₁) N₂ P₂ (by linarith) hN₂ hSimple) hβlo hβhi

end GaussianZ.V11
