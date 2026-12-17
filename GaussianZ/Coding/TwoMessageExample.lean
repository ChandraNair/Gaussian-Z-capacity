import GaussianZ.Coding.AsymptoticAssembly

/-! A concrete two-message codebook.  It checks non-vacuity of the finite
analysis; its asymptotic rate is zero, so it is not a positive-rate solution. -/

namespace GaussianZ.PositiveRateBase

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix
open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode

/-- One standard-coordinate vector with squared total-block energy `n * P`. -/
noncomputable def signalVector (n : ℕ) [NeZero n] (P : ℝ) : Block n :=
  Real.sqrt ((n : ℝ) * P) • EuclideanSpace.single (0 : Fin n) 1

lemma signalVector_norm_sq (n : ℕ) [NeZero n] {P : ℝ} (hP : 0 ≤ (n : ℝ) * P) :
    ‖signalVector n P‖ ^ 2 = (n : ℝ) * P := by
  rw [signalVector, norm_smul]
  simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sq_sqrt hP

/-- The explicit two-message codebook `0` versus `sqrt(nP) e₀`. -/
noncomputable def twoMessageCode (n : ℕ) [NeZero n] (P : ℝ) : Fin 2 → Block n :=
  ![0, signalVector n P]

lemma twoMessageCode_energy (n : ℕ) [NeZero n] {P : ℝ} (hP : 0 ≤ P) (w : Fin 2) :
    ‖twoMessageCode n P w‖ ^ 2 ≤ (n : ℝ) * P := by
  have hnP : 0 ≤ (n : ℝ) * P := mul_nonneg (Nat.cast_nonneg n) hP
  fin_cases w
  · simp [twoMessageCode, hnP]
  · simp [twoMessageCode, signalVector_norm_sq n hnP]

lemma twoMessageCode_separation (n : ℕ) [NeZero n] {P : ℝ}
    (hP : 0 ≤ (n : ℝ) * P) (w j : Fin 2) (hwj : j ≠ w) :
    ‖twoMessageCode n P j - twoMessageCode n P w‖ ^ 2 = (n : ℝ) * P := by
  fin_cases w <;> fin_cases j <;> simp_all [twoMessageCode, signalVector_norm_sq n hP]

/-- Exact pairwise majorant for the explicit two-message codebook. -/
lemma firstPairwiseBound_twoMessageCode (n : ℕ) [NeZero n] {P : ℝ}
    (hP : 0 ≤ (n : ℝ) * P) :
    firstPairwiseBound (twoMessageCode n P) = Real.exp (-(n : ℝ) * P / 8) := by
  rw [firstPairwiseBound, Fin.sum_univ_two]
  have h01 := twoMessageCode_separation n hP 0 1 (by decide)
  have h10 := twoMessageCode_separation n hP 1 0 (by decide)
  simp [h01, h10]
  ring

/-- At every positive blocklength this code has positive finite-block rate
`log 2 / n`.  As `n → ∞` that rate tends to zero, so this is only a non-vacuity
check and not the requested positive-rate base theorem. -/
lemma twoMessageCode_rate_pos (n : ℕ) [NeZero n] {P₁ P₂ : ℝ}
    (a : ℝ) (c₂ : Fin 1 → Block n) :
    0 < (superpositionCode a (twoMessageCode n P₁) c₂).rate₁ := by
  change 0 < Real.log 2 / (n : ℝ)
  exact div_pos (Real.log_pos (by norm_num)) (by exact_mod_cast NeZero.pos n)

end
end GaussianZ.PositiveRateBase
