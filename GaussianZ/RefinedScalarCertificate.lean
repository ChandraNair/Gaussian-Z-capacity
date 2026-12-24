import GaussianZ.EnlargedPowerCondition
import GaussianZ.EnlargedFrontier
import GaussianZ.EnlargedJointBracket
import GaussianZ.EnlargedCaseOne
import GaussianZ.EnlargedCaseTwo

/-!
# The arbitrary-width scalar certificate behind Proposition 16′

The certificate contains exactly the scalar hypotheses of the refined proof:
positivity, `A ≤ ell`, `0 ≤ s ≤ δ`, the rotation gate (H), and global
nonnegativity of `B_s`.  It contains neither the old width polynomial nor the
old contact margin.  The two cases of the primed power condition construct it.
-/

noncomputable section

namespace GaussianZ.V11.EnlargedCapacity

open GaussianZ GaussianZ.EnlargedCapacity.PowerCondition

/-- Scalar hypotheses of the arbitrary-width/primed-contact argument. -/
structure ScalarCertificate (A N Q : ℝ) where
  ell : ℝ
  s : ℝ
  A_pos : 0 < A
  N_pos : 0 < N
  Q_pos : 0 < Q
  ell_pos : 0 < ell
  A_le_ell : A ≤ ell
  s_nonneg : 0 ≤ s
  s_le_delta : s ≤ 1 - EnlargedFrontier.theta A N Q
  rotationGate : (1 + s) * (1 + N / Q) ≤
    (1 + 5 * N / (2 * ell + 3 * A)) ^ ((2 : ℝ) / 5)
  quadratic_nonneg : ∀ t : ℝ, 0 ≤ replicaB A N (A + N + Q)
    (EnlargedFrontier.theta A N Q) (1 - EnlargedFrontier.theta A N Q) ell s t

namespace ScalarCertificate

lemma caseOne_quadratic_eq (A N Q ell s t : ℝ) :
    Proposition16Prime.Case1.B A N Q ell s t =
      replicaB A N (A + N + Q) (EnlargedFrontier.theta A N Q)
        (1 - EnlargedFrontier.theta A N Q) ell s t := by
  simp only [Proposition16Prime.Case1.B, Proposition16Prime.Case1.theta,
    Proposition16Prime.Case1.delta, Proposition16Prime.Case1.w,
    replicaB, EnlargedFrontier.theta]
  ring

lemma caseTwo_quadratic_eq (A N Q ell s t : ℝ) :
    GaussianZ.EnlargedCapacity.Case2.B A N (A + N + Q)
      (EnlargedFrontier.theta A N Q) (1 - EnlargedFrontier.theta A N Q) ell s t =
      replicaB A N (A + N + Q) (EnlargedFrontier.theta A N Q)
        (1 - EnlargedFrontier.theta A N Q) ell s t := by
  unfold GaussianZ.EnlargedCapacity.Case2.B replicaB
  ring

/-- Case 1 of the primed power line supplies the scalar certificate. -/
def ofCaseOne (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (hline : 28 * A + 5 * N ≤ Q) : ScalarCertificate A N Q where
  ell := Proposition16Prime.Case1.ell A N
  s := Proposition16Prime.Case1.s A N Q
  A_pos := hA
  N_pos := hN
  Q_pos := hQ
  ell_pos := Proposition16Prime.Case1.ell_pos A N hA hN
  A_le_ell := (Proposition16Prime.Case1.case1_scalar_test A N Q hA hN hQ hline).1
  s_nonneg := (Proposition16Prime.Case1.case1_scalar_test A N Q hA hN hQ hline).2.1
  s_le_delta := by
    exact (Proposition16Prime.Case1.case1_scalar_test A N Q hA hN hQ hline).2.2.1
  rotationGate := by
    exact (Proposition16Prime.Case1.case1_scalar_test A N Q hA hN hQ hline).2.2.2.1
  quadratic_nonneg := by
    intro t
    rw [← caseOne_quadratic_eq]
    exact (Proposition16Prime.Case1.case1_scalar_test A N Q hA hN hQ hline).2.2.2.2.2 t

/-- Case 2 of the primed power line supplies the scalar certificate. -/
def ofCaseTwo (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (hline : 54 * A + 3 * N ≤ Q) : ScalarCertificate A N Q where
  ell := GaussianZ.EnlargedCapacity.Case2.ell A N Q
  s := GaussianZ.EnlargedCapacity.Case2.s A N Q
  A_pos := hA
  N_pos := hN
  Q_pos := hQ
  ell_pos := by
    have h := GaussianZ.EnlargedCapacity.Case2.four_mul_lt_ell A N Q hA hN hline
    linarith
  A_le_ell := by
    have h := GaussianZ.EnlargedCapacity.Case2.four_mul_lt_ell A N Q hA hN hline
    linarith
  s_nonneg := (GaussianZ.EnlargedCapacity.Case2.zero_lt_s A N Q hN hQ).le
  s_le_delta := by
    exact (GaussianZ.EnlargedCapacity.Case2.s_lt_delta A N Q hA hN hline).le
  rotationGate := by
    exact GaussianZ.EnlargedCapacity.Case2.case2_H A N Q hA hN hline
  quadratic_nonneg := by
    intro t
    rw [← caseTwo_quadratic_eq]
    exact GaussianZ.EnlargedCapacity.Case2.case2_B_nonneg A N Q hA hN hline t

/-- The primed power condition selects one of its two certified branches. -/
def ofPrimedPowerCondition (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (h : PrimedPowerCondition A N Q) : ScalarCertificate A N Q := by
  change min (28 * A + 5 * N) (54 * A + 3 * N) ≤ Q at h
  by_cases h₁ : 28 * A + 5 * N ≤ Q
  · exact ofCaseOne A N Q hA hN hQ h₁
  · apply ofCaseTwo A N Q hA hN hQ
    rcases min_choice (28 * A + 5 * N) (54 * A + 3 * N) with hmin | hmin
    · rw [hmin] at h
      exact (h₁ h).elim
    · rwa [hmin] at h


end ScalarCertificate

end GaussianZ.V11.EnlargedCapacity

#print axioms GaussianZ.V11.EnlargedCapacity.ScalarCertificate.ofCaseOne
#print axioms GaussianZ.V11.EnlargedCapacity.ScalarCertificate.ofCaseTwo
#print axioms GaussianZ.V11.EnlargedCapacity.ScalarCertificate.ofPrimedPowerCondition
