import GaussianZ.V11.ExactBoundary
import Mathlib.Tactic

/-!
Independent comparison of the optimized-contact region with V11's exact
fixed-width region.  This file proves scalar inequalities only; it does not
assert the information-theoretic converse mechanism.
-/

noncomputable section

namespace GaussianZ.V11.OptimizedComparison

open GaussianZ.V11.ExactBoundary

/-- The complementary contact coefficient. -/
def delta (A N Q : ℝ) : ℝ := 1 - theta A N Q

/-- The optimized-contact margin, before imposing `A ≤ Q`. -/
def margin (A N Q : ℝ) : ℝ :=
  A + N + Q - 4*N*delta A N Q - 8*Real.sqrt (A*Q)

/-- The proposed optimized-contact region. -/
def NewRegion (A N Q : ℝ) : Prop := A ≤ Q ∧ 0 ≤ margin A N Q

/-- The width quadratic from the manuscript. -/
def widthQuad (A N Q ℓ : ℝ) : ℝ :=
  4*ℓ^2 + (4*N*delta A N Q - (A+N+Q))*ℓ + 4*A*Q

/-- Exact rational form of `delta`. -/
theorem delta_eq (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    delta A N Q = N*(A+N+Q)/((A+N)*(Q+N)) := by
  exact one_sub_theta_eq A N Q hA hN hQ

/-- The key identity: the optimal-width test is exactly nonnegativity of
the margin.  Notice that `A ≤ Q` is not part of this equivalence. -/
theorem ell_mul_margin (A N Q ℓ : ℝ) (hAQ : 0 ≤ A*Q) :
    ℓ*margin A N Q = -widthQuad A N Q ℓ
      + 4*(ℓ-Real.sqrt (A*Q))^2 := by
  have hs : (Real.sqrt (A*Q))^2 = A*Q := Real.sq_sqrt hAQ
  unfold margin widthQuad
  linear_combination -4*hs

/-- A nonpositive value at a positive width certifies the margin. -/
theorem margin_nonneg_of_widthQuad_nonpos (A N Q ℓ : ℝ)
    (hℓ : 0 < ℓ) (hAQ : 0 ≤ A*Q) (hf : widthQuad A N Q ℓ ≤ 0) :
    0 ≤ margin A N Q := by
  have hprod : 0 ≤ ℓ*margin A N Q := by
    rw [ell_mul_margin A N Q ℓ hAQ]
    exact add_nonneg (neg_nonneg.mpr hf)
      (mul_nonneg (by norm_num) (sq_nonneg _))
  exact nonneg_of_mul_nonneg_right hprod hℓ

/-- Conversely, nonnegativity of the margin gives the explicit optimal
width `ℓ = √(AQ)`. -/
theorem widthQuad_optimal (A N Q : ℝ) (hAQ : 0 ≤ A*Q) :
    widthQuad A N Q (Real.sqrt (A*Q)) =
      -Real.sqrt (A*Q)*margin A N Q := by
  have h := ell_mul_margin A N Q (Real.sqrt (A*Q)) hAQ
  simp at h
  nlinarith [h]

/-- The margin inequality alone is equivalent to existence of a positive
feasible width. -/
theorem exists_positive_width_iff_margin (A N Q : ℝ) (hAQ : 0 < A*Q) :
    (∃ ℓ : ℝ, 0 < ℓ ∧ widthQuad A N Q ℓ ≤ 0) ↔ 0 ≤ margin A N Q := by
  constructor
  · rintro ⟨ℓ, hℓ, hf⟩
    exact margin_nonneg_of_widthQuad_nonpos A N Q ℓ hℓ hAQ.le hf
  · intro hm
    refine ⟨Real.sqrt (A*Q), Real.sqrt_pos.2 hAQ, ?_⟩
    rw [widthQuad_optimal A N Q hAQ.le]
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Real.sqrt_nonneg _)) hm

/-- Substitution of the old fixed width gives the old boundary polynomial,
with the indicated negative factor. -/
theorem widthQuad_eight (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    widthQuad A N Q (8*A) =
      -(4*A/((A+N)*(Q+N)))*F A N Q := by
  rw [widthQuad, delta_eq A N Q hA hN hQ]
  unfold F B
  field_simp
  ring

/-- The entire old exact fixed-width region is contained in the proposed
region.  This is a comparison of sufficient scalar tests, not a capacity
statement. -/
theorem old_region_subset_new (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N)
    (hQ : 0 ≤ Q) (hold : T A N ≤ Q) : NewRegion A N Q := by
  have hT60 := threshold_gt_60A A N hA hN
  have hQpos : 0 < Q := lt_of_lt_of_le (by linarith) hold
  have hF : 0 ≤ F A N Q :=
    (threshold_le_iff_F_nonneg A N Q hA hN hQ).mp hold
  have hden : 0 < (A+N)*(Q+N) := by positivity
  have hf : widthQuad A N Q (8*A) ≤ 0 := by
    rw [widthQuad_eight A N Q hA hN hQpos]
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg (by positivity) hden.le)) hF
  exact ⟨by linarith,
    margin_nonneg_of_widthQuad_nonpos A N Q (8*A) (by positivity)
      (mul_nonneg hA.le hQ) hf⟩

/-- The manuscript's simple sufficient line is consequently also included. -/
theorem simple_line_subset_new (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N)
    (hQ : 62*A+6*N ≤ Q) : NewRegion A N Q :=
  old_region_subset_new A N Q hA hN (by nlinarith [hA, hN])
    (sufficient_simple A N Q hA hN hQ)

/-- At the finite-separation parameters, the new margin is the displayed
strictly positive rational number. -/
theorem finite_separation_margin : margin 2 512 2048 = 10762/1285 := by
  have hs : Real.sqrt ((2:ℝ)*2048) = 64 := by
    rw [show (2:ℝ)*2048 = 64^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [margin, hs]
  norm_num [delta, theta, beta]

/-- The same point is strictly outside the old fixed-width region. -/
theorem finite_separation_not_old : ¬ T 2 512 ≤ 2048 := by
  intro hold
  have hF := (threshold_le_iff_F_nonneg 2 512 2048
    (by norm_num) (by norm_num) (by norm_num)).mp hold
  norm_num [F, B] at hF

/-- The finite-separation point satisfies the complete new test. -/
theorem finite_separation_new : NewRegion 2 512 2048 := by
  refine ⟨by norm_num, ?_⟩
  rw [finite_separation_margin]
  norm_num

/-- Existence of a width does not imply the additional rotation-side
restriction `A ≤ Q`. -/
theorem width_does_not_imply_power_restriction :
    widthQuad 100 1 1 10 < 0 ∧ ¬ (100:ℝ) ≤ 1 := by
  constructor
  · norm_num [widthQuad, delta, theta, beta]
  · norm_num

end GaussianZ.V11.OptimizedComparison
