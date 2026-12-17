import Mathlib

/-!
# Scope audit: Sato-to-lower-contact propagation

This file checks only the real-arithmetic interface used to pass from one
Sato contact to all smaller contacts. It does not assume any replica or
rotation estimate. The simplified margin is algebraically equal to the
manuscript's `w - 4*N*delta - 8*sqrt(A*Q)` at the contact value of delta.
-/

noncomputable section

namespace GaussianZ.ScopeAudit

/-- The contact margin after expanding `delta` and clearing its `w` factor. -/
def margin (A N Q : ℝ) : ℝ :=
  A + N + Q - 4*N^2/(Q+N) - 4*N^2*Q/((Q+N)*(A+N)) -
    8*Real.sqrt (A*Q)

/-- The original optimized contact margin. -/
def contactMargin (A N Q : ℝ) : ℝ :=
  let w := A+N+Q
  let theta := A*Q/((A+N)*(Q+N))
  let delta := 1-theta
  w - 4*N*delta - 8*Real.sqrt (A*Q)

lemma contactMargin_eq_margin (A N Q : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    contactMargin A N Q = margin A N Q := by
  have hAN : A+N ≠ 0 := by positivity
  have hQN : Q+N ≠ 0 := by positivity
  unfold contactMargin margin
  dsimp
  field_simp
  ring

/-- Exact difference formula, with no differentiation and no sign assumption
on the bracket yet. -/
lemma margin_sub_margin (A₁ A₂ N Q : ℝ)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hN : 0 < N) (hQ : 0 < Q) :
    margin A₂ N Q - margin A₁ N Q =
      (A₂-A₁) *
        (1 + 4*N^2*Q/((Q+N)*((A₁+N)*(A₂+N))) -
          8*Real.sqrt Q/(Real.sqrt A₁+Real.sqrt A₂)) := by
  have hA₁N : A₁+N ≠ 0 := by positivity
  have hA₂N : A₂+N ≠ 0 := by positivity
  have hQN : Q+N ≠ 0 := by positivity
  have hs₁ : 0 < Real.sqrt A₁ := Real.sqrt_pos.2 hA₁
  have hs₂ : 0 < Real.sqrt A₂ := Real.sqrt_pos.2 hA₂
  have hs : Real.sqrt A₁+Real.sqrt A₂ ≠ 0 := by positivity
  have hprod : (Real.sqrt A₂-Real.sqrt A₁) *
      (Real.sqrt A₂+Real.sqrt A₁) = A₂-A₁ := by
    nlinarith [Real.sq_sqrt hA₁.le, Real.sq_sqrt hA₂.le]
  unfold margin
  rw [Real.sqrt_mul hA₁.le Q, Real.sqrt_mul hA₂.le Q]
  field_simp
  ring_nf
  rw [Real.sq_sqrt hA₁.le, Real.sq_sqrt hA₂.le]
  ring

/-- In the regime already forced at a feasible Sato contact, the optimized
margin strictly decreases as the reference variance `A` increases. -/
lemma margin_strictAnti_of_large_ratio (A₁ A₂ N Q : ℝ)
    (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hN : 0 < N) (hQ : 0 < Q)
    (hratio : 53*A₂ < Q) :
    margin A₂ N Q < margin A₁ N Q := by
  have hA₂ : 0 < A₂ := lt_trans hA₁ hA₁₂
  have hs₁ : 0 < Real.sqrt A₁ := Real.sqrt_pos.2 hA₁
  have hs₂ : 0 < Real.sqrt A₂ := Real.sqrt_pos.2 hA₂
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  have hs_lt : Real.sqrt A₁ < Real.sqrt A₂ :=
    Real.sqrt_lt_sqrt hA₁.le hA₁₂
  have hten : 10*Real.sqrt A₂ < 4*Real.sqrt Q := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hA₂.le, Real.sq_sqrt hQ.le]
    nlinarith
  have hsum : 5*(Real.sqrt A₁+Real.sqrt A₂) < 4*Real.sqrt Q := by
    nlinarith
  have hsqrt_term : 5 < 8*Real.sqrt Q/(Real.sqrt A₁+Real.sqrt A₂) := by
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith
  have hNsq : N^2 < (A₁+N)*(A₂+N) := by
    have h₁ : N < A₁+N := by linarith
    have h₂ : N < A₂+N := by linarith
    calc
      N^2 = N*N := by ring
      _ < (A₁+N)*N := mul_lt_mul_of_pos_right h₁ hN
      _ < (A₁+N)*(A₂+N) := mul_lt_mul_of_pos_left h₂ (by positivity)
  have hQN : 0 < Q+N := by positivity
  have hden : 0 < (Q+N)*((A₁+N)*(A₂+N)) := by positivity
  have hprod : N^2*Q < (Q+N)*((A₁+N)*(A₂+N)) := by
    calc
      N^2*Q < N^2*(Q+N) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ < ((A₁+N)*(A₂+N))*(Q+N) := mul_lt_mul_of_pos_right hNsq hQN
      _ = (Q+N)*((A₁+N)*(A₂+N)) := by ring
  have hC : 4*N^2*Q/((Q+N)*((A₁+N)*(A₂+N))) < 4 := by
    apply (div_lt_iff₀ hden).2
    nlinarith
  have hbracket : 1 + 4*N^2*Q/((Q+N)*((A₁+N)*(A₂+N))) -
      8*Real.sqrt Q/(Real.sqrt A₁+Real.sqrt A₂) < 0 := by
    linarith
  have hdiff : margin A₂ N Q - margin A₁ N Q < 0 := by
    rw [margin_sub_margin A₁ A₂ N Q hA₁ hA₂ hN hQ]
    exact mul_neg_of_pos_of_neg (by linarith) hbracket
  linarith

/-- Consequently a feasible margin at a larger reference variance propagates
to every smaller positive reference variance, with no new epsilon. -/
lemma margin_ge_of_large_ratio (A A₀ N Q : ℝ)
    (hA : 0 < A) (hA₀ : A ≤ A₀) (hN : 0 < N) (hQ : 0 < Q)
    (hratio : 53*A₀ < Q) (hSato : 0 ≤ margin A₀ N Q) :
    0 ≤ margin A N Q := by
  rcases eq_or_lt_of_le hA₀ with rfl | hlt
  · exact hSato
  · have h := margin_strictAnti_of_large_ratio A A₀ N Q hA hlt hN hQ hratio
    linarith

end GaussianZ.ScopeAudit

namespace GaussianZ.ScopeAudit

/-- The full contact test forces the high-ratio bound used by Sato
propagation. The power restriction `A ≤ Q` is essential here. -/
lemma fifty_three_lt_of_contact_feasible (A N Q : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (hAQ : A ≤ Q) (hm : 0 ≤ margin A N Q) : 53*A < Q := by
  have hAN : 0 < A+N := by positivity
  have hQN : 0 < Q+N := by positivity
  have hden : 0 < (A+N)*(Q+N) := by positivity
  have hfrac : N*Q/((A+N)*(Q+N)) < 1 := by
    apply (div_lt_one hden).2
    nlinarith [mul_pos hA hQ, mul_pos hA hN, sq_pos_of_pos hN]
  let theta := A*Q/((A+N)*(Q+N))
  have hNtheta : 4*N*theta < 4*A := by
    calc
      4*N*theta = 4*A*(N*Q/((A+N)*(Q+N))) := by
        dsimp [theta]
        field_simp
      _ < 4*A*1 := mul_lt_mul_of_pos_left hfrac (by positivity)
      _ = 4*A := by ring
  have hm' : 0 ≤ contactMargin A N Q := by
    rw [contactMargin_eq_margin A N Q hA hN hQ]
    exact hm
  have hupper : contactMargin A N Q < 5*A+Q-3*N-8*Real.sqrt (A*Q) := by
    unfold contactMargin
    dsimp
    change A+N+Q-4*N*(1-theta)-8*Real.sqrt (A*Q) < _
    nlinarith
  have hstrict : 0 < 5*A+Q-8*Real.sqrt (A*Q) := by
    nlinarith
  let K := Real.sqrt Q/Real.sqrt A
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKsq : K^2 = Q/A := by
    dsimp [K]
    rw [div_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hQ.le]
  have hAKsq : A*K^2 = Q := by
    rw [hKsq]
    field_simp
  have hAK : A*K = Real.sqrt (A*Q) := by
    rw [Real.sqrt_mul hA.le Q]
    dsimp [K]
    field_simp [ne_of_gt hsA]
    nlinarith [Real.sq_sqrt hA.le]
  have hp : 0 < 5+K^2-8*K := by
    have hpA : 0 < A*(5+K^2-8*K) := by
      calc
        0 < 5*A+Q-8*Real.sqrt (A*Q) := hstrict
        _ = A*(5+K^2-8*K) := by linear_combination -hAKsq + 8*hAK
    exact (mul_pos_iff_of_pos_left hA).1 hpA
  have hKone : 1 ≤ K := by
    have hr : 1 ≤ Q/A := (le_div_iff₀ hA).2 (by simpa using hAQ)
    rw [← hKsq] at hr
    nlinarith
  by_contra hn
  have hn' : Q ≤ 53*A := le_of_not_gt hn
  have hK53 : K^2 ≤ 53 := by
    rw [hKsq]
    exact (div_le_iff₀ hA).2 hn'
  have hK73 : K < 73/10 := by
    apply (sq_lt_sq₀ hK (by norm_num)).mp
    norm_num
    nlinarith
  have hprod : 0 ≤ (K-1)*(73/10-K) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Complete scalar propagation used in the final capacity assertion: both
contact inequalities at the larger reference variance imply both contact
inequalities at every smaller positive reference variance. -/
lemma feasible_of_sato_feasible (A A₀ N Q : ℝ)
    (hA : 0 < A) (hA₀ : A ≤ A₀) (hN : 0 < N) (hQ : 0 < Q)
    (hSato : A₀ ≤ Q ∧ 0 ≤ contactMargin A₀ N Q) :
    A ≤ Q ∧ 0 ≤ contactMargin A N Q := by
  have hA₀pos : 0 < A₀ := lt_of_lt_of_le hA hA₀
  have hSm : 0 ≤ margin A₀ N Q := by
    rw [← contactMargin_eq_margin A₀ N Q hA₀pos hN hQ]
    exact hSato.2
  have hratio : 53*A₀ < Q :=
    fifty_three_lt_of_contact_feasible A₀ N Q hA₀pos hN hQ hSato.1 hSm
  have hm := margin_ge_of_large_ratio A A₀ N Q hA hA₀ hN hQ hratio hSm
  refine ⟨hA₀.trans hSato.1, ?_⟩
  rw [contactMargin_eq_margin A N Q hA hN hQ]
  exact hm

end GaussianZ.ScopeAudit
