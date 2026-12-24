import GaussianZ.EnlargedPropagation

/-!
# Comparison and propagation of the enlarged power condition

This file verifies the scalar assertions in the remark following Lemma 4 of
`GaussianZEnlargedCapacity_HeatFlow_red.pdf`.  The original complete contact
condition implies the new primed condition strictly.  The proof uses the
already verified Lemma 4 bound `53 * A < Q`, then performs the two bootstraps
`56 * A < Q` and `54 * A + 3 * N < Q` when `A < N`.
-/

noncomputable section

namespace GaussianZ.EnlargedCapacity.PowerCondition

open Real

/-- The manuscript's weight `theta = AQ / ((A+N)(Q+N))`. -/
def theta (A N Q : ℝ) : ℝ := A * Q / ((A + N) * (Q + N))

/-- The complementary weight `delta = 1 - theta`. -/
def delta (A N Q : ℝ) : ℝ := 1 - theta A N Q

/-- The late-output variance `w = A+N+Q`. -/
def w (A N Q : ℝ) : ℝ := A + N + Q

/-- The original complete power condition (4). -/
def CompletePowerCondition (A N Q : ℝ) : Prop :=
  A ≤ Q ∧ 8 * Real.sqrt (A * Q) ≤ w A N Q - 4 * N * delta A N Q

/-- The proposed enlarged power condition (4′). -/
def PrimedPowerCondition (A N Q : ℝ) : Prop :=
  min (28 * A + 5 * N) (54 * A + 3 * N) ≤ Q

/-- The strict form of (4′), which is what (4) implies. -/
def StrictPrimedPowerCondition (A N Q : ℝ) : Prop :=
  min (28 * A + 5 * N) (54 * A + 3 * N) < Q

lemma contactMargin_eq_contact_expression (A N Q : ℝ) :
    GaussianZ.ScopeAudit.contactMargin A N Q =
      w A N Q - 4 * N * delta A N Q - 8 * Real.sqrt (A * Q) := by
  rfl

lemma contactMargin_nonneg_of_complete {A N Q : ℝ}
    (h : CompletePowerCondition A N Q) :
    0 ≤ GaussianZ.ScopeAudit.contactMargin A N Q := by
  rw [contactMargin_eq_contact_expression]
  exact sub_nonneg.mpr h.2

/-- The sharper consequence of the contact margin used in both bootstraps. -/
lemma eight_sqrt_lt_of_contact {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (hm : 0 ≤ GaussianZ.ScopeAudit.contactMargin A N Q) :
    8 * Real.sqrt (A * Q) < 5 * A + Q - 3 * N := by
  have hden : 0 < (A + N) * (Q + N) := by positivity
  have hfrac : N * Q / ((A + N) * (Q + N)) < 1 := by
    apply (div_lt_one hden).2
    nlinarith [mul_pos hA hQ, mul_pos hA hN, sq_pos_of_pos hN]
  have hNtheta : 4 * N * theta A N Q < 4 * A := by
    calc
      4 * N * theta A N Q = 4 * A * (N * Q / ((A + N) * (Q + N))) := by
        unfold theta
        field_simp
      _ < 4 * A * 1 := mul_lt_mul_of_pos_left hfrac (by positivity)
      _ = 4 * A := by ring
  rw [contactMargin_eq_contact_expression] at hm
  unfold w delta at hm
  nlinarith

/-- The already formalized Lemma 4, restated directly for condition (4). -/
lemma fifty_three_lt_of_complete {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (h : CompletePowerCondition A N Q) : 53 * A < Q := by
  apply GaussianZ.ScopeAudit.fifty_three_lt_of_contact_feasible
    A N Q hA hN hQ h.1
  rw [← GaussianZ.ScopeAudit.contactMargin_eq_margin A N Q hA hN hQ]
  exact contactMargin_nonneg_of_complete h

/-- A square-root comparison proved entirely by squaring positive quantities. -/
lemma scaled_mul_lt_sqrt_mul {A Q c : ℝ}
    (hA : 0 < A) (hQ : 0 < Q) (hc : 0 ≤ c)
    (h : c ^ 2 * A < Q) : c * A < Real.sqrt (A * Q) := by
  apply (sq_lt_sq₀ (mul_nonneg hc hA.le) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (mul_nonneg hA.le hQ.le)]
  have hmul := mul_lt_mul_of_pos_left h hA
  nlinarith

/-- Condition (4) implies condition (4′), with a strict inequality. -/
theorem complete_implies_primed_strict {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (h : CompletePowerCondition A N Q) : StrictPrimedPowerCondition A N Q := by
  have hm : 0 ≤ GaussianZ.ScopeAudit.contactMargin A N Q :=
    contactMargin_nonneg_of_complete h
  have h53 : 53 * A < Q := fifty_three_lt_of_complete hA hN hQ h
  have hbound : 8 * Real.sqrt (A * Q) < 5 * A + Q - 3 * N :=
    eight_sqrt_lt_of_contact hA hN hQ hm
  by_cases hNA : N ≤ A
  · have hfirst : 28 * A + 5 * N < Q := by nlinarith
    exact lt_of_le_of_lt (min_le_left _ _) hfirst
  · have hAN : A < N := lt_of_not_ge hNA
    have hc53 : (29 / 4 : ℝ) ^ 2 * A < Q := by
      norm_num
      nlinarith
    have hs53 : (29 / 4 : ℝ) * A < Real.sqrt (A * Q) :=
      scaled_mul_lt_sqrt_mul hA hQ (by norm_num) hc53
    have h56 : 56 * A < Q := by nlinarith
    have hc56 : (59 / 8 : ℝ) ^ 2 * A < Q := by
      norm_num
      nlinarith
    have hs56 : (59 / 8 : ℝ) * A < Real.sqrt (A * Q) :=
      scaled_mul_lt_sqrt_mul hA hQ (by norm_num) hc56
    have hsecond : 54 * A + 3 * N < Q := by nlinarith
    exact lt_of_le_of_lt (min_le_right _ _) hsecond

/-- In particular, every old feasible contact belongs to the enlarged regime. -/
theorem complete_implies_primed {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (h : CompletePowerCondition A N Q) : PrimedPowerCondition A N Q :=
  le_of_lt (complete_implies_primed_strict hA hN hQ h)

/-- Condition (4′) propagates to every smaller reference variance `A`.
No positivity hypotheses are needed for this purely affine monotonicity step. -/
theorem primed_propagate {A A₀ N Q : ℝ} (hA : A ≤ A₀)
    (h : PrimedPowerCondition A₀ N Q) : PrimedPowerCondition A N Q := by
  unfold PrimedPowerCondition at h ⊢
  have h₁ : 28 * A + 5 * N ≤ 28 * A₀ + 5 * N := by nlinarith
  have h₂ : 54 * A + 3 * N ≤ 54 * A₀ + 3 * N := by nlinarith
  exact (min_le_min h₁ h₂).trans h

/-- The strict form of (4′) propagates in the same way. -/
theorem strict_primed_propagate {A A₀ N Q : ℝ} (hA : A ≤ A₀)
    (h : StrictPrimedPowerCondition A₀ N Q) : StrictPrimedPowerCondition A N Q := by
  unfold StrictPrimedPowerCondition at h ⊢
  have h₁ : 28 * A + 5 * N ≤ 28 * A₀ + 5 * N := by nlinarith
  have h₂ : 54 * A + 3 * N ≤ 54 * A₀ + 3 * N := by nlinarith
  exact lt_of_le_of_lt (min_le_min h₁ h₂) h

/-- Private-power form of propagation, with `A = 1 + PV`. -/
theorem primed_propagate_privatePower {PV PV₀ N Q : ℝ} (hPV : PV ≤ PV₀)
    (h : PrimedPowerCondition (1 + PV₀) N Q) :
    PrimedPowerCondition (1 + PV) N Q :=
  primed_propagate (by linarith) h

end GaussianZ.EnlargedCapacity.PowerCondition

#print axioms GaussianZ.EnlargedCapacity.PowerCondition.complete_implies_primed_strict
#print axioms GaussianZ.EnlargedCapacity.PowerCondition.complete_implies_primed
#print axioms GaussianZ.EnlargedCapacity.PowerCondition.primed_propagate
#print axioms GaussianZ.EnlargedCapacity.PowerCondition.strict_primed_propagate
#print axioms GaussianZ.EnlargedCapacity.PowerCondition.primed_propagate_privatePower
