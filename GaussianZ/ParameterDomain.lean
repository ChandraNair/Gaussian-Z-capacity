import GaussianZ.V11.ExactBoundary
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Parameter-domain audit for the optimized contact test

This module deliberately proves only normalization and feasibility-domain facts.
It does not assert the statewise divergence comparison or any capacity theorem.
The physical power is `P`, the private power is `v`, and `Q = P / a^2`.
-/

noncomputable section

namespace GaussianZ.NewContact.ParameterAudit

open GaussianZ.V11.ExactBoundary

/-- The exact contact weight is strictly above one in the nondegenerate channel. -/
theorem beta_sub_one_eq (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    beta A N Q - 1 = N * (A + N + Q) / (A * Q) := by
  unfold beta
  have hS : 0 < A + N := by positivity
  field_simp [hA.ne', hQ.ne', hS.ne']
  ring

theorem beta_gt_one (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    1 < beta A N Q := by
  have h := beta_sub_one_eq A N Q hA hN hQ
  have hp : 0 < N * (A + N + Q) / (A * Q) := by positivity
  linarith

theorem delta_pos (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    0 < 1 - theta A N Q := by
  rw [one_sub_theta_eq A N Q hA hN hQ]
  positivity

theorem delta_lt_one (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    1 - theta A N Q < 1 := by
  have h := theta_pos A N Q hA hN hQ
  linarith

/-- The manuscript's `N*w*theta/delta = A*Q` identity, with all denominators
justified by the physical domain. -/
theorem contact_relation (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    N * (A + N + Q) * theta A N Q / (1 - theta A N Q) = A * Q := by
  rw [one_sub_theta_eq A N Q hA hN hQ, theta_eq A N Q hA hN hQ]
  have hS : 0 < A + N := by positivity
  have hQN : 0 < Q + N := by positivity
  have hW : 0 < A + N + Q := by positivity
  field_simp [hA.ne', hN.ne', hQ.ne', hS.ne', hQN.ne', hW.ne']

/-- The normalized contact weight is literally the physical Sato--Costa
contact weight after `A=1+v`, `N=a^-2-1`, and `Q=P/a^2`. -/
theorem beta_normalized_eq_physical (a v P : ℝ) (ha : 0 < a) (hv : 0 ≤ v) (hP : 0 < P) :
    beta (1 + v) (1 / a^2 - 1) (P / a^2) =
      (1 + a^2 * v) * (P + 1 - a^2) / (a^2 * (1 + v) * P) := by
  have ha2 : 0 < a^2 := by positivity
  have hA : 0 < 1 + v := by linarith
  unfold beta
  field_simp [ha.ne', ha2.ne', hA.ne', hP.ne']
  ring

theorem theta_normalized_eq_physical (a v P : ℝ) (ha : 0 < a) (hv : 0 ≤ v) (hP : 0 < P) :
    theta (1 + v) (1 / a^2 - 1) (P / a^2) =
      1 / ((1 + a^2 * v) * (P + 1 - a^2) / (a^2 * (1 + v) * P)) := by
  unfold theta
  rw [beta_normalized_eq_physical a v P ha hv hP]

/-- For fixed `N,Q>0`, increasing `A=1+v` strictly decreases the contact
weight.  This justifies the orientation of the Sato--Costa weight interval. -/
theorem beta_strictAnti_left (A₁ A₂ N Q : ℝ)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hN : 0 < N) (hQ : 0 < Q) (hA : A₁ < A₂) :
    beta A₂ N Q < beta A₁ N Q := by
  have hdiff : beta A₁ N Q - beta A₂ N Q =
      N * (A₂ - A₁) * (Q + N) / (A₁ * A₂ * Q) := by
    unfold beta
    field_simp [hA₁.ne', hA₂.ne', hN.ne', hQ.ne']
    ring
  have hp : 0 < N * (A₂ - A₁) * (Q + N) / (A₁ * A₂ * Q) := by positivity
  linarith

/-- Multiplying normalized total variance by `a^2` gives the physical margin
intercept exactly. -/
theorem scaled_w (a v P : ℝ) (ha : a ≠ 0) :
    a^2 * ((1 + v) + (1 / a^2 - 1) + P / a^2) = 1 + a^2 * v + P := by
  have ha2 : a^2 ≠ 0 := pow_ne_zero 2 ha
  field_simp [ha2]
  ring

theorem scaled_N (a : ℝ) (ha : a ≠ 0) :
    a^2 * (1 / a^2 - 1) = 1 - a^2 := by
  have ha2 : a^2 ≠ 0 := pow_ne_zero 2 ha
  field_simp [ha2]

theorem scaled_margin_left (a v P D : ℝ) (ha : a ≠ 0) :
    a^2 * (((1 + v) + (1 / a^2 - 1) + P / a^2) -
      4 * (1 / a^2 - 1) * D) =
    1 + a^2 * v + P - 4 * (1 - a^2) * D := by
  rw [mul_sub, scaled_w a v P ha]
  have hN := scaled_N a ha
  calc
    1 + a^2 * v + P - a^2 * (4 * (1 / a^2 - 1) * D) =
        1 + a^2 * v + P - 4 * (a^2 * (1 / a^2 - 1)) * D := by ring
    _ = _ := by rw [hN]

/-- Square roots scale with the same positive factor as the two margins. -/
theorem scaled_sqrt (a A P : ℝ) (ha : 0 < a) (hA : 0 < A) (hP : 0 < P) :
    a^2 * Real.sqrt (A * (P / a^2)) = Real.sqrt (a^2 * A * P) := by
  have hnorm : A * (P / a^2) = (A * P) / a^2 := by ring
  have hphys : a^2 * A * P = a^2 * (A * P) := by ring
  rw [hnorm, Real.sqrt_div (mul_nonneg hA.le hP.le), Real.sqrt_sq ha.le,
    hphys, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  field_simp [ha.ne']

/-- The first contact inequality is invariant under the physical normalization. -/
theorem first_test_physical_iff (a A P : ℝ) (ha : 0 < a) :
    A ≤ P / a^2 ↔ a^2 * A ≤ P := by
  have ha2 : 0 < a^2 := by positivity
  simpa [mul_comm] using (le_div_iff₀ (a := A) (b := P) (c := a^2) ha2)

/-- The whole optimized contact test, including its square-root margin, is
exactly equivalent to the manuscript's traditional-parameter display. -/
theorem contact_test_physical_iff (a v P : ℝ) (ha : 0 < a) (hv : 0 ≤ v) (hP : 0 < P) :
    let A := 1 + v
    let N := 1 / a^2 - 1
    let Q := P / a^2
    let D := 1 - theta A N Q
    (A ≤ Q ∧ 8 * Real.sqrt (A * Q) ≤ A + N + Q - 4 * N * D) ↔
      (a^2 * (1 + v) ≤ P ∧
        8 * Real.sqrt (a^2 * (1 + v) * P) ≤
          1 + a^2 * v + P - 4 * (1 - a^2) * D) := by
  dsimp only
  have ha2 : 0 < a^2 := by positivity
  have hA : 0 < 1 + v := by linarith
  rw [first_test_physical_iff a (1 + v) P ha]
  constructor
  · rintro ⟨hfirst, hmargin⟩
    refine ⟨hfirst, ?_⟩
    have hs := scaled_sqrt a (1 + v) P ha hA hP
    have hm := scaled_margin_left a v P (1 - theta (1 + v) (1 / a^2 - 1) (P / a^2)) ha.ne'
    have hscaled := (mul_le_mul_iff_of_pos_left ha2).2 hmargin
    calc
      8 * Real.sqrt (a^2 * (1 + v) * P) =
          8 * (a^2 * Real.sqrt ((1 + v) * (P / a^2))) := by rw [hs]
      _ = a^2 * (8 * Real.sqrt ((1 + v) * (P / a^2))) := by ring
      _ ≤ a^2 * (((1 + v) + (1 / a^2 - 1) + P / a^2) -
          4 * (1 / a^2 - 1) * (1 - theta (1 + v) (1 / a^2 - 1) (P / a^2))) := hscaled
      _ = _ := hm
  · rintro ⟨hfirst, hmargin⟩
    refine ⟨hfirst, ?_⟩
    have hs := scaled_sqrt a (1 + v) P ha hA hP
    have hm := scaled_margin_left a v P (1 - theta (1 + v) (1 / a^2 - 1) (P / a^2)) ha.ne'
    apply (mul_le_mul_iff_of_pos_left ha2).1
    calc
      a^2 * (8 * Real.sqrt ((1 + v) * (P / a^2))) =
          8 * (a^2 * Real.sqrt ((1 + v) * (P / a^2))) := by ring
      _ = 8 * Real.sqrt (a^2 * (1 + v) * P) := by rw [hs]
      _ ≤ 1 + a^2 * v + P - 4 * (1 - a^2) *
          (1 - theta (1 + v) (1 / a^2 - 1) (P / a^2)) := hmargin
      _ = a^2 * (((1 + v) + (1 / a^2 - 1) + P / a^2) -
          4 * (1 / a^2 - 1) * (1 - theta (1 + v) (1 / a^2 - 1) (P / a^2))) := hm.symm

/-- The same equivalence with the right-hand side written using the physical
 contact weight, exactly as in `traditionaltest`. -/
theorem contact_test_traditional_iff (a v P : ℝ) (ha : 0 < a) (hv : 0 ≤ v) (hP : 0 < P) :
    let A := 1 + v
    let N := 1 / a^2 - 1
    let Q := P / a^2
    let B := (1 + a^2 * v) * (P + 1 - a^2) / (a^2 * (1 + v) * P)
    (A ≤ Q ∧ 8 * Real.sqrt (A * Q) ≤ A + N + Q - 4 * N * (1 - theta A N Q)) ↔
      (a^2 * (1 + v) ≤ P ∧
        8 * Real.sqrt (a^2 * (1 + v) * P) ≤
          1 + a^2 * v + P - 4 * (1 - a^2) * (1 - 1 / B)) := by
  dsimp only
  rw [← theta_normalized_eq_physical a v P ha hv hP]
  exact contact_test_physical_iff a v P ha hv hP

/-- The old exact fixed-width threshold has the same normalization law. -/
theorem old_threshold_physical_iff (a A N P : ℝ) (ha : 0 < a) :
    T A N ≤ P / a^2 ↔ a^2 * T A N ≤ P := by
  have ha2 : 0 < a^2 := by positivity
  simpa [mul_comm] using (le_div_iff₀ (a := T A N) (b := P) (c := a^2) ha2)

theorem optimal_width_pos (A Q : ℝ) (hA : 0 < A) (hQ : 0 < Q) :
    0 < Real.sqrt (A * Q) := Real.sqrt_pos.2 (mul_pos hA hQ)

theorem normalized_proxy_ge_one (A Q : ℝ) (hA : 0 < A) (hQ : A ≤ Q) :
    1 ≤ Real.sqrt (Q / A) := by
  rw [Real.one_le_sqrt]
  exact (le_div_iff₀ hA).2 (by simpa using hQ)

/-- At `a = 1` the complementary contact factor vanishes.  Clearing its
denominator would therefore manufacture the false identity `0 = A*Q`. -/
theorem zero_noise_contact_relation_false (A Q : ℝ) (hA : A ≠ 0) (hAQ : A * Q ≠ 0) :
    (0 : ℝ) * (A + 0 + Q) * theta A 0 Q / (1 - theta A 0 Q) ≠ A * Q := by
  have hQ : Q ≠ 0 := by
    intro hQ
    apply hAQ
    simp [hQ]
  simp [theta, beta, hA, hQ]

/-- The new finite-separation witness passes the optimized normalized test. -/
theorem finite_separation_new_test :
    (2 : ℝ) ≤ 2048 ∧
      8 * Real.sqrt ((2 : ℝ) * 2048) ≤
        (2 + 512 + 2048) - 4 * 512 * (1 - theta 2 512 2048) := by
  have ht : theta (2 : ℝ) 512 2048 = 4 / 1285 := by
    rw [theta_eq 2 512 2048 (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hs : Real.sqrt ((2 : ℝ) * 2048) = 64 := by
    rw [show (2 : ℝ) * 2048 = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [ht, hs]
  norm_num

/-- The same witness fails the old exact threshold, not merely an older
sufficient straight line. -/
theorem finite_separation_old_threshold_fails : ¬ T (2 : ℝ) 512 ≤ 2048 := by
  rw [threshold_le_iff_F_nonneg 2 512 2048 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [F, B]

/-- Exact discriminant at the Sato endpoint of the Costa-ray example. -/
theorem costa_ray_sato_discriminant :
    let A : ℝ := 6 / 5
    let N : ℝ := 1
    let Q : ℝ := 65
    let D := 1 - theta A N Q
    (4 * N * D - (A + N + Q))^2 - 64 * A * Q = -264101504 / 366025 := by
  dsimp only
  rw [theta_eq (6 / 5 : ℝ) 1 65 (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Exact negative value of the width polynomial at `ell = 8` for the Costa
contact of that example. -/
theorem costa_ray_width_eight :
    let A : ℝ := 1
    let N : ℝ := 1
    let Q : ℝ := 65
    let D := 1 - theta A N Q
    4 * (8 : ℝ)^2 + (4 * N * D - (A + N + Q)) * 8 + 4 * A * Q = -124 / 33 := by
  dsimp only
  rw [theta_eq (1 : ℝ) 1 65 (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end GaussianZ.NewContact.ParameterAudit

namespace GaussianZ.NewContact.ParameterAudit

open GaussianZ.V11.ExactBoundary

/-- Bare positive-width feasibility needs no separate `A ≤ Q` hypothesis.
That extra hypothesis is used only by the rotation proxy `K ≥ 1`. -/
theorem quadratic_feasible_iff_margin (A N Q D : ℝ) (hA : 0 < A) (hQ : 0 < Q) :
    (∃ ell : ℝ, 0 < ell ∧
      4 * ell^2 + (4 * N * D - (A + N + Q)) * ell + 4 * A * Q ≤ 0) ↔
      8 * Real.sqrt (A * Q) ≤ A + N + Q - 4 * N * D := by
  let k := Real.sqrt (A * Q)
  have hk : 0 < k := Real.sqrt_pos.2 (mul_pos hA hQ)
  have hk2 : k^2 = A * Q := Real.sq_sqrt (mul_nonneg hA.le hQ.le)
  have hspecial : 4 * k^2 + (4 * N * D - (A + N + Q)) * k + 4 * A * Q =
      k * (8 * k + 4 * N * D - (A + N + Q)) := by
    nlinarith [hk2]
  constructor
  · rintro ⟨ell, hell, hquad⟩
    have hid : 4 * ell + 4 * N * D - (A + N + Q) + 4 * A * Q / ell =
        (4 * ell^2 + (4 * N * D - (A + N + Q)) * ell + 4 * A * Q) / ell := by
      field_simp [hell.ne'] ; ring
    have hbase : 4 * ell + 4 * N * D - (A + N + Q) + 4 * A * Q / ell ≤ 0 := by
      rw [hid]
      exact div_nonpos_of_nonpos_of_nonneg hquad hell.le
    have ham : 8 * k ≤ 4 * ell + 4 * A * Q / ell := by
      have hsquare : 0 ≤ 4 * (ell - k)^2 / ell :=
        div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hell.le
      have hid2 : 4 * ell + 4 * A * Q / ell - 8 * k = 4 * (ell - k)^2 / ell := by
        field_simp [hell.ne']
        nlinarith [hk2]
      linarith
    dsimp only [k] at hspecial ham ⊢
    linarith
  · intro hmargin
    refine ⟨k, hk, ?_⟩
    rw [hspecial]
    exact mul_nonpos_of_nonneg_of_nonpos hk.le (by dsimp only [k] at hmargin ⊢; linarith)

/-- The manuscript's substitution `ell = 8A` is exactly the negative of the
old boundary polynomial, up to a strictly positive rational factor. -/
theorem quadratic_at_eightA_eq (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    4 * (8 * A)^2 +
        (4 * N * (1 - theta A N Q) - (A + N + Q)) * (8 * A) + 4 * A * Q =
      -4 * A / ((A + N) * (Q + N)) * F A N Q := by
  rw [theta_eq A N Q hA hN hQ]
  have hS : 0 < A + N := by positivity
  have hQN : 0 < Q + N := by positivity
  unfold F B
  field_simp [hA.ne', hQ.ne', hS.ne', hQN.ne']
  ring

/-- Hence the previous exact fixed-width root is contained in the new
contact frontier.  This proves no operational converse by itself. -/
theorem old_threshold_implies_contact_test (A N Q : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hold : T A N ≤ Q) :
    A ≤ Q ∧
      8 * Real.sqrt (A * Q) ≤
        A + N + Q - 4 * N * (1 - theta A N Q) := by
  have hfirst : A ≤ Q := by
    have h60 := threshold_gt_60A A N hA hN
    linarith
  refine ⟨hfirst, ?_⟩
  apply (quadratic_feasible_iff_margin A N Q (1 - theta A N Q) hA hQ).1
  refine ⟨8 * A, by positivity, ?_⟩
  rw [quadratic_at_eightA_eq A N Q hA hN hQ]
  have hF : 0 ≤ F A N Q :=
    (threshold_le_iff_F_nonneg A N Q hA hN hQ.le).1 hold
  have hfactor : 0 ≤ 4 * A / ((A + N) * (Q + N)) := by positivity
  have hrewrite : -4 * A / ((A + N) * (Q + N)) =
      -(4 * A / ((A + N) * (Q + N))) := by ring
  rw [hrewrite]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hfactor) hF

end GaussianZ.NewContact.ParameterAudit
