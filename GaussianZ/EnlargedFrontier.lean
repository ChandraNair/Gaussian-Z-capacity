import Mathlib
import GaussianZ.V11.ExactBoundary

/-!
Independent arithmetic frontier for the enlarged contact condition.
No result from the OU/free-width mechanism is used.
-/

noncomputable section

namespace GaussianZ.EnlargedFrontier

open GaussianZ.V11

/-- Contact parameters in normalized variables. -/
def theta (A N Q : ℝ) : ℝ := A*Q/((A+N)*(Q+N))
def w (A N Q : ℝ) : ℝ := A+N+Q
def quad (A N Q ell : ℝ) : ℝ :=
  4*ell^2 + (4*N*(1-theta A N Q)-w A N Q)*ell + 4*A*Q
def discriminant (A N Q : ℝ) : ℝ :=
  (w A N Q-4*N*(1-theta A N Q))^2-64*A*Q

lemma theta_pos (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    0 < theta A N Q := by
  unfold theta
  positivity

lemma theta_lt_one (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    theta A N Q < 1 := by
  rw [theta, div_lt_one (by positivity : 0 < (A+N)*(Q+N))]
  nlinarith [mul_pos hA hN, mul_pos hN hQ, mul_pos hN hN]

lemma contact_identity (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    N*w A N Q*theta A N Q = (1-theta A N Q)*A*Q := by
  have hS : 0 < A+N := by positivity
  have hT : 0 < Q+N := by positivity
  unfold theta w
  field_simp [hA.ne', hN.ne', hQ.ne', hS.ne', hT.ne']
  ring

/-- The exact optimal-width inequality, before maximizing over ell. -/
lemma eight_sqrt_le_width (A Q ell : ℝ) (hA : 0 < A) (hQ : 0 < Q)
    (hell : 0 < ell) :
    8*Real.sqrt (A*Q) ≤ 4*ell + 4*A*Q/ell := by
  have hs0 : 0 ≤ Real.sqrt (A*Q) := Real.sqrt_nonneg _
  have hs : (Real.sqrt (A*Q))^2 = A*Q := Real.sq_sqrt (mul_nonneg hA.le hQ.le)
  have hid : 4*ell + 4*A*Q/ell - 8*Real.sqrt (A*Q) =
      4*(ell-Real.sqrt (A*Q))^2/ell := by
    field_simp [hell.ne']
    nlinarith [hs]
  have hn : 0 ≤ 4*ell + 4*A*Q/ell - 8*Real.sqrt (A*Q) := by
    rw [hid]
    positivity
  linarith

/-- Bare quadratic feasibility is exactly the margin inequality.  The
additional condition Q ≥ A is deliberately not present in this equivalence. -/
theorem exists_quad_iff_margin (A N Q : ℝ) (hA : 0 < A) (hQ : 0 < Q) :
    (∃ ell > 0, quad A N Q ell ≤ 0) ↔
      8*Real.sqrt (A*Q) ≤ w A N Q-4*N*(1-theta A N Q) := by
  constructor
  · rintro ⟨ell, hell, hq⟩
    have hid : quad A N Q ell/ell =
        4*ell + 4*A*Q/ell - (w A N Q-4*N*(1-theta A N Q)) := by
      unfold quad
      field_simp [hell.ne']
      ring
    have hd : quad A N Q ell/ell ≤ 0 := div_nonpos_of_nonpos_of_nonneg hq hell.le
    rw [hid] at hd
    exact (eight_sqrt_le_width A Q ell hA hQ hell).trans (by linarith)
  · intro hm
    let s := Real.sqrt (A*Q)
    have hs0 : 0 < s := Real.sqrt_pos.2 (mul_pos hA hQ)
    have hs : s^2 = A*Q := Real.sq_sqrt (mul_nonneg hA.le hQ.le)
    refine ⟨s, hs0, ?_⟩
    have hid : quad A N Q s = s*(8*s-(w A N Q-4*N*(1-theta A N Q))) := by
      unfold quad
      dsimp [s]
      nlinarith [hs]
    rw [hid]
    exact mul_nonpos_of_nonneg_of_nonpos hs0.le (sub_nonpos.mpr hm)

/-- Correct full-criterion equivalence: Q ≥ A must remain on both sides. -/
theorem full_criterion_iff (A N Q : ℝ) (hA : 0 < A) (hQ : 0 < Q) :
    (A ≤ Q ∧ 8*Real.sqrt (A*Q) ≤ w A N Q-4*N*(1-theta A N Q)) ↔
      (A ≤ Q ∧ ∃ ell > 0, quad A N Q ell ≤ 0) := by
  rw [and_congr_right_iff]
  intro _
  exact (exists_quad_iff_margin A N Q hA hQ).symm

/-- At the optimal width the quadratic factors by the remaining margin. -/
theorem quad_optimal_width (A N Q : ℝ) (hA : 0 < A) (hQ : 0 < Q) :
    quad A N Q (Real.sqrt (A*Q)) = Real.sqrt (A*Q) *
      (8*Real.sqrt (A*Q)-(w A N Q-4*N*(1-theta A N Q))) := by
  have hs : (Real.sqrt (A*Q))^2 = A*Q := Real.sq_sqrt (mul_nonneg hA.le hQ.le)
  unfold quad
  nlinarith [hs]

/-- The margin condition is also the nonnegative-right-root/discriminant form. -/
theorem margin_iff_discriminant (A N Q : ℝ) (hA : 0 < A) (hQ : 0 < Q) :
    8*Real.sqrt (A*Q) ≤ w A N Q-4*N*(1-theta A N Q) ↔
      0 ≤ w A N Q-4*N*(1-theta A N Q) ∧ 0 ≤ discriminant A N Q := by
  let m := w A N Q-4*N*(1-theta A N Q)
  let s := Real.sqrt (A*Q)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : s^2 = A*Q := Real.sq_sqrt (mul_nonneg hA.le hQ.le)
  change 8*s ≤ m ↔ 0 ≤ m ∧ 0 ≤ m^2-64*A*Q
  constructor
  · intro h
    have hm : 0 ≤ m := by nlinarith
    have hD : 0 ≤ m^2-64*A*Q := by nlinarith [sq_nonneg (m-8*s)]
    exact ⟨hm, hD⟩
  · rintro ⟨hm, hD⟩
    by_contra! hms
    have hp : 0 < (8*s-m)*(8*s+m) := by
      apply mul_pos
      · linarith
      · positivity
    nlinarith [hs]

/-- Exact comparison with the existing fixed-width boundary at ell=8A. -/
theorem quad_eight_identity (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    quad A N Q (8*A) = -4*A/((A+N)*(Q+N))*ExactBoundary.F A N Q := by
  have hS : 0 < A+N := by positivity
  have hT : 0 < Q+N := by positivity
  unfold quad theta w ExactBoundary.F ExactBoundary.B
  field_simp [hA.ne', hS.ne', hT.ne']
  ring

/-- Hence the enlarged condition contains the existing exact threshold.
This uses only an algebraic comparison of criteria, not the OU converse proof. -/
theorem new_criterion_of_old_exact (A N Q : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hT : ExactBoundary.T A N ≤ Q) :
    A ≤ Q ∧ 8*Real.sqrt (A*Q) ≤ w A N Q-4*N*(1-theta A N Q) := by
  have hF : 0 ≤ ExactBoundary.F A N Q :=
    (ExactBoundary.threshold_le_iff_F_nonneg A N Q hA hN hQ.le).mp hT
  have hAQ : A ≤ Q := by
    have h60 := ExactBoundary.threshold_gt_60A A N hA hN
    nlinarith
  refine ⟨hAQ, (exists_quad_iff_margin A N Q hA hQ).mp ⟨8*A, by positivity, ?_⟩⟩
  rw [quad_eight_identity A N Q hA hN hQ]
  have hden : 0 < (A+N)*(Q+N) := by positivity
  apply mul_nonpos_of_nonpos_of_nonneg _ hF
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden.le

/-- Normalized contact parameters x=N/A, r=Q/A. -/
def thetaN (x r : ℝ) : ℝ := r/((1+x)*(r+x))
def marginN (x r : ℝ) : ℝ := 1+x+r-4*x*(1-thetaN x r)

lemma thetaN_eq (A N Q : ℝ) (hA : 0 < A) :
    thetaN (N/A) (Q/A) = theta A N Q := by
  unfold thetaN theta
  field_simp [hA.ne']

lemma x_mul_thetaN_lt_one (x r : ℝ) (hx : 0 ≤ x) (hr : 0 < r) :
    x*thetaN x r < 1 := by
  have hden : 0 < (1+x)*(r+x) := by positivity
  rw [thetaN, show x*(r/((1+x)*(r+x))) = x*r/((1+x)*(r+x)) by ring,
    div_lt_one hden]
  nlinarith [sq_nonneg x]

/-- The manuscript's lower frontier.  It uses r ≥ 1; the separate rational
counterexample below shows why that hypothesis cannot simply be dropped. -/
theorem fifty_three_lt_of_margin (x r : ℝ) (hx : 0 ≤ x) (hr : 1 ≤ r)
    (hm : 8*Real.sqrt r ≤ marginN x r) : 53 < r := by
  have hr0 : 0 < r := by linarith
  let s := Real.sqrt r
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : s^2 = r := Real.sq_sqrt hr0.le
  have hxt := x_mul_thetaN_lt_one x r hx hr0
  have h3 : 3*x < r+5-8*s := by
    dsimp [s]
    unfold marginN at hm
    nlinarith
  have hp : 0 < s^2-8*s+5 := by
    have hx3 : 0 ≤ 3*x := by positivity
    nlinarith
  have hs1 : 1 ≤ s := by
    by_contra! h
    have hp' : 0 < (1-s)*(1+s) := mul_pos (by linarith) (by linarith)
    nlinarith [hs]
  have hs7 : 7 < s := by
    by_contra! h
    have hp' : 0 ≤ (s-1)*(7-s) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  by_contra! hr53
  have hs73 : s ≤ 73/10 := by
    by_contra! h
    have hp' : 0 < (s-73/10)*(s+73/10) := mul_pos (by linarith) (by linarith)
    nlinarith [hs]
  have hp' : 0 ≤ (s-7)*(73/10-s) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Exact difference for the upper two-branch rotation coefficient. -/
lemma upper_rotation_sub (x r K : ℝ) (hr : 0 < r) (hK : 0 < K+2) :
    1-(1+x/r)*(1-x/(K+2)) = x*(r+x-(K+2))/(r*(K+2)) := by
  field_simp [hr.ne', hK.ne']
  ring

lemma upper_rotation_le_one (x r K : ℝ) (hx : 0 ≤ x) (hr : 0 < r)
    (hK : 0 < K+2) (h : K+2 ≤ r+x) :
    (1+x/r)*(1-x/(K+2)) ≤ 1 := by
  have hn : 0 ≤ 1-(1+x/r)*(1-x/(K+2)) := by
    rw [upper_rotation_sub x r K hr hK]
    positivity
  linarith

/-- Exact difference for the lower two-branch rotation coefficient. -/
lemma lower_rotation_sub (x r K : ℝ) (hr : 0 < r) (hx1 : 0 < 1+x)
    (hd : 0 < 3+2*(K-1)/(1+x)) :
    1-(1+x/r)*(2+2*(K-1)/(1+x))/(3+2*(K-1)/(1+x)) =
      (r-x*(2+2*(K-1)/(1+x)))/(r*(3+2*(K-1)/(1+x))) := by
  have hmul := mul_pos hd hx1
  have heq : (3+2*(K-1)/(1+x))*(1+x) = 1+x*3+K*2 := by
    field_simp [hx1.ne']
    ring
  rw [heq] at hmul
  have hInv : (1+x*3+K*2)*(1+x*3+K*2)⁻¹ = 1 := mul_inv_cancel₀ hmul.ne'
  field_simp [hr.ne', hx1.ne', hd.ne', hmul.ne']
  linear_combination -r*hInv

lemma lower_rotation_le_one (x r K : ℝ) (hr : 0 < r) (hx1 : 0 < 1+x)
    (hd : 0 < 3+2*(K-1)/(1+x))
    (h : x*(2+2*(K-1)/(1+x)) ≤ r) :
    (1+x/r)*(2+2*(K-1)/(1+x))/(3+2*(K-1)/(1+x)) ≤ 1 := by
  have hn : 0 ≤ 1-(1+x/r)*(2+2*(K-1)/(1+x))/(3+2*(K-1)/(1+x)) := by
    rw [lower_rotation_sub x r K hr hx1 hd]
    positivity
  linarith

/-- Strict upper branch under the conclusion of fifty_three_lt_of_margin. -/
lemma upper_rotation_strict_of_large_r (x r : ℝ) (hx : 0 < x) (hr : 53 < r) :
    (1+x/ r)*(1-x/(Real.sqrt r+2)) < 1 := by
  have hr0 : 0 < r := by positivity
  let K := Real.sqrt r
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hKs : K^2 = r := Real.sq_sqrt hr0.le
  have hK2 : 2 < K := by
    by_contra! h
    have hp : 0 ≤ (2-K)*(2+K) := mul_nonneg (by linarith) (by linarith)
    dsimp [K] at hp
    nlinarith [hKs]
  have hKr : K+2 < r+x := by
    have hp : 0 < (K-2)*(K+1) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hKd : 0 < K+2 := by positivity
  have hd : 0 < 1-(1+x/r)*(1-x/(K+2)) := by
    rw [upper_rotation_sub x r K hr0 hKd]
    exact div_pos (mul_pos hx (by linarith)) (by positivity)
  dsimp [K] at hd
  linarith

/-- The lower branch condition follows by the manuscript's strict chain. -/
lemma lower_rotation_condition_of_large_r (x r : ℝ) (hx : 1 ≤ x) (hr : 53 < r)
    (h3 : 3*x < r+5-8*Real.sqrt r) :
    x*(2+2*(Real.sqrt r-1)/(1+x)) < r := by
  have hr0 : 0 < r := by positivity
  let K := Real.sqrt r
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hKs : K^2 = r := Real.sq_sqrt hr0.le
  have hK1 : 1 < K := by
    by_contra! h
    have hp : 0 ≤ (1-K)*(1+K) := mul_nonneg (by linarith) (by linarith)
    dsimp [K] at hp
    nlinarith [hKs]
  have hfirst : 2*x+2*(K-1) < (2*r+4-10*K)/3 := by
    dsimp [K]
    nlinarith
  have hsecond : (2*r+4-10*K)/3 < r := by nlinarith
  have hid : 2*x+2*(K-1)-x*(2+2*(K-1)/(1+x)) = 2*(K-1)/(1+x) := by
    field_simp [(show (0:ℝ) < 1+x by linarith).ne']
    ring
  have hstep : x*(2+2*(K-1)/(1+x)) < 2*x+2*(K-1) := by
    have hp : 0 < 2*(K-1)/(1+x) := div_pos (by linarith) (by linarith)
    linarith
  dsimp [K] at hstep
  linarith

lemma lower_rotation_lt_one (x r K : ℝ) (hr : 0 < r) (hx1 : 0 < 1+x)
    (hd : 0 < 3+2*(K-1)/(1+x))
    (h : x*(2+2*(K-1)/(1+x)) < r) :
    (1+x/r)*(2+2*(K-1)/(1+x))/(3+2*(K-1)/(1+x)) < 1 := by
  have hn : 0 < 1-(1+x/r)*(2+2*(K-1)/(1+x))/(3+2*(K-1)/(1+x)) := by
    rw [lower_rotation_sub x r K hr hx1 hd]
    exact div_pos (by linarith) (mul_pos hr hd)
  linarith

/-- Both strict two-branch rotation estimates follow at the optimal width.
Here x>0 is the physical N/A>0, r≥1 is Q≥A, and K=√r=ell/A. -/
theorem strict_rotation_of_normalized_margin (x r : ℝ) (hx : 0 < x) (hr : 1 ≤ r)
    (hm : 8*Real.sqrt r ≤ marginN x r) :
    ((x ≤ 1 → (1+x/r)*(1-x/(Real.sqrt r+2)) < 1) ∧
      (1 ≤ x → (1+x/r)*(2+2*(Real.sqrt r-1)/(1+x))/(3+2*(Real.sqrt r-1)/(1+x)) < 1)) := by
  have hr0 : 0 < r := by linarith
  have hr53 : 53 < r := fifty_three_lt_of_margin x r hx.le hr hm
  have hxt := x_mul_thetaN_lt_one x r hx.le hr0
  have h3 : 3*x < r+5-8*Real.sqrt r := by
    unfold marginN at hm
    nlinarith
  constructor
  · intro _
    exact upper_rotation_strict_of_large_r x r hx hr53
  · intro hx1
    have hcond := lower_rotation_condition_of_large_r x r hx1 hr53 h3
    have hK : 1 ≤ Real.sqrt r := by
      have h := Real.sqrt_le_sqrt hr
      simpa using h
    apply lower_rotation_lt_one x r (Real.sqrt r) hr0 (by positivity)
    · positivity
    · exact hcond

/-- The quadratic in the regression variable t in eq:regression. -/
def reg (N ell theta delta W t : ℝ) : ℝ :=
  t^2/N + delta*(1/2-t)^2/ell - 2*theta*t/ell - delta/W

/-- The manuscript's displayed minimum of reg. -/
def regMin (N ell theta delta W : ℝ) : ℝ :=
  delta*((1-4*N*theta/(ell*delta))/(4*(ell+N*delta))-1/W)

/-- The minimizing correlation parameter. -/
def regVertex (N ell theta delta : ℝ) : ℝ :=
  N*(1+theta)/(2*(ell+N*delta))

/-- Completing the square gives the displayed minimum, including its vertex. -/
theorem reg_eq_min_add_sq (N ell theta delta W t : ℝ)
    (hN : 0 < N) (hell : 0 < ell) (hW : 0 < W) (hdelta : 0 < delta)
    (hsum : delta = 1-theta) :
    reg N ell theta delta W t = regMin N ell theta delta W +
      (ell+N*delta)/(N*ell)*(t-regVertex N ell theta delta)^2 := by
  have hden : 0 < ell+N*delta := by positivity
  unfold reg regMin regVertex
  field_simp [hN.ne', hell.ne', hW.ne', hdelta.ne', hden.ne']
  rw [hsum]
  ring

lemma reg_ge_min (N ell theta delta W t : ℝ)
    (hN : 0 < N) (hell : 0 < ell) (hW : 0 < W) (hdelta : 0 < delta)
    (hsum : delta = 1-theta) :
    regMin N ell theta delta W ≤ reg N ell theta delta W t := by
  rw [reg_eq_min_add_sq N ell theta delta W t hN hell hW hdelta hsum]
  have hc : 0 ≤ (ell+N*delta)/(N*ell) := by positivity
  exact le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg _))

lemma reg_at_vertex (N ell theta delta W : ℝ)
    (hN : 0 < N) (hell : 0 < ell) (hW : 0 < W) (hdelta : 0 < delta)
    (hsum : delta = 1-theta) :
    reg N ell theta delta W (regVertex N ell theta delta) =
      regMin N ell theta delta W := by
  rw [reg_eq_min_add_sq N ell theta delta W _ hN hell hW hdelta hsum]
  ring

/-- Under the contact relation, the sign of the minimum is exactly the sign
of the negative width quadratic. -/
theorem regMin_quad_identity (A N Q ell theta delta W : ℝ)
    (hN : 0 < N) (hell : 0 < ell) (hW : 0 < W) (hdelta : 0 < delta)
    (hcontact : N*W*theta = delta*A*Q) :
    regMin N ell theta delta W =
      -delta*(4*ell^2+(4*N*delta-W)*ell+4*A*Q)/
        (4*W*ell*(ell+N*delta)) := by
  have hden : 0 < ell+N*delta := by positivity
  unfold regMin
  field_simp [hN.ne', hell.ne', hW.ne', hdelta.ne', hden.ne']
  linear_combination (-4)*hcontact

/-- In particular, the displayed regression minimum is nonnegative exactly
at widths permitted by eq:quadratic. -/
theorem regMin_nonneg_iff_quad (A N Q ell theta delta W : ℝ)
    (hN : 0 < N) (hell : 0 < ell) (hW : 0 < W) (hdelta : 0 < delta)
    (hcontact : N*W*theta = delta*A*Q) :
    0 ≤ regMin N ell theta delta W ↔
      4*ell^2+(4*N*delta-W)*ell+4*A*Q ≤ 0 := by
  have hden : 0 < ell+N*delta := by positivity
  have hD : 0 < 4*W*ell*(ell+N*delta) := by positivity
  rw [regMin_quad_identity A N Q ell theta delta W hN hell hW hdelta hcontact]
  constructor
  · intro hm
    by_contra! hq
    have hn : -delta*(4*ell^2+(4*N*delta-W)*ell+4*A*Q) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hq
    exact (not_lt_of_ge hm) (div_neg_of_neg_of_pos hn hD)
  · intro hq
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) hq) hD.le

/-! Rational counterchecks. -/

/-- Bare quadratic feasibility does not imply the full criterion. -/
theorem counterexample_missing_Q_ge_A :
    let A : ℝ := 1
    let N : ℝ := 1/100
    let Q : ℝ := 1/100
    (¬ A ≤ Q) ∧
      (8*Real.sqrt (A*Q) ≤ w A N Q-4*N*(1-theta A N Q)) ∧
      quad A N Q (1/10) < 0 := by
  dsimp
  have hs : Real.sqrt ((1:ℝ)*(1/100)) = 1/10 := by
    rw [show (1:ℝ)*(1/100) = (1/10)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs]
  norm_num [w, theta, quad]

/-- The finite-separation channel passes the new margin exactly. -/
theorem finite_separation_new_margin :
    (2:ℝ) ≤ 2048 ∧
      8*Real.sqrt ((2:ℝ)*2048) ≤ w 2 512 2048-4*512*(1-theta 2 512 2048) := by
  have hs : Real.sqrt ((2:ℝ)*2048) = 64 := by
    rw [show (2:ℝ)*2048 = 64^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs]
  norm_num [w, theta]

/-- It fails the current exact fixed-width threshold, since F(Q)<0. -/
theorem finite_separation_fails_old_exact :
    ExactBoundary.F 2 512 2048 < 0 := by
  norm_num [ExactBoundary.F, ExactBoundary.B]

theorem finite_separation_Q_lt_old_exact_T :
    (2048:ℝ) < ExactBoundary.T 2 512 := by
  by_contra! h
  have hF := (ExactBoundary.threshold_le_iff_F_nonneg 2 512 2048
    (by norm_num) (by norm_num) (by norm_num)).mp h
  have hn := finite_separation_fails_old_exact
  linarith

/-- Costa example: ell=8 has a strictly negative quadratic. -/
theorem costa_example_quad :
    quad 1 1 65 8 = -124/33 := by
  norm_num [quad, theta, w]

/-- Sato example: the exact discriminant claimed in the manuscript. -/
theorem sato_example_discriminant :
    discriminant (6/5) 1 65 = -264101504/366025 := by
  norm_num [discriminant, theta, w]

end GaussianZ.EnlargedFrontier
