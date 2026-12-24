import Mathlib

/-!
# Proposition 16′: Case 1 scalar test

This file verifies the real-arithmetic part of Case 1 of the scalar test (R6),
for `Q ≥ 28A+5N`, `ℓ = (11A+N)/2`, and `s = 3N/(Q+N)`.
It also verifies the fractional-power rotation gate (H) for this choice.
No information-theoretic statement is assumed here.
-/

noncomputable section

namespace GaussianZ.Proposition16Prime.Case1

/-- The sum variance in the manuscript. -/
def w (A N Q : ℝ) : ℝ := A + N + Q

/-- The contact coefficient in the manuscript. -/
def theta (A N Q : ℝ) : ℝ := A*Q/((A+N)*(Q+N))

/-- The complementary contact coefficient. -/
def delta (A N Q : ℝ) : ℝ := 1 - theta A N Q

/-- The width selected in Case 1. -/
def ell (A N : ℝ) : ℝ := (11*A+N)/2

/-- The replica parameter selected in Case 1. -/
def s (_A N Q : ℝ) : ℝ := 3*N/(Q+N)

/-- The quadratic `B_s(t)` in Lemma 13′. -/
def B (A N Q ℓ s t : ℝ) : ℝ :=
  (1-s)/N*t^2 + (delta A N Q-s)*(1/2-t)^2/ℓ -
    2*theta A N Q*t/ℓ + s/(4*(A+N)) - delta A N Q/w A N Q

/-- The displayed negative discriminant (R6). -/
def R6 (A N Q ℓ s : ℝ) : ℝ :=
  (1-s)/(N*ℓ)*(delta A N Q-s-4*N*theta A N Q/ℓ) +
    ((1-s)/N+(delta A N Q-s)/ℓ) *
      (s/(A+N)-4*delta A N Q/w A N Q)

/-- The rotation gate (H), with the two sides written in the opposite
order so that the conclusion is an upper bound on the contact factor. -/
def H (A N Q ℓ s : ℝ) : Prop :=
  (1+s)*(1+N/Q) ≤ (1+5*N/(2*ℓ+3*A))^(2/5 : ℝ)

lemma w_pos (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    0 < w A N Q := by
  unfold w
  positivity

lemma theta_pos (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    0 < theta A N Q := by
  unfold theta
  positivity

lemma delta_eq (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    delta A N Q = N*w A N Q/((A+N)*(Q+N)) := by
  have hAN : A+N ≠ 0 := by positivity
  have hQN : Q+N ≠ 0 := by positivity
  unfold delta theta w
  field_simp
  ring

lemma theta_add_delta (A N Q : ℝ) : theta A N Q + delta A N Q = 1 := by
  unfold delta
  ring

lemma ell_gt_four (A N : ℝ) (hA : 0 < A) (hN : 0 < N) :
    4*A < ell A N := by
  unfold ell
  linarith

lemma ell_pos (A N : ℝ) (hA : 0 < A) (hN : 0 < N) : 0 < ell A N := by
  have h := ell_gt_four A N hA hN
  linarith

lemma s_pos (A N Q : ℝ) (hN : 0 < N) (hQ : 0 < Q) : 0 < s A N Q := by
  unfold s
  positivity

/-- A polynomial certificate for the fractional-power estimate used in
Case 1.  Raising both nonnegative sides to the fifth power reduces the claim
to a polynomial with manifestly nonnegative coefficients. -/
lemma rpow_two_fifths_ge_ratio (x : ℝ) (hx : 0 ≤ x) :
    (10+7*x)/(10+3*x) ≤ (1+x)^(2/5 : ℝ) := by
  have hbase : 0 ≤ 1+x := by linarith
  have hden : 0 < 10+3*x := by positivity
  have hratio : 0 ≤ (10+7*x)/(10+3*x) := by positivity
  have hpoly : (10+7*x)^5 ≤ (1+x)^2*(10+3*x)^5 := by
    have hid : (1+x)^2*(10+3*x)^5 - (10+7*x)^5 =
        x^3*(243*x^4+4536*x^3+18536*x^2+28000*x+14000) := by ring
    have hnonneg : 0 ≤ x^3*(243*x^4+4536*x^3+18536*x^2+28000*x+14000) := by
      positivity
    linarith
  have hpoweq : ((1+x)^(2/5 : ℝ))^5 = (1+x)^2 := by
    rw [← Real.rpow_mul_natCast hbase]
    norm_num [Real.rpow_natCast]
  apply (pow_le_pow_iff_left₀ hratio (Real.rpow_nonneg hbase _)
    (by norm_num : 5 ≠ 0)).mp
  rw [hpoweq, div_pow]
  exact (div_le_iff₀ (pow_pos hden 5)).2 (by nlinarith [hpoly])

/-- The power line implies the two simpler lower bounds used repeatedly in
Case 1. -/
lemma power_line_consequences (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N)
    (hline : 28*A+5*N ≤ Q) :
    2*(A+N) < Q ∧ 2*N < Q := by
  constructor <;> linarith

lemma s_le_delta (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (hline : 28*A+5*N ≤ Q) : s A N Q ≤ delta A N Q := by
  have hAN : 0 < A+N := by positivity
  have hQN : 0 < Q+N := by positivity
  have hline' : 2*(A+N) < Q := (power_line_consequences A N Q hA hN hline).1
  rw [s, delta_eq A N Q hA hN hQ]
  apply (div_le_div_iff₀ hQN (mul_pos hAN hQN)).2
  have hfactor : 0 ≤ N*(Q+N)*(Q-2*(A+N)) := by
    exact mul_nonneg (mul_nonneg hN.le hQN.le) (by linarith)
  unfold w
  nlinarith

/-- Case 1 satisfies the rotation gate (H). -/
lemma rotation_gate (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (hline : 28*A+5*N ≤ Q) : H A N Q (ell A N) (s A N Q) := by
  have hD : 0 < 14*A+N := by positivity
  have hD₀ : 0 < 28*A+5*N := by positivity
  have hQN : 0 < Q+N := by positivity
  let x : ℝ := 5*N/(14*A+N)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hr := rpow_two_fifths_ge_ratio x hx
  have hxden : 10+3*x ≠ 0 := by positivity
  have hratio : (10+7*x)/(10+3*x) = 1+4*N/(28*A+5*N) := by
    dsimp [x]
    field_simp [hD.ne', hD₀.ne', hxden]
    ring
  have hell : 2*ell A N+3*A = 14*A+N := by
    unfold ell
    ring
  rw [H, hell]
  have hr' : 1+4*N/(28*A+5*N) ≤ (1+5*N/(14*A+N))^(2/5 : ℝ) := by
    rw [← hratio]
    exact hr
  have hfrac : 4*N/Q ≤ 4*N/(28*A+5*N) := by
    apply (div_le_div_iff₀ hQ hD₀).2
    nlinarith [mul_le_mul_of_nonneg_left hline (show 0 ≤ 4*N by positivity)]
  have hsidentity : (1+s A N Q)*(1+N/Q) = 1+4*N/Q := by
    unfold s
    field_simp [hQ.ne', hQN.ne']
    ring
  rw [hsidentity]
  linarith

/-- The exact completed-square identity behind the scalar discriminant test. -/
lemma completed_square (A N Q ℓ s t : ℝ)
    (hN : N ≠ 0) (hℓ : ℓ ≠ 0) (hAN : A+N ≠ 0)
    (hw : w A N Q ≠ 0) :
    let a := (1-s)/N+(delta A N Q-s)/ℓ
    let b := -(delta A N Q-s+2*theta A N Q)/ℓ
    4*a*B A N Q ℓ s t = (2*a*t+b)^2 + R6 A N Q ℓ s := by
  dsimp
  unfold B R6 delta theta w at *
  field_simp [hN, hℓ, hAN, hw]
  ring

/-- Positive leading coefficient and nonnegative (R6) imply `B_s(t) ≥ 0`
for every real `t`. -/
lemma B_nonneg_of_R6_nonneg (A N Q ℓ s : ℝ)
    (hN : 0 < N) (hℓ : 0 < ℓ) (hAN : 0 < A+N) (hw : 0 < w A N Q)
    (hδ : delta A N Q < 1) (hsδ : s ≤ delta A N Q) (hR : 0 ≤ R6 A N Q ℓ s) :
    ∀ t : ℝ, 0 ≤ B A N Q ℓ s t := by
  have h1s : 0 < 1-s := by
    have hθ : theta A N Q = 1-delta A N Q := by unfold delta; ring
    linarith
  have hds : 0 ≤ delta A N Q-s := by linarith
  let a := (1-s)/N+(delta A N Q-s)/ℓ
  let b := -(delta A N Q-s+2*theta A N Q)/ℓ
  have ha : 0 < a := by
    dsimp [a]
    positivity
  intro t
  have hid := completed_square A N Q ℓ s t hN.ne' hℓ.ne' hAN.ne' hw.ne'
  dsimp only at hid
  change 4*a*B A N Q ℓ s t = (2*a*t+b)^2 + R6 A N Q ℓ s at hid
  have hsquare : 0 ≤ (2*a*t+b)^2 := sq_nonneg _
  nlinarith

end GaussianZ.Proposition16Prime.Case1

namespace GaussianZ.Proposition16Prime.Case1

/-- The part of the scaled (R6) quotient which is affine in `Q`. -/
def residual (A N Q : ℝ) : ℝ :=
  Q*(1-4*A/ell A N)-2*(A+N)-ell A N

/-- The positive lower bound for the scaled (R6) quotient. -/
def quotientFloor (A N : ℝ) : ℝ :=
  residual A N (28*A+5*N)-N^2/(A+N)

lemma quotientFloor_eq (A N : ℝ) (hA : 0 < A) (hN : 0 < N) :
    quotientFloor A N =
      (3*A^3+19*A^2*N-A*N^2+3*N^3)/(2*(A+N)*(11*A+N)) := by
  have hAN : A+N ≠ 0 := by positivity
  have h11 : 11*A+N ≠ 0 := by positivity
  unfold quotientFloor residual ell
  field_simp [hAN, h11]
  ring

lemma quotient_numerator_pos (A N : ℝ) (hA : 0 < A) (hN : 0 < N) :
    0 < 3*A^3+19*A^2*N-A*N^2+3*N^3 := by
  rcases le_total N A with hNA | hAN
  · have hprod : 0 ≤ A*(A-N)*(A+N) := by positivity
    have hrest : 0 < 2*A^3+19*A^2*N+3*N^3 := by positivity
    nlinarith
  · have hprod : 0 ≤ N^2*(N-A) := by positivity
    have hrest : 0 < 3*A^3+19*A^2*N+2*N^3 := by positivity
    nlinarith

lemma quotientFloor_pos (A N : ℝ) (hA : 0 < A) (hN : 0 < N) :
    0 < quotientFloor A N := by
  rw [quotientFloor_eq A N hA hN]
  exact div_pos (quotient_numerator_pos A N hA hN) (by positivity)

lemma residual_mono (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N)
    (hline : 28*A+5*N ≤ Q) :
    residual A N (28*A+5*N) ≤ residual A N Q := by
  have hℓ : 0 < ell A N := ell_pos A N hA hN
  have h4 : 4*A < ell A N := ell_gt_four A N hA hN
  have hcoef : 0 < 1-4*A/ell A N := by
    have : 4*A/ell A N < 1 := (div_lt_one hℓ).2 h4
    linarith
  have hmul := mul_le_mul_of_nonneg_right hline hcoef.le
  unfold residual
  nlinarith

/-- Exact substitution of Case 1 into (R6), multiplied by the positive
factor `ℓ(A+N)(Q+N)^2` from the manuscript. -/
lemma scaled_R6_eq (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    ell A N*(A+N)*(Q+N)^2*R6 A N Q (ell A N) (s A N Q) =
      (Q-2*N)*residual A N Q-N^2*(Q-2*(A+N))/(A+N) := by
  have hAN : A+N ≠ 0 := by positivity
  have hQN : Q+N ≠ 0 := by positivity
  have hw : w A N Q ≠ 0 := (w_pos A N Q hA hN hQ).ne'
  have h11 : (11*A+N)/2 ≠ 0 := by positivity
  unfold R6 residual s delta theta w ell
  field_simp [hN.ne', hAN, hQN, hw, h11]
  ring

/-- The same scaled expression, written as `Q-2N` times the quotient used
in the manuscript's positivity argument. -/
lemma scaled_R6_eq_mul_quotient (A N Q : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hQ2N : 0 < Q-2*N) :
    ell A N*(A+N)*(Q+N)^2*R6 A N Q (ell A N) (s A N Q) =
      (Q-2*N)*(residual A N Q-(N^2/(A+N))*
        ((Q-2*(A+N))/(Q-2*N))) := by
  rw [scaled_R6_eq A N Q hA hN hQ]
  have hAN : A+N ≠ 0 := by positivity
  field_simp [hAN, hQ2N.ne']

lemma scaled_R6_pos (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (hline : 28*A+5*N ≤ Q) :
    0 < ell A N*(A+N)*(Q+N)^2*R6 A N Q (ell A N) (s A N Q) := by
  have hQ2N : 0 < Q-2*N := by
    have h := (power_line_consequences A N Q hA hN hline).2
    linarith
  have hr : 0 ≤ N^2/(A+N) := by positivity
  have hz : (Q-2*(A+N))/(Q-2*N) ≤ 1 := by
    apply (div_le_one hQ2N).2
    linarith
  have hrz : (N^2/(A+N))*((Q-2*(A+N))/(Q-2*N)) ≤ N^2/(A+N) := by
    simpa using mul_le_mul_of_nonneg_left hz hr
  have hres := residual_mono A N Q hA hN hline
  have hfloor := quotientFloor_pos A N hA hN
  have hquot : 0 < residual A N Q-(N^2/(A+N))*
      ((Q-2*(A+N))/(Q-2*N)) := by
    unfold quotientFloor at hfloor
    linarith
  rw [scaled_R6_eq_mul_quotient A N Q hA hN hQ hQ2N]
  exact mul_pos hQ2N hquot

/-- Strict positivity of the displayed scalar test (R6) in Case 1. -/
theorem case1_R6_pos (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (hline : 28*A+5*N ≤ Q) :
    0 < R6 A N Q (ell A N) (s A N Q) := by
  have hscaled := scaled_R6_pos A N Q hA hN hQ hline
  have hscale : 0 < ell A N*(A+N)*(Q+N)^2 := by
    have hℓ := ell_pos A N hA hN
    positivity
  exact (mul_pos_iff_of_pos_left hscale).1 hscaled

/-- Consequently the refined replica quadratic is globally nonnegative at
the Case 1 parameters. -/
theorem case1_B_nonneg (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (hline : 28*A+5*N ≤ Q) :
    ∀ t : ℝ, 0 ≤ B A N Q (ell A N) (s A N Q) t := by
  have hℓ := ell_pos A N hA hN
  have hθ := theta_pos A N Q hA hN hQ
  have hδ : delta A N Q < 1 := by
    unfold delta
    linarith
  exact B_nonneg_of_R6_nonneg A N Q (ell A N) (s A N Q) hN hℓ
    (by positivity) (w_pos A N Q hA hN hQ) hδ
    (s_le_delta A N Q hA hN hQ hline) (case1_R6_pos A N Q hA hN hQ hline).le

/-- Complete real-arithmetic certificate for Proposition 16′, Case 1:
width feasibility, parameter feasibility, the rotation gate (H), strict
positivity of (R6), and global nonnegativity of `B_s`. -/
theorem case1_scalar_test (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (hline : 28*A+5*N ≤ Q) :
    A ≤ ell A N ∧ 0 ≤ s A N Q ∧ s A N Q ≤ delta A N Q ∧
      H A N Q (ell A N) (s A N Q) ∧
      0 < R6 A N Q (ell A N) (s A N Q) ∧
      ∀ t : ℝ, 0 ≤ B A N Q (ell A N) (s A N Q) t := by
  have h4 := ell_gt_four A N hA hN
  exact ⟨by linarith, (s_pos A N Q hN hQ).le,
    s_le_delta A N Q hA hN hQ hline,
    rotation_gate A N Q hA hN hQ hline,
    case1_R6_pos A N Q hA hN hQ hline,
    case1_B_nonneg A N Q hA hN hQ hline⟩

/-- The coefficient supplied by Lemma 15′, written with a positive
reciprocal so that (H) can be applied directly. -/
def rotationCoefficient (A N ℓ : ℝ) : ℝ :=
  (A/(A+N))/(1+5*N/(2*ℓ+3*A))^(2/5 : ℝ)

lemma rotationCoefficient_eq_neg_rpow (A N ℓ : ℝ)
    (hbase : 0 ≤ 1+5*N/(2*ℓ+3*A)) :
    rotationCoefficient A N ℓ =
      (A/(A+N))*(1+5*N/(2*ℓ+3*A))^(-(2/5) : ℝ) := by
  unfold rotationCoefficient
  rw [Real.rpow_neg hbase]
  ring

/-- The gate (H) is exactly the coefficient comparison needed to transfer
the arbitrary-width rotation estimate to the first bracket of (R5). -/
lemma coefficient_gate_of_H (A N Q ℓ s : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hℓ : 0 < ℓ)
    (hH : H A N Q ℓ s) :
    (1+s)*rotationCoefficient A N ℓ ≤ theta A N Q := by
  have hAN : 0 < A+N := by positivity
  have hb : 0 < 1+N/Q := by positivity
  have hden : 0 < 2*ℓ+3*A := by positivity
  have hbase : 0 < 1+5*N/(2*ℓ+3*A) := by positivity
  have hr : 0 < (1+5*N/(2*ℓ+3*A))^(2/5 : ℝ) :=
    Real.rpow_pos_of_pos hbase _
  have hk : 0 ≤ A/(A+N) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hH hk
  have htheta : A/(A+N)/(1+N/Q) = theta A N Q := by
    have hQN : Q+N ≠ 0 := by positivity
    unfold theta
    field_simp [hA.ne', hAN.ne', hQ.ne', hQN]
  change (1+s)*((A/(A+N))/(1+5*N/(2*ℓ+3*A))^(2/5 : ℝ)) ≤ theta A N Q
  rw [show (1+s)*((A/(A+N))/(1+5*N/(2*ℓ+3*A))^(2/5 : ℝ)) =
      ((1+s)*(A/(A+N)))/(1+5*N/(2*ℓ+3*A))^(2/5 : ℝ) by ring]
  rw [← htheta]
  apply (div_le_div_iff₀ hr hb).2
  nlinarith

/-- The transfer step from an arbitrary-width rotation estimate to the
first bracket in (R5).  Here `c` is the rotation coefficient, so the
component estimate has the form `D_T ≤ c D_Y`. -/
lemma first_bracket_of_rotation_transfer {θ s c DY DT : ℝ}
    (hs : 0 ≤ s) (hDY : 0 ≤ DY)
    (hc : (1+s)*c ≤ θ) (hDT : DT ≤ c*DY) :
    0 ≤ θ*DY-(1+s)*DT := by
  have hs1 : 0 ≤ 1+s := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hDT hs1
  have h₂ := mul_le_mul_of_nonneg_right hc hDY
  nlinarith

/-- Case 1 therefore makes the rotation bracket in (R5) nonnegative
whenever Lemma 15′ supplies its component estimate. -/
theorem case1_first_bracket (A N Q DY DT : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (hline : 28*A+5*N ≤ Q) (hDY : 0 ≤ DY)
    (hDT : DT ≤ rotationCoefficient A N (ell A N)*DY) :
    0 ≤ theta A N Q*DY-(1+s A N Q)*DT := by
  have hs := (s_pos A N Q hN hQ).le
  exact first_bracket_of_rotation_transfer hs hDY
    (coefficient_gate_of_H A N Q (ell A N) (s A N Q) hA hN hQ
      (ell_pos A N hA hN) (rotation_gate A N Q hA hN hQ hline)) hDT

/-- The second and first brackets in (R5) add to the scaled version of the
original local comparison. -/
lemma joint_bracket_nonneg {θ δ s DY DT IT IY IL DL : ℝ}
    (hrot : 0 ≤ θ*DY-(1+s)*DT)
    (hinfo : 0 ≤ s*DT+IT-θ*IY-δ*(IL-DL)) :
    0 ≤ θ*DY-DT+IT-θ*IY-δ*(IL-DL) := by
  linarith

/-- Exact multiplication of (R4) by `θ`.  The two displayed terms on the
right are precisely the rotation and information brackets in (R5). -/
lemma scale_R4 {β θ δ s DY DT IT IY IL DL : ℝ}
    (hβ : θ*β = 1) (hδ : δ = θ*(β-1)) :
    θ*((DY-β*DT)+(β*IT-IY-(β-1)*(IL-DL))) =
      (θ*DY-(1+s)*DT)+(s*DT+IT-θ*IY-δ*(IL-DL)) := by
  calc
    θ*((DY-β*DT)+(β*IT-IY-(β-1)*(IL-DL))) =
        θ*DY-(θ*β)*DT+(θ*β)*IT-θ*IY-θ*(β-1)*(IL-DL) := by ring
    _ = (θ*DY-(1+s)*DT)+(s*DT+IT-θ*IY-δ*(IL-DL)) := by
      rw [hβ, hδ]
      ring

/-- Thus the two nonnegative brackets give a nonnegative `θ`-scaled (R4). -/
lemma scaled_R4_nonneg {β θ δ s DY DT IT IY IL DL : ℝ}
    (hβ : θ*β = 1) (hδ : δ = θ*(β-1))
    (hrot : 0 ≤ θ*DY-(1+s)*DT)
    (hinfo : 0 ≤ s*DT+IT-θ*IY-δ*(IL-DL)) :
    0 ≤ θ*((DY-β*DT)+(β*IT-IY-(β-1)*(IL-DL))) := by
  rw [scale_R4 hβ hδ]
  exact add_nonneg hrot hinfo

#print axioms GaussianZ.Proposition16Prime.Case1.scaled_R4_nonneg
#print axioms GaussianZ.Proposition16Prime.Case1.case1_first_bracket
#print axioms GaussianZ.Proposition16Prime.Case1.rpow_two_fifths_ge_ratio
#print axioms GaussianZ.Proposition16Prime.Case1.rotation_gate
#print axioms GaussianZ.Proposition16Prime.Case1.case1_R6_pos
#print axioms GaussianZ.Proposition16Prime.Case1.case1_B_nonneg
#print axioms GaussianZ.Proposition16Prime.Case1.case1_scalar_test

end GaussianZ.Proposition16Prime.Case1
