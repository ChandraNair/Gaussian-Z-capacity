import Mathlib

/-!
# Proposition 16′, Case 2

This file verifies the scalar part of Case 2 of the scalar test (R6), including
(R7), for the choices `ell = 4*A*Q/(Q-3*(A+N))` and `s = 4*N/(Q+N)`.
All variables are real.  The power estimate is proved without differentiation:
after `y = sqrt (1+x)`, it becomes a polynomial inequality on `1 ≤ y ≤ sqrt(8/3)`.
-/

noncomputable section

namespace GaussianZ.EnlargedCapacity.Case2

/-- The contact weight reciprocal from Subsection 1.1.3. -/
def theta (A N Q : ℝ) : ℝ := A*Q/((A+N)*(Q+N))

/-- The complementary contact weight. -/
def delta (A N Q : ℝ) : ℝ := 1-theta A N Q

/-- The width selected in Case 2. -/
def ell (A N Q : ℝ) : ℝ := 4*A*Q/(Q-3*(A+N))

/-- The replica-information parameter selected in Case 2. -/
def s (_A N Q : ℝ) : ℝ := 4*N/(Q+N)

/-- The quadratic in Lemma 13′. -/
def B (A N w θ δ ℓ s t : ℝ) : ℝ :=
  (1-s)*t^2/N + (δ-s)*(1/2-t)^2/ℓ - 2*θ*t/ℓ + s/(4*(A+N)) - δ/w

/-- The ordinary discriminant of `B`, after collecting its coefficients. -/
def disc (A N w θ δ ℓ s : ℝ) : ℝ :=
  ((δ-s+2*θ)/ℓ)^2 -
    4*((1-s)/N+(δ-s)/ℓ)*((δ-s)/(4*ℓ)+s/(4*(A+N))-δ/w)

/-- The right side of the displayed negative-discriminant identity (R6). -/
def R6 (A N w θ δ ℓ s : ℝ) : ℝ :=
  (1-s)/(N*ℓ)*(δ-s-4*N*θ/ℓ) +
    ((1-s)/N+(δ-s)/ℓ)*(s/(A+N)-4*δ/w)

/-- A quadratic upper bound for the `5/2` power on the Case 2 range. -/
theorem rpow_five_halves_le_quadratic {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 5/3) :
    (1+x)^(5/2 : ℝ) ≤ 1+(5/2)*x+(93/40)*x^2 := by
  let y := Real.sqrt (1+x)
  have hx1 : 0 ≤ 1+x := by linarith
  have hy : y^2 = 1+x := Real.sq_sqrt hx1
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy1 : 1 ≤ y := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1+x by linarith)
    simpa [y] using h
  have hy2 : y^2 ≤ 8/3 := by rw [hy]; linarith
  have hcubic : 40*y^3 ≤ (320/3)*y := by
    have h := mul_nonneg (show 0 ≤ 40*y by positivity) (sub_nonneg.mpr hy2)
    nlinarith
  have hquad : 0 ≤ 13*y^2-(122/3)*y+33 := by
    nlinarith [sq_nonneg (39*y-61)]
  have hfactor : 40*y^3 ≤ 13*y^2+66*y+33 := by
    nlinarith
  have hp : 0 ≤ (y-1)^2*(13*y^2+66*y+33-40*y^3) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hfactor)
  have hpow : (1+x)^(5/2 : ℝ) = y^5 := by
    calc
      (1+x)^(5/2 : ℝ) = (1+x)^(2 : ℝ)*(1+x)^(1/2 : ℝ) := by
        rw [← Real.rpow_add (by positivity : 0 < 1+x)]
        congr 1
        norm_num
      _ = (1+x)^2*y := by rw [Real.rpow_two, ← Real.sqrt_eq_rpow]
      _ = y^5 := by rw [← hy]; ring
  rw [← sub_nonneg, hpow]
  have hid : 1+(5/2)*x+(93/40)*x^2-y^5 =
      (y-1)^2*(13*y^2+66*y+33-40*y^3)/40 := by
    have hxy : x = y^2-1 := by linarith
    rw [hxy]
    ring
  rw [hid]
  exact div_nonneg hp (by norm_num)

/-- The rational factor estimate behind (R7). -/
theorem rpow_five_halves_mul_sub_one_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 5/3) :
    (8/51+(1/18)*(1-3*x/5))*((1+x)^(5/2 : ℝ)-1) ≤ x := by
  let D : ℝ := 8/51+(1/18)*(1-3*x/5)
  have hD : 0 < D := by
    have : 0 ≤ 1-3*x/5 := by linarith
    dsimp [D]
    positivity
  have hlin : D*(5/2+(93/40)*x) ≤ 1 := by
    have h1 : 3*x-5 ≤ 0 := by linarith
    have h2 : 1581*x-5740 ≤ 0 := by linarith
    have hp := mul_nonneg_of_nonpos_of_nonpos h1 h2
    dsimp [D]
    nlinarith
  have hpow := rpow_five_halves_le_quadratic hx hx'
  have hstep : (1+x)^(5/2 : ℝ)-1 ≤ (5/2)*x+(93/40)*x^2 := by
    linarith
  calc
    D*((1+x)^(5/2 : ℝ)-1) ≤ D*((5/2)*x+(93/40)*x^2) :=
      mul_le_mul_of_nonneg_left hstep hD.le
    _ = x*(D*(5/2+(93/40)*x)) := by ring
    _ ≤ x*1 := mul_le_mul_of_nonneg_left hlin hx
    _ = x := mul_one x

/-- `R6` is exactly the negative discriminant when `θ+δ=1`. -/
theorem R6_eq_neg_disc (A N w θ δ ℓ s : ℝ) (hN : N ≠ 0) (hθδ : θ+δ = 1) :
    R6 A N w θ δ ℓ s = -disc A N w θ δ ℓ s := by
  have hθ : θ = 1-δ := by linarith
  unfold R6 disc
  rw [hθ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring_nf
  simp [hN]

/-- Nonnegativity of a quadratic from a nonpositive discriminant. -/
theorem quadratic_nonneg_of_disc_nonpos {a b c : ℝ} (ha : 0 < a)
    (hd : b^2-4*a*c ≤ 0) (t : ℝ) : 0 ≤ a*t^2+b*t+c := by
  have hs := sq_nonneg (2*a*t+b)
  have hid : 4*a*(a*t^2+b*t+c) = (2*a*t+b)^2-(b^2-4*a*c) := by ring
  have hp : 0 ≤ 4*a*(a*t^2+b*t+c) := by rw [hid]; linarith
  by_contra hn
  have hneg : a*t^2+b*t+c < 0 := lt_of_not_ge hn
  have : 4*a*(a*t^2+b*t+c) < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
  linarith

/-- The quadratic `B` is nonnegative whenever its leading coefficient is positive
and the scalar expression (R6) is nonnegative. -/
theorem B_nonneg_of_R6_nonneg (A N w θ δ ℓ s t : ℝ)
    (hN : N ≠ 0) (hθδ : θ+δ = 1) (ha : 0 < (1-s)/N+(δ-s)/ℓ)
    (hR : 0 ≤ R6 A N w θ δ ℓ s) : 0 ≤ B A N w θ δ ℓ s t := by
  let a : ℝ := (1-s)/N+(δ-s)/ℓ
  let b : ℝ := -(δ-s+2*θ)/ℓ
  let c : ℝ := (δ-s)/(4*ℓ)+s/(4*(A+N))-δ/w
  have hB : B A N w θ δ ℓ s t = a*t^2+b*t+c := by
    unfold B
    dsimp [a,b,c]
    ring
  have hd : b^2-4*a*c ≤ 0 := by
    have h := R6_eq_neg_disc A N w θ δ ℓ s hN hθδ
    have hb : b^2 = ((δ-s+2*θ)/ℓ)^2 := by dsimp [b]; ring
    rw [hb]
    dsimp [a,c]
    unfold disc at h
    linarith
  rw [hB]
  exact quadratic_nonneg_of_disc_nonpos ha hd t

/-- Exact rational formula for the complementary contact weight. -/
theorem delta_eq (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    delta A N Q = N*(A+N+Q)/((A+N)*(Q+N)) := by
  have hS : 0 < A+N := by positivity
  have hQN : 0 < Q+N := by positivity
  unfold delta theta
  field_simp [hS.ne', hQN.ne']
  ring

theorem theta_pos (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    0 < theta A N Q := by
  have hS : 0 < A+N := by positivity
  have hQN : 0 < Q+N := by positivity
  unfold theta
  positivity

theorem theta_add_delta (A N Q : ℝ) : theta A N Q+delta A N Q = 1 := by
  unfold delta
  ring

/-- The Case 2 denominator is positive under the second power bound. -/
theorem denominator_pos (A N Q : ℝ) (hA : 0 < A) (_hN : 0 < N)
    (hQ : 54*A+3*N ≤ Q) : 0 < Q-3*(A+N) := by
  linarith

/-- The selected width is strictly larger than `4*A`. -/
theorem four_mul_lt_ell (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N)
    (hQ : 54*A+3*N ≤ Q) : 4*A < ell A N Q := by
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity : 0 < 54*A+3*N) hQ
  have hD : 0 < Q-3*(A+N) := denominator_pos A N Q hA hN hQ
  have hS : 0 < A+N := by positivity
  unfold ell
  rw [lt_div_iff₀ hD]
  nlinarith [mul_pos hA hS]

/-- The first displayed cancellation in Case 2. -/
theorem s_div_eq_four_delta_div_w (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N)
    (hQ : 0 < Q) :
    s A N Q/(A+N) = 4*delta A N Q/(A+N+Q) := by
  have hS : 0 < A+N := by positivity
  have hQN : 0 < Q+N := by positivity
  have hw : 0 < A+N+Q := by positivity
  rw [delta_eq A N Q hA hN hQ]
  unfold s
  field_simp [hS.ne', hQN.ne', hw.ne']

/-- The second displayed cancellation in Case 2. -/
theorem delta_sub_s_eq (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N)
    (hQ : 54*A+3*N ≤ Q) :
    delta A N Q-s A N Q = 4*N*theta A N Q/ell A N Q := by
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity : 0 < 54*A+3*N) hQ
  have hS : 0 < A+N := by positivity
  have hQN : 0 < Q+N := by positivity
  have hD : 0 < Q-3*(A+N) := denominator_pos A N Q hA hN hQ
  unfold delta theta s ell
  field_simp [hA.ne', hQ0.ne', hS.ne', hQN.ne', hD.ne']
  ring

/-- Both factors in (R6) vanish for the Case 2 parameters. -/
theorem case2_R6_zero (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N)
    (hQ : 54*A+3*N ≤ Q) :
    R6 A N (A+N+Q) (theta A N Q) (delta A N Q) (ell A N Q) (s A N Q) = 0 := by
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity : 0 < 54*A+3*N) hQ
  rw [R6, delta_sub_s_eq A N Q hA hN hQ,
    s_div_eq_four_delta_div_w A N Q hA hN hQ0]
  ring

/-- The normalized upper bound for `(2*ell+3*A)/Q` used in (R7). -/
theorem normalized_width_le (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N)
    (hQ : 54*A+3*N ≤ Q) :
    (2*ell A N Q+3*A)/Q ≤ 8/51+(1/18)*(1-3*(5*N/Q)/5) := by
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity : 0 < 54*A+3*N) hQ
  have hD : 0 < Q-3*(A+N) := denominator_pos A N Q hA hN hQ
  have hD51 : 51*A ≤ Q-3*(A+N) := by linarith
  have heq : (2*ell A N Q+3*A)/Q = 8*A/(Q-3*(A+N))+3*A/Q := by
    unfold ell
    field_simp [hQ0.ne', hD.ne']
    ring
  have h1 : 8*A/(Q-3*(A+N)) ≤ 8/51 := by
    rw [div_le_div_iff₀ hD (by norm_num : (0 : ℝ) < 51)]
    nlinarith
  have h2 : 54*A/Q ≤ 1-3*N/Q := by
    have he : 1-3*N/Q = (Q-3*N)/Q := by field_simp [hQ0.ne']
    rw [he]
    exact (div_le_div_iff_of_pos_right hQ0).2 (by linarith)
  have h2' : 3*A/Q ≤ (1/18)*(1-3*(5*N/Q)/5) := by
    calc
      3*A/Q = (1/18)*(54*A/Q) := by ring
      _ ≤ (1/18)*(1-3*N/Q) := by gcongr
      _ = (1/18)*(1-3*(5*N/Q)/5) := by ring
  rw [heq]
  linarith

/-- The displayed inequality (R7) for the Case 2 width. -/
theorem case2_R7 (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N)
    (hQ : 54*A+3*N ≤ Q) :
    (1+5*N/(2*ell A N Q+3*A))^(2/5 : ℝ) ≥ 1+5*N/Q := by
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity : 0 < 54*A+3*N) hQ
  have hℓ4 : 4*A < ell A N Q := four_mul_lt_ell A N Q hA hN hQ
  have hℓ : 0 < ell A N Q := by linarith
  have hE : 0 < 2*ell A N Q+3*A := by positivity
  let x : ℝ := 5*N/Q
  let D : ℝ := 8/51+(1/18)*(1-3*x/5)
  let R : ℝ := (2*ell A N Q+3*A)/Q
  let u : ℝ := 5*N/(2*ell A N Q+3*A)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ 5/3 := by
    dsimp [x]
    apply (div_le_iff₀ hQ0).2
    nlinarith
  have hD : 0 < D := by
    have hnon : 0 ≤ 1-3*x/5 := by linarith
    dsimp [D]
    positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hRD : R ≤ D := by
    dsimp [R,D,x]
    exact normalized_width_le A N Q hA hN hQ
  have hRu : R*u = x := by
    dsimp [R,u,x]
    field_simp [hQ0.ne', hE.ne']
  have hcore : D*((1+x)^(5/2 : ℝ)-1) ≤ x := by
    dsimp [D]
    exact rpow_five_halves_mul_sub_one_le hx hx'
  have hDprod : D*((1+x)^(5/2 : ℝ)-1) ≤ D*u := by
    calc
      D*((1+x)^(5/2 : ℝ)-1) ≤ x := hcore
      _ = R*u := hRu.symm
      _ ≤ D*u := mul_le_mul_of_nonneg_right hRD hu
  have hcancel : (1+x)^(5/2 : ℝ)-1 ≤ u :=
    le_of_mul_le_mul_left hDprod hD
  have hpow : (1+x)^(5/2 : ℝ) ≤ 1+u := by linarith
  have hroot : 1+x ≤ (1+u)^(2/5 : ℝ) := by
    calc
      1+x = (1+x)^(1 : ℝ) := by rw [Real.rpow_one]
      _ = (1+x)^((5/2)*(2/5) : ℝ) := by norm_num
      _ = ((1+x)^(5/2 : ℝ))^(2/5 : ℝ) :=
        Real.rpow_mul (by positivity : 0 ≤ 1+x) _ _
      _ ≤ (1+u)^(2/5 : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by positivity : 0 ≤ 1+x) _) hpow
          (by norm_num)
  dsimp [x,u] at hroot
  exact hroot

/-- In Case 2, (R7) is exactly hypothesis (H). -/
theorem case2_H (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N)
    (hQ : 54*A+3*N ≤ Q) :
    (1+5*N/(2*ell A N Q+3*A))^(2/5 : ℝ) ≥
      (1+s A N Q)*(1+N/Q) := by
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity : 0 < 54*A+3*N) hQ
  have hQN : 0 < Q+N := by positivity
  have hid : (1+s A N Q)*(1+N/Q) = 1+5*N/Q := by
    unfold s
    field_simp [hQ0.ne', hQN.ne']
    ring
  rw [hid]
  exact case2_R7 A N Q hA hN hQ

theorem zero_lt_s (A N Q : ℝ) (hN : 0 < N) (hQ : 0 < Q) :
    0 < s A N Q := by
  unfold s
  positivity

/-- The strict form of `s ≤ δ` for the Case 2 parameters. -/
theorem s_lt_delta (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N)
    (hQ : 54*A+3*N ≤ Q) : s A N Q < delta A N Q := by
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity : 0 < 54*A+3*N) hQ
  have hθ : 0 < theta A N Q := theta_pos A N Q hA hN hQ0
  have hℓ4 : 4*A < ell A N Q := four_mul_lt_ell A N Q hA hN hQ
  have hℓ : 0 < ell A N Q := by linarith
  have hd : 0 < delta A N Q-s A N Q := by
    rw [delta_sub_s_eq A N Q hA hN hQ]
    positivity
  linarith

theorem delta_lt_one (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    delta A N Q < 1 := by
  have hθ := theta_pos A N Q hA hN hQ
  unfold delta
  linarith

/-- The Case 2 parameters make the quadratic in Lemma 13′ nonnegative for
all real `t`. -/
theorem case2_B_nonneg (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N)
    (hQ : 54*A+3*N ≤ Q) (t : ℝ) :
    0 ≤ B A N (A+N+Q) (theta A N Q) (delta A N Q) (ell A N Q) (s A N Q) t := by
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity : 0 < 54*A+3*N) hQ
  have hℓ4 : 4*A < ell A N Q := four_mul_lt_ell A N Q hA hN hQ
  have hℓ : 0 < ell A N Q := by linarith
  have hsδ : s A N Q < delta A N Q := s_lt_delta A N Q hA hN hQ
  have hδ1 : delta A N Q < 1 := delta_lt_one A N Q hA hN hQ0
  have ha : 0 < (1-s A N Q)/N+(delta A N Q-s A N Q)/ell A N Q := by
    have h1 : 0 < 1-s A N Q := by linarith
    have h2 : 0 < delta A N Q-s A N Q := by linarith
    positivity
  apply B_nonneg_of_R6_nonneg A N (A+N+Q) (theta A N Q) (delta A N Q)
    (ell A N Q) (s A N Q) t hN.ne' (theta_add_delta A N Q) ha
  rw [case2_R6_zero A N Q hA hN hQ]

/-- Complete scalar verification of Proposition 16′, Case 2. -/
theorem case2_scalar_test (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N)
    (hQ : 54*A+3*N ≤ Q) :
    0 < Q-3*(A+N) ∧
    4*A < ell A N Q ∧
    0 < s A N Q ∧
    s A N Q < delta A N Q ∧
    R6 A N (A+N+Q) (theta A N Q) (delta A N Q) (ell A N Q) (s A N Q) = 0 ∧
    (∀ t : ℝ, 0 ≤ B A N (A+N+Q) (theta A N Q) (delta A N Q)
      (ell A N Q) (s A N Q) t) ∧
    (1+5*N/(2*ell A N Q+3*A))^(2/5 : ℝ) ≥
      (1+s A N Q)*(1+N/Q) := by
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity : 0 < 54*A+3*N) hQ
  exact ⟨denominator_pos A N Q hA hN hQ,
    four_mul_lt_ell A N Q hA hN hQ,
    zero_lt_s A N Q hN hQ0,
    s_lt_delta A N Q hA hN hQ,
    case2_R6_zero A N Q hA hN hQ,
    case2_B_nonneg A N Q hA hN hQ,
    case2_H A N Q hA hN hQ⟩

#print axioms GaussianZ.EnlargedCapacity.Case2.case2_R7
#print axioms GaussianZ.EnlargedCapacity.Case2.case2_B_nonneg
#print axioms GaussianZ.EnlargedCapacity.Case2.case2_scalar_test

end GaussianZ.EnlargedCapacity.Case2
