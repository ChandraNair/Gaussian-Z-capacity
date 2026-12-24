import Mathlib

/-!
# Proposition 16′: joint brackets and the scalar test R6

This file isolates the exact scalar content of the general case of
Proposition 16′.  It does not assume any information-theoretic statement as
an axiom.  The final theorem takes as hypotheses the scalar outputs of
Lemma 13′ and Lemma 15′ and proves nonnegativity of the residual in (R4).

The notation follows the manuscript.  `replicaB` is (27′), and `r6` is the
negative discriminant displayed in (R6).
-/

noncomputable section

namespace GaussianZ.V11.EnlargedCapacity

/-- The refined replica quadratic `B_s(t)` in (27′). -/
def replicaB (A N w θ δ ℓ s t : ℝ) : ℝ :=
  (1 - s) * t ^ 2 / N + (δ - s) * (1 / 2 - t) ^ 2 / ℓ -
    2 * θ * t / ℓ + s / (4 * (A + N)) - δ / w

/-- The negative discriminant in the scalar test (R6). -/
def r6 (A N w θ δ ℓ s : ℝ) : ℝ :=
  (1 - s) / (N * ℓ) * (δ - s - 4 * N * θ / ℓ) +
    ((1 - s) / N + (δ - s) / ℓ) * (s / (A + N) - 4 * δ / w)

/-- Leading coefficient of `replicaB`, regarded as a quadratic in `t`. -/
def replicaQuadA (N δ ℓ s : ℝ) : ℝ := (1 - s) / N + (δ - s) / ℓ

/-- Linear coefficient of `replicaB`, regarded as a quadratic in `t`. -/
def replicaQuadB (θ δ ℓ s : ℝ) : ℝ := -(δ - s + 2 * θ) / ℓ

/-- Constant coefficient of `replicaB`, regarded as a quadratic in `t`. -/
def replicaQuadC (A N w _θ δ ℓ s : ℝ) : ℝ :=
  (δ - s) / (4 * ℓ) + s / (4 * (A + N)) - δ / w

/-- Expansion of (27′) in powers of `t`. -/
theorem replicaB_eq_quadratic (A N w θ δ ℓ s t : ℝ) :
    replicaB A N w θ δ ℓ s t =
      replicaQuadA N δ ℓ s * t ^ 2 + replicaQuadB θ δ ℓ s * t +
        replicaQuadC A N w θ δ ℓ s := by
  unfold replicaB replicaQuadA replicaQuadB replicaQuadC
  ring

/-- The displayed expression (R6) is exactly the negative discriminant of
(27′).  The only contact identity needed is `θ + δ = 1`. -/
theorem replica_neg_discriminant (A N w θ δ ℓ s : ℝ)
    (hN : N ≠ 0) (hℓ : ℓ ≠ 0) (hAN : A + N ≠ 0) (hw : w ≠ 0)
    (hθδ : θ + δ = 1) :
    4 * replicaQuadA N δ ℓ s * replicaQuadC A N w θ δ ℓ s -
        replicaQuadB θ δ ℓ s ^ 2 = r6 A N w θ δ ℓ s := by
  have hδ : δ = 1 - θ := by linarith
  subst δ
  unfold replicaQuadA replicaQuadB replicaQuadC r6
  field_simp [hN, hℓ, hAN, hw]
  ring

/-- A positive-leading-coefficient quadratic is everywhere nonnegative iff
its negative discriminant is nonnegative. -/
theorem quadratic_nonneg_iff_neg_discriminant_nonneg (a b c : ℝ)
    (ha : 0 < a) :
    (∀ t : ℝ, 0 ≤ a * t ^ 2 + b * t + c) ↔ 0 ≤ 4 * a * c - b ^ 2 := by
  have hsquare (t : ℝ) :
      4 * a * (a * t ^ 2 + b * t + c) =
        (2 * a * t + b) ^ 2 + (4 * a * c - b ^ 2) := by
    ring
  constructor
  · intro h
    let t₀ : ℝ := -b / (2 * a)
    have ht₀ : 2 * a * t₀ + b = 0 := by
      dsimp [t₀]
      field_simp [ne_of_gt ha]
      ring
    have hvalue := h t₀
    have hid := hsquare t₀
    rw [ht₀] at hid
    norm_num at hid
    have hleft : 0 ≤ 4 * a * (a * t₀ ^ 2 + b * t₀ + c) :=
      mul_nonneg (by positivity) hvalue
    linarith
  · intro hd t
    have hleft : 0 ≤ 4 * a * (a * t ^ 2 + b * t + c) := by
      rw [hsquare]
      exact add_nonneg (sq_nonneg _) hd
    have h4a : 0 < 4 * a := by positivity
    by_contra! hneg
    have hproduct : 4 * a * (a * t ^ 2 + b * t + c) < 0 :=
      mul_neg_of_pos_of_neg h4a hneg
    linarith

/-- **General scalar test R6.**  Under the stated positivity and contact
hypotheses, `B_s(t) ≥ 0` for every real `t` exactly when (R6) is nonnegative. -/
theorem replicaB_nonneg_iff_r6_nonneg (A N w θ δ ℓ s : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hw : 0 < w) (hℓ : 0 < ℓ)
    (hδ : δ < 1) (hsδ : s ≤ δ) (hθδ : θ + δ = 1) :
    (∀ t : ℝ, 0 ≤ replicaB A N w θ δ ℓ s t) ↔ 0 ≤ r6 A N w θ δ ℓ s := by
  have h1s : 0 < 1 - s := by linarith
  have hδs : 0 ≤ δ - s := by linarith
  have ha : 0 < replicaQuadA N δ ℓ s := by
    unfold replicaQuadA
    exact add_pos_of_pos_of_nonneg (div_pos h1s hN) (div_nonneg hδs hℓ.le)
  simp_rw [replicaB_eq_quadratic]
  rw [quadratic_nonneg_iff_neg_discriminant_nonneg _ _ _ ha]
  rw [replica_neg_discriminant A N w θ δ ℓ s hN.ne' hℓ.ne'
    (by positivity : A + N ≠ 0) hw.ne' hθδ]

/-- The exact completing-the-square identity behind (R6). -/
theorem four_mul_quadA_mul_replicaB (A N w θ δ ℓ s t : ℝ)
    (hN : N ≠ 0) (hℓ : ℓ ≠ 0) (hAN : A + N ≠ 0) (hw : w ≠ 0)
    (hθδ : θ + δ = 1) :
    4 * replicaQuadA N δ ℓ s * replicaB A N w θ δ ℓ s t =
      (2 * replicaQuadA N δ ℓ s * t + replicaQuadB θ δ ℓ s) ^ 2 +
        r6 A N w θ δ ℓ s := by
  rw [replicaB_eq_quadratic]
  have hid := replica_neg_discriminant A N w θ δ ℓ s hN hℓ hAN hw hθδ
  linear_combination hid

/-- The residual on the right side of (R4), before multiplication by `θ`.
Here `DY` and `DT` are the two averaged component divergences. -/
def r4Residual (β DY DT IY IT IL DL : ℝ) : ℝ :=
  DY - β * DT + β * IT - IY - (β - 1) * (IL - DL)

/-- The divergence bracket in (R5). -/
def rotationBracket (θ s DY DT : ℝ) : ℝ := θ * DY - (1 + s) * DT

/-- The information bracket in (R5). -/
def informationBracket (θ δ s DT IY IT IL DL : ℝ) : ℝ :=
  s * DT + IT - θ * IY - δ * (IL - DL)

/-- Multiplying (R4) by `θ` gives exactly the sum of the two brackets in
(R5).  In particular, the auxiliary `s * DT` terms cancel. -/
theorem theta_mul_r4Residual (β θ δ s DY DT IY IT IL DL : ℝ)
    (hβθ : β * θ = 1) (hθδ : θ + δ = 1) :
    θ * r4Residual β DY DT IY IT IL DL =
      rotationBracket θ s DY DT +
        informationBracket θ δ s DT IY IT IL DL := by
  unfold r4Residual rotationBracket informationBracket
  linear_combination (IT - DT - (IL - DL)) * hβθ + (IL - DL) * hθδ

/-- Lemma 15′'s conclusion (H), written as `θ DY - DT ≥ s DT`, makes the
first bracket in (R5) nonnegative. -/
theorem rotationBracket_nonneg_of_H (θ s DY DT : ℝ)
    (hH : s * DT ≤ θ * DY - DT) : 0 ≤ rotationBracket θ s DY DT := by
  unfold rotationBracket
  linarith

/-- The positive-replica branch of Lemma 13′ makes the second bracket in
(R5) nonnegative whenever its quadratic lower bound is nonnegative. -/
theorem informationBracket_nonneg_of_replica_bound
    (A N w θ δ ℓ s DT IY IT IL DL E t : ℝ) (hE : 0 ≤ E)
    (hB : 0 ≤ replicaB A N w θ δ ℓ s t)
    (hbound : E * replicaB A N w θ δ ℓ s t / 2 ≤
      informationBracket θ δ s DT IY IT IL DL) :
    0 ≤ informationBracket θ δ s DT IY IT IL DL := by
  have hlower : 0 ≤ E * replicaB A N w θ δ ℓ s t / 2 :=
    div_nonneg (mul_nonneg hE hB) (by norm_num)
  exact hlower.trans hbound

/-- Joint bracket argument: nonnegativity of both brackets in (R5) implies
nonnegativity of the original residual in (R4). -/
theorem r4Residual_nonneg_of_brackets (β θ δ s DY DT IY IT IL DL : ℝ)
    (hθ : 0 < θ) (hβθ : β * θ = 1) (hθδ : θ + δ = 1)
    (hrot : 0 ≤ rotationBracket θ s DY DT)
    (hinfo : 0 ≤ informationBracket θ δ s DT IY IT IL DL) :
    0 ≤ r4Residual β DY DT IY IT IL DL := by
  have hscaled : 0 ≤ θ * r4Residual β DY DT IY IT IL DL := by
    rw [theta_mul_r4Residual β θ δ s DY DT IY IT IL DL hβθ hθδ]
    exact add_nonneg hrot hinfo
  by_contra! hneg
  have hproduct : θ * r4Residual β DY DT IY IT IL DL < 0 :=
    mul_neg_of_pos_of_neg hθ hneg
  linarith

/-- **General Proposition 16′ scalar assembly.**  The scalar outputs of
Lemmas 13′ and 15′, together with (R6), imply nonnegativity of the (R4)
residual.  No specialization to Case 1 or Case 2 is made. -/
theorem r4Residual_nonneg_of_H_of_r6
    (A N w β θ δ ℓ s DY DT IY IT IL DL E t : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hw : 0 < w) (hℓ : 0 < ℓ)
    (hθ : 0 < θ) (hδ : δ < 1) (hsδ : s ≤ δ)
    (hθδ : θ + δ = 1) (hβθ : β * θ = 1)
    (hH : s * DT ≤ θ * DY - DT) (hE : 0 ≤ E) (hR6 : 0 ≤ r6 A N w θ δ ℓ s)
    (hbound : E * replicaB A N w θ δ ℓ s t / 2 ≤
      informationBracket θ δ s DT IY IT IL DL) :
    0 ≤ r4Residual β DY DT IY IT IL DL := by
  have hBall : ∀ u : ℝ, 0 ≤ replicaB A N w θ δ ℓ s u :=
    (replicaB_nonneg_iff_r6_nonneg A N w θ δ ℓ s
      hA hN hw hℓ hδ hsδ hθδ).mpr hR6
  have hB : 0 ≤ replicaB A N w θ δ ℓ s t := hBall t
  have hinfo := informationBracket_nonneg_of_replica_bound
    A N w θ δ ℓ s DT IY IT IL DL E t hE hB hbound
  exact r4Residual_nonneg_of_brackets β θ δ s DY DT IY IT IL DL hθ hβθ hθδ
    (rotationBracket_nonneg_of_H θ s DY DT hH) hinfo

#print axioms quadratic_nonneg_iff_neg_discriminant_nonneg
#print axioms replica_neg_discriminant
#print axioms replicaB_nonneg_iff_r6_nonneg
#print axioms theta_mul_r4Residual
#print axioms r4Residual_nonneg_of_brackets
#print axioms r4Residual_nonneg_of_H_of_r6

end GaussianZ.V11.EnlargedCapacity
