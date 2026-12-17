import Mathlib

/-!
# Exact scalar contact feasibility

This standalone module contains only real algebra and calculus for the frozen
extension's contact conditions. It proves the corrected discriminant
`B^2 - 64*A*Q`, the positive-root fixed-`ell` threshold and its scalar OU
consequences. It deliberately has no coding model, capacity region, Fano
interface, or weighted-support conclusion: those require separate physical
arguments. All logarithms are natural and all scalars are real.

Source: `gaussian_z_extensions.tex`, Sections 2--3. The proof text was
reviewed against the compiled declarations; no root interface is imported.
-/

noncomputable section

namespace GaussianZ.ContactAlgebra

def contactWidth (A N Q : ℝ) : ℝ := A + N + Q

/-- The contact weight `β = (A+N)/A * (1+N/Q)`, written with one denominator. -/
def degradedContactWeight (A N Q : ℝ) : ℝ := (A + N) * (Q + N) / (A * Q)

/-- The inverse contact weight. -/
def contactTheta (A N Q : ℝ) : ℝ := (degradedContactWeight A N Q)⁻¹

/-- The coefficient of `ell` after clearing the intermediate comparison. -/
def contactLinearCoeff (A N Q : ℝ) : ℝ :=
  4 * N * (1 - contactTheta A N Q) - contactWidth A N Q

/-- The corrected discriminant of the exact intermediate quadratic. -/
def contactDiscriminant (A N Q : ℝ) : ℝ :=
  (contactLinearCoeff A N Q)^2 - 64 * A * Q

/-- The exact quadratic obtained from the exact intermediate comparison. -/
def contactQuadratic (A N Q ell : ℝ) : ℝ :=
  4 * ell^2 + contactLinearCoeff A N Q * ell + 4 * A * Q

/-- The generalized intermediate condition, exactly as written in the source. -/
def GeneralizedIntermediate (A N Q ell : ℝ) : Prop :=
  4 * (N / ell) * (ell * (1 - contactTheta A N Q)^2 +
      contactWidth A N Q * contactTheta A N Q) ≤
    (1 - contactTheta A N Q) * (contactWidth A N Q - 4 * ell)

/-- The same condition after multiplying by the positive number `ell`. -/
def ClearedIntermediate (A N Q ell : ℝ) : Prop :=
  4 * N * (ell * (1 - contactTheta A N Q)^2 +
      contactWidth A N Q * contactTheta A N Q) ≤
    ell * (1 - contactTheta A N Q) * (contactWidth A N Q - 4 * ell)

lemma degradedContactWeight_eq_source {A N Q : ℝ} (hA : A ≠ 0) (hQ : Q ≠ 0) :
    degradedContactWeight A N Q = (A + N) / A * (1 + N / Q) := by
  unfold degradedContactWeight
  field_simp

/-- Adapter to the traditional contact-weight formula used by the shared rate API. -/
theorem degradedContactWeight_traditional {a P₂ v : ℝ}
    (ha : a ≠ 0) (hP₂ : P₂ ≠ 0) (hA : 1 + v ≠ 0) :
    degradedContactWeight (1 + v) (1 / a^2 - 1) (P₂ / a^2) =
      (1 + a^2 * v) * (P₂ + 1 - a^2) / (a^2 * (1 + v) * P₂) := by
  unfold degradedContactWeight
  field_simp
  ring

lemma contactWidth_eq (A N Q : ℝ) : contactWidth A N Q = A + N + Q := rfl

lemma contact_pos_identities {A N Q : ℝ} (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    0 < degradedContactWeight A N Q ∧ degradedContactWeight A N Q - 1 =
      N * contactWidth A N Q / (A * Q) := by
  have hβ : degradedContactWeight A N Q = (A + N) * (Q + N) / (A * Q) := rfl
  have hden : 0 < A * Q := mul_pos hA hQ
  have hnum : 0 < (A + N) * (Q + N) := mul_pos (by positivity) (by positivity)
  constructor
  · rw [hβ]
    exact div_pos hnum hden
  · rw [hβ]
    unfold contactWidth
    field_simp
    ring

lemma contactTheta_eq {A N Q : ℝ} (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    contactTheta A N Q = A * Q / ((A + N) * (Q + N)) := by
  have hβ := (contact_pos_identities hA hN hQ).1
  rw [contactTheta, degradedContactWeight]
  have hS : A + N ≠ 0 := by positivity
  have hQN : Q + N ≠ 0 := by positivity
  have hA0 : A ≠ 0 := ne_of_gt hA
  have hQ0 : Q ≠ 0 := ne_of_gt hQ
  field_simp

lemma one_sub_contactTheta_eq {A N Q : ℝ} (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    1 - contactTheta A N Q = N * contactWidth A N Q / ((A + N) * (Q + N)) := by
  rw [contactTheta_eq hA hN hQ]
  unfold contactWidth
  field_simp
  ring

lemma contactTheta_pos {A N Q : ℝ} (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    0 < contactTheta A N Q := by
  rw [contactTheta_eq hA hN hQ]
  positivity

lemma contactTheta_lt_one {A N Q : ℝ} (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    contactTheta A N Q < 1 := by
  have h := one_sub_contactTheta_eq hA hN hQ
  have hp : 0 < N * contactWidth A N Q / ((A + N) * (Q + N)) := by
    unfold contactWidth
    positivity
  linarith

lemma contactTheta_ratio {A N Q : ℝ} (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    contactTheta A N Q / (1 - contactTheta A N Q) =
      A * Q / (N * contactWidth A N Q) := by
  rw [one_sub_contactTheta_eq hA hN hQ, contactTheta_eq hA hN hQ]
  have hS : A + N ≠ 0 := by positivity
  have hQN : Q + N ≠ 0 := by positivity
  have hW : contactWidth A N Q ≠ 0 := by unfold contactWidth; positivity
  field_simp

lemma generalizedIntermediate_iff_cleared {A N Q ell : ℝ} (hell : 0 < ell) :
    GeneralizedIntermediate A N Q ell ↔ ClearedIntermediate A N Q ell := by
  unfold GeneralizedIntermediate ClearedIntermediate
  have hell0 : ell ≠ 0 := ne_of_gt hell
  constructor <;> intro h
  · have h' := mul_le_mul_of_nonneg_left h hell.le
    rw [show ell * (4 * (N / ell) *
        (ell * (1 - contactTheta A N Q)^2 +
          contactWidth A N Q * contactTheta A N Q)) =
        4 * N * (ell * (1 - contactTheta A N Q)^2 +
          contactWidth A N Q * contactTheta A N Q) by field_simp] at h'
    simpa only [mul_assoc] using h'
  · have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hell.le)
    have heq : ell⁻¹ * (4 * N *
        (ell * (1 - contactTheta A N Q)^2 +
          contactWidth A N Q * contactTheta A N Q)) =
        4 * (N / ell) * (ell * (1 - contactTheta A N Q)^2 +
          contactWidth A N Q * contactTheta A N Q) := by
      field_simp
    rw [heq] at h'
    have heq' : ell⁻¹ * (ell * (1 - contactTheta A N Q) *
        (contactWidth A N Q - 4 * ell)) =
        (1 - contactTheta A N Q) * (contactWidth A N Q - 4 * ell) := by
      field_simp
    rw [heq'] at h'
    exact h'

lemma contact_cloud_theta_mul {A N Q : ℝ} (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    N * contactWidth A N Q * contactTheta A N Q =
      A * Q * (1 - contactTheta A N Q) := by
  rw [one_sub_contactTheta_eq hA hN hQ, contactTheta_eq hA hN hQ]
  have hS : A + N ≠ 0 := by positivity
  have hQN : Q + N ≠ 0 := by positivity
  unfold contactWidth
  field_simp

/-- Clearing the generalized comparison gives exactly the stated quadratic. -/
lemma clearedIntermediate_iff_quadratic {A N Q ell : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    ClearedIntermediate A N Q ell ↔ contactQuadratic A N Q ell ≤ 0 := by
  have hθ := contactTheta_lt_one hA hN hQ
  have hu : 0 < 1 - contactTheta A N Q := sub_pos.mpr hθ
  have hc := contact_cloud_theta_mul hA hN hQ
  have hid :
      ell * (1 - contactTheta A N Q) * (contactWidth A N Q - 4 * ell) -
          4 * N * (ell * (1 - contactTheta A N Q)^2 +
            contactWidth A N Q * contactTheta A N Q) =
        -(1 - contactTheta A N Q) * contactQuadratic A N Q ell := by
    unfold contactQuadratic contactLinearCoeff
    linear_combination -4 * hc
  unfold ClearedIntermediate
  constructor <;> intro h
  · have hr : 0 ≤ -(1 - contactTheta A N Q) * contactQuadratic A N Q ell := by
      rw [← hid]
      linarith
    have hr' : 0 ≤ (1 - contactTheta A N Q) * (-contactQuadratic A N Q ell) := by
      convert hr using 1 <;> ring
    have hn := (mul_nonneg_iff_of_pos_left hu).mp hr'
    linarith
  · have hr : 0 ≤ -(1 - contactTheta A N Q) * contactQuadratic A N Q ell := by
      have hn : 0 ≤ -contactQuadratic A N Q ell := by linarith
      have := mul_nonneg hu.le hn
      convert this using 1 <;> ring
    rw [← hid] at hr
    linarith

/-- The original source condition is equivalent to the exact quadratic for `ell > 0`. -/
theorem generalizedIntermediate_iff_quadratic {A N Q ell : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hell : 0 < ell) :
    GeneralizedIntermediate A N Q ell ↔ contactQuadratic A N Q ell ≤ 0 :=
  (generalizedIntermediate_iff_cleared hell).trans
    (clearedIntermediate_iff_quadratic hA hN hQ)

/-- The smaller real root of the corrected contact quadratic. -/
def contactLowerRoot (A N Q : ℝ) : ℝ :=
  (-contactLinearCoeff A N Q - Real.sqrt (contactDiscriminant A N Q)) / 8

/-- The larger real root of the corrected contact quadratic. -/
def contactUpperRoot (A N Q : ℝ) : ℝ :=
  (-contactLinearCoeff A N Q + Real.sqrt (contactDiscriminant A N Q)) / 8

lemma contactQuadratic_eq_factor {A N Q : ℝ}
    (hΔ : 0 ≤ contactDiscriminant A N Q) (ell : ℝ) :
    contactQuadratic A N Q ell =
      4 * (ell - contactLowerRoot A N Q) * (ell - contactUpperRoot A N Q) := by
  have hs := Real.sq_sqrt hΔ
  unfold contactQuadratic contactLowerRoot contactUpperRoot
  unfold contactDiscriminant at hs ⊢
  ring_nf at hs ⊢
  linear_combination (1 / 16 : ℝ) * hs

lemma contactLower_le_Upper (A N Q : ℝ) :
    contactLowerRoot A N Q ≤ contactUpperRoot A N Q := by
  unfold contactLowerRoot contactUpperRoot
  have := Real.sqrt_nonneg (contactDiscriminant A N Q)
  linarith

lemma contactQuadratic_nonpos_iff_roots {A N Q : ℝ}
    (hΔ : 0 ≤ contactDiscriminant A N Q) (ell : ℝ) :
    contactQuadratic A N Q ell ≤ 0 ↔
      ell ∈ Set.Icc (contactLowerRoot A N Q) (contactUpperRoot A N Q) := by
  rw [contactQuadratic_eq_factor hΔ]
  have hLU := contactLower_le_Upper A N Q
  constructor
  · intro h
    have hp : (ell - contactLowerRoot A N Q) * (ell - contactUpperRoot A N Q) ≤ 0 := by
      nlinarith
    rcases mul_nonpos_iff.mp hp with hl | hr
    · constructor <;> linarith
    · constructor <;> linarith
  · rintro ⟨hl, hu⟩
    have h1 : 0 ≤ ell - contactLowerRoot A N Q := by linarith
    have h2 : ell - contactUpperRoot A N Q ≤ 0 := by linarith
    have hm : (ell - contactLowerRoot A N Q) * (ell - contactUpperRoot A N Q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1 h2
    nlinarith

lemma contactDiscriminant_lt_sq_of_neg {A N Q : ℝ}
    (hA : 0 < A) (hQ : 0 < Q) (hB : contactLinearCoeff A N Q < 0) :
    contactDiscriminant A N Q < (contactLinearCoeff A N Q)^2 := by
  unfold contactDiscriminant
  nlinarith [mul_pos hA hQ]

lemma contactLowerRoot_pos {A N Q : ℝ}
    (hA : 0 < A) (hQ : 0 < Q) (hB : contactLinearCoeff A N Q < 0)
    (hΔ : 0 ≤ contactDiscriminant A N Q) :
    0 < contactLowerRoot A N Q := by
  have hslt : Real.sqrt (contactDiscriminant A N Q) < -contactLinearCoeff A N Q := by
    have hs := Real.sq_sqrt hΔ
    have hd := contactDiscriminant_lt_sq_of_neg hA hQ hB
    have hsn := Real.sqrt_nonneg (contactDiscriminant A N Q)
    nlinarith
  unfold contactLowerRoot
  linarith

/-- Necessity of the sign and discriminant conditions for a positive feasible `ell`. -/
lemma exists_positive_quadratic_nonpos_conditions {A N Q : ℝ}
    (hA : 0 < A) (hQ : 0 < Q)
    (h : ∃ ell : ℝ, 0 < ell ∧ contactQuadratic A N Q ell ≤ 0) :
    contactLinearCoeff A N Q < 0 ∧ 0 ≤ contactDiscriminant A N Q := by
  obtain ⟨ell, hell, hf⟩ := h
  have hB : contactLinearCoeff A N Q < 0 := by
    by_contra hn
    have hBn : 0 ≤ contactLinearCoeff A N Q := le_of_not_gt hn
    have hbe : 0 ≤ contactLinearCoeff A N Q * ell := mul_nonneg hBn hell.le
    unfold contactQuadratic at hf
    nlinarith [mul_pos hA hQ, sq_pos_of_pos hell]
  refine ⟨hB, ?_⟩
  unfold contactQuadratic at hf
  unfold contactDiscriminant
  nlinarith [sq_nonneg (ell + contactLinearCoeff A N Q / 8)]

/-- Exact positive-`ell` feasibility, including the complete admissible interval. -/
theorem contact_feasibility {A N Q : ℝ} (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    (∃ ell : ℝ, 0 < ell ∧ GeneralizedIntermediate A N Q ell) ↔
      contactLinearCoeff A N Q < 0 ∧ 0 ≤ contactDiscriminant A N Q := by
  constructor
  · rintro ⟨ell, hell, hi⟩
    apply exists_positive_quadratic_nonpos_conditions hA hQ
    exact ⟨ell, hell, (generalizedIntermediate_iff_quadratic hA hN hQ hell).mp hi⟩
  · rintro ⟨hB, hΔ⟩
    let ell := contactLowerRoot A N Q
    have hell : 0 < ell := contactLowerRoot_pos hA hQ hB hΔ
    refine ⟨ell, hell, ?_⟩
    apply (generalizedIntermediate_iff_quadratic hA hN hQ hell).mpr
    exact (contactQuadratic_nonpos_iff_roots hΔ ell).mpr
      ⟨le_rfl, contactLower_le_Upper A N Q⟩

/-- On the feasible branch, the admissible positive `ell` are precisely the root interval. -/
theorem contact_admissible_interval {A N Q ell : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hell : 0 < ell)
    (hB : contactLinearCoeff A N Q < 0) (hΔ : 0 ≤ contactDiscriminant A N Q) :
    GeneralizedIntermediate A N Q ell ↔
      ell ∈ Set.Icc (contactLowerRoot A N Q) (contactUpperRoot A N Q) :=
  (generalizedIntermediate_iff_quadratic hA hN hQ hell).trans
    (contactQuadratic_nonpos_iff_roots hΔ ell)

/-! ## The fixed `ell = 8 * A` boundary -/

/-- The linear coefficient in the fixed-`ell` boundary quadratic. -/
def fixedBoundaryB (A N : ℝ) : ℝ := 62 * A^2 + 59 * A * N + 5 * N^2

/-- The positive constant term (with its sign removed) in the boundary quadratic. -/
def fixedBoundaryC (A N : ℝ) : ℝ := 2 * (A + N) * N * (3 * N + 31 * A)

/-- The exact fixed-`ell` polynomial `S Q^2 - B Q - C`. -/
def fixedBoundaryPoly (A N Q : ℝ) : ℝ :=
  (A + N) * Q^2 - fixedBoundaryB A N * Q - fixedBoundaryC A N

/-- The discriminant of `fixedBoundaryPoly`. -/
def fixedBoundaryDisc (A N : ℝ) : ℝ :=
  (fixedBoundaryB A N)^2 + 4 * (A + N) * fixedBoundaryC A N

/-- The unique positive root of the fixed-`ell` boundary polynomial. -/
def fixedBoundary (A N : ℝ) : ℝ :=
  (fixedBoundaryB A N + Real.sqrt (fixedBoundaryDisc A N)) / (2 * (A + N))

/-- The other (negative) root of the fixed-`ell` boundary polynomial. -/
def fixedBoundaryOtherRoot (A N : ℝ) : ℝ :=
  (fixedBoundaryB A N - Real.sqrt (fixedBoundaryDisc A N)) / (2 * (A + N))

lemma fixedBoundaryB_pos {A N : ℝ} (hA : 0 < A) (hN : 0 < N) :
    0 < fixedBoundaryB A N := by
  unfold fixedBoundaryB
  positivity

lemma fixedBoundaryC_pos {A N : ℝ} (hA : 0 < A) (hN : 0 < N) :
    0 < fixedBoundaryC A N := by
  unfold fixedBoundaryC
  positivity

lemma fixedBoundaryDisc_nonneg {A N : ℝ} (hA : 0 < A) (hN : 0 < N) :
    0 ≤ fixedBoundaryDisc A N := by
  unfold fixedBoundaryDisc
  have hC := fixedBoundaryC_pos hA hN
  positivity

lemma fixedBoundaryDisc_eq_source (A N : ℝ) :
    fixedBoundaryDisc A N = (fixedBoundaryB A N)^2 +
      8 * (A + N)^2 * N * (3 * N + 31 * A) := by
  unfold fixedBoundaryDisc fixedBoundaryC
  ring

lemma fixedBoundaryDisc_gt_sq {A N : ℝ} (hA : 0 < A) (hN : 0 < N) :
    (fixedBoundaryB A N)^2 < fixedBoundaryDisc A N := by
  have hS : 0 < A + N := by positivity
  have hC := fixedBoundaryC_pos hA hN
  unfold fixedBoundaryDisc
  nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hS) hC]

lemma fixedBoundary_sqrt_gt {A N : ℝ} (hA : 0 < A) (hN : 0 < N) :
    fixedBoundaryB A N < Real.sqrt (fixedBoundaryDisc A N) := by
  have h := Real.sqrt_lt_sqrt (sq_nonneg (fixedBoundaryB A N))
    (fixedBoundaryDisc_gt_sq hA hN)
  rwa [Real.sqrt_sq (fixedBoundaryB_pos hA hN).le] at h

lemma fixedBoundary_pos {A N : ℝ} (hA : 0 < A) (hN : 0 < N) :
    0 < fixedBoundary A N := by
  have hB := fixedBoundaryB_pos hA hN
  have hs := Real.sqrt_nonneg (fixedBoundaryDisc A N)
  have hS : 0 < A + N := by positivity
  unfold fixedBoundary
  positivity

lemma fixedBoundaryOtherRoot_neg {A N : ℝ} (hA : 0 < A) (hN : 0 < N) :
    fixedBoundaryOtherRoot A N < 0 := by
  have hs := fixedBoundary_sqrt_gt hA hN
  have hS : 0 < A + N := by positivity
  unfold fixedBoundaryOtherRoot
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

lemma fixedBoundary_factor {A N : ℝ} (hA : 0 < A) (hN : 0 < N) (Q : ℝ) :
    fixedBoundaryPoly A N Q = (A + N) *
      (Q - fixedBoundary A N) * (Q - fixedBoundaryOtherRoot A N) := by
  have hD := fixedBoundaryDisc_nonneg hA hN
  have hs := Real.sq_sqrt hD
  have hS : 2 * (A + N) ≠ 0 := by positivity
  unfold fixedBoundaryPoly fixedBoundary fixedBoundaryOtherRoot
  field_simp
  unfold fixedBoundaryDisc at hs ⊢
  ring_nf at hs ⊢
  linear_combination hs

lemma fixedBoundary_root {A N : ℝ} (hA : 0 < A) (hN : 0 < N) :
    fixedBoundaryPoly A N (fixedBoundary A N) = 0 := by
  rw [fixedBoundary_factor hA hN]
  ring

/-- The upward fixed-`ell` quadratic is nonnegative exactly above its positive root. -/
theorem fixedBoundary_nonneg_iff {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    0 ≤ fixedBoundaryPoly A N Q ↔ fixedBoundary A N ≤ Q := by
  rw [fixedBoundary_factor hA hN]
  have hother := fixedBoundaryOtherRoot_neg hA hN
  have hpos : 0 < Q - fixedBoundaryOtherRoot A N := by linarith
  constructor
  · intro h
    have hS : 0 < A + N := by positivity
    have h' : 0 ≤ (A + N) *
        ((Q - fixedBoundary A N) * (Q - fixedBoundaryOtherRoot A N)) := by
      simpa only [mul_assoc] using h
    have hp := (mul_nonneg_iff_of_pos_left hS).mp h'
    have hp' : 0 ≤ (Q - fixedBoundaryOtherRoot A N) * (Q - fixedBoundary A N) := by
      simpa only [mul_comm] using hp
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hpos).mp hp')
  · intro h
    have h1 : 0 ≤ Q - fixedBoundary A N := sub_nonneg.mpr h
    exact mul_nonneg (mul_nonneg (by positivity) h1) hpos.le

theorem fixedBoundary_neg_iff {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    fixedBoundaryPoly A N Q < 0 ↔ Q < fixedBoundary A N := by
  rw [← not_le, fixedBoundary_nonneg_iff hA hN hQ, not_le]

lemma fixedBoundary_eq_zero_iff {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    fixedBoundaryPoly A N Q = 0 ↔ Q = fixedBoundary A N := by
  constructor
  · intro h
    have hle : fixedBoundary A N ≤ Q :=
      (fixedBoundary_nonneg_iff hA hN hQ).mp h.ge
    apply le_antisymm ?_ hle
    by_contra hn
    have hgt : fixedBoundary A N < Q := lt_of_not_ge hn
    have hother := fixedBoundaryOtherRoot_neg hA hN
    have hp : 0 < fixedBoundaryPoly A N Q := by
      rw [fixedBoundary_factor hA hN]
      exact mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
    linarith
  · rintro rfl
    exact fixedBoundary_root hA hN

/-- The right side minus the left side of the intermediate comparison at `ell = 8A`. -/
def fixedEightARemainder (A N Q : ℝ) : ℝ :=
  (1 - contactTheta A N Q) * (contactWidth A N Q - 32 * A) -
    4 * (N / (8 * A)) * (8 * A * (1 - contactTheta A N Q)^2 +
      contactWidth A N Q * contactTheta A N Q)

/-- The exact positive-prefactor factorization used by the fixed-`ell` theorem. -/
lemma fixedEightARemainder_factor {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    fixedEightARemainder A N Q =
      N * contactWidth A N Q / (2 * (A + N)^2 * (Q + N)^2) *
        fixedBoundaryPoly A N Q := by
  unfold fixedEightARemainder
  rw [one_sub_contactTheta_eq hA hN hQ, contactTheta_eq hA hN hQ]
  unfold fixedBoundaryPoly fixedBoundaryB fixedBoundaryC
  unfold contactWidth
  have hA0 : A ≠ 0 := ne_of_gt hA
  have hS : A + N ≠ 0 := by positivity
  have hQN : Q + N ≠ 0 := by positivity
  field_simp
  ring

lemma generalizedIntermediate_eightA_iff (A N Q : ℝ) :
    GeneralizedIntermediate A N Q (8 * A) ↔ 0 ≤ fixedEightARemainder A N Q := by
  unfold GeneralizedIntermediate
  have heq : fixedEightARemainder A N Q =
      (1 - contactTheta A N Q) * (contactWidth A N Q - 4 * (8 * A)) -
        4 * (N / (8 * A)) * (8 * A * (1 - contactTheta A N Q)^2 +
          contactWidth A N Q * contactTheta A N Q) := by
    unfold fixedEightARemainder
    ring
  rw [heq]
  exact sub_nonneg.symm

lemma fixedEightARemainder_nonneg_iff {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    0 ≤ fixedEightARemainder A N Q ↔ 0 ≤ fixedBoundaryPoly A N Q := by
  rw [fixedEightARemainder_factor hA hN hQ]
  have hp : 0 < N * contactWidth A N Q /
      (2 * (A + N)^2 * (Q + N)^2) := by
    unfold contactWidth
    positivity
  exact mul_nonneg_iff_of_pos_left hp

/-- At `ell = 8A`, the intermediate comparison holds exactly above the positive root. -/
theorem fixedEll_intermediate_iff_threshold {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    GeneralizedIntermediate A N Q (8 * A) ↔ fixedBoundary A N ≤ Q :=
  (generalizedIntermediate_eightA_iff A N Q).trans <|
    (fixedEightARemainder_nonneg_iff hA hN hQ).trans
      (fixedBoundary_nonneg_iff hA hN hQ)

lemma fixedBoundaryPoly_sixtyA (A N : ℝ) :
    fixedBoundaryPoly A N (60 * A) =
      -2 * (60 * A^3 + A^2 * N + 184 * A * N^2 + 3 * N^3) := by
  unfold fixedBoundaryPoly fixedBoundaryB fixedBoundaryC
  ring

lemma fixedBoundaryPoly_sixN (A N : ℝ) :
    fixedBoundaryPoly A N (6 * N) = -2 * A * N * (217 * A + 193 * N) := by
  unfold fixedBoundaryPoly fixedBoundaryB fixedBoundaryC
  ring

lemma fixedBoundaryPoly_simpleLine (A N : ℝ) :
    fixedBoundaryPoly A N (62 * A + 6 * N) = 16 * A * N * (31 * A + 3 * N) := by
  unfold fixedBoundaryPoly fixedBoundaryB fixedBoundaryC
  ring

theorem sixtyA_lt_fixedBoundary {A N : ℝ} (hA : 0 < A) (hN : 0 < N) :
    60 * A < fixedBoundary A N := by
  apply (fixedBoundary_neg_iff hA hN (by positivity : 0 < 60 * A)).mp
  rw [fixedBoundaryPoly_sixtyA]
  nlinarith [show 0 < 60 * A^3 + A^2 * N + 184 * A * N^2 + 3 * N^3 by positivity]

theorem sixN_lt_fixedBoundary {A N : ℝ} (hA : 0 < A) (hN : 0 < N) :
    6 * N < fixedBoundary A N := by
  apply (fixedBoundary_neg_iff hA hN (by positivity : 0 < 6 * N)).mp
  rw [fixedBoundaryPoly_sixN]
  nlinarith [show 0 < A * N * (217 * A + 193 * N) by positivity]

theorem fixedBoundary_lt_simpleLine {A N : ℝ} (hA : 0 < A) (hN : 0 < N) :
    fixedBoundary A N < 62 * A + 6 * N := by
  have hline : 0 < 62 * A + 6 * N := by positivity
  have hpos : 0 < fixedBoundaryPoly A N (62 * A + 6 * N) := by
    rw [fixedBoundaryPoly_simpleLine]
    positivity
  have hle : fixedBoundary A N ≤ 62 * A + 6 * N :=
    (fixedBoundary_nonneg_iff hA hN hline).mp hpos.le
  apply lt_of_le_of_ne hle
  intro heq
  have hr := fixedBoundary_root hA hN
  rw [heq] at hr
  linarith

/-- A finite-difference identity makes strict contact monotonicity derivative-free. -/
lemma fixedBoundaryPoly_step_neg {A N Q D : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hD : 0 < D)
    (hroot : fixedBoundaryPoly A N Q = 0) :
    fixedBoundaryPoly (A + D) N Q < 0 := by
  let P := 31 * A^2 * N + 31 * A^2 * Q + 31 * A * D * N +
    31 * A * D * Q + 62 * A * N^2 + 62 * A * N * Q +
    31 * D * N^2 + 31 * D * N * Q + 31 * N^3 + 27 * N^2 * Q
  have hid : (A + N) * fixedBoundaryPoly (A + D) N Q = -2 * D * P := by
    calc
      (A + N) * fixedBoundaryPoly (A + D) N Q =
          (A + D + N) * fixedBoundaryPoly A N Q - 2 * D * P := by
        unfold fixedBoundaryPoly fixedBoundaryB fixedBoundaryC P
        ring
      _ = -2 * D * P := by rw [hroot]; ring
  have hP : 0 < P := by
    dsimp [P]
    positivity
  have hprod : (A + N) * fixedBoundaryPoly (A + D) N Q < 0 := by
    rw [hid]
    nlinarith [mul_pos hD hP]
  by_contra hn
  have hf : 0 ≤ fixedBoundaryPoly (A + D) N Q := le_of_not_gt hn
  have hS : 0 < A + N := by positivity
  have := mul_nonneg hS.le hf
  linarith

/-- For fixed positive noise `N`, the exact positive root is strictly increasing in `A`. -/
theorem fixedBoundary_strictMonoOn (N : ℝ) (hN : 0 < N) :
    StrictMonoOn (fun A : ℝ => fixedBoundary A N) (Set.Ioi 0) := by
  intro A₁ hA₁ A₂ hA₂ hAA
  have hroot := fixedBoundary_root hA₁ hN
  have hstep := fixedBoundaryPoly_step_neg hA₁ hN
    (fixedBoundary_pos hA₁ hN) (sub_pos.mpr hAA) hroot
  have hneg : fixedBoundaryPoly A₂ N (fixedBoundary A₁ N) < 0 := by
    convert hstep using 1 <;> ring
  have hn : ¬ fixedBoundary A₂ N ≤ fixedBoundary A₁ N := by
    intro hle
    have hp := (fixedBoundary_nonneg_iff hA₂ hN (fixedBoundary_pos hA₁ hN)).mpr hle
    linarith
  exact lt_of_not_ge hn

theorem fixedBoundary_mono {A₁ A₂ N : ℝ}
    (hN : 0 < N) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hAA : A₁ ≤ A₂) :
    fixedBoundary A₁ N ≤ fixedBoundary A₂ N := by
  rcases hAA.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (fixedBoundary_strictMonoOn N hN hA₁ hA₂ hlt).le

/-- The maximum contact `S` certifies every positive contact below it. -/
theorem fixedEll_intermediate_of_top_threshold {A S N Q : ℝ}
    (hA : 0 < A) (hS : 0 < S) (hN : 0 < N) (hQ : 0 < Q)
    (hAS : A ≤ S) (htop : fixedBoundary S N ≤ Q) :
    GeneralizedIntermediate A N Q (8 * A) := by
  apply (fixedEll_intermediate_iff_threshold hA hN hQ).mpr
  exact (fixedBoundary_mono hN hA hS hAS).trans htop

/-- Conversion from normalized to traditional powers for the exact threshold. -/
theorem exact_threshold_traditional_iff {c T P₂ : ℝ} (hc : 0 < c) :
    T ≤ P₂ / c ↔ c * T ≤ P₂ := by
  simpa only [mul_comm] using (le_div_iff₀ (a := T) (b := P₂) hc)

/-- The simple line `Q ≥ 62(1+P₁)+6N` in traditional power units. -/
theorem simple_threshold_traditional_iff {c P₁ P₂ : ℝ} (hc : 0 < c) :
    62 * (1 + P₁) + 6 * (1 / c - 1) ≤ P₂ / c ↔
      6 + 56 * c + 62 * c * P₁ ≤ P₂ := by
  have heq : (62 * (1 + P₁) + 6 * (1 / c - 1)) * c =
      6 + 56 * c + 62 * c * P₁ := by
    field_simp
    ring
  constructor
  · intro h
    have h' := (le_div_iff₀ hc).mp h
    rw [heq] at h'
    exact h'
  · intro h
    apply (le_div_iff₀ hc).mpr
    rw [heq]
    exact h

/-- The strengthened simple condition is strictly weaker than the previous one. -/
theorem strengthened_threshold_strict {c P₁ : ℝ} (hc : 0 < c) (hP₁ : 0 ≤ P₁) :
    6 + 56 * c + 62 * c * P₁ < 7 + 56 * c + 63 * c * P₁ := by
  have : 0 < 1 + c * P₁ := by positivity
  linarith

/-! ## General logarithmic OU feasibility and the contact intersection -/

/-- The exact logarithmic cutoff `Kstar` from the source. -/
def contactKstar (A N Q : ℝ) : ℝ :=
  Real.log ((A + N) / A) / Real.log (1 + N / Q) - 2

/-- The OU coefficient with a general subgaussian parameter `K`. -/
def generalRotationCoefficient (A N Q K : ℝ) : ℝ :=
  degradedContactWeight A N Q * (A / (A + N)) ^ (1 + 1 / (K + 2) : ℝ)

/-- The same OU requirement after cancelling the positive cloud factor. -/
def GeneralOUCondition (A N Q K : ℝ) : Prop :=
  1 + N / Q ≤ (1 + N / A) ^ (1 / (K + 2) : ℝ)

lemma generalRotationCoefficient_eq {A N Q K : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    generalRotationCoefficient A N Q K =
      (1 + N / Q) * (A / (A + N)) ^ (1 / (K + 2) : ℝ) := by
  have hz : 0 < A / (A + N) := div_pos hA (by positivity)
  have hβz : degradedContactWeight A N Q * (A / (A + N)) = 1 + N / Q := by
    unfold degradedContactWeight
    field_simp
  unfold generalRotationCoefficient
  rw [Real.rpow_add hz, Real.rpow_one]
  calc
    degradedContactWeight A N Q *
        ((A / (A + N)) * (A / (A + N)) ^ (1 / (K + 2) : ℝ)) =
      (degradedContactWeight A N Q * (A / (A + N))) *
        (A / (A + N)) ^ (1 / (K + 2) : ℝ) := by ring
    _ = _ := by rw [hβz]

lemma generalRotationCoefficient_iff {A N Q K : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    generalRotationCoefficient A N Q K ≤ 1 ↔ GeneralOUCondition A N Q K := by
  rw [generalRotationCoefficient_eq hA hN hQ]
  have hz : 0 < A / (A + N) := div_pos hA (by positivity)
  have hu : 0 < (A / (A + N)) ^ (1 / (K + 2) : ℝ) := Real.rpow_pos_of_pos hz _
  have hbase : (A / (A + N))⁻¹ = 1 + N / A := by field_simp
  unfold GeneralOUCondition
  rw [← hbase, Real.inv_rpow hz.le]
  simpa only [one_div, mul_comm] using
    (le_div_iff₀ (a := 1 + N / Q) (b := 1)
      (c := (A / (A + N)) ^ (1 / (K + 2) : ℝ)) hu).symm

lemma generalOUCondition_log_iff {A N Q K : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hK : 0 < K + 2) :
    GeneralOUCondition A N Q K ↔
      Real.log (1 + N / Q) * (K + 2) ≤ Real.log ((A + N) / A) := by
  have hbase : 1 + N / A = (A + N) / A := by field_simp
  have hSA : 0 < (A + N) / A := by positivity
  unfold GeneralOUCondition
  rw [hbase]
  constructor
  · intro h
    have hl := Real.log_le_log (by positivity : 0 < 1 + N / Q) h
    rw [Real.log_rpow hSA] at hl
    have hl' : Real.log (1 + N / Q) ≤ Real.log ((A + N) / A) / (K + 2) := by
      convert hl using 1 <;> ring
    exact (le_div_iff₀ hK).mp hl'
  · intro h
    have hl' : Real.log (1 + N / Q) ≤ Real.log ((A + N) / A) / (K + 2) :=
      (le_div_iff₀ hK).mpr h
    have hl : Real.log (1 + N / Q) ≤
        Real.log (((A + N) / A) ^ (1 / (K + 2) : ℝ)) := by
      rw [Real.log_rpow hSA]
      convert hl' using 1 <;> ring
    exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hSA _)).mp hl

/-- For `K > -2`, the source OU condition is exactly `K ≤ Kstar`. -/
theorem generalOUCondition_iff_kstar {A N Q K : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hK : 0 < K + 2) :
    generalRotationCoefficient A N Q K ≤ 1 ↔ K ≤ contactKstar A N Q := by
  rw [generalRotationCoefficient_iff hA hN hQ]
  have hNQP : 0 < N / Q := div_pos hN hQ
  have hL : 0 < Real.log (1 + N / Q) := Real.log_pos (by linarith)
  constructor
  · intro h
    have hp := (generalOUCondition_log_iff hA hN hQ hK).mp h
    have hd : K + 2 ≤ Real.log ((A + N) / A) / Real.log (1 + N / Q) :=
      (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using hp)
    unfold contactKstar
    linarith
  · intro h
    apply (generalOUCondition_log_iff hA hN hQ hK).mpr
    have hd : K + 2 ≤ Real.log ((A + N) / A) / Real.log (1 + N / Q) := by
      unfold contactKstar at h
      linarith
    have hp := (le_div_iff₀ hL).mp hd
    simpa only [mul_comm] using hp

/-- At `ell ≤ A` the source method uses `K=1`; otherwise it uses `K=ell/A`. -/
def GeneralOUAtEll (A N Q ell : ℝ) : Prop :=
  GeneralOUCondition A N Q (max (ell / A) 1)

/-- The exact OU interval `Kstar ≥ 1`, `0 < ell ≤ A*Kstar`. -/
theorem generalOUAtEll_iff {A N Q ell : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hell : 0 < ell) :
    (generalRotationCoefficient A N Q (max (ell / A) 1) ≤ 1) ↔
      (1 ≤ contactKstar A N Q ∧ ell ≤ A * contactKstar A N Q) := by
  by_cases he : ell ≤ A
  · have he' : ell / A ≤ 1 := (div_le_one hA).mpr he
    rw [max_eq_right he', generalOUCondition_iff_kstar hA hN hQ (by norm_num)]
    constructor
    · intro hK
      refine ⟨hK, ?_⟩
      have hm := mul_le_mul_of_nonneg_left hK hA.le
      nlinarith
    · exact And.left
  · have he' : A < ell := lt_of_not_ge he
    have hr : 1 < ell / A := (one_lt_div hA).mpr he'
    rw [max_eq_left hr.le, generalOUCondition_iff_kstar hA hN hQ (by positivity)]
    constructor
    · intro h
      have hsecond : ell ≤ A * contactKstar A N Q := by
        have hh := (div_le_iff₀ hA).mp h
        nlinarith
      exact ⟨by nlinarith, hsecond⟩
    · rintro ⟨_, hsecond⟩
      apply (div_le_iff₀ hA).mpr
      nlinarith

/-- Exact joint feasibility of the corrected quadratic interval and the OU interval. -/
theorem contact_intermediate_OU_feasibility {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    (∃ ell : ℝ, 0 < ell ∧ GeneralizedIntermediate A N Q ell ∧
        generalRotationCoefficient A N Q (max (ell / A) 1) ≤ 1) ↔
      (contactLinearCoeff A N Q < 0 ∧ 0 ≤ contactDiscriminant A N Q ∧
        1 ≤ contactKstar A N Q ∧
        ∃ ell ∈ Set.Icc (contactLowerRoot A N Q) (contactUpperRoot A N Q),
          ell ≤ A * contactKstar A N Q) := by
  constructor
  · rintro ⟨ell, hell, hi, ho⟩
    have hq := (generalizedIntermediate_iff_quadratic hA hN hQ hell).mp hi
    have hcond := exists_positive_quadratic_nonpos_conditions hA hQ ⟨ell, hell, hq⟩
    have ho' := (generalOUAtEll_iff hA hN hQ hell).mp ho
    have hroots := (contactQuadratic_nonpos_iff_roots hcond.2 ell).mp hq
    exact ⟨hcond.1, hcond.2, ho'.1, ell, hroots, ho'.2⟩
  · rintro ⟨hB, hΔ, hK, ell, hroots, hellock⟩
    have hlow := contactLowerRoot_pos hA hQ hB hΔ
    have hell : 0 < ell := hlow.trans_le hroots.1
    have hq := (contactQuadratic_nonpos_iff_roots hΔ ell).mpr hroots
    refine ⟨ell, hell, (generalizedIntermediate_iff_quadratic hA hN hQ hell).mpr hq, ?_⟩
    exact (generalOUAtEll_iff hA hN hQ hell).mpr ⟨hK, hellock⟩

/-! ## The OU condition at the same fixed normalization -/

/-- The exact OU threshold after taking tenth roots at `K = 8`. -/
def fixedEllOUThreshold (A N : ℝ) : ℝ :=
  N / ((1 + N / A) ^ (1 / 10 : ℝ) - 1)

/-- The OU inequality after cancelling its positive cloud factor. -/
def FixedEllOUCondition (A N Q : ℝ) : Prop :=
  1 + N / Q ≤ (1 + N / A) ^ (1 / 10 : ℝ)

/-- The manuscript's original rotation coefficient at `K = 8`. -/
def fixedEllRotationCoefficient (A N Q : ℝ) : ℝ :=
  degradedContactWeight A N Q *
    (A / (A + N)) ^ (1 + 1 / (8 + 2 : ℝ) : ℝ)

lemma fixedEllRotationCoefficient_eq {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    fixedEllRotationCoefficient A N Q =
      (1 + N / Q) * (A / (A + N)) ^ (1 / 10 : ℝ) := by
  have hz : 0 < A / (A + N) := div_pos hA (by positivity)
  have hβz : degradedContactWeight A N Q * (A / (A + N)) = 1 + N / Q := by
    unfold degradedContactWeight
    field_simp
  unfold fixedEllRotationCoefficient
  rw [show (1 + 1 / (8 + 2 : ℝ) : ℝ) = 1 + (1 / 10 : ℝ) by norm_num,
    Real.rpow_add hz, Real.rpow_one]
  calc
    degradedContactWeight A N Q *
        ((A / (A + N)) * (A / (A + N)) ^ (1 / 10 : ℝ)) =
      (degradedContactWeight A N Q * (A / (A + N))) *
        (A / (A + N)) ^ (1 / 10 : ℝ) := by ring
    _ = _ := by rw [hβz]

/-- The normalized OU predicate is literally the source coefficient condition. -/
theorem fixedEllRotationCoefficient_iff {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    fixedEllRotationCoefficient A N Q ≤ 1 ↔ FixedEllOUCondition A N Q := by
  rw [fixedEllRotationCoefficient_eq hA hN hQ]
  have hz : 0 < A / (A + N) := div_pos hA (by positivity)
  have hu : 0 < (A / (A + N)) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hz _
  have hbase : (A / (A + N))⁻¹ = 1 + N / A := by
    field_simp
  unfold FixedEllOUCondition
  rw [← hbase, Real.inv_rpow hz.le]
  simpa only [one_div, mul_comm] using
    (le_div_iff₀ (a := 1 + N / Q) (b := 1)
      (c := (A / (A + N)) ^ (1 / 10 : ℝ)) hu).symm

lemma fixedEllOUThreshold_iff {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    fixedEllOUThreshold A N ≤ Q ↔ FixedEllOUCondition A N Q := by
  have hx : 0 < N / A := div_pos hN hA
  have hy : 1 < (1 + N / A) ^ (1 / 10 : ℝ) :=
    Real.one_lt_rpow (by linarith) (by norm_num)
  have hy1 : 0 < (1 + N / A) ^ (1 / 10 : ℝ) - 1 := sub_pos.mpr hy
  unfold fixedEllOUThreshold FixedEllOUCondition
  constructor
  · intro h
    have h' := (div_le_iff₀ hy1).mp h
    have hn : N / Q ≤ (1 + N / A) ^ (1 / 10 : ℝ) - 1 := by
      apply (div_le_iff₀ hQ).mpr
      nlinarith
    linarith
  · intro h
    have hn : N / Q ≤ (1 + N / A) ^ (1 / 10 : ℝ) - 1 := by linarith
    have h' := (div_le_iff₀ hQ).mp hn
    apply (div_le_iff₀ hy1).mpr
    nlinarith

/-- The geometric-series identity behind the rotation estimate. -/
lemma fixedEllOUThreshold_geometric {A N : ℝ} (hA : 0 < A) (hN : 0 < N) :
    let y := (1 + N / A) ^ (1 / 10 : ℝ)
    N / (y - 1) = A * ∑ j ∈ Finset.range 10, y^j := by
  intro y
  have hx : 0 < N / A := div_pos hN hA
  have hy : 1 < y := by
    dsimp [y]
    exact Real.one_lt_rpow (by linarith) (by norm_num)
  have hy1 : y - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hy)
  have hy10 : y^10 = 1 + N / A := by
    dsimp [y]
    convert Real.rpow_inv_natCast_pow (x := 1 + N / A) (n := 10)
      (by positivity) (by norm_num) using 1 <;> norm_num
  have hsum : (y - 1) * (∑ j ∈ Finset.range 10, y^j) = y^10 - 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  apply (div_eq_iff hy1).mpr
  symm
  calc
    (A * ∑ j ∈ Finset.range 10, y^j) * (y - 1) =
        A * ((y - 1) * ∑ j ∈ Finset.range 10, y^j) := by ring
    _ = A * (y^10 - 1) := by rw [hsum]
    _ = N := by
      rw [hy10]
      field_simp
      ring

lemma fixedEllOU_geometric_term {x : ℝ} (hx : 0 ≤ x) (j : ℕ) (hj : j ∈ Finset.range 10) :
    (1 + x) ^ ((j : ℝ) / 10) ≤ 1 + (j : ℝ) / 10 * x := by
  apply rpow_one_add_le_one_add_mul_self (by linarith)
  · positivity
  · have hj' : j ≤ 9 := by
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hj'' : (j : ℝ) ≤ 10 := by exact_mod_cast hj'.trans (by norm_num)
    linarith

/-- The source's explicit `10A + (9/2)N` upper bound for the exact OU threshold. -/
theorem fixedEllOUThreshold_le_simple {A N : ℝ} (hA : 0 < A) (hN : 0 < N) :
    fixedEllOUThreshold A N ≤ 10 * A + (9 / 2 : ℝ) * N := by
  let x := N / A
  let y := (1 + x) ^ (1 / 10 : ℝ)
  have hx : 0 < x := div_pos hN hA
  have hy : 1 < y := by
    dsimp [y]
    exact Real.one_lt_rpow (by linarith) (by norm_num)
  have hy1 : 0 < y - 1 := sub_pos.mpr hy
  have hterm (j : ℕ) : y^j = (1 + x) ^ ((j : ℝ) / 10) := by
    calc
      y^j = y ^ (j : ℝ) := (Real.rpow_natCast y j).symm
      _ = (1 + x) ^ ((1 / 10 : ℝ) * (j : ℝ)) := by
        dsimp [y]
        exact (Real.rpow_mul (by positivity) (1 / 10 : ℝ) (j : ℝ)).symm
      _ = (1 + x) ^ ((j : ℝ) / 10) := by
        rw [show (1 / 10 : ℝ) * (j : ℝ) = (j : ℝ) / 10 by ring]
  have hsum : (∑ j ∈ Finset.range 10, y^j) ≤ 10 + (9 / 2 : ℝ) * x := by
    calc
      (∑ j ∈ Finset.range 10, y^j) =
          ∑ j ∈ Finset.range 10, (1 + x) ^ ((j : ℝ) / 10) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hterm j
      _ ≤ ∑ j ∈ Finset.range 10, (1 + (j : ℝ) / 10 * x) := by
        apply Finset.sum_le_sum
        intro j hj
        exact fixedEllOU_geometric_term hx.le j hj
      _ = 10 + (9 / 2 : ℝ) * x := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
        ring
  unfold fixedEllOUThreshold
  change N / (y - 1) ≤ 10 * A + (9 / 2 : ℝ) * N
  rw [show N / (y - 1) = A * ∑ j ∈ Finset.range 10, y^j from
    fixedEllOUThreshold_geometric hA hN]
  calc
    A * (∑ j ∈ Finset.range 10, y^j) ≤ A * (10 + (9 / 2 : ℝ) * x) :=
      mul_le_mul_of_nonneg_left hsum hA.le
    _ = 10 * A + (9 / 2 : ℝ) * N := by
      dsimp [x]
      field_simp

/-- The intermediate root strictly dominates the exact OU root. -/
theorem fixedEllOUThreshold_lt_fixedBoundary {A N : ℝ} (hA : 0 < A) (hN : 0 < N) :
    fixedEllOUThreshold A N < fixedBoundary A N := by
  have h60 := sixtyA_lt_fixedBoundary hA hN
  have h6 := sixN_lt_fixedBoundary hA hN
  have hline : 10 * A + (9 / 2 : ℝ) * N ≤ max (60 * A) (6 * N) := by
    rcases le_total N (10 * A) with h | h
    · apply le_trans ?_ (le_max_left _ _)
      nlinarith
    · apply le_trans ?_ (le_max_right _ _)
      nlinarith
  have hm : max (60 * A) (6 * N) < fixedBoundary A N := max_lt h60 h6
  exact (fixedEllOUThreshold_le_simple hA hN).trans_lt (hline.trans_lt hm)

/-- The exact intermediate threshold also certifies the OU requirement at `ell = 8A`. -/
theorem fixedEll_ou_of_threshold {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hT : fixedBoundary A N ≤ Q) :
    FixedEllOUCondition A N Q := by
  apply (fixedEllOUThreshold_iff hA hN hQ).mp
  exact (fixedEllOUThreshold_lt_fixedBoundary hA hN).le.trans hT

/-- Both separate fixed-`ell` source conditions are certified by the same positive root. -/
theorem fixedEll_certificate {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    fixedBoundary A N ≤ Q ↔
      GeneralizedIntermediate A N Q (8 * A) ∧ FixedEllOUCondition A N Q := by
  constructor
  · intro h
    exact ⟨(fixedEll_intermediate_iff_threshold hA hN hQ).mpr h,
      fixedEll_ou_of_threshold hA hN hQ h⟩
  · exact fun h => (fixedEll_intermediate_iff_threshold hA hN hQ).mp h.1

/-- The simple line suffices for both fixed-`ell` comparisons. -/
theorem fixedEll_certificate_of_simpleLine {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (h : 62 * A + 6 * N ≤ Q) :
    GeneralizedIntermediate A N Q (8 * A) ∧ FixedEllOUCondition A N Q :=
  (fixedEll_certificate hA hN hQ).mp
    ((fixedBoundary_lt_simpleLine hA hN).le.trans h)

end GaussianZ.ContactAlgebra

#print axioms GaussianZ.ContactAlgebra.contact_feasibility
#print axioms GaussianZ.ContactAlgebra.contact_admissible_interval
#print axioms GaussianZ.ContactAlgebra.fixedEll_intermediate_iff_threshold
#print axioms GaussianZ.ContactAlgebra.fixedBoundary_strictMonoOn
#print axioms GaussianZ.ContactAlgebra.fixedEll_intermediate_of_top_threshold
#print axioms GaussianZ.ContactAlgebra.simple_threshold_traditional_iff
#print axioms GaussianZ.ContactAlgebra.contact_intermediate_OU_feasibility
#print axioms GaussianZ.ContactAlgebra.fixedEllOUThreshold_lt_fixedBoundary
#print axioms GaussianZ.ContactAlgebra.fixedEll_certificate
#print axioms GaussianZ.ContactAlgebra.fixedEll_certificate_of_simpleLine
