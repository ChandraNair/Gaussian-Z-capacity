import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Numerical parameters in the Gaussian-Z proof

This file verifies the real-algebraic steps in Parts 2 and 3 of
`Gaussian-Z-divergence-and-rotation.tex` (2026-12-04).
It does not assume or formalize the probabilistic inequalities in those parts.

The rotation estimate is obtained by an elementary tenth-power estimate,
using the stated (stronger) channel condition directly, rather than by the
intermediate concavity bound in the manuscript.
-/

namespace GaussianZ.V11.Parameters

theorem threshold_C (P₁ P₂ a N₂ C : ℝ)
    (ha : a ≤ P₁ + 1) (hP₂ : 63 * (P₁ + 1) + 7 * N₂ ≤ P₂)
    (hC : C = a + N₂ + P₂) :
    64 * a + 8 * N₂ ≤ C := by
  linarith

/-- Algebra for the residual quadratic coefficient in Part 2. -/
theorem posterior_quadratic_identity (θ α r u₀ v : ℝ)
    (hθ : θ < 1)
    (hu₀ : u₀ = (r - θ) / (1 - θ))
    (hv : v = u₀ - α * r ^ 2 / (1 - θ)) :
    v - u₀ ^ 2 =
      (-(1 + α * (1 - θ)) * r ^ 2 + (1 + θ) * r - θ) / (1 - θ) ^ 2 := by
  rw [hv, hu₀]
  field_simp [ne_of_gt (sub_pos.mpr hθ)]
  ring

/-- The two coefficients in the posterior exponent interpolate exactly. -/
theorem posterior_interpolation_identities (θ α r u₀ v : ℝ)
    (hθ : θ < 1)
    (hu₀ : u₀ = (r - θ) / (1 - θ))
    (hv : v = u₀ - α * r ^ 2 / (1 - θ)) :
    θ + (1 - θ) * u₀ = r ∧
      θ + (1 - θ) * v = r - α * r ^ 2 := by
  constructor
  · rw [hu₀]
    field_simp [ne_of_gt (sub_pos.mpr hθ)]
    ring
  · rw [hv, hu₀]
    field_simp [ne_of_gt (sub_pos.mpr hθ)]
    ring

/-- Positivity of the two coefficients needed in Part 2's finiteness argument. -/
theorem posterior_exponents_positive (θ α r u₀ v : ℝ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hα : 0 ≤ α)
    (hr : r = (1 + θ) / (2 * (1 + α * (1 - θ))))
    (hu₀ : u₀ = (r - θ) / (1 - θ))
    (hv : v = u₀ - α * r ^ 2 / (1 - θ))
    (hq : 0 < v - u₀ ^ 2) :
    0 < r ∧ 0 < r - α * r ^ 2 := by
  have hθ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hv₀ : 0 < v := by nlinarith [sq_nonneg u₀]
  constructor
  · rw [hr]
    positivity
  · rw [← (posterior_interpolation_identities θ α r u₀ v hθ₁ hu₀ hv).2]
    positivity

/-- The stated choice of interpolation parameter yields the manuscript's
closed form for the residual quadratic coefficient. -/
theorem posterior_optimal_coefficient (θ α r u₀ v : ℝ)
    (hθ : θ < 1) (hα : 0 ≤ α)
    (hr : r = (1 + θ) / (2 * (1 + α * (1 - θ))))
    (hu₀ : u₀ = (r - θ) / (1 - θ))
    (hv : v = u₀ - α * r ^ 2 / (1 - θ)) :
    v - u₀ ^ 2 =
      (1 - 4 * α * θ / (1 - θ)) / (4 * (1 + α * (1 - θ))) := by
  rw [posterior_quadratic_identity θ α r u₀ v hθ hu₀ hv, hr]
  have h₁ : 0 < 1 - θ := sub_pos.mpr hθ
  have h₂ : 0 < 1 + α * (1 - θ) := by positivity
  field_simp [ne_of_gt h₁, ne_of_gt h₂]
  ring

/-- This is the analytic-parameter consequence of the lower bound
β ≥ 1 + N₂/a on the channel weight. Here θ = 1/β and α = N₂/(8a). -/
theorem posterior_theta_alpha_bound (a N₂ β : ℝ)
    (ha : 0 < a) (hN₂ : 0 < N₂)
    (hβ : 1 + N₂ / a ≤ β) :
    (N₂ / (8 * a)) * (1 / β) / (1 - 1 / β) ≤ 1 / 8 := by
  have hβ₁ : 1 < β := lt_of_lt_of_le (by linarith [div_pos hN₂ ha]) hβ
  have hβ₀ : 0 < β := by linarith
  have hθ : 1 / β < (1 : ℝ) := by
    apply (div_lt_iff₀ hβ₀).2
    simpa using hβ₁
  have hβₘ : 0 < β - 1 := sub_pos.mpr hβ₁
  have hcross : N₂ ≤ a * (β - 1) := by
    have h : N₂ / a ≤ β - 1 := by linarith
    have h' := (div_le_iff₀ ha).mp h
    nlinarith
  calc
    (N₂ / (8 * a)) * (1 / β) / (1 - 1 / β) =
        N₂ / (8 * a * (β - 1)) := by
          field_simp [ne_of_gt ha, ne_of_gt hβ₀, ne_of_gt hβₘ,
            ne_of_gt (sub_pos.mpr hθ)]
    _ ≤ 1 / 8 := by
      apply (div_le_div_iff₀ (by positivity : 0 < 8 * a * (β - 1))
        (by norm_num : (0 : ℝ) < 8)).2
      nlinarith

theorem posterior_coefficient_lower_bound (θ α : ℝ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hα : 0 ≤ α)
    (h : α * θ / (1 - θ) ≤ 1 / 8) :
    1 / (8 * (1 + α)) ≤
      (1 - 4 * α * θ / (1 - θ)) / (4 * (1 + α * (1 - θ))) := by
  have h₁ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have h₂ : 0 < 1 + α * (1 - θ) := by positivity
  have h₃ : 0 < 1 + α := by positivity
  have hnum : (1 : ℝ) / 2 ≤ 1 - 4 * α * θ / (1 - θ) := by
    rw [show 4 * α * θ / (1 - θ) = 4 * (α * θ / (1 - θ)) by ring]
    linarith
  calc
    1 / (8 * (1 + α)) = (1 / 2) / (4 * (1 + α)) := by
      field_simp [ne_of_gt h₃]
      ring
    _ ≤ (1 / 2) / (4 * (1 + α * (1 - θ))) := by
      apply (div_le_div_iff₀ (by positivity : 0 < 4 * (1 + α))
        (by positivity : 0 < 4 * (1 + α * (1 - θ)))).2
      nlinarith [mul_nonneg hα hθ₀]
    _ ≤ (1 - 4 * α * θ / (1 - θ)) / (4 * (1 + α * (1 - θ))) :=
      div_le_div_of_nonneg_right hnum (by positivity)

/-- The interpolation coefficient is positive and its induced kernel width
is no larger than the Gaussian reference width permitted by the channel condition. -/
theorem posterior_width_le (ℓ N₂ θ α r u₀ v C : ℝ)
    (hℓ : 0 < ℓ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hα₀ : 0 ≤ α) (hα : α = N₂ / ℓ)
    (hsmall : α * θ / (1 - θ) ≤ 1 / 8)
    (hr : r = (1 + θ) / (2 * (1 + α * (1 - θ))))
    (hu₀ : u₀ = (r - θ) / (1 - θ))
    (hv : v = u₀ - α * r ^ 2 / (1 - θ))
    (hC : 8 * ℓ + 8 * N₂ ≤ C) :
    0 < v - u₀ ^ 2 ∧ ℓ / (v - u₀ ^ 2) ≤ C := by
  have hq : 1 / (8 * (1 + α)) ≤ v - u₀ ^ 2 := by
    rw [posterior_optimal_coefficient θ α r u₀ v hθ₁ hα₀ hr hu₀ hv]
    exact posterior_coefficient_lower_bound θ α hθ₀ hθ₁ hα₀ hsmall
  have hden : (0 : ℝ) < 1 / (8 * (1 + α)) := by positivity
  have hq₀ : 0 < v - u₀ ^ 2 := lt_of_lt_of_le hden hq
  refine ⟨hq₀, ?_⟩
  calc
    ℓ / (v - u₀ ^ 2) ≤ ℓ / (1 / (8 * (1 + α))) := by
      apply (div_le_div_iff₀ hq₀ hden).2
      exact mul_le_mul_of_nonneg_left hq hℓ.le
    _ = 8 * ℓ * (1 + α) := by
      rw [div_div_eq_mul_div, div_one]
      ring
    _ = 8 * ℓ + 8 * N₂ := by
      rw [hα]
      field_simp [ne_of_gt hℓ]
    _ ≤ C := hC

/-- The physical channel condition gives the positive interpolation
coefficient and the required upper bound on its Gaussian kernel width.
The original manuscript uses ℓ = 8a, θ = 1/β, α = N₂/ℓ. -/
theorem physical_posterior_width (P₁ P₂ a N₂ β C ℓ θ α r u₀ v : ℝ)
    (ha : 0 < a) (hN₂ : 0 < N₂)
    (haP : a ≤ P₁ + 1) (hP₂ : 63 * (P₁ + 1) + 7 * N₂ ≤ P₂)
    (hC : C = a + N₂ + P₂)
    (hℓ : ℓ = 8 * a) (hθ : θ = 1 / β) (hα : α = N₂ / ℓ)
    (hβ : 1 + N₂ / a ≤ β)
    (hr : r = (1 + θ) / (2 * (1 + α * (1 - θ))))
    (hu₀ : u₀ = (r - θ) / (1 - θ))
    (hv : v = u₀ - α * r ^ 2 / (1 - θ)) :
    0 < v - u₀ ^ 2 ∧ ℓ / (v - u₀ ^ 2) ≤ C := by
  have hβ₁ : 1 < β := lt_of_lt_of_le (by linarith [div_pos hN₂ ha]) hβ
  have hβ₀ : 0 < β := by linarith
  have hℓ₀ : 0 < ℓ := by rw [hℓ]; positivity
  have hθ₀ : 0 ≤ θ := by rw [hθ]; positivity
  have hθ₁ : θ < 1 := by
    rw [hθ]
    apply (div_lt_iff₀ hβ₀).2
    simpa using hβ₁
  have hα₀ : 0 ≤ α := by rw [hα]; positivity
  have hsmall : α * θ / (1 - θ) ≤ 1 / 8 := by
    rw [hα, hθ, hℓ]
    exact posterior_theta_alpha_bound a N₂ β ha hN₂ hβ
  have hwidth : 8 * ℓ + 8 * N₂ ≤ C := by
    rw [hℓ]
    linarith [threshold_C P₁ P₂ a N₂ C haP hP₂ hC]
  exact posterior_width_le ℓ N₂ θ α r u₀ v C hℓ₀ hθ₀ hθ₁ hα₀ hα
    hsmall hr hu₀ hv hwidth

/-- Simple sufficient tenth-power bound for the scalar coefficient used
in Part 3 of the proof. -/
theorem pow_ten_le_affine (y : ℝ)
    (hy : 0 ≤ y) (hy₇ : y ≤ 1 / 7) :
    (1 + y) ^ (10 : ℕ) ≤ 1 + 63 * y := by
  have hbase : 0 ≤ 1 + y := by positivity
  have hupper : 1 + y ≤ (8 : ℝ) / 7 := by linarith
  have hbound (j : ℕ) (hj : j ≤ 9) : (1 + y)^j ≤ (6 : ℝ) := by
    have h := pow_le_pow_left₀ hbase hupper j
    interval_cases j <;> norm_num at h ⊢ <;> linarith
  have hsum :
      (1 + y)^9 + (1 + y)^8 + (1 + y)^7 + (1 + y)^6 +
      (1 + y)^5 + (1 + y)^4 + (1 + y)^3 + (1 + y)^2 +
      (1 + y)^1 + 1 ≤ 63 := by
    linarith [hbound 9 (by decide), hbound 8 (by decide), hbound 7 (by decide),
      hbound 6 (by decide), hbound 5 (by decide), hbound 4 (by decide),
      hbound 3 (by decide), hbound 2 (by decide), hbound 1 (by decide)]
  calc
    (1 + y)^10 = 1 + y * (
        (1 + y)^9 + (1 + y)^8 + (1 + y)^7 + (1 + y)^6 +
        (1 + y)^5 + (1 + y)^4 + (1 + y)^3 + (1 + y)^2 +
        (1 + y)^1 + 1) := by ring
    _ ≤ 1 + 63 * y := by
      have h := mul_le_mul_of_nonneg_left hsum hy
      linarith

theorem rotation_coefficient_pow (a N₂ P₂ : ℝ)
    (ha : 0 < a) (hN₂ : 0 < N₂)
    (hP₂ : 63 * a + 7 * N₂ ≤ P₂) :
    (1 + N₂ / P₂) ^ (10 : ℕ) ≤ (a + N₂) / a := by
  have hP₂₀ : 0 < P₂ := by linarith
  have hy₇ : N₂ / P₂ ≤ (1 : ℝ) / 7 := by
    apply (div_le_div_iff₀ hP₂₀ (by norm_num : (0 : ℝ) < 7)).2
    linarith
  have h₆₃ : 63 * (N₂ / P₂) ≤ N₂ / a := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hP₂₀ ha).2
    have h : 63 * a ≤ P₂ := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h hN₂.le]
  calc
    (1 + N₂ / P₂) ^ (10 : ℕ) ≤ 1 + 63 * (N₂ / P₂) :=
      pow_ten_le_affine (N₂ / P₂) (by positivity) hy₇
    _ ≤ 1 + N₂ / a := by linarith
    _ = (a + N₂) / a := by rw [add_div, div_self (ne_of_gt ha)]

/-- The exact real-power coefficient needed to convert the rotation
contraction (18) to inequality (19). -/
theorem rotation_coefficient (a b N₂ P₂ β : ℝ)
    (ha : 0 < a) (hN₂ : 0 < N₂)
    (hb : b = a + N₂)
    (hP₂ : 63 * a + 7 * N₂ ≤ P₂)
    (hβ : β = (b / a) * (1 + N₂ / P₂)) :
    β * (a / b) ^ ((11 : ℝ) / 10) ≤ 1 := by
  have hb₀ : 0 < b := by linarith
  have hP₂₀ : 0 < P₂ := by linarith
  have hlo : 0 ≤ 1 + N₂ / P₂ := by positivity
  have hten : (1 + N₂ / P₂) ^ (10 : ℕ) ≤ b / a := by
    rw [hb]
    exact rotation_coefficient_pow a N₂ P₂ ha hN₂ hP₂
  have hroot : 1 + N₂ / P₂ ≤ (b / a) ^ ((1 : ℝ) / 10) := by
    calc
      1 + N₂ / P₂ = (1 + N₂ / P₂) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (1 + N₂ / P₂) ^ ((10 : ℝ) * (1 / 10)) := by norm_num
      _ = ((1 + N₂ / P₂) ^ (10 : ℝ)) ^ ((1 : ℝ) / 10) :=
        Real.rpow_mul hlo _ _
      _ = ((1 + N₂ / P₂) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) := by
        rw [← Real.rpow_natCast]
        norm_num
      _ ≤ (b / a) ^ ((1 : ℝ) / 10) :=
        Real.rpow_le_rpow (pow_nonneg hlo _) hten (by norm_num)
  have hab : 0 < a / b := div_pos ha hb₀
  have hba : 0 < b / a := div_pos hb₀ ha
  have hcancel : (b / a) * (a / b) = 1 := by
    field_simp [ne_of_gt ha, ne_of_gt hb₀]
  rw [hβ, show (11 : ℝ) / 10 = 1 + 1 / 10 by norm_num,
    Real.rpow_add hab, Real.rpow_one]
  calc
    (b / a) * (1 + N₂ / P₂) * ((a / b) * (a / b) ^ ((1 : ℝ) / 10)) =
        ((b / a) * (a / b)) *
          ((1 + N₂ / P₂) * (a / b) ^ ((1 : ℝ) / 10)) := by ring
    _ = (1 + N₂ / P₂) * (a / b) ^ ((1 : ℝ) / 10) := by rw [hcancel, one_mul]
    _ ≤ (b / a) ^ ((1 : ℝ) / 10) * (a / b) ^ ((1 : ℝ) / 10) :=
      mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hab.le _)
    _ = ((b / a) * (a / b)) ^ ((1 : ℝ) / 10) :=
      (Real.mul_rpow hba.le hab.le).symm
    _ = 1 := by rw [hcancel, Real.one_rpow]

theorem physical_rotation_coefficient (P₁ P₂ a b N₂ β : ℝ)
    (ha : 0 < a) (hN₂ : 0 < N₂) (haP : a ≤ P₁ + 1)
    (hP₂ : 63 * (P₁ + 1) + 7 * N₂ ≤ P₂)
    (hb : b = a + N₂) (hβ : β = (b / a) * (1 + N₂ / P₂)) :
    β * (a / b) ^ ((11 : ℝ) / 10) ≤ 1 := by
  apply rotation_coefficient a b N₂ P₂ β ha hN₂ hb _ hβ
  linarith

/-- The physical weight at private power k. At k=P₁ this is the Sato
endpoint and at k=0 it is the Costa endpoint. -/
noncomputable def betaOfPrivatePower (N₂ P₂ k : ℝ) : ℝ :=
  ((1 + k + N₂) / (1 + k)) * (1 + N₂ / P₂)

theorem betaOfPrivatePower_eq (N₂ P₂ k : ℝ) (hk : 0 ≤ k) :
    betaOfPrivatePower N₂ P₂ k =
      (1 + N₂ / P₂) + ((1 + N₂ / P₂) * N₂) / (1 + k) := by
  unfold betaOfPrivatePower
  rw [add_div, div_self (by linarith : 1 + k ≠ 0)]
  ring

/-- The weight is strictly decreasing for all nonnegative private powers. -/
theorem strictAntiOn_betaOfPrivatePower (N₂ P₂ : ℝ)
    (hN₂ : 0 < N₂) (hP₂ : 0 < P₂) :
    StrictAntiOn (betaOfPrivatePower N₂ P₂) (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx₀ : 0 ≤ x := hx
  have hy₀ : 0 ≤ y := hy
  rw [betaOfPrivatePower_eq N₂ P₂ y hy₀, betaOfPrivatePower_eq N₂ P₂ x hx₀]
  apply add_lt_add_right
  apply (div_lt_div_iff₀ (by linarith : 0 < 1 + y) (by linarith : 0 < 1 + x)).2
  exact mul_lt_mul_of_pos_left (by linarith : 1 + x < 1 + y) (by positivity)

/-- For positive noise and user-2 power, the Gaussian weight is strictly larger
than b/a = 1 + N₂/(1+k). -/
theorem betaOfPrivatePower_gt_one_add (N₂ P₂ k : ℝ)
    (hN₂ : 0 < N₂) (hP₂ : 0 < P₂) (hk : 0 ≤ k) :
    1 + N₂ / (1 + k) < betaOfPrivatePower N₂ P₂ k := by
  have hk₁ : 0 < 1 + k := by linarith
  unfold betaOfPrivatePower
  rw [add_div, div_self hk₁.ne']
  have h : (1 : ℝ) < 1 + N₂ / P₂ := by linarith [div_pos hN₂ hP₂]
  calc
    1 + N₂ / (1 + k) = (1 + N₂ / (1 + k)) * 1 := by ring
    _ < (1 + N₂ / (1 + k)) * (1 + N₂ / P₂) :=
      mul_lt_mul_of_pos_left h (by positivity)

/-- Each weight between the two endpoints is obtained by a private power in
the physical interval. The proof gives the inverse explicitly. -/
theorem betaOfPrivatePower_interval_surj (P₁ P₂ N₂ β : ℝ)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 < P₂) (hN₂ : 0 < N₂)
    (hβlo : betaOfPrivatePower N₂ P₂ P₁ ≤ β)
    (hβhi : β ≤ betaOfPrivatePower N₂ P₂ 0) :
    ∃ k, 0 ≤ k ∧ k ≤ P₁ ∧ β = betaOfPrivatePower N₂ P₂ k := by
  let c := 1 + N₂ / P₂
  have hc : 0 < c := by dsimp [c]; positivity
  have hcoef : 0 < c * N₂ := mul_pos hc hN₂
  have hlo : c + (c * N₂) / (1 + P₁) ≤ β := by
    simpa only [betaOfPrivatePower_eq N₂ P₂ P₁ hP₁, c] using hβlo
  have hhi : β ≤ c + c * N₂ := by
    simpa only [betaOfPrivatePower_eq N₂ P₂ 0 le_rfl, add_zero, div_one, c] using hβhi
  have hP₁₁ : 0 < 1 + P₁ := by linarith
  have hden : 0 < β - c := by linarith [div_pos hcoef hP₁₁]
  let k := c * N₂ / (β - c) - 1
  have hk₀ : 0 ≤ k := by
    dsimp [k]
    have h : 1 ≤ (c * N₂) / (β - c) := by
      apply (le_div_iff₀ hden).2
      linarith
    linarith
  have hkP : k ≤ P₁ := by
    dsimp [k]
    have h : (c * N₂) / (1 + P₁) ≤ β - c := by linarith
    have h' : (c * N₂) / (β - c) ≤ 1 + P₁ := by
      apply (div_le_iff₀ hden).2
      simpa only [mul_comm (1 + P₁) (β - c)] using (div_le_iff₀ hP₁₁).1 h
    linarith
  refine ⟨k, hk₀, hkP, ?_⟩
  rw [betaOfPrivatePower_eq N₂ P₂ k hk₀]
  change β = c + c * N₂ / (1 + k)
  have hkeq : (1 + k) * (β - c) = c * N₂ := by
    dsimp [k]
    field_simp [ne_of_gt hden]
    ring
  have hk₁ : 0 < 1 + k := by linarith
  have hdiv : c * N₂ / (1 + k) = β - c := by
    apply (div_eq_iff hk₁.ne').2
    nlinarith [hkeq]
  rw [hdiv]
  ring

/-- Exact characterization of the closed Sato--Costa weight interval. -/
theorem betaOfPrivatePower_interval_iff (P₁ P₂ N₂ β : ℝ)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 < P₂) (hN₂ : 0 < N₂) :
    betaOfPrivatePower N₂ P₂ P₁ ≤ β ∧ β ≤ betaOfPrivatePower N₂ P₂ 0 ↔
      ∃ k, 0 ≤ k ∧ k ≤ P₁ ∧ β = betaOfPrivatePower N₂ P₂ k := by
  constructor
  · rintro ⟨hβlo, hβhi⟩
    exact betaOfPrivatePower_interval_surj P₁ P₂ N₂ β hP₁ hP₂ hN₂ hβlo hβhi
  · rintro ⟨k, hk₀, hkP, rfl⟩
    have hm := (strictAntiOn_betaOfPrivatePower N₂ P₂ hN₂ hP₂).antitoneOn
    exact ⟨hm hk₀ hP₁ hkP, hm (le_rfl : (0 : ℝ) ≤ 0) hk₀ hk₀⟩

/-- The two supporting prices are positive throughout the closed interval. -/
theorem support_prices_positive (P₁ P₂ N₂ k β V C lambda₁ lambda₂ : ℝ)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 < P₂) (hN₂ : 0 < N₂) (hk : 0 ≤ k)
    (hβ : β = betaOfPrivatePower N₂ P₂ k)
    (hV : V = P₁ + 1 + N₂ + P₂) (hC : C = 1 + k + N₂ + P₂)
    (hlambda₁ : 2 * lambda₁ = 1 / V) (hlambda₂ : 2 * lambda₂ = 1 / V + (β - 1) / C) :
    1 < β ∧ 0 < lambda₁ ∧ 0 < lambda₂ := by
  have hV₀ : 0 < V := by rw [hV]; positivity
  have hC₀ : 0 < C := by rw [hC]; positivity
  have hk₁ : 0 < 1 + k := by linarith
  have hβ₁ : 1 < β := by
    rw [hβ]
    linarith [betaOfPrivatePower_gt_one_add N₂ P₂ k hN₂ hP₂ hk, div_pos hN₂ hk₁]
  have hlambda₁₀ : 0 < lambda₁ := by linarith [one_div_pos.mpr hV₀]
  have hlambda₂₀ : 0 < lambda₂ := by
    linarith [one_div_pos.mpr hV₀, div_pos (sub_pos.mpr hβ₁) hC₀]
  exact ⟨hβ₁, hlambda₁₀, hlambda₂₀⟩

end GaussianZ.V11.Parameters
