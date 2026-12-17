import Mathlib

/-!
# Scalar and perturbative ingredients of Nair's Gaussian extremal inequality

This is separate from the finite hypercontractivity development and from the
manuscript. `β` ranges over `(0, π)`, correcting the PDF's apparent `(0, -π)`
typo. The perturbation uses a plus-sign square and a deliberate arctangent branch.
-/

namespace GaussianZ.Hypercontractivity

open scoped BigOperators Topology
open Filter

noncomputable section

/-- The critical price in Nair's scalar Gaussian extremal calculation. -/
def criticalLambda (p β : ℝ) : ℝ := (p * Real.cos β ^ 2 + Real.sin β ^ 2) / p

/-- The angular residual used in the corrected form of ITA equation (16). -/
def criticalResidual (p β θ : ℝ) : ℝ :=
  criticalLambda p β * (p * Real.cos θ ^ 2 + Real.sin θ ^ 2) -
    Real.sin (θ - β) ^ 2

lemma sin_pos_of_beta_mem_Ioo {β : ℝ} (hβ : β ∈ Set.Ioo 0 Real.pi) :
    0 < Real.sin β := Real.sin_pos_of_mem_Ioo hβ

lemma one_sub_criticalLambda {p β : ℝ} (hp : 0 < p) :
    1 - criticalLambda p β = (p - 1) * Real.sin β ^ 2 / p := by
  unfold criticalLambda
  have hs := Real.sin_sq_add_cos_sq β
  field_simp [hp.ne']
  nlinarith

lemma criticalResidual_eq_plus_square {p β θ : ℝ} (hp : 0 < p) :
    criticalResidual p β θ =
      (Real.sqrt p * Real.cos θ * Real.cos β +
        Real.sin θ * Real.sin β / Real.sqrt p) ^ 2 := by
  unfold criticalResidual criticalLambda
  rw [Real.sin_sub]
  have hsqrt : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  have hθ := Real.sin_sq_add_cos_sq θ
  have hβ := Real.sin_sq_add_cos_sq β
  have hsθ : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
  have hsβ : Real.sin β ^ 2 = 1 - Real.cos β ^ 2 := by linarith
  field_simp [hp.ne', hsqrt.ne']
  rw [hs, hsθ, hsβ]
  field_simp [hp.ne']
  ring_nf
  simp only [hsθ, hsβ]
  ring

lemma criticalResidual_eq_pricing_gap {p β θ : ℝ} :
    criticalResidual p β θ =
      Real.cos (θ - β) ^ 2 + criticalLambda p β * (p - 1) * Real.cos θ ^ 2 -
        (1 - criticalLambda p β) := by
  unfold criticalResidual
  rw [Real.cos_sub, Real.sin_sub]
  have hsθ : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hsβ : Real.sin β ^ 2 = 1 - Real.cos β ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq β]
  ring_nf
  simp only [hsθ, hsβ]
  ring

/-- Corrected form of the angular inequality preceding ITA equation (17). -/
theorem critical_pricing_residual_nonneg {p β θ : ℝ} (hp : 0 < p) :
    0 ≤ criticalResidual p β θ := by
  rw [criticalResidual_eq_plus_square hp]
  exact sq_nonneg _

/-- ITA equation (16) at the critical price. -/
theorem one_sub_criticalLambda_le_pricing {p β θ : ℝ} (hp : 0 < p) :
    1 - criticalLambda p β ≤
      Real.cos (θ - β) ^ 2 + criticalLambda p β * (p - 1) * Real.cos θ ^ 2 := by
  have h := critical_pricing_residual_nonneg (p := p) (β := β) (θ := θ) hp
  rw [criticalResidual_eq_pricing_gap] at h
  linarith

lemma tangent_perturbation_identity {p β : ℝ} (hp : 0 < p)
    (hβ : β ∈ Set.Ioo 0 Real.pi) :
    let θ := -Real.arctan (p * (Real.cos β / Real.sin β))
    Real.sin θ * Real.sin β = -p * Real.cos θ * Real.cos β := by
  intro θ
  have hs : 0 < Real.sin β := sin_pos_of_beta_mem_Ioo hβ
  have hc : 0 < Real.cos θ := by
    dsimp [θ]
    rw [Real.cos_neg]
    exact Real.cos_arctan_pos _
  have ht : Real.tan θ = -p * Real.cos β / Real.sin β := by
    dsimp [θ]
    rw [Real.tan_neg, Real.tan_arctan]
    field_simp [hs.ne', hp.ne']
  rw [Real.tan_eq_sin_div_cos] at ht
  field_simp [hc.ne', hs.ne'] at ht
  nlinarith

/-- The critical residual vanishes at the explicit perturbation angle used here. -/
theorem criticalResidual_neg_arctan {p β : ℝ} (hp : 0 < p)
    (hβ : β ∈ Set.Ioo 0 Real.pi) :
    criticalResidual p β (-Real.arctan (p * (Real.cos β / Real.sin β))) = 0 := by
  have ht := tangent_perturbation_identity hp hβ
  rw [criticalResidual_eq_plus_square hp, ht]
  have hsqrt : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  have hsroot : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  have hzero : Real.sqrt p * Real.cos (-Real.arctan (p * (Real.cos β / Real.sin β))) *
      Real.cos β + -p * Real.cos (-Real.arctan (p * (Real.cos β / Real.sin β))) *
      Real.cos β / Real.sqrt p = 0 := by
    have hroot : Real.sqrt p = p / Real.sqrt p := by
      field_simp [hsqrt.ne']
      exact hsroot
    rw [hroot]
    field_simp [hsqrt.ne', hp.ne']
    rw [hsroot]
    ring
  rw [hzero]
  norm_num

/-- The subcritical residual is strictly positive at the same angle, without any
additional restriction beyond `1 < p`, `0 < β < π`, and `λ < criticalLambda`. -/
theorem sin_sq_sub_lambda_pricing_pos_of_lt_critical {p β l : ℝ}
    (hp : 1 < p) (hβ : β ∈ Set.Ioo 0 Real.pi) (hl : l < criticalLambda p β) :
    0 < Real.sin (-Real.arctan (p * (Real.cos β / Real.sin β)) - β) ^ 2 -
      l * (p * Real.cos (-Real.arctan (p * (Real.cos β / Real.sin β))) ^ 2 +
        Real.sin (-Real.arctan (p * (Real.cos β / Real.sin β))) ^ 2) := by
  have hcrit := criticalResidual_neg_arctan (lt_trans zero_lt_one hp) hβ
  have hB : 0 < p * Real.cos (-Real.arctan (p * (Real.cos β / Real.sin β))) ^ 2 +
      Real.sin (-Real.arctan (p * (Real.cos β / Real.sin β))) ^ 2 := by
    have hc : 0 < Real.cos (-Real.arctan (p * (Real.cos β / Real.sin β))) := by
      rw [Real.cos_neg]
      exact Real.cos_arctan_pos _
    have hp0 : 0 < p := lt_trans zero_lt_one hp
    positivity
  unfold criticalResidual at hcrit
  nlinarith [mul_pos (sub_pos.mpr hl) hB]


lemma normalized_amgm {γ w : ℝ} (hγ : 0 < γ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    (1 / γ) ^ w ≤ w * (1 / γ) + (1 - w) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hw₀ (sub_nonneg.mpr hw₁)
    (inv_pos.mpr hγ).le zero_le_one (by ring)
  simpa using h

lemma normalized_cos_sq_le {γ φ : ℝ} (hγ : 0 < γ) :
    (1 / γ) ^ (Real.cos φ ^ 2) ≤ Real.cos φ ^ 2 / γ + Real.sin φ ^ 2 := by
  have hφ := Real.sin_sq_add_cos_sq φ
  have hc : Real.cos φ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.sin φ)]
  have h := normalized_amgm hγ (sq_nonneg (Real.cos φ)) hc
  calc
    (1 / γ) ^ (Real.cos φ ^ 2) ≤ Real.cos φ ^ 2 * (1 / γ) + (1 - Real.cos φ ^ 2) := h
    _ = Real.cos φ ^ 2 / γ + Real.sin φ ^ 2 := by
      rw [show Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 by linarith]
      ring

lemma tiltedWeight_pos {γ θ : ℝ} (hγ : 0 < γ) :
    0 < Real.cos θ ^ 2 + γ * Real.sin θ ^ 2 := by
  by_cases hc : Real.cos θ = 0
  · have hs : Real.sin θ ^ 2 = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [hc, hs]
    simpa using hγ
  · have hcpos : 0 < Real.cos θ ^ 2 := sq_pos_of_ne_zero hc
    positivity

/-- Normalized power inequality obtained from weighted AM--GM and the angular
pricing condition. This is the algebraic core of Nair's Lemma 1. -/
theorem normalized_power_le_of_pricing {p γ β θ l : ℝ}
    (hp : 1 < p) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hl : 0 < l)
    (hprice : 1 - l ≤ Real.cos (θ - β) ^ 2 + l * (p - 1) * Real.cos θ ^ 2) :
    (1 / γ) ^ (1 - l) ≤
      (Real.cos (θ - β) ^ 2 / γ + Real.sin (θ - β) ^ 2) *
        (Real.cos θ ^ 2 / γ + Real.sin θ ^ 2) ^ (l * (p - 1)) := by
  have hc : 0 ≤ l * (p - 1) := by positivity
  have hnormA := normalized_cos_sq_le (φ := θ - β) hγ
  have hnormB := normalized_cos_sq_le (φ := θ) hγ
  have hBpow : ((1 / γ) ^ (Real.cos θ ^ 2)) ^ (l * (p - 1)) ≤
      (Real.cos θ ^ 2 / γ + Real.sin θ ^ 2) ^ (l * (p - 1)) :=
    Real.rpow_le_rpow (by positivity) hnormB hc
  have hmul : (1 / γ) ^ (Real.cos (θ - β) ^ 2) *
      ((1 / γ) ^ (Real.cos θ ^ 2)) ^ (l * (p - 1)) ≤
      (Real.cos (θ - β) ^ 2 / γ + Real.sin (θ - β) ^ 2) *
        (Real.cos θ ^ 2 / γ + Real.sin θ ^ 2) ^ (l * (p - 1)) := by
    exact mul_le_mul hnormA hBpow (by positivity) (by positivity)
  have hz : 1 ≤ 1 / γ := by
    simpa only [one_div] using (one_le_inv₀ hγ).mpr hγ1
  calc
    (1 / γ) ^ (1 - l) ≤
        (1 / γ) ^ (Real.cos (θ - β) ^ 2 + l * (p - 1) * Real.cos θ ^ 2) :=
      Real.rpow_le_rpow_of_exponent_le hz hprice
    _ = (1 / γ) ^ (Real.cos (θ - β) ^ 2) *
        ((1 / γ) ^ (Real.cos θ ^ 2)) ^ (l * (p - 1)) := by
      have hpow := (Real.rpow_add (x := 1 / γ) (y := Real.cos (θ - β) ^ 2)
        (z := l * (p - 1) * Real.cos θ ^ 2) (by positivity))
      rw [show l * (p - 1) * Real.cos θ ^ 2 = Real.cos θ ^ 2 * (l * (p - 1)) by ring,
        Real.rpow_mul (by positivity)] at hpow
      simpa only [mul_comm] using hpow
    _ ≤ _ := hmul



lemma rpow_mul_inv_rpow_self {γ l : ℝ} (hγ : 0 < γ) :
    γ ^ l * (γ⁻¹) ^ l = 1 := by
  rw [Real.inv_rpow hγ.le, ← Real.rpow_neg hγ.le, ← Real.rpow_add hγ]
  norm_num

lemma scaled_normalized_power {p γ A B l : ℝ}
    (hγ : 0 < γ) (hB : 0 ≤ B) :
    γ ^ (1 + l * (p - 1)) * ((A / γ) * (B / γ) ^ (l * (p - 1))) = A * B ^ (l * (p - 1)) := by
  have hc : γ ^ (l * (p - 1)) * (γ⁻¹) ^ (l * (p - 1)) = 1 :=
    rpow_mul_inv_rpow_self hγ
  have hsplit : γ ^ (1 + l * (p - 1)) = γ * γ ^ (l * (p - 1)) := by
    calc
      γ ^ (1 + l * (p - 1)) = γ ^ (1 : ℝ) * γ ^ (l * (p - 1)) :=
        Real.rpow_add hγ _ _
      _ = γ * γ ^ (l * (p - 1)) := by rw [Real.rpow_one]
  rw [div_eq_mul_inv, div_eq_mul_inv, Real.mul_rpow hB (inv_nonneg.mpr hγ.le)]
  calc
    γ ^ (1 + l * (p - 1)) * (A * γ⁻¹ * (B ^ (l * (p - 1)) * (γ⁻¹) ^ (l * (p - 1)))) =
        (γ * γ ^ (l * (p - 1))) * (A * γ⁻¹ * (B ^ (l * (p - 1)) * (γ⁻¹) ^ (l * (p - 1)))) := by rw [hsplit]
    _ = (γ * γ⁻¹) * (γ ^ (l * (p - 1)) * (γ⁻¹) ^ (l * (p - 1))) *
          (A * B ^ (l * (p - 1))) := by ring
    _ = A * B ^ (l * (p - 1)) := by
      rw [hc]
      field_simp [hγ.ne']

lemma normalize_power_identity {p γ l : ℝ} (hγ : 0 < γ) :
    γ ^ (l * p) = γ ^ (1 + l * (p - 1)) * ((1 / γ) ^ (1 - l)) := by
  rw [show 1 / γ = γ⁻¹ from one_div γ, Real.inv_rpow hγ.le,
    ← Real.rpow_neg hγ.le, ← Real.rpow_add hγ]
  congr 1
  ring

lemma unscaled_power_le_of_normalized {p γ A B l : ℝ}
    (hγ : 0 < γ) (hB : 0 ≤ B)
    (h : (1 / γ) ^ (1 - l) ≤ (A / γ) * (B / γ) ^ (l * (p - 1))) :
    γ ^ (l * p) ≤ A * B ^ (l * (p - 1)) := by
  calc
    γ ^ (l * p) = γ ^ (1 + l * (p - 1)) * ((1 / γ) ^ (1 - l)) :=
      normalize_power_identity hγ
    _ ≤ γ ^ (1 + l * (p - 1)) * ((A / γ) * (B / γ) ^ (l * (p - 1))) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hγ.le _)
    _ = A * B ^ (l * (p - 1)) := scaled_normalized_power hγ hB

lemma unscaled_power_lt_of_normalized {p γ A B l : ℝ}
    (hγ : 0 < γ) (hB : 0 ≤ B)
    (h : (A / γ) * (B / γ) ^ (l * (p - 1)) < (1 / γ) ^ (1 - l)) :
    A * B ^ (l * (p - 1)) < γ ^ (l * p) := by
  calc
    A * B ^ (l * (p - 1)) = γ ^ (1 + l * (p - 1)) * ((A / γ) * (B / γ) ^ (l * (p - 1))) :=
      (scaled_normalized_power hγ hB).symm
    _ < γ ^ (1 + l * (p - 1)) * ((1 / γ) ^ (1 - l)) :=
      mul_lt_mul_of_pos_left h (Real.rpow_pos_of_pos hγ _)
    _ = γ ^ (l * p) := (normalize_power_identity hγ).symm



lemma criticalLambda_pos {p β : ℝ} (hp : 1 < p) : 0 < criticalLambda p β := by
  have hsum := Real.sin_sq_add_cos_sq β
  have hnum : 0 < p * Real.cos β ^ 2 + Real.sin β ^ 2 := by
    have hc : 1 ≤ p * Real.cos β ^ 2 + Real.sin β ^ 2 := by
      calc
        1 = Real.cos β ^ 2 + Real.sin β ^ 2 := by linarith
        _ ≤ p * Real.cos β ^ 2 + Real.sin β ^ 2 := by
          have h := mul_nonneg (sub_nonneg.mpr hp.le) (sq_nonneg (Real.cos β))
          nlinarith
    exact zero_lt_one.trans_le hc
  exact div_pos hnum (lt_trans zero_lt_one hp)

/-- The first part of Nair's scalar extremal lemma, with explicit positive
power-constraint parameter range. -/
theorem critical_power_le {p γ β θ : ℝ}
    (hp : 1 < p) (_hβ : β ∈ Set.Ioo 0 Real.pi) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    γ ^ (criticalLambda p β * p) ≤
      (Real.cos (θ - β) ^ 2 + γ * Real.sin (θ - β) ^ 2) *
        (Real.cos θ ^ 2 + γ * Real.sin θ ^ 2) ^ (criticalLambda p β * (p - 1)) := by
  apply unscaled_power_le_of_normalized hγ
    (add_nonneg (sq_nonneg _) (mul_nonneg hγ.le (sq_nonneg _)))
  convert normalized_power_le_of_pricing hp hγ hγ1 (criticalLambda_pos hp)
    (one_sub_criticalLambda_le_pricing (lt_trans zero_lt_one hp) (β := β) (θ := θ)) using 1 ;
  field_simp [hγ.ne']

/-- Difference between the two sides of the normalized power inequality. -/
def normalizedPowerDifference (p β θ l γ : ℝ) : ℝ :=
  (1 / γ) ^ (1 - l) -
    (Real.cos (θ - β) ^ 2 / γ + Real.sin (θ - β) ^ 2) *
      (Real.cos θ ^ 2 / γ + Real.sin θ ^ 2) ^ (l * (p - 1))

lemma normalizedPowerDifference_one (p β θ l : ℝ) :
    normalizedPowerDifference p β θ l 1 = 0 := by
  simp [normalizedPowerDifference]

lemma normalizedPowerDifference_hasDerivAt_one (p β θ l : ℝ) :
    HasDerivAt (normalizedPowerDifference p β θ l)
      (-(Real.sin (θ - β) ^ 2 - l * (p * Real.cos θ ^ 2 + Real.sin θ ^ 2))) 1 := by
  have hInv : HasDerivAt (fun γ : ℝ => 1 / γ) (-1) 1 := by
    have h := hasDerivAt_inv (x := (1 : ℝ)) one_ne_zero
    simpa only [one_div, one_pow, inv_one] using h
  have hfirst : HasDerivAt (fun γ : ℝ => (1 / γ) ^ (1 - l)) (-(1 - l)) 1 := by
    have h := hInv.rpow_const (p := 1 - l) (Or.inl (by norm_num : (1 / 1 : ℝ) ≠ 0))
    convert h using 1 ; norm_num
  have hA : HasDerivAt
      (fun γ : ℝ => Real.cos (θ - β) ^ 2 / γ + Real.sin (θ - β) ^ 2)
      (-(Real.cos (θ - β) ^ 2)) 1 := by
    have h := (hInv.const_mul (Real.cos (θ - β) ^ 2)).const_add (Real.sin (θ - β) ^ 2)
    convert h using 1
    · ext γ
      ring
    · ring
  have hB : HasDerivAt (fun γ : ℝ => Real.cos θ ^ 2 / γ + Real.sin θ ^ 2)
      (-(Real.cos θ ^ 2)) 1 := by
    have h := (hInv.const_mul (Real.cos θ ^ 2)).const_add (Real.sin θ ^ 2)
    convert h using 1
    · ext γ
      ring
    · ring
  have hBpower : HasDerivAt
      (fun γ : ℝ => (Real.cos θ ^ 2 / γ + Real.sin θ ^ 2) ^ (l * (p - 1)))
      (-(l * (p - 1)) * Real.cos θ ^ 2) 1 := by
    have hsum : Real.cos θ ^ 2 / (1 : ℝ) + Real.sin θ ^ 2 ≠ 0 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have h := hB.rpow_const (p := l * (p - 1)) (Or.inl hsum)
    convert h using 1 ; norm_num ; ring
  have hprod := hA.mul hBpower
  have hfd := hfirst.sub hprod
  have hsumθ : Real.cos θ ^ 2 / (1 : ℝ) + Real.sin θ ^ 2 = 1 := by
    rw [div_one, add_comm]
    exact Real.sin_sq_add_cos_sq θ
  have hsumβ : Real.cos (θ - β) ^ 2 / (1 : ℝ) + Real.sin (θ - β) ^ 2 = 1 := by
    rw [div_one, add_comm]
    exact Real.sin_sq_add_cos_sq (θ - β)
  norm_num [hsumθ, hsumβ] at hfd
  change HasDerivAt (normalizedPowerDifference p β θ l) _ 1
  convert hfd using 1
  · ext γ
    simp only [normalizedPowerDifference, Pi.sub_apply, Pi.mul_apply, one_div]
  · have hsβ : Real.sin (θ - β) ^ 2 = 1 - Real.cos (θ - β) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (θ - β)]
    rw [hsβ, show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by
      linarith [Real.sin_sq_add_cos_sq θ]]
    ring


/-- A negative derivative at a root makes the function positive on a punctured
left neighborhood of the root. -/
lemma eventually_pos_left_of_hasDerivAt {f : ℝ → ℝ} {a : ℝ}
    (hf : HasDerivAt f a 1) (ha : a < 0) (hfzero : f 1 = 0) :
    ∀ᶠ γ in 𝓝[<] 1, 0 < f γ := by
  have hmono : 𝓝[<] (1 : ℝ) ≤ 𝓝[≠] 1 :=
    nhdsWithin_mono _ (fun _ hγ => ne_of_lt hγ)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hf).mono_left hmono
  filter_upwards [hslope.eventually (eventually_lt_nhds ha), self_mem_nhdsWithin] with γ hs hγ
  rw [slope_def_field] at hs
  have hden : γ - 1 < 0 := sub_neg.mpr hγ
  have hdenne : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne
  have hprod := mul_pos_of_neg_of_neg hs hden
  rw [div_mul_cancel₀ _ hdenne] at hprod
  simpa [hfzero] using hprod

/-- Existence of the explicit perturbative sign change below the critical price. -/
theorem exists_normalizedPowerDifference_pos_subcritical {p β l : ℝ}
    (hp : 1 < p) (hβ : β ∈ Set.Ioo 0 Real.pi) (hl : l < criticalLambda p β) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      0 < normalizedPowerDifference p β
        (-Real.arctan (p * (Real.cos β / Real.sin β))) l γ := by
  let θ := -Real.arctan (p * (Real.cos β / Real.sin β))
  have hd : 0 < Real.sin (θ - β) ^ 2 -
      l * (p * Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
    dsimp [θ]
    exact sin_sq_sub_lambda_pricing_pos_of_lt_critical hp hβ hl
  have hderiv : HasDerivAt (normalizedPowerDifference p β θ l)
      (-(Real.sin (θ - β) ^ 2 - l * (p * Real.cos θ ^ 2 + Real.sin θ ^ 2))) 1 :=
    normalizedPowerDifference_hasDerivAt_one p β θ l
  have hleft := eventually_pos_left_of_hasDerivAt hderiv (by linarith)
    (normalizedPowerDifference_one p β θ l)
  have hpositive : ∀ᶠ γ in 𝓝[<] (1 : ℝ), 0 < γ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hall : ∀ᶠ γ in 𝓝[<] (1 : ℝ), 0 < γ ∧ γ < 1 ∧
      0 < normalizedPowerDifference p β θ l γ := by
    filter_upwards [hpositive, self_mem_nhdsWithin, hleft] with γ hγpos hγlt hF
    exact ⟨hγpos, hγlt, hF⟩
  obtain ⟨γ, hγpos, hγlt, hF⟩ := hall.exists
  exact ⟨γ, hγpos, hγlt, hF⟩

/-- The subcritical (second) part of the scalar extremal lemma, proved by an
explicit one-sided perturbation. -/
theorem exists_subcritical_power_gt {p β l : ℝ}
    (hp : 1 < p) (hβ : β ∈ Set.Ioo 0 Real.pi) (hl : l < criticalLambda p β) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      (Real.cos (-Real.arctan (p * (Real.cos β / Real.sin β)) - β) ^ 2 +
        γ * Real.sin (-Real.arctan (p * (Real.cos β / Real.sin β)) - β) ^ 2) *
          (Real.cos (-Real.arctan (p * (Real.cos β / Real.sin β))) ^ 2 +
            γ * Real.sin (-Real.arctan (p * (Real.cos β / Real.sin β))) ^ 2) ^ (l * (p - 1)) <
        γ ^ (l * p) := by
  obtain ⟨γ, hγpos, hγlt, hF⟩ := exists_normalizedPowerDifference_pos_subcritical hp hβ hl
  refine ⟨γ, hγpos, hγlt, ?_⟩
  have hnonneg : 0 ≤ Real.cos (-Real.arctan (p * (Real.cos β / Real.sin β))) ^ 2 +
      γ * Real.sin (-Real.arctan (p * (Real.cos β / Real.sin β))) ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg hγpos.le (sq_nonneg _))
  exact unscaled_power_lt_of_normalized hγpos hnonneg (by
    convert sub_pos.mp hF using 1 ;
    field_simp [hγpos.ne']
  )

end
end GaussianZ.Hypercontractivity

#print axioms GaussianZ.Hypercontractivity.criticalResidual_eq_plus_square
#print axioms GaussianZ.Hypercontractivity.one_sub_criticalLambda_le_pricing
#print axioms GaussianZ.Hypercontractivity.criticalResidual_neg_arctan
#print axioms GaussianZ.Hypercontractivity.sin_sq_sub_lambda_pricing_pos_of_lt_critical
#print axioms GaussianZ.Hypercontractivity.critical_power_le
#print axioms GaussianZ.Hypercontractivity.exists_normalizedPowerDifference_pos_subcritical
#print axioms GaussianZ.Hypercontractivity.exists_subcritical_power_gt
