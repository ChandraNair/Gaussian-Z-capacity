import GaussianZ.Analysis.Contact

/-!
# Scalar certificates for the frozen Gaussian-Z OU/reassembly argument

This file is independent of both root Lean files.  It checks only algebra:
no channel-code, rate--distortion, entropy, KL, or OU probabilistic theorem is
asserted here.  `A = 1 + P_V`, `N = a⁻² - 1`, and `Q = P₂/a²`.
The general-`ell` statements are the ones used in the separate extension note;
the frozen manuscript specializes `ell = 8 * A`, hence `K = 8`.
-/

namespace GaussianZ.OU

noncomputable section

/-- The contact weight from frozen `eq:prices`. -/
def contactWeight (A N Q : ℝ) : ℝ := (A + N) / A * (1 + N / Q)

/-- The OU signal fraction in the physical rotation. -/
def signalFraction (A N : ℝ) : ℝ := A / (A + N)

/-- The coefficient which must be at most one after `lem:rotation`. -/
def coefficient (A N Q K : ℝ) : ℝ :=
  contactWeight A N Q * signalFraction A N ^ (1 + 1 / (K + 2))

/-- Logarithmic endpoint appearing in the exact general-`K` criterion. -/
def criticalK (A N Q : ℝ) : ℝ :=
  Real.log ((A + N) / A) / Real.log (1 + N / Q) - 2

/-- Elementary cancellation `βz = 1 + N/Q` at a physical contact. -/
theorem contactWeight_mul_signalFraction {A N Q : ℝ}
    (hA : 0 < A) (hAN : 0 < A + N) :
    contactWeight A N Q * signalFraction A N = 1 + N / Q := by
  dsimp [contactWeight, signalFraction]
  field_simp

/-- Exact coefficient formula used in both frozen and general-`K` sources. -/
theorem coefficient_eq {A N Q K : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    coefficient A N Q K =
      (1 + N / Q) * signalFraction A N ^ (1 / (K + 2)) := by
  have hAN : 0 < A + N := by positivity
  have hz : 0 < signalFraction A N := by dsimp [signalFraction]; positivity
  rw [coefficient, show 1 + 1 / (K + 2) = 1 / (K + 2) + 1 by ring,
    Real.rpow_add hz, Real.rpow_one]
  calc
    contactWeight A N Q * (signalFraction A N ^ (1 / (K + 2)) * signalFraction A N) =
        (contactWeight A N Q * signalFraction A N) * signalFraction A N ^ (1 / (K + 2)) := by ring
    _ = (1 + N / Q) * signalFraction A N ^ (1 / (K + 2)) := by
      rw [contactWeight_mul_signalFraction hA hAN]

/-- The OU coefficient condition is exactly the displayed logarithmic test. -/
theorem coefficient_le_one_iff_log {A N Q K : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hK : 1 ≤ K) :
    coefficient A N Q K ≤ 1 ↔
      Real.log (1 + N / Q) * (K + 2) ≤ Real.log ((A + N) / A) := by
  have hAN : 0 < A + N := by positivity
  have hz : 0 < signalFraction A N := by dsimp [signalFraction]; positivity
  have hNQ : 0 < 1 + N / Q := by positivity
  have hK2 : 0 < K + 2 := by linarith
  rw [coefficient_eq hA hN hQ]
  have hc : 0 < (1 + N / Q) * signalFraction A N ^ (1 / (K + 2)) := by positivity
  have hiff : (1 + N / Q) * signalFraction A N ^ (1 / (K + 2)) ≤ 1 ↔
      Real.log ((1 + N / Q) * signalFraction A N ^ (1 / (K + 2))) ≤ 0 := by
    simpa only [Real.exp_zero] using
      (Real.log_le_iff_le_exp (x := (1 + N / Q) * signalFraction A N ^ (1 / (K + 2)))
        (y := 0) hc).symm
  rw [hiff, Real.log_mul (ne_of_gt hNQ)
      (ne_of_gt (Real.rpow_pos_of_pos hz _)), Real.log_rpow hz]
  have hlogz : Real.log (signalFraction A N) = -Real.log ((A + N) / A) := by
    rw [signalFraction, Real.log_div (ne_of_gt hA) (ne_of_gt hAN),
      Real.log_div (ne_of_gt hAN) (ne_of_gt hA)]
    ring
  rw [hlogz]
  constructor <;> intro h
  · have h' : Real.log (1 + N / Q) ≤
        Real.log ((A + N) / A) / (K + 2) := by
      have h'' : Real.log (1 + N / Q) -
          Real.log ((A + N) / A) / (K + 2) ≤ 0 := by
        convert h using 1 <;> ring
      linarith
    have := (le_div_iff₀ hK2).mp h'
    nlinarith
  · have h' : Real.log (1 + N / Q) ≤
        Real.log ((A + N) / A) / (K + 2) := by
      apply (le_div_iff₀ hK2).mpr
      nlinarith
    have h'' : Real.log (1 + N / Q) -
        Real.log ((A + N) / A) / (K + 2) ≤ 0 := by linarith
    convert h'' using 1 <;> ring

/-- Extension-note `lem:interval`: the coefficient test is `K ≤ K_star`. -/
theorem coefficient_le_one_iff_K_le {A N Q K : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hK : 1 ≤ K) :
    coefficient A N Q K ≤ 1 ↔ K ≤ criticalK A N Q := by
  have hNQ : 1 < 1 + N / Q := by
    have : 0 < N / Q := div_pos hN hQ
    linarith
  have hlog : 0 < Real.log (1 + N / Q) := Real.log_pos hNQ
  rw [coefficient_le_one_iff_log hA hN hQ hK, criticalK]
  constructor <;> intro h
  · have h' : K + 2 ≤ Real.log ((A + N) / A) / Real.log (1 + N / Q) := by
      apply (le_div_iff₀ hlog).mpr
      nlinarith
    linarith
  · have h' : K + 2 ≤ Real.log ((A + N) / A) / Real.log (1 + N / Q) := by
      linarith
    have := (le_div_iff₀ hlog).mp h'
    nlinarith

/-- All positive `ell` admitted by `K = max (ell/A) 1` are precisely those
below `A*K_star`, provided the `K = 1` endpoint itself is admissible. -/
theorem admissible_ell_iff {A N Q ell : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hell : 0 < ell)
    (hstar : 1 ≤ criticalK A N Q) :
    coefficient A N Q (max (ell / A) 1) ≤ 1 ↔
      ell ≤ A * criticalK A N Q := by
  have hone : (1 : ℝ) ≤ max (ell / A) 1 := le_max_right _ _
  rw [coefficient_le_one_iff_K_le hA hN hQ hone, max_le_iff]
  constructor
  · rintro ⟨h, -⟩
    simpa only [mul_comm] using (div_le_iff₀ hA).mp h
  · intro h
    exact ⟨(div_le_iff₀ hA).mpr (by simpa only [mul_comm] using h), hstar⟩

/-- Extension-note criterion: some positive `ell` is OU-admissible exactly
when `1 ≤ K_star`.  The backward witness is `ell = A`, for which `K = 1`. -/
theorem exists_admissible_ell_iff {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    (∃ ell : ℝ, 0 < ell ∧
      coefficient A N Q (max (ell / A) 1) ≤ 1) ↔
      1 ≤ criticalK A N Q := by
  constructor
  · rintro ⟨ell, hell, h⟩
    have hone : (1 : ℝ) ≤ max (ell / A) 1 := le_max_right _ _
    have hle := (coefficient_le_one_iff_K_le hA hN hQ hone).mp h
    exact hone.trans hle
  · intro hstar
    refine ⟨A, hA, ?_⟩
    have hmax : max (A / A) 1 = (1 : ℝ) := by simp [ne_of_gt hA]
    rw [hmax]
    exact (coefficient_le_one_iff_K_le hA hN hQ (by norm_num)).mpr hstar

/-- The exact Gaussian-reference/contact identity cancelling the common
conditional-mean quadratic in frozen `eq:residualdecomposition`. -/
theorem contact_variance_identity {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    1 / A + (contactWeight A N Q - 1) / (A + N + Q) -
      contactWeight A N Q / (A + N) = 0 := by
  have hAN : 0 < A + N := by positivity
  have hANQ : 0 < A + N + Q := by positivity
  dsimp [contactWeight]
  field_simp
  ring

/-- Pure algebra behind frozen `eq:residualdecomposition`.

`D₁,Dh,D₂` are the three marginal Gaussian KL's; `E₁,Eh,E₂` are the
conditional, Gaussian-centered components; `I₁,Ih,I₂` are the three mutual
informations; `q2` is `E‖Q*‖²`; and `B` is the unnormalized cloud quantity.
The first three hypotheses are exactly frozen `eq:meanKL`.  No nonnegativity
of a residual is assumed or proved here. -/
theorem exact_reassembly_algebra
    {β D1 Dh D2 E1 Eh E2 I1 Ih I2 q2 v1 vh v2 B : ℝ}
    (h1 : D1 = E1 + q2 / (2 * v1) - I1)
    (hh : Dh = Eh + q2 / (2 * vh) - Ih)
    (h2 : D2 = E2 + q2 / (2 * v2) - I2)
    (hcontact : q2 / (2 * v1) + (β - 1) * (q2 / (2 * v2)) -
      β * (q2 / (2 * vh)) = 0) :
    D1 + (β - 1) * D2 - β * Dh =
      (E1 - β * Eh) +
      (β * Ih - I1 - (β - 1) * B) +
      (β - 1) * (B - I2 + E2) := by
  rw [h1, hh, h2]
  linear_combination hcontact

/-- Algebraic passage to the traditional conditional-information form.
`J1 = I(Q*;Y₁ | Ŷ₁)` and `Jh = I(Q*;Ŷ₁ | Y₂)`. -/
theorem reassembly_conditional_information_algebra
    {β Rrot I1 Ih I2 B E2 J1 Jh : ℝ}
    (h1 : I1 = Ih + J1) (hh : Ih = I2 + Jh) :
    Rrot + (β * Ih - I1 - (β - 1) * B) +
        (β - 1) * (B - I2 + E2) =
      Rrot + (β - 1) * (Jh + E2) - J1 := by
  rw [h1, hh]
  ring

/-- The normalized degraded contact weight is literally the generic OU weight
at `A = 1 + P_V`, `N = a⁻² - 1`, and `Q = P₂/a²`. -/
theorem degradedWeight_eq_contactWeight (a P₂ v : ℝ) :
    Contact.degradedWeight a P₂ v =
      contactWeight (1 + v) (Contact.extraNoise a) (Contact.normalizedPower a P₂) := by
  unfold Contact.degradedWeight contactWeight Contact.extraNoise
  ring

/-- The traditional frozen `eq:betak` weight agrees with the generic OU
weight in the physical coordinates. -/
theorem weight_eq_contactWeight {a P₂ v : ℝ}
    (ha : a ≠ 0) (hP₂ : P₂ ≠ 0) (hv : 1 + v ≠ 0) :
    Contact.weight a P₂ v =
      contactWeight (1 + v) (Contact.extraNoise a) (Contact.normalizedPower a P₂) :=
  (Contact.weight_eq_degradedWeight ha hP₂ hv).trans
    (degradedWeight_eq_contactWeight a P₂ v)

/-- `A + N` is the intermediate-contact variance `P_V + a⁻²`. -/
theorem physical_variance_sum (a v : ℝ) :
    1 + v + Contact.extraNoise a = v + 1 / a ^ 2 := by
  unfold Contact.extraNoise
  ring

/-- The physical contact precision identity in the generic OU notation. -/
theorem physical_contact_variance_identity {a P₂ v : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hP₂ : 0 < P₂) (hv : 0 ≤ v) :
    1 / (1 + v) +
        (Contact.weight a P₂ v - 1) /
          (v + 1 / a ^ 2 + Contact.normalizedPower a P₂) -
        Contact.weight a P₂ v / (v + 1 / a ^ 2) = 0 := by
  have hA : 0 < 1 + v := by linarith
  have hN : 0 < Contact.extraNoise a := Contact.extraNoise_pos ha ha1
  have hQ : 0 < Contact.normalizedPower a P₂ :=
    Contact.normalizedPower_pos ha hP₂
  have h := contact_variance_identity
    (A := 1 + v) (N := Contact.extraNoise a)
    (Q := Contact.normalizedPower a P₂) hA hN hQ
  rw [← weight_eq_contactWeight ha.ne' hP₂.ne' hA.ne'] at h
  rw [physical_variance_sum] at h
  exact h

/-- The frozen smoothing choice `ell = 8A`, together with `K = max (ell/A) 1`,
really specializes the MGF constant to `8`. -/
theorem frozen_smoothing_constant {A : ℝ} (hA : 0 < A) :
    max (8 * A / A) 1 = (8 : ℝ) := by
  have hA0 : A ≠ 0 := hA.ne'
  rw [mul_div_cancel_right₀ _ hA0]
  norm_num

/-- At the frozen `K = 8` choice, coefficient admissibility is exactly
`8 ≤ K_star`; no universal admissibility assertion is made. -/
theorem frozen_coefficient_le_one_iff {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    coefficient A N Q (max (8 * A / A) 1) ≤ 1 ↔ 8 ≤ criticalK A N Q := by
  rw [frozen_smoothing_constant hA]
  exact coefficient_le_one_iff_K_le hA hN hQ (by norm_num)

/-- A convenient positive lower bound for the physical logarithm
`log ((A+N)/A)`.  It is just Mathlib's
`2x/(x+2) ≤ log(1+x)` after clearing denominators. -/
theorem log_physical_ratio_lower {A N : ℝ} (hA : 0 < A) (hN : 0 < N) :
    2 * N / (N + 2 * A) ≤ Real.log ((A + N) / A) := by
  have hAN : 0 < A + N := by positivity
  have hx : 0 ≤ N / A := (div_pos hN hA).le
  have hlog := Real.le_log_one_add_of_nonneg hx
  have hid : 2 * (N / A) / (N / A + 2) = 2 * N / (N + 2 * A) := by
    have hden : N / A + 2 ≠ 0 := by positivity
    field_simp [hA.ne', hden]
  have harg : (A + N) / A = 1 + N / A := by
    field_simp [hA.ne']
  rw [harg, ← hid]
  exact hlog

/-- A direct sufficient power condition for the frozen `K = 8` coefficient.
The logarithmic bound used here is stronger than the more familiar
`x/(1+x) ≤ log(1+x)` and yields the displayed constants. -/
theorem coefficient_eight_le_one_of_linear_bound {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (hbig : 10 * A + 5 * N ≤ Q) : coefficient A N Q 8 ≤ 1 := by
  apply (coefficient_le_one_iff_log hA hN hQ (K := 8) (by norm_num)).mpr
  have hlogNQ : Real.log (1 + N / Q) ≤ N / Q := by
    have h := Real.log_le_sub_one_of_pos (x := 1 + N / Q) (by positivity)
    linarith
  have hS : 0 < N + 2 * A := by positivity
  have hb : 5 * (N + 2 * A) ≤ Q := by nlinarith
  have hfrac : N / Q ≤ N / (5 * (N + 2 * A)) := by
    apply (div_le_div_iff₀ hQ (by positivity)).mpr
    exact mul_le_mul_of_nonneg_left hb hN.le
  have hmain : 10 * Real.log (1 + N / Q) ≤ 2 * N / (N + 2 * A) := by
    calc
      10 * Real.log (1 + N / Q) ≤ 10 * (N / Q) := by nlinarith
      _ ≤ 10 * (N / (5 * (N + 2 * A))) := by gcongr
      _ = 2 * N / (N + 2 * A) := by field_simp [hS.ne']; ring
  have hfinal := hmain.trans (log_physical_ratio_lower hA hN)
  convert hfinal using 1 <;> ring

/-- The normalized frozen threshold and `0 ≤ P_V ≤ P₁` imply the preceding
linear sufficient condition, hence bound the frozen OU coefficient by one.
This is a scalar coefficient theorem, not an OU entropy-contraction proof. -/
theorem physical_frozen_coefficient_le_one_of_normalizedThreshold
    {a P₁ P₂ v : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hP₂ : 0 < P₂)
    (hv : 0 ≤ v) (hvP : v ≤ P₁)
    (hthreshold : Contact.normalizedThreshold a P₁ P₂) :
    coefficient (1 + v) (Contact.extraNoise a) (Contact.normalizedPower a P₂) 8 ≤ 1 := by
  have hA : 0 < 1 + v := by linarith
  have hN : 0 < Contact.extraNoise a := Contact.extraNoise_pos ha ha1
  have hQ : 0 < Contact.normalizedPower a P₂ :=
    Contact.normalizedPower_pos ha hP₂
  apply coefficient_eight_le_one_of_linear_bound hA hN hQ
  unfold Contact.normalizedThreshold at hthreshold
  nlinarith

/-- Raw-parameter form of the same coefficient check using frozen
`eq:threshold` literally. -/
theorem physical_frozen_coefficient_le_one_of_threshold
    {a P₁ P₂ v : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hP₂ : 0 < P₂)
    (hv : 0 ≤ v) (hvP : v ≤ P₁)
    (hthreshold : Contact.traditionalThreshold a P₁ P₂) :
    coefficient (1 + v) (Contact.extraNoise a) (Contact.normalizedPower a P₂) 8 ≤ 1 :=
  physical_frozen_coefficient_le_one_of_normalizedThreshold ha ha1 hP₂ hv hvP
    ((Contact.normalizedThreshold_iff_traditional ha.ne').mpr hthreshold)

/-- Combining the exact reassembly with the three independently required sign
inputs proves nonnegativity of the reassembled scalar residual.  This theorem
is only the sign/algebra step: it supplies none of the three probabilistic
inputs itself. -/
theorem residual_nonneg_of_reassembly
    {β D1 Dh D2 E1 Eh E2 I1 Ih I2 q2 v1 vh v2 B : ℝ}
    (hβ : 1 ≤ β)
    (h1 : D1 = E1 + q2 / (2 * v1) - I1)
    (hh : Dh = Eh + q2 / (2 * vh) - Ih)
    (h2 : D2 = E2 + q2 / (2 * v2) - I2)
    (hcontact : q2 / (2 * v1) + (β - 1) * (q2 / (2 * v2)) -
      β * (q2 / (2 * vh)) = 0)
    (hrot : 0 ≤ E1 - β * Eh)
    (hpost : 0 ≤ β * Ih - I1 - (β - 1) * B)
    (hcloud : 0 ≤ B - I2 + E2) :
    0 ≤ D1 + (β - 1) * D2 - β * Dh := by
  rw [exact_reassembly_algebra h1 hh h2 hcontact]
  have hβ0 : 0 ≤ β - 1 := sub_nonneg.mpr hβ
  positivity

#print axioms GaussianZ.OU.physical_variance_sum
#print axioms GaussianZ.OU.frozen_smoothing_constant
#print axioms GaussianZ.OU.degradedWeight_eq_contactWeight
#print axioms GaussianZ.OU.weight_eq_contactWeight
#print axioms GaussianZ.OU.physical_contact_variance_identity
#print axioms GaussianZ.OU.frozen_coefficient_le_one_iff
#print axioms GaussianZ.OU.residual_nonneg_of_reassembly
#print axioms GaussianZ.OU.log_physical_ratio_lower
#print axioms GaussianZ.OU.coefficient_eight_le_one_of_linear_bound
#print axioms GaussianZ.OU.physical_frozen_coefficient_le_one_of_normalizedThreshold
#print axioms GaussianZ.OU.physical_frozen_coefficient_le_one_of_threshold
#print axioms GaussianZ.OU.contactWeight_mul_signalFraction
#print axioms GaussianZ.OU.coefficient_eq
#print axioms GaussianZ.OU.coefficient_le_one_iff_log
#print axioms GaussianZ.OU.coefficient_le_one_iff_K_le
#print axioms GaussianZ.OU.admissible_ell_iff
#print axioms GaussianZ.OU.exists_admissible_ell_iff
#print axioms GaussianZ.OU.contact_variance_identity
#print axioms GaussianZ.OU.exact_reassembly_algebra
#print axioms GaussianZ.OU.reassembly_conditional_information_algebra

end
end GaussianZ.OU
