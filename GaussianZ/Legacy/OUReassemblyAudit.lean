import Mathlib

/-!
# Scalar certificates for the frozen Gaussian-Z OU/reassembly argument

This file is independent of both root Lean files.  It checks only algebra:
no channel-code, rate--distortion, entropy, KL, or OU probabilistic theorem is
asserted here.  `A = 1 + P_V`, `N = a⁻² - 1`, and `Q = P₂/a²`.
The general-`ell` statements are the ones used in the separate extension note;
the frozen manuscript specializes `ell = 8 * A`, hence `K = 8`.
-/

namespace GaussianZ.OUReassemblyAudit

noncomputable section

/-- The contact weight from frozen `eq:prices`. -/
def contactBeta (A N Q : ℝ) : ℝ := (A + N) / A * (1 + N / Q)

/-- The OU signal fraction in the physical rotation. -/
def rotationZ (A N : ℝ) : ℝ := A / (A + N)

/-- The coefficient which must be at most one after `lem:rotation`. -/
def rotationCoefficient (A N Q K : ℝ) : ℝ :=
  contactBeta A N Q * rotationZ A N ^ (1 + 1 / (K + 2))

/-- Logarithmic endpoint appearing in the exact general-`K` criterion. -/
def rotationKstar (A N Q : ℝ) : ℝ :=
  Real.log ((A + N) / A) / Real.log (1 + N / Q) - 2

/-- Elementary cancellation `βz = 1 + N/Q` at a physical contact. -/
theorem contactBeta_mul_rotationZ {A N Q : ℝ}
    (hA : 0 < A) (hAN : 0 < A + N) :
    contactBeta A N Q * rotationZ A N = 1 + N / Q := by
  dsimp [contactBeta, rotationZ]
  field_simp

/-- Exact coefficient formula used in both frozen and general-`K` sources. -/
theorem rotationCoefficient_eq {A N Q K : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    rotationCoefficient A N Q K =
      (1 + N / Q) * rotationZ A N ^ (1 / (K + 2)) := by
  have hAN : 0 < A + N := by positivity
  have hz : 0 < rotationZ A N := by dsimp [rotationZ]; positivity
  rw [rotationCoefficient, show 1 + 1 / (K + 2) = 1 / (K + 2) + 1 by ring,
    Real.rpow_add hz, Real.rpow_one]
  calc
    contactBeta A N Q * (rotationZ A N ^ (1 / (K + 2)) * rotationZ A N) =
        (contactBeta A N Q * rotationZ A N) * rotationZ A N ^ (1 / (K + 2)) := by ring
    _ = (1 + N / Q) * rotationZ A N ^ (1 / (K + 2)) := by
      rw [contactBeta_mul_rotationZ hA hAN]

/-- The OU coefficient condition is exactly the displayed logarithmic test. -/
theorem rotationCoefficient_le_one_iff_log {A N Q K : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hK : 1 ≤ K) :
    rotationCoefficient A N Q K ≤ 1 ↔
      Real.log (1 + N / Q) * (K + 2) ≤ Real.log ((A + N) / A) := by
  have hAN : 0 < A + N := by positivity
  have hz : 0 < rotationZ A N := by dsimp [rotationZ]; positivity
  have hNQ : 0 < 1 + N / Q := by positivity
  have hK2 : 0 < K + 2 := by linarith
  rw [rotationCoefficient_eq hA hN hQ]
  have hc : 0 < (1 + N / Q) * rotationZ A N ^ (1 / (K + 2)) := by positivity
  have hiff : (1 + N / Q) * rotationZ A N ^ (1 / (K + 2)) ≤ 1 ↔
      Real.log ((1 + N / Q) * rotationZ A N ^ (1 / (K + 2))) ≤ 0 := by
    simpa only [Real.exp_zero] using
      (Real.log_le_iff_le_exp (x := (1 + N / Q) * rotationZ A N ^ (1 / (K + 2)))
        (y := 0) hc).symm
  rw [hiff, Real.log_mul (ne_of_gt hNQ)
      (ne_of_gt (Real.rpow_pos_of_pos hz _)), Real.log_rpow hz]
  have hlogz : Real.log (rotationZ A N) = -Real.log ((A + N) / A) := by
    rw [rotationZ, Real.log_div (ne_of_gt hA) (ne_of_gt hAN),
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
theorem rotationCoefficient_le_one_iff_K_le {A N Q K : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hK : 1 ≤ K) :
    rotationCoefficient A N Q K ≤ 1 ↔ K ≤ rotationKstar A N Q := by
  have hNQ : 1 < 1 + N / Q := by
    have : 0 < N / Q := div_pos hN hQ
    linarith
  have hlog : 0 < Real.log (1 + N / Q) := Real.log_pos hNQ
  rw [rotationCoefficient_le_one_iff_log hA hN hQ hK, rotationKstar]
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
    (hstar : 1 ≤ rotationKstar A N Q) :
    rotationCoefficient A N Q (max (ell / A) 1) ≤ 1 ↔
      ell ≤ A * rotationKstar A N Q := by
  have hone : (1 : ℝ) ≤ max (ell / A) 1 := le_max_right _ _
  rw [rotationCoefficient_le_one_iff_K_le hA hN hQ hone, max_le_iff]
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
      rotationCoefficient A N Q (max (ell / A) 1) ≤ 1) ↔
      1 ≤ rotationKstar A N Q := by
  constructor
  · rintro ⟨ell, hell, h⟩
    have hone : (1 : ℝ) ≤ max (ell / A) 1 := le_max_right _ _
    have hle := (rotationCoefficient_le_one_iff_K_le hA hN hQ hone).mp h
    exact hone.trans hle
  · intro hstar
    refine ⟨A, hA, ?_⟩
    have hmax : max (A / A) 1 = (1 : ℝ) := by simp [ne_of_gt hA]
    rw [hmax]
    exact (rotationCoefficient_le_one_iff_K_le hA hN hQ (by norm_num)).mpr hstar

/-- The exact Gaussian-reference/contact identity cancelling the common
conditional-mean quadratic in frozen `eq:residualdecomposition`. -/
theorem contact_variance_identity {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    1 / A + (contactBeta A N Q - 1) / (A + N + Q) -
      contactBeta A N Q / (A + N) = 0 := by
  have hAN : 0 < A + N := by positivity
  have hANQ : 0 < A + N + Q := by positivity
  dsimp [contactBeta]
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

#print axioms GaussianZ.OUReassemblyAudit.contactBeta_mul_rotationZ
#print axioms GaussianZ.OUReassemblyAudit.rotationCoefficient_eq
#print axioms GaussianZ.OUReassemblyAudit.rotationCoefficient_le_one_iff_log
#print axioms GaussianZ.OUReassemblyAudit.rotationCoefficient_le_one_iff_K_le
#print axioms GaussianZ.OUReassemblyAudit.admissible_ell_iff
#print axioms GaussianZ.OUReassemblyAudit.exists_admissible_ell_iff
#print axioms GaussianZ.OUReassemblyAudit.contact_variance_identity
#print axioms GaussianZ.OUReassemblyAudit.exact_reassembly_algebra
#print axioms GaussianZ.OUReassemblyAudit.reassembly_conditional_information_algebra

end
end GaussianZ.OUReassemblyAudit
