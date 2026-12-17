import Mathlib

/-!
Independent audit of the orthogonal rotation and the two algebraic branch
conditions in `Expanded LaTeX manuscript(1).tex`, Section "A Gaussian rotation
for the conditional divergence" and Section "Optimizing the width".

No probability statement is assumed as an axiom here.  The first lemmas are the
exact orthogonal/PSD certificate.  The later lemmas prove the coefficient
algebra from the optimized-width contact margin.
-/

open Real

noncomputable section

/-- The first coordinate of the 45-degree rotation. -/
def rotPlus (x y : ℝ) : ℝ := (x + y) / Real.sqrt 2

/-- The second coordinate of the 45-degree rotation. -/
def rotMinus (x y : ℝ) : ℝ := (x - y) / Real.sqrt 2

lemma sqrt_two_ne : Real.sqrt (2 : ℝ) ≠ 0 := by positivity

lemma sqrt_two_mul_self : Real.sqrt (2 : ℝ) * Real.sqrt 2 = 2 := by
  exact Real.mul_self_sqrt (by norm_num)

/-- The rotation preserves the bilinear form.  Applying this entrywise to
`R (Σ ⊕ I) Rᵀ` proves that the rotated covariance is PSD whenever `Σ` is PSD. -/
theorem rot_inner (x y u v : ℝ) :
    rotPlus x y * rotPlus u v + rotMinus x y * rotMinus u v = x * u + y * v := by
  unfold rotPlus rotMinus
  field_simp [sqrt_two_ne]
  rw [show Real.sqrt (2 : ℝ) ^ 2 = 2 by exact Real.sq_sqrt (by norm_num)]
  ring

/-- The displayed rotation is an isometry, hence has no hidden covariance
feasibility restriction beyond positive semidefiniteness of the input. -/
theorem rot_sum_sq (x y : ℝ) :
    rotPlus x y ^ 2 + rotMinus x y ^ 2 = x ^ 2 + y ^ 2 := by
  simpa [pow_two] using rot_inner x y x y

/-- The two variances after rotation and their cross-covariance, in scalar
covariance coordinates, still come from an orthogonal congruence. -/
theorem rotated_covariance_entries (s : ℝ) :
    let vp := (s + 1) / 2
    let vm := (s + 1) / 2
    let c := (s - 1) / 2
    vp * vm - c ^ 2 = s := by
  dsimp
  ring

/-- `beta = (1+x)(1+x/r)` and `z = 1/(1+x)` give `beta*z = 1+x/r`. -/
theorem contact_beta_mul_z (x r : ℝ) (hx : 0 ≤ x) (hr : 0 < r) :
    ((1 + x) * (1 + x / r)) * (1 / (1 + x)) = 1 + x / r := by
  have hx1 : 1 + x ≠ 0 := by positivity
  field_simp [hx1, ne_of_gt hr]

/-- Exact residual for the upper (`1/2 ≤ z`) rotation coefficient. -/
theorem one_sub_beta_upper (x r K : ℝ) (hx : 0 ≤ x) (hr : 0 < r)
    (hK : 1 ≤ K) :
    1 - ((1 + x) * (1 + x / r)) *
      ((1 / (1 + x)) - (1 - 1 / (1 + x)) / (K + 2)) =
      x * (r + x - K - 2) / (r * (K + 2)) := by
  have hx1 : 1 + x ≠ 0 := by positivity
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hK2 : K + 2 ≠ 0 := by positivity
  field_simp [hx1, hr0, hK2]
  ring

/-- Exact residual for the lower (`0 ≤ z ≤ 1/2`) rotation coefficient. -/
theorem one_sub_beta_lower (x r K : ℝ) (hx : 0 ≤ x) (hr : 0 < r)
    (hK : 1 ≤ K) :
    1 - ((1 + x) * (1 + x / r)) *
      ((1 / (1 + x)) * (1 - 1 / (3 + 2 * (1 / (1 + x)) * (K - 1)))) =
      (r * (1 + x) - 2 * x * (K + x)) / (r * (2 * K + 3 * x + 1)) := by
  have hx1 : 1 + x ≠ 0 := by positivity
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hden : 2 * K + 3 * x + 1 ≠ 0 := by positivity
  field_simp [hx1, hr0, hden]
  ring

/-- The upper coefficient is at most one exactly under the manuscript's side
condition `K+2 ≤ r+x`. -/
theorem beta_upper_le_one (x r K : ℝ) (hx : 0 ≤ x) (hr : 0 < r)
    (hK : 1 ≤ K) (hside : K + 2 ≤ r + x) :
    ((1 + x) * (1 + x / r)) *
      ((1 / (1 + x)) - (1 - 1 / (1 + x)) / (K + 2)) ≤ 1 := by
  have hres := one_sub_beta_upper x r K hx hr hK
  have hden : 0 < r * (K + 2) := mul_pos hr (by linarith)
  have hnum : 0 ≤ x * (r + x - K - 2) := mul_nonneg hx (by linarith)
  have : 0 ≤ 1 - ((1 + x) * (1 + x / r)) *
      ((1 / (1 + x)) - (1 - 1 / (1 + x)) / (K + 2)) := by
    rw [hres]
    exact div_nonneg hnum hden.le
  linarith

/-- The lower coefficient is at most one under the manuscript's displayed
side condition. -/
theorem beta_lower_le_one (x r K : ℝ) (hx : 0 ≤ x) (hr : 0 < r)
    (hK : 1 ≤ K)
    (hside : x * (2 + 2 * (K - 1) / (1 + x)) ≤ r) :
    ((1 + x) * (1 + x / r)) *
      ((1 / (1 + x)) * (1 - 1 / (3 + 2 * (1 / (1 + x)) * (K - 1)))) ≤ 1 := by
  have hx1 : 0 < 1 + x := by positivity
  have hres := one_sub_beta_lower x r K hx hr hK
  have heq : r * (1 + x) - 2 * x * (K + x) =
      (1 + x) * (r - x * (2 + 2 * (K - 1) / (1 + x))) := by
    field_simp [ne_of_gt hx1]
    ring
  have hnum : 0 ≤ r * (1 + x) - 2 * x * (K + x) := by
    rw [heq]
    exact mul_nonneg hx1.le (by linarith)
  have hden : 0 < r * (2 * K + 3 * x + 1) :=
    mul_pos hr (by linarith)
  have : 0 ≤ 1 - ((1 + x) * (1 + x / r)) *
      ((1 / (1 + x)) * (1 - 1 / (3 + 2 * (1 / (1 + x)) * (K - 1)))) := by
    rw [hres]
    exact div_nonneg hnum hden.le
  linarith

/-- From the contact margin and `K = sqrt r`, the two side conditions used in
Section "Optimizing the width" hold strictly.  Here `u = x*theta`; the only
property needed of theta is `x*theta < 1`. -/
theorem contact_side_conditions (x r K u : ℝ)
    (hx : 0 ≤ x) (hK : 1 ≤ K) (hr : r = K ^ 2) (hu : u < 1)
    (hmargin : 8 * K ≤ 1 + r - 3 * x + 4 * u) :
    K + 2 < r + x ∧ x * (2 + 2 * (K - 1) / (1 + x)) < r := by
  have hx1 : 0 < 1 + x := by positivity
  have hrpos : 0 < r := by rw [hr]; nlinarith
  have h3x : 3 * x < r + 5 - 8 * K := by linarith
  have haug : 0 < K ^ 2 - 8 * K + 5 := by nlinarith [hx]
  have hK7 : 7 < K := by
    by_contra hnot
    have hk7 : K ≤ 7 := le_of_not_gt hnot
    have hprod : 0 ≤ (K - 1) * (7 - K) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hupper : K + 2 < r + x := by
    have hprod : 0 < (K - 2) * (K + 1) :=
      mul_pos (by linarith) (by linarith)
    rw [hr]
    nlinarith
  have hfrac : x / (1 + x) ≤ 1 := by
    exact (div_le_one hx1).2 (by linarith)
  have hmul : (2 * (K - 1)) * (x / (1 + x)) ≤ 2 * (K - 1) := by
    simpa using mul_le_mul_of_nonneg_left hfrac (show 0 ≤ 2 * (K - 1) by linarith)
  have hrewrite : x * (2 + 2 * (K - 1) / (1 + x)) =
      2 * x + (2 * (K - 1)) * (x / (1 + x)) := by
    field_simp [ne_of_gt hx1]
  have hfirst : x * (2 + 2 * (K - 1) / (1 + x)) ≤ 2 * x + 2 * (K - 1) := by
    rw [hrewrite]
    linarith
  have hsecond : 2 * x + 2 * (K - 1) < (2 * r + 4 - 10 * K) / 3 := by
    linarith
  have hthird : (2 * r + 4 - 10 * K) / 3 < r := by
    have : 0 < K := by linarith
    nlinarith
  exact ⟨hupper, lt_of_le_of_lt hfirst (hsecond.trans hthird)⟩

/-- The physical contact value satisfies `x*theta < 1`, with the denominator
written in the exact normalized form used in the manuscript. -/
theorem contact_x_theta_lt_one (x r : ℝ) (hx : 0 ≤ x) (hr : 0 < r) :
    x * (r / ((1 + x) * (r + x))) < 1 := by
  have hx1 : 0 < 1 + x := by positivity
  have hrx : 0 < r + x := by positivity
  have hden : 0 < (1 + x) * (r + x) := mul_pos hx1 hrx
  rw [show x * (r / ((1 + x) * (r + x))) = (x * r) / ((1 + x) * (r + x)) by ring]
  apply (div_lt_one hden).2
  nlinarith [sq_nonneg x]

/-- Combined exact rotation-coefficient audit at the minimizing width
`K = sqrt r`.  No numerical approximation or extra logarithmic width test is
used. -/
theorem contact_rotation_coefficients_le_one (x r K : ℝ)
    (hx : 0 ≤ x) (hK : 1 ≤ K) (hr : r = K ^ 2)
    (hmargin : 8 * K ≤ 1 + r - 3 * x +
      4 * (x * (r / ((1 + x) * (r + x))))) :
    let beta := (1 + x) * (1 + x / r)
    let z := 1 / (1 + x)
    beta * (z - (1 - z) / (K + 2)) ≤ 1 ∧
    beta * (z * (1 - 1 / (3 + 2 * z * (K - 1)))) ≤ 1 := by
  have hrpos : 0 < r := by rw [hr]; nlinarith
  have hu := contact_x_theta_lt_one x r hx hrpos
  have hsides := contact_side_conditions x r K
    (x * (r / ((1 + x) * (r + x)))) hx hK hr hu hmargin
  dsimp only
  exact ⟨beta_upper_le_one x r K hx hrpos hK hsides.1.le,
    beta_lower_le_one x r K hx hrpos hK hsides.2.le⟩

/-- Strict version of the upper estimate in the genuine noisy case `x>0`. -/
theorem beta_upper_lt_one (x r K : ℝ) (hx : 0 < x) (hr : 0 < r)
    (hK : 1 ≤ K) (hside : K + 2 < r + x) :
    ((1 + x) * (1 + x / r)) *
      ((1 / (1 + x)) - (1 - 1 / (1 + x)) / (K + 2)) < 1 := by
  have hres := one_sub_beta_upper x r K hx.le hr hK
  have hden : 0 < r * (K + 2) := mul_pos hr (by linarith)
  have hnum : 0 < x * (r + x - K - 2) := mul_pos hx (by linarith)
  have hpos : 0 < 1 - ((1 + x) * (1 + x / r)) *
      ((1 / (1 + x)) - (1 - 1 / (1 + x)) / (K + 2)) := by
    rw [hres]
    exact div_pos hnum hden
  linarith

/-- Strict version of the lower estimate in the genuine noisy case `x>0`. -/
theorem beta_lower_lt_one (x r K : ℝ) (hx : 0 < x) (hr : 0 < r)
    (hK : 1 ≤ K)
    (hside : x * (2 + 2 * (K - 1) / (1 + x)) < r) :
    ((1 + x) * (1 + x / r)) *
      ((1 / (1 + x)) * (1 - 1 / (3 + 2 * (1 / (1 + x)) * (K - 1)))) < 1 := by
  have hx1 : 0 < 1 + x := by positivity
  have hres := one_sub_beta_lower x r K hx.le hr hK
  have heq : r * (1 + x) - 2 * x * (K + x) =
      (1 + x) * (r - x * (2 + 2 * (K - 1) / (1 + x))) := by
    field_simp [ne_of_gt hx1]
    ring
  have hnum : 0 < r * (1 + x) - 2 * x * (K + x) := by
    rw [heq]
    exact mul_pos hx1 (by linarith)
  have hden : 0 < r * (2 * K + 3 * x + 1) := mul_pos hr (by linarith)
  have hpos : 0 < 1 - ((1 + x) * (1 + x / r)) *
      ((1 / (1 + x)) * (1 - 1 / (3 + 2 * (1 / (1 + x)) * (K - 1)))) := by
    rw [hres]
    exact div_pos hnum hden
  linarith

/-- Strict coefficient contraction at every feasible physical contact, where
`N>0` and `A>0` imply `x>0`. -/
theorem contact_rotation_coefficients_lt_one (x r K : ℝ)
    (hx : 0 < x) (hK : 1 ≤ K) (hr : r = K ^ 2)
    (hmargin : 8 * K ≤ 1 + r - 3 * x +
      4 * (x * (r / ((1 + x) * (r + x))))) :
    let beta := (1 + x) * (1 + x / r)
    let z := 1 / (1 + x)
    beta * (z - (1 - z) / (K + 2)) < 1 ∧
    beta * (z * (1 - 1 / (3 + 2 * z * (K - 1)))) < 1 := by
  have hrpos : 0 < r := by rw [hr]; nlinarith
  have hu := contact_x_theta_lt_one x r hx.le hrpos
  have hsides := contact_side_conditions x r K
    (x * (r / ((1 + x) * (r + x)))) hx.le hK hr hu hmargin
  dsimp only
  exact ⟨beta_upper_lt_one x r K hx hrpos hK hsides.1,
    beta_lower_lt_one x r K hx hrpos hK hsides.2⟩

end
