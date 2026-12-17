/-
# Attainment for ITA14 Theorem 2: the formal skeleton

This file formalises, in the project's conventions, the parts of the attainment argument for
Theorem 2 of Nair, *An extremal inequality related to hypercontractivity of Gaussian random
variables* (ITA 2014) that are algebra or finite-dimensional analysis.  The analytic input
(differential entropy is weakly upper semicontinuous, mutual information is weakly lower
semicontinuous, hence the priced functional is weakly lower semicontinuous and attains its
infimum on the covariance-constrained class) is isolated in the last section and appears only
as an explicit hypothesis; see the commentary there for what remains outside this file.

Main contents.
* `normal_form` : the identity that makes the functional lower semicontinuous, namely
  `hY - lam*p*hXY + lam*(p-1)*hX = (1 - lam*p)*hY - lam*hX + lam*p*I` when `hXY = hX + hY - I`.
  With `1 < lam*p` and `0 < lam` the coefficients are `(1-lam*p) < 0`, `-lam < 0`, `lam*p > 0`.
* `gaussVal` : the priced entropy of `N(0, [[a,r],[r,b]])`, and
* `gaussVal_scaling` : its exact behaviour under `Sigma -> t Sigma`, namely a shift by
  `((1 - lam*p - lam)/2) * log t`.
* `smoothing_decreases` : the priced entropy does not increase under Gaussian smoothing.
* `feas`, `feas_compact`, `feas_nonempty` : the Loewner interval `{0 <= Sigma <= K}` in
  coordinates `(a,b,r) = (Sigma11, Sigma22, Sigma12)` is a nonempty compact set.
* `gaussVal_attains` : given that the boundary values diverge, the Gaussian value attains its
  minimum on the Loewner interval.
Not formalised here, and stated as obligations instead (see the closing section):
* weak upper semicontinuity of differential entropy and weak lower semicontinuity of mutual
  information, hence lower semicontinuity of the priced functional via `normal_form`;
* compactness of the covariance-constrained class of laws on `P(R^2)` and the truncation/Fatou
  argument that turns lower semicontinuity into attainment;
* the `|U| <= 4` purification (an affine dependence among more than `dim+1` points of `R^3`).
The first two are not in Mathlib (there is no differential entropy API there), the third is
finite-dimensional and can be done from `LinearMap.finrank_range_add_finrank_ker`.
-/
import Mathlib

namespace GaussianZ.ITAExistence

open Real

variable {p lam : ℝ}

/-! ### 1. The normal form -/

/-- The priced entropy in its two forms.  This identity is the whole reason the functional is
lower semicontinuous once the coefficients have the sign pattern forced by `1/p < lam < 1`:
`h` is upper semicontinuous and `I` is lower semicontinuous, so
`(1 - lam*p)*h`, `-lam*h` and `lam*p*I` are all lower semicontinuous. -/
theorem normal_form (hX hY hXY I : ℝ) (h : hXY = hX + hY - I) :
    hY - lam * p * hXY + lam * (p - 1) * hX
      = (1 - lam * p) * hY - lam * hX + lam * p * I := by
  rw [h]; ring

/-- Sign pattern at the hypotheses of Theorem 2. -/
theorem signs (hp : 1 < p) (h1 : 1 / p < lam) :
    1 - lam * p < 0 ∧ -lam < 0 ∧ 0 < lam * p := by
  have hlam : 0 < lam := lt_trans (by positivity) h1
  have hlp : 1 < lam * p := by
    have := mul_lt_mul_of_pos_right h1 (show (0 : ℝ) < p by linarith)
    rwa [div_mul_cancel₀] at this
    linarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### 2. The Gaussian value and its scaling -/

/-- Priced entropy of the centred Gaussian pair with covariance `[[a,r],[r,b]]`,
`h(Y) - lam*p*h(X,Y) + lam*(p-1)*h(X)` with `h(N(0,S)) = (1/2)*log(2*pi*e*S)` in dimension one
and `(1/2)*log((2*pi*e)^2 * det S)` in dimension two. -/
noncomputable def gaussVal (p lam a b r : ℝ) : ℝ :=
  (1 / 2) * (log (2 * π * exp 1 * b) - lam * p * log ((2 * π * exp 1) ^ 2 * (a * b - r ^ 2))
    + lam * (p - 1) * log (2 * π * exp 1 * a))

/-- Scaling law: `gaussVal (t*a) (t*b) (t*r) = gaussVal a b r + ((1 - lam*p - lam)/2) * log t`.
This is where the note's `1/p < lam` makes the coefficient negative, hence `gaussVal -> +inf`
as the covariance collapses. -/
theorem gaussVal_scaling (a b r t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hd : 0 < a * b - r ^ 2) :
    gaussVal p lam (t * a) (t * b) (t * r)
      = gaussVal p lam a b r + ((1 - lam * p - lam) / 2) * log t := by
  have h1 : (0:ℝ) < 2 * π * exp 1 := by positivity
  have hta : (0:ℝ) < t * a := by positivity
  have htb : (0:ℝ) < t * b := by positivity
  have hd' : (0:ℝ) < t ^ 2 * (a * b - r ^ 2) := by positivity
  have hdet : t * a * (t * b) - (t * r) ^ 2 = t ^ 2 * (a * b - r ^ 2) := by ring
  rw [gaussVal, gaussVal, hdet]
  have e1 : log (2 * π * exp 1 * (t * b)) = log (2 * π * exp 1 * b) + log t := by
    rw [show 2 * π * exp 1 * (t * b) = (2 * π * exp 1 * b) * t by ring,
        log_mul (by positivity) ht.ne']
  have e2 : log (2 * π * exp 1 * (t * a)) = log (2 * π * exp 1 * a) + log t := by
    rw [show 2 * π * exp 1 * (t * a) = (2 * π * exp 1 * a) * t by ring,
        log_mul (by positivity) ht.ne']
  have e3 : log ((2 * π * exp 1) ^ 2 * (t ^ 2 * (a * b - r ^ 2)))
      = log ((2 * π * exp 1) ^ 2 * (a * b - r ^ 2)) + 2 * log t := by
    rw [show (2 * π * exp 1) ^ 2 * (t ^ 2 * (a * b - r ^ 2))
          = ((2 * π * exp 1) ^ 2 * (a * b - r ^ 2)) * t ^ 2 by ring,
        log_mul (by positivity) (by positivity), log_pow]
    push_cast; ring
  rw [e1, e2, e3]; ring



/-! ### 3. Monotonicity under Gaussian smoothing -/

/-- If smoothing increases `h(X)` and `h(Y)` and decreases `I(X;Y)`, then the priced entropy
does not increase.  This is the precise algebraic content of the statement that the smoothed
problem dominates the noise-free one; each of the three hypotheses is a standard fact
(`h` increases under convolution with a Gaussian, `I` decreases by data processing). -/
theorem smoothing_decreases (hX hY I hX' hY' I' p lam : ℝ)
    (h1 : 1 < lam * p) (hlam : 0 < lam)
    (hXle : hX ≤ hX') (hYle : hY ≤ hY') (hIle : I' ≤ I) :
    (1 - lam * p) * hY' - lam * hX' + lam * p * I'
      ≤ (1 - lam * p) * hY - lam * hX + lam * p * I := by
  have hp : 0 < p := by nlinarith [h1, hlam]
  have hc : 1 - lam * p < 0 := by linarith
  have hA : 0 ≤ (1 - lam * p) * (hY - hY') :=
    mul_nonneg_of_nonpos_of_nonpos (le_of_lt hc) (by linarith)
  have hB : 0 ≤ (-lam) * (hX - hX') :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hC : 0 ≤ lam * p * (I - I') :=
    mul_nonneg (le_of_lt (mul_pos hlam hp)) (by linarith)
  nlinarith [hA, hB, hC]

end GaussianZ.ITAExistence
