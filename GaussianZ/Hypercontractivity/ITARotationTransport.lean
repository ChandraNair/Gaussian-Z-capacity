/-
# The affine-transport and coefficient justifications in the component-rotation proof

Section 4.4 identifies the original and noised conditional divergences with the
heat-flow profile by pushing forward along the invertible affine maps
`S_v(y) = (y-q)/sqrt v`, and checks two scalar coefficient gates coming from the
enlarged contact margin.  This file restates those steps as declarations in the
Hypercontractivity series.
-/

import GaussianZ.AffineRotationEndpoints
import GaussianZ.RotationArithmetic

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

namespace GaussianZ.ITARotationTransport

open GaussianZ.V11

variable {n : ℕ}

/-! ## Affine standardization -/

/-- Standardization sends the Gaussian reference `N(q, a I)` to `gamma_I`. -/
theorem normalization_maps_gaussian (q : Block n) {a : ℝ} (ha : 0 < a) :
    (isotropicGaussian q a).map (normalizationEquiv q a ha) = stdGaussian (Block n) :=
  GaussianZ.V11.normalization_maps_gaussian q ha

/-- A `(K a)`-subgaussian residual becomes `K`-subgaussian after standardization. -/
theorem normalization_subgaussian (P : Measure (Block n)) (q : Block n) {a K : ℝ}
    (ha : 0 < a) (hSub : GaussianZ.V11.DirectionalSubgaussianAbout (K * a) P q) :
    GaussianZ.V11.DirectionalSubgaussian K (P.map (normalizationEquiv q a ha)) :=
  GaussianZ.V11.normalization_subgaussian P q ha hSub

/-- Standardization about the conditional mean produces a centered law. -/
theorem normalization_mean_zero (P : Measure (Block n)) [IsProbabilityMeasure P]
    (q : Block n) {a : ℝ} (ha : 0 < a) (hP : HasFiniteSecondMoment P)
    (hMean : mean P = q) :
    mean (P.map (normalizationEquiv q a ha)) = 0 :=
  GaussianZ.V11.normalization_mean_zero P q ha hP hMean

/-- Adding independent Gaussian noise then standardizing is OU smoothing at `a/(a+N₂)`. -/
theorem normalized_independentSum_eq_ouSmoothing (P : Measure (Block n))
    [IsProbabilityMeasure P] (q : Block n) {a b N₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hN₂ : 0 < N₂) (hEq : b = a + N₂) :
    (independentSum P (isotropicGaussian 0 N₂)).map (normalizationEquiv q b hb) =
      ouSmoothing (P.map (normalizationEquiv q a ha)) (a / b) :=
  GaussianZ.V11.normalized_independentSum_eq_ouSmoothing P q ha hb hN₂ hEq

/-- The same identity including the zero-noise endpoint `N₂ = 0`. -/
theorem normalized_independentSum_eq_ouSmoothing_of_nonneg (P : Measure (Block n))
    [IsProbabilityMeasure P] (q : Block n) {a N₂ : ℝ} (ha : 0 < a) (hN₂ : 0 ≤ N₂) :
    let b := a + N₂
    (independentSum P (isotropicGaussian 0 N₂)).map
        (normalizationEquiv q b (by positivity)) =
      ouSmoothing (P.map (normalizationEquiv q a ha)) (a / b) :=
  GaussianZ.V11.normalized_independentSum_eq_ouSmoothing_of_nonneg P q ha hN₂

/-- KL invariance identifies the unit-reference and actual conditional divergences. -/
theorem normalization_kl (P : Measure (Block n)) [IsProbabilityMeasure P]
    (q : Block n) {a : ℝ} (ha : 0 < a) :
    KL (P.map (normalizationEquiv q a ha)) (stdGaussian (Block n)) =
      KL P (isotropicGaussian q a) :=
  GaussianZ.V11.normalization_kl P q ha

theorem normalization_klReal (P : Measure (Block n)) [IsProbabilityMeasure P]
    (q : Block n) {a : ℝ} (ha : 0 < a) :
    KLReal (P.map (normalizationEquiv q a ha)) (stdGaussian (Block n)) =
      KLReal P (isotropicGaussian q a) :=
  GaussianZ.V11.normalization_klReal P q ha

theorem normalized_affine_kl_identities (P : Measure (Block n)) [IsProbabilityMeasure P]
    (q : Block n) {a N₂ : ℝ} (ha : 0 < a) (hN₂ : 0 ≤ N₂) :
    let T := independentSum P (isotropicGaussian 0 N₂)
    KL (P.map (normalizationEquiv q a ha)) (stdGaussian (Block n)) =
        KL P (isotropicGaussian q a) ∧
      KL (ouSmoothing (P.map (normalizationEquiv q a ha)) (a / (a + N₂)))
          (stdGaussian (Block n)) = KL T (isotropicGaussian q (a + N₂)) :=
  GaussianZ.V11.normalized_affine_kl_identities P q ha hN₂

theorem normalized_affine_klReal_identities (P : Measure (Block n)) [IsProbabilityMeasure P]
    (q : Block n) {a N₂ : ℝ} (ha : 0 < a) (hN₂ : 0 ≤ N₂) :
    let T := independentSum P (isotropicGaussian 0 N₂)
    KLReal (P.map (normalizationEquiv q a ha)) (stdGaussian (Block n)) =
        KLReal P (isotropicGaussian q a) ∧
      KLReal (ouSmoothing (P.map (normalizationEquiv q a ha)) (a / (a + N₂)))
          (stdGaussian (Block n)) = KLReal T (isotropicGaussian q (a + N₂)) :=
  GaussianZ.V11.normalized_affine_klReal_identities P q ha hN₂

theorem noised_affine_kl_ne_top (P : Measure (Block n)) [IsProbabilityMeasure P]
    (q : Block n) {a N₂ : ℝ} (ha : 0 < a) (hN₂ : 0 ≤ N₂)
    (hFin : KL P (isotropicGaussian q a) ≠ ∞) :
    KL (independentSum P (isotropicGaussian 0 N₂))
      (isotropicGaussian q (a + N₂)) ≠ ∞ :=
  GaussianZ.V11.noised_affine_kl_ne_top P q ha hN₂ hFin

/-! ## The two coefficient residuals and the contact-margin gates -/

/-- Exact upper-branch residual, with `beta=(1+x)(1+x/r)` and `t=1/(1+x)`. -/
theorem upper_residual_eq (x r K : ℝ) (hx : 0 ≤ x) (hr : 0 < r) (hK : 1 ≤ K) :
    1 - ((1 + x) * (1 + x / r)) *
      ((1 / (1 + x)) - (1 - 1 / (1 + x)) / (K + 2)) =
      x * (r + x - K - 2) / (r * (K + 2)) :=
  one_sub_beta_upper x r K hx hr hK

/-- Exact lower-branch residual. -/
theorem lower_residual_eq (x r K : ℝ) (hx : 0 ≤ x) (hr : 0 < r) (hK : 1 ≤ K) :
    1 - ((1 + x) * (1 + x / r)) *
      ((1 / (1 + x)) * (1 - 1 / (3 + 2 * (1 / (1 + x)) * (K - 1)))) =
      (r * (1 + x) - 2 * x * (K + x)) / (r * (2 * K + 3 * x + 1)) :=
  one_sub_beta_lower x r K hx hr hK

/-- The contact margin makes both rotation coefficient gates hold. -/
theorem contact_margin_gates (x r K : ℝ) (hx : 0 ≤ x) (hK : 1 ≤ K)
    (hr : r = K ^ 2)
    (hmargin : 8 * K ≤ 1 + r - 3 * x +
      4 * (x * (r / ((1 + x) * (r + x))))) :
    let beta := (1 + x) * (1 + x / r)
    let z := 1 / (1 + x)
    beta * (z - (1 - z) / (K + 2)) ≤ 1 ∧
    beta * (z * (1 - 1 / (3 + 2 * (K - 1) * z))) ≤ 1 := by
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    contact_rotation_coefficients_le_one x r K hx hK hr hmargin

/-- Strict gates in the genuinely noisy case `x > 0`. -/
theorem contact_margin_strict_gates (x r K : ℝ) (hx : 0 < x) (hK : 1 ≤ K)
    (hr : r = K ^ 2)
    (hmargin : 8 * K ≤ 1 + r - 3 * x +
      4 * (x * (r / ((1 + x) * (r + x))))) :
    let beta := (1 + x) * (1 + x / r)
    let z := 1 / (1 + x)
    beta * (z - (1 - z) / (K + 2)) < 1 ∧
    beta * (z * (1 - 1 / (3 + 2 * (K - 1) * z))) < 1 := by
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    contact_rotation_coefficients_lt_one x r K hx hK hr hmargin

end GaussianZ.ITARotationTransport
