import GaussianZ.V11.ComponentRotation
import GaussianZ.V11.OUEndpoints

/-!
# Affine rotation transport, including the zero-noise and zero-block endpoints

This file does not assume an OU contraction. It proves the measure and KL
identities used to specialize a unit-Gaussian rotation estimate to conditional
channel components. The positive-noise identity is the public
`normalized_independentSum_eq_ouSmoothing`; the `N₂ = 0` case is proved here
by identifying both independent sums with the original measure.
-/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory WithLp Matrix Complex
open scoped ENNReal RealInnerProductSpace

namespace GaussianZ.V11

/-- A zero-covariance isotropic Gaussian is the point mass at its mean. -/
theorem isotropicGaussian_zero_eq_dirac {n : ℕ} (q : Block n) :
    isotropicGaussian q 0 = Measure.dirac q := by
  simp [isotropicGaussian, multivariateGaussian]

/-- Adding zero-variance Gaussian noise leaves a probability law unchanged. -/
theorem independentSum_isotropicGaussian_zero {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] :
    independentSum P (isotropicGaussian 0 0) = P := by
  rw [isotropicGaussian_zero_eq_dirac]
  unfold independentSum
  rw [Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
  have hfun : ((fun x : Block n × Block n => x.1 + x.2) ∘
      fun x : Block n => (x, 0)) = id := by
    funext x
    simp
  rw [hfun, Measure.map_id]

/-- At signal fraction one, OU smoothing is exactly the original law. -/
theorem ouSmoothing_one {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] : ouSmoothing P 1 = P := by
  unfold ouSmoothing
  norm_num

/-- At signal fraction zero, OU smoothing is exactly the independent standard
Gaussian. -/
theorem ouSmoothing_zero {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] : ouSmoothing P 0 = stdGaussian (Block n) := by
  unfold ouSmoothing
  norm_num

/-- Unconditional lower rotation endpoint `z = 0`. -/
theorem rotation_lower_zero {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (K : ℝ) :
    KL (ouSmoothing P 0) (stdGaussian (Block n)) ≠ ∞ ∧
      KLReal (ouSmoothing P 0) (stdGaussian (Block n)) ≤
        (0 * (1 - 1 / (3 + 2 * 0 * (K - 1)))) *
          KLReal P (stdGaussian (Block n)) := by
  rw [ouSmoothing_zero]
  constructor
  · change klDiv (stdGaussian (Block n)) (stdGaussian (Block n)) ≠ ∞
    simp
  · change (klDiv (stdGaussian (Block n)) (stdGaussian (Block n))).toReal ≤ _
    simp

/-- The upper rotation endpoint is an equality whenever the input divergence
is finite. -/
theorem rotation_upper_one {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (K : ℝ)
    (hFin : KL P (stdGaussian (Block n)) ≠ ∞) :
    KL (ouSmoothing P 1) (stdGaussian (Block n)) ≠ ∞ ∧
      KLReal (ouSmoothing P 1) (stdGaussian (Block n)) =
        (1 - (1 - 1) / (K + 2)) * KLReal P (stdGaussian (Block n)) := by
  rw [ouSmoothing_one]
  exact ⟨hFin, by ring⟩

/-- Unit-reference KL is invariant under the affine standardization map. -/
theorem normalization_kl {n : ℕ} (P : Measure (Block n)) [IsProbabilityMeasure P]
    (q : Block n) {a : ℝ} (ha : 0 < a) :
    KL (P.map (normalizationEquiv q a ha)) (stdGaussian (Block n)) =
      KL P (isotropicGaussian q a) := by
  have h := RelativeEntropy.klDiv_map_equiv P (isotropicGaussian q a)
    (normalizationEquiv q a ha)
  rwa [normalization_maps_gaussian q ha] at h

/-- Real-valued form of `normalization_kl`; no finiteness is manufactured. -/
theorem normalization_klReal {n : ℕ} (P : Measure (Block n)) [IsProbabilityMeasure P]
    (q : Block n) {a : ℝ} (ha : 0 < a) :
    KLReal (P.map (normalizationEquiv q a ha)) (stdGaussian (Block n)) =
      KLReal P (isotropicGaussian q a) :=
  congrArg ENNReal.toReal (normalization_kl P q ha)

/-- The physical independent-noise law standardizes to OU smoothing for every
nonnegative noise variance, including `N₂ = 0`. -/
theorem normalized_independentSum_eq_ouSmoothing_of_nonneg {n : ℕ}
    (P : Measure (Block n)) [IsProbabilityMeasure P] (q : Block n)
    {a N₂ : ℝ} (ha : 0 < a) (hN₂ : 0 ≤ N₂) :
    let b := a + N₂
    (independentSum P (isotropicGaussian 0 N₂)).map
        (normalizationEquiv q b (by positivity)) =
      ouSmoothing (P.map (normalizationEquiv q a ha)) (a / b) := by
  dsimp only
  rcases hN₂.eq_or_lt with hzero | hpos
  · subst N₂
    rw [independentSum_isotropicGaussian_zero]
    simp only [add_zero, div_self ha.ne', ouSmoothing_one]
  · exact normalized_independentSum_eq_ouSmoothing P q ha (by positivity) hpos rfl

/-- The physical signal fraction lies in the closed unit interval. -/
theorem signalFraction_mem_unit_interval {a N₂ : ℝ} (ha : 0 < a)
    (hN₂ : 0 ≤ N₂) : 0 ≤ a / (a + N₂) ∧ a / (a + N₂) ≤ 1 := by
  have hb : 0 < a + N₂ := by positivity
  exact ⟨div_nonneg ha.le hb.le,
    (div_le_one hb).mpr (by linarith)⟩

/-- The upper branch of the physical specialization is exactly `N₂ ≤ a`. -/
theorem half_le_signalFraction_iff {a N₂ : ℝ} (ha : 0 < a)
    (hN₂ : 0 ≤ N₂) : 1 / 2 ≤ a / (a + N₂) ↔ N₂ ≤ a := by
  have hb : 0 < a + N₂ := by positivity
  rw [le_div_iff₀ hb]
  constructor <;> intro h <;> nlinarith

/-- The lower branch of the physical specialization is exactly `a ≤ N₂`. -/
theorem signalFraction_le_half_iff {a N₂ : ℝ} (ha : 0 < a)
    (hN₂ : 0 ≤ N₂) : a / (a + N₂) ≤ 1 / 2 ↔ a ≤ N₂ := by
  have hb : 0 < a + N₂ := by positivity
  rw [div_le_iff₀ hb]
  constructor <;> intro h <;> nlinarith

/-- Exact extended-real KL identities at both affine Gaussian references. -/
theorem normalized_affine_kl_identities {n : ℕ}
    (P : Measure (Block n)) [IsProbabilityMeasure P] (q : Block n)
    {a N₂ : ℝ} (ha : 0 < a) (hN₂ : 0 ≤ N₂) :
    let T := independentSum P (isotropicGaussian 0 N₂)
    KL (P.map (normalizationEquiv q a ha)) (stdGaussian (Block n)) =
        KL P (isotropicGaussian q a) ∧
      KL (ouSmoothing (P.map (normalizationEquiv q a ha)) (a / (a + N₂)))
          (stdGaussian (Block n)) = KL T (isotropicGaussian q (a + N₂)) := by
  dsimp only
  refine ⟨normalization_kl P q ha, ?_⟩
  have hb : 0 < a + N₂ := by positivity
  have h := RelativeEntropy.klDiv_map_equiv
    (independentSum P (isotropicGaussian 0 N₂))
    (isotropicGaussian q (a + N₂)) (normalizationEquiv q (a + N₂) hb)
  rw [normalization_maps_gaussian q hb,
    normalized_independentSum_eq_ouSmoothing_of_nonneg P q ha hN₂] at h
  exact h

/-- Both real conditional divergences are exactly the unit-reference
quantities `D(1)` and `D(z)` with `z = a / (a + N₂)`. -/
theorem normalized_affine_klReal_identities {n : ℕ}
    (P : Measure (Block n)) [IsProbabilityMeasure P] (q : Block n)
    {a N₂ : ℝ} (ha : 0 < a) (hN₂ : 0 ≤ N₂) :
    let T := independentSum P (isotropicGaussian 0 N₂)
    KLReal (P.map (normalizationEquiv q a ha)) (stdGaussian (Block n)) =
        KLReal P (isotropicGaussian q a) ∧
      KLReal (ouSmoothing (P.map (normalizationEquiv q a ha)) (a / (a + N₂)))
          (stdGaussian (Block n)) = KLReal T (isotropicGaussian q (a + N₂)) := by
  exact let h := normalized_affine_kl_identities P q ha hN₂
    ⟨congrArg ENNReal.toReal h.1, congrArg ENNReal.toReal h.2⟩

/-- Finiteness at the two affine references is equivalent to finiteness after
standardization. -/
theorem normalized_affine_kl_ne_top_iff {n : ℕ}
    (P : Measure (Block n)) [IsProbabilityMeasure P] (q : Block n)
    {a N₂ : ℝ} (ha : 0 < a) (hN₂ : 0 ≤ N₂) :
    let H := P.map (normalizationEquiv q a ha)
    let T := independentSum P (isotropicGaussian 0 N₂)
    (KL H (stdGaussian (Block n)) ≠ ∞ ↔ KL P (isotropicGaussian q a) ≠ ∞) ∧
      (KL (ouSmoothing H (a / (a + N₂))) (stdGaussian (Block n)) ≠ ∞ ↔
        KL T (isotropicGaussian q (a + N₂)) ≠ ∞) := by
  obtain ⟨h1, h2⟩ := normalized_affine_kl_identities P q ha hN₂
  exact ⟨by rw [h1], by rw [h2]⟩

/-- Finite input KL gives finite OU-output KL by genuine channel data
processing, for every signal fraction in `[0,1]`. -/
theorem ouSmoothing_kl_ne_top {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (hFin : KL P (stdGaussian (Block n)) ≠ ∞) :
    KL (ouSmoothing P z) (stdGaussian (Block n)) ≠ ∞ := by
  exact ne_of_lt (lt_of_le_of_lt (OUEndpoints.ouSmoothing_KL_le P z hz₀ hz₁)
    (lt_top_iff_ne_top.mpr hFin))

/-- Finiteness at `D(1)` therefore gives finiteness of the actual noised
affine-reference divergence `D(z)`; no `toReal` convention is used here. -/
theorem noised_affine_kl_ne_top {n : ℕ}
    (P : Measure (Block n)) [IsProbabilityMeasure P] (q : Block n)
    {a N₂ : ℝ} (ha : 0 < a) (hN₂ : 0 ≤ N₂)
    (hFin : KL P (isotropicGaussian q a) ≠ ∞) :
    KL (independentSum P (isotropicGaussian 0 N₂))
      (isotropicGaussian q (a + N₂)) ≠ ∞ := by
  let H := P.map (normalizationEquiv q a ha)
  have hH : KL H (stdGaussian (Block n)) ≠ ∞ := by
    rw [normalization_kl P q ha]
    exact hFin
  have hz := signalFraction_mem_unit_interval ha hN₂
  have hOut : KL (ouSmoothing H (a / (a + N₂))) (stdGaussian (Block n)) ≠ ∞ :=
    ouSmoothing_kl_ne_top H hz.1 hz.2 hH
  exact (normalized_affine_kl_ne_top_iff P q ha hN₂).2.mp hOut

/-- The zero-noise endpoint is an equality, with the upper rotation coefficient
at `z = 1` equal to one. -/
theorem zero_noise_affine_rotation_endpoint {n : ℕ}
    (P : Measure (Block n)) [IsProbabilityMeasure P] (q : Block n)
    {a K : ℝ} (ha : 0 < a)
    (hFin : KL P (isotropicGaussian q a) ≠ ∞) :
    KL (independentSum P (isotropicGaussian 0 0))
        (isotropicGaussian q (a + 0)) ≠ ∞ ∧
      KLReal (independentSum P (isotropicGaussian 0 0))
          (isotropicGaussian q (a + 0)) =
        (a / (a + 0) - (1 - a / (a + 0)) / (K + 2)) *
          KLReal P (isotropicGaussian q a) := by
  rw [independentSum_isotropicGaussian_zero]
  constructor
  · simpa using hFin
  · have ha0 : a + 0 = a := add_zero a
    rw [ha0, div_self ha.ne']
    ring

/-- A probability measure on a measurable singleton type is the point mass. -/
theorem probability_eq_dirac_of_subsingleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Subsingleton X]
    (P : Measure X) [IsProbabilityMeasure P] (x : X) : P = Measure.dirac x := by
  ext s hs
  by_cases hx : x ∈ s
  · have hsu : s = Set.univ := Set.eq_univ_of_forall fun y => by
      simpa only [Subsingleton.elim y x] using hx
    subst s
    simp
  · have hse : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy =>
      hx (by simpa only [Subsingleton.elim y x] using hy)
    subst s
    simp

/-- On a length-zero block every KL between probability laws is genuinely zero. -/
theorem zeroBlock_klReal (P Q : Measure (Block 0))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : KLReal P Q = 0 := by
  have hP : P = Measure.dirac (0 : Block 0) := probability_eq_dirac_of_subsingleton P 0
  have hQ : Q = Measure.dirac (0 : Block 0) := probability_eq_dirac_of_subsingleton Q 0
  rw [hP, hQ]
  change (klDiv (Measure.dirac (0 : Block 0)) (Measure.dirac 0)).toReal = 0
  simp

/-- Both new rotation branches are unconditional on the zero-dimensional
block: the two divergences and the products with either coefficient vanish. -/
theorem zeroBlock_rotation_branches (P : Measure (Block 0))
    [IsProbabilityMeasure P] (K z : ℝ) :
    KLReal (ouSmoothing P z) (stdGaussian (Block 0)) ≤
        (z - (1 - z) / (K + 2)) * KLReal P (stdGaussian (Block 0)) ∧
      KLReal (ouSmoothing P z) (stdGaussian (Block 0)) ≤
        (z * (1 - 1 / (3 + 2 * z * (K - 1)))) *
          KLReal P (stdGaussian (Block 0)) := by
  rw [zeroBlock_klReal, zeroBlock_klReal]
  simp

end GaussianZ.V11

#print axioms GaussianZ.V11.isotropicGaussian_zero_eq_dirac
#print axioms GaussianZ.V11.normalized_independentSum_eq_ouSmoothing_of_nonneg
#print axioms GaussianZ.V11.normalized_affine_kl_identities
#print axioms GaussianZ.V11.noised_affine_kl_ne_top
#print axioms GaussianZ.V11.rotation_lower_zero
#print axioms GaussianZ.V11.rotation_upper_one
#print axioms GaussianZ.V11.zero_noise_affine_rotation_endpoint
#print axioms GaussianZ.V11.zeroBlock_rotation_branches
