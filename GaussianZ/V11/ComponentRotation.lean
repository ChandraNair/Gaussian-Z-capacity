import GaussianZ.V11.MeanShift
import GaussianZ.V11.RelativeEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Normalization of the componentwise rotation inequality

The remaining OU contraction theorem is stated explicitly at the unit
Gaussian reference. All transformations needed to apply that theorem to a
conditional reproduction component are actual measure pushforwards, and
the relative entropy is transported by measurable equivalences.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory WithLp Matrix Complex
open scoped ENNReal RealInnerProductSpace

namespace GaussianZ.V11

/-- An affine standardization map with its measurable inverse. -/
def normalizationEquiv {n : ℕ} (q : Block n) (a : ℝ) (ha : 0 < a) :
    Block n ≃ᵐ Block n where
  toEquiv :=
    { toFun := fun x => (Real.sqrt a)⁻¹ • (x - q)
      invFun := fun x => q + Real.sqrt a • x
      left_inv := by
        intro x
        change q + Real.sqrt a • ((Real.sqrt a)⁻¹ • (x-q)) = x
        rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr ha).ne', one_smul]
        abel
      right_inv := by
        intro x
        change (Real.sqrt a)⁻¹ • (q + Real.sqrt a • x - q) = x
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr ha).ne', one_smul] }
  measurable_toFun := by
    change Measurable (fun x : Block n => (Real.sqrt a)⁻¹ • (x-q))
    fun_prop
  measurable_invFun := by
    change Measurable (fun x : Block n => q + Real.sqrt a • x)
    fun_prop

@[simp] theorem normalizationEquiv_apply {n : ℕ} (q : Block n) (a : ℝ)
    (ha : 0 < a) (x : Block n) :
    normalizationEquiv q a ha x = (Real.sqrt a)⁻¹ • (x - q) := rfl

/-- Scaling a centered isotropic Gaussian changes its scalar variance by
the square of the scaling factor. -/
theorem isotropicGaussian_zero_map_smul {n : ℕ} (c v : ℝ) (hv : 0 ≤ v) :
    (isotropicGaussian (0 : Block n) v).map (fun x => c • x) =
      isotropicGaussian (0 : Block n) (c ^ 2 * v) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_smul]
  unfold isotropicGaussian
  rw [charFun_multivariateGaussian (isotropic_posSemidef hv),
    charFun_multivariateGaussian (isotropic_posSemidef (mul_nonneg (sq_nonneg c) hv))]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
    Matrix.smul_mulVec, Matrix.one_mulVec, WithLp.ofLp_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-- The reference Gaussian becomes the actual standard Gaussian under
standardization. -/
theorem normalization_maps_gaussian {n : ℕ} (q : Block n) {a : ℝ} (ha : 0 < a) :
    (isotropicGaussian q a).map (normalizationEquiv q a ha) = stdGaussian (Block n) := by
  have hMap : (isotropicGaussian q a).map (fun x => x - q) = isotropicGaussian 0 a := by
    simpa only [sub_eq_add_neg, add_comm, neg_add_cancel, add_neg_cancel] using
      isotropicGaussian_map_add (-q) q a
  have hVar : (Real.sqrt a)⁻¹ ^ 2 * a = 1 := by
    rw [inv_pow, Real.sq_sqrt ha.le]
    exact inv_mul_cancel₀ ha.ne'
  rw [show (normalizationEquiv q a ha : Block n → Block n) =
      (fun y : Block n => (Real.sqrt a)⁻¹ • y) ∘ (fun x => x - q) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), hMap,
    isotropicGaussian_zero_map_smul _ _ ha.le, hVar]
  simp [isotropicGaussian, multivariateGaussian_zero_one]

/-- Directional exponential-moment bounds for the centered residual, with
integrability of every tested exponential explicitly required. -/
def DirectionalSubgaussianAbout {n : ℕ} (K : ℝ) (P : Measure (Block n))
    (q : Block n) : Prop :=
  ∀ t : Block n, Integrable (fun x => Real.exp (inner ℝ t (x - q))) P ∧
    (∫ x, Real.exp (inner ℝ t (x - q)) ∂P) ≤ Real.exp (K * ‖t‖ ^ 2 / 2)

/-- A (K a)-subgaussian residual becomes K-subgaussian after dividing by
sqrt(a). -/
theorem normalization_subgaussian {n : ℕ} (P : Measure (Block n))
    (q : Block n) {a K : ℝ} (ha : 0 < a)
    (hSub : DirectionalSubgaussianAbout (K * a) P q) :
    DirectionalSubgaussian K (P.map (normalizationEquiv q a ha)) := by
  intro t
  let s := (Real.sqrt a)⁻¹
  let e := normalizationEquiv q a ha
  have hFunc (x : Block n) :
      Real.exp (⟪t, e x⟫) = Real.exp (⟪s • t, x - q⟫) := by
    simp only [e, normalizationEquiv_apply, s, real_inner_smul_left, real_inner_smul_right]
  obtain ⟨hInt, hMGF⟩ := hSub (s • t)
  constructor
  · apply (integrable_map_measure (by fun_prop) e.measurable.aemeasurable).2
    simpa only [Function.comp_def, hFunc] using hInt
  · rw [integral_map e.measurable.aemeasurable (by fun_prop)]
    simp_rw [hFunc]
    refine hMGF.trans ?_
    apply le_of_eq
    congr 1
    have hs : s ^ 2 * a = 1 := by
      dsimp [s]
      rw [inv_pow, Real.sq_sqrt ha.le]
      exact inv_mul_cancel₀ ha.ne'
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    calc
      K * a * (s ^ 2 * ‖t‖ ^ 2) / 2 = K * (s ^ 2 * a) * ‖t‖ ^ 2 / 2 := by ring
      _ = K * ‖t‖ ^ 2 / 2 := by rw [hs, mul_one]

/-- Standardization about the actual mean gives a centered distribution. -/
theorem normalization_mean_zero {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (q : Block n) {a : ℝ} (ha : 0 < a)
    (hP : HasFiniteSecondMoment P) (hMean : mean P = q) :
    mean (P.map (normalizationEquiv q a ha)) = 0 := by
  unfold mean at hMean ⊢
  rw [integral_map (normalizationEquiv q a ha).measurable.aemeasurable (by fun_prop)]
  simp_rw [normalizationEquiv_apply]
  rw [integral_smul, integral_sub (integrable_id_of_finiteMoment P hP) (integrable_const q),
    hMean, integral_const]
  simp

/-- Under standardization, adding independent Gaussian noise of variance
N₂ corresponds exactly to the OU smoothing at z=a/b, where b=a+N₂. -/
theorem normalized_independentSum_eq_ouSmoothing {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (q : Block n) {a b N₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hN₂ : 0 < N₂) (hEq : b = a + N₂) :
    (independentSum P (isotropicGaussian 0 N₂)).map (normalizationEquiv q b hb) =
      ouSmoothing (P.map (normalizationEquiv q a ha)) (a / b) := by
  let eₐ := normalizationEquiv q a ha
  let e_b := normalizationEquiv q b hb
  let e_N := normalizationEquiv (0 : Block n) N₂ hN₂
  let γ := isotropicGaussian (0 : Block n) N₂
  have hGauss : γ.map e_N = stdGaussian (Block n) := normalization_maps_gaussian 0 hN₂
  have hRatio : 1 - a/b = N₂/b := by
    field_simp [hb.ne']
    linarith
  have hSa : Real.sqrt (a/b) * (Real.sqrt a)⁻¹ = (Real.sqrt b)⁻¹ := by
    rw [Real.sqrt_div ha.le b]
    field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne']
  have hSN : Real.sqrt (1-a/b) * (Real.sqrt N₂)⁻¹ = (Real.sqrt b)⁻¹ := by
    rw [hRatio, Real.sqrt_div hN₂.le b]
    field_simp [(Real.sqrt_pos.mpr hN₂).ne', (Real.sqrt_pos.mpr hb).ne']
  change ((P.prod γ).map (fun x : Block n × Block n => x.1 + x.2)).map e_b =
    ((P.map eₐ).prod (stdGaussian (Block n))).map
      (fun x : Block n × Block n => Real.sqrt (a/b) • x.1 + Real.sqrt (1-a/b) • x.2)
  rw [← hGauss, Measure.map_prod_map P γ eₐ.measurable e_N.measurable,
    Measure.map_map e_b.measurable (by fun_prop),
    Measure.map_map (by fun_prop) (eₐ.measurable.prodMap e_N.measurable)]
  congr 1
  funext x
  change (Real.sqrt b)⁻¹ • (x.1 + x.2 - q) =
    Real.sqrt (a/b) • ((Real.sqrt a)⁻¹ • (x.1-q)) +
      Real.sqrt (1-a/b) • ((Real.sqrt N₂)⁻¹ • (x.2-0))
  rw [sub_zero, smul_smul, smul_smul, hSa, hSN, ← smul_add]
  congr 1
  abel

/-- The remaining strengthened OU contraction statement (11), specialized
to K=8, with its finite KL domain and conclusion explicitly stated. -/
def OUContraction (n : ℕ) : Prop :=
  ∀ (H : Measure (Block n)) [IsProbabilityMeasure H], mean H = 0 →
    DirectionalSubgaussian 8 H → KL H (stdGaussian (Block n)) ≠ ∞ →
    ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      KL (ouSmoothing H z) (stdGaussian (Block n)) ≠ ∞ ∧
      KLReal (ouSmoothing H z) (stdGaussian (Block n)) ≤
        z ^ ((11 : ℝ) / 10) * KLReal H (stdGaussian (Block n))

/-- The componentwise weighted divergence contraction (19), now a
consequence of the unit-reference contraction and the proved physical
coefficient estimate. All KL transformations are actual pushforwards. -/
theorem component_rotation {n : ℕ} (R : Reference) (hOU : OUContraction n)
    (P : Measure (Block n)) [IsProbabilityMeasure P] (q : Block n)
    (hP : HasFiniteSecondMoment P) (hMean : mean P = q)
    (hSub : DirectionalSubgaussianAbout (8 * R.a) P q)
    (hFin : KL P (isotropicGaussian q R.a) ≠ ∞) :
    KL (independentSum P (isotropicGaussian 0 R.N₂)) (isotropicGaussian q R.b) ≠ ∞ ∧
    R.β * KLReal (independentSum P (isotropicGaussian 0 R.N₂)) (isotropicGaussian q R.b) ≤
      KLReal P (isotropicGaussian q R.a) := by
  let H := P.map (normalizationEquiv q R.a R.a_pos)
  let T := independentSum P (isotropicGaussian (0 : Block n) R.N₂)
  have hHp : IsProbabilityMeasure H :=
    Measure.isProbabilityMeasure_map (normalizationEquiv q R.a R.a_pos).measurable.aemeasurable
  have hM : mean H = 0 := normalization_mean_zero P q R.a_pos hP hMean
  have hS : DirectionalSubgaussian 8 H := normalization_subgaussian P q R.a_pos hSub
  have hK₁ : KL H (stdGaussian (Block n)) = KL P (isotropicGaussian q R.a) := by
    have h := RelativeEntropy.klDiv_map_equiv P (isotropicGaussian q R.a)
      (normalizationEquiv q R.a R.a_pos)
    rw [normalization_maps_gaussian q R.a_pos] at h
    exact h
  have hK₂ : KL (ouSmoothing H (R.a/R.b)) (stdGaussian (Block n)) =
      KL T (isotropicGaussian q R.b) := by
    have h := RelativeEntropy.klDiv_map_equiv T (isotropicGaussian q R.b)
      (normalizationEquiv q R.b R.b_pos)
    rw [normalization_maps_gaussian q R.b_pos] at h
    change KL (T.map (normalizationEquiv q R.b R.b_pos)) (stdGaussian (Block n)) =
      KL T (isotropicGaussian q R.b) at h
    rw [show T.map (normalizationEquiv q R.b R.b_pos) = ouSmoothing H (R.a/R.b) from
      normalized_independentSum_eq_ouSmoothing P q R.a_pos R.b_pos R.N₂_pos rfl] at h
    exact h
  have hK₁R : KLReal H (stdGaussian (Block n)) = KLReal P (isotropicGaussian q R.a) :=
    congrArg ENNReal.toReal hK₁
  have hK₂R : KLReal (ouSmoothing H (R.a/R.b)) (stdGaussian (Block n)) =
      KLReal T (isotropicGaussian q R.b) := congrArg ENNReal.toReal hK₂
  have hz0 : 0 ≤ R.a/R.b := div_nonneg R.a_pos.le R.b_pos.le
  have hz1 : R.a/R.b ≤ 1 := (div_le_one R.b_pos).2 (by unfold Reference.b; linarith [R.N₂_pos])
  obtain ⟨hFinOut, hBound⟩ := hOU H hM hS (by rw [hK₁]; exact hFin) _ hz0 hz1
  rw [hK₂] at hFinOut
  rw [hK₂R, hK₁R] at hBound
  refine ⟨hFinOut, ?_⟩
  have hBeta : 0 ≤ R.β := by linarith [R.beta_ge_one]
  have hNonneg : 0 ≤ KLReal P (isotropicGaussian q R.a) := ENNReal.toReal_nonneg
  calc
    R.β * KLReal T (isotropicGaussian q R.b) ≤
        R.β * ((R.a/R.b)^((11:ℝ)/10) * KLReal P (isotropicGaussian q R.a)) :=
      mul_le_mul_of_nonneg_left hBound hBeta
    _ = (R.β * (R.a/R.b)^((11:ℝ)/10)) * KLReal P (isotropicGaussian q R.a) := by ring
    _ ≤ 1 * KLReal P (isotropicGaussian q R.a) :=
      mul_le_mul_of_nonneg_right R.rotationBound hNonneg
    _ = _ := one_mul _

/-- The averaged inequality (19) used by the reproduction certificate,
assuming the two component KL integrals are finite as established in the
reassembly part of the proof. -/
theorem Reproduction.rotation_of_OU {n : ℕ} (Q : Reproduction n) (R : Reference)
    (hOU : OUContraction n)
    (hP : ∀ᵐ q ∂Q.ν, HasFiniteSecondMoment (Q.κ q))
    (hMean : ∀ᵐ q ∂Q.ν, mean (Q.κ q) = q)
    (hSub : ∀ᵐ q ∂Q.ν, DirectionalSubgaussianAbout (8*R.a) (Q.κ q) q)
    (hFin : ∀ᵐ q ∂Q.ν, KL (Q.κ q) (isotropicGaussian q R.a) ≠ ∞)
    (hInt₁ : Integrable (fun q => KLReal (Q.κ q) (isotropicGaussian q R.a)) Q.ν)
    (hIntT : Integrable (fun q => KLReal (Q.κT R q) (isotropicGaussian q R.b)) Q.ν) :
    R.β * Q.averagedDiv (Q.κT R) R.b ≤ Q.averagedDiv Q.κ R.a := by
  have hPointwise : ∀ᵐ q ∂Q.ν, R.β * KLReal (Q.κT R q) (isotropicGaussian q R.b) ≤
      KLReal (Q.κ q) (isotropicGaussian q R.a) := by
    filter_upwards [hP,hMean,hSub,hFin] with q hp hm hs hf
    rw [κT, addIndependent_apply]
    exact (component_rotation R hOU (Q.κ q) q hp hm hs hf).2
  have h := integral_mono_ae (hIntT.const_mul R.β) hInt₁ hPointwise
  simpa only [averagedDiv, integral_const_mul] using h

end GaussianZ.V11
