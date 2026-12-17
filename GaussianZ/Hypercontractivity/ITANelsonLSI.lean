/-
# Nelson hypercontractivity implies the Gaussian log-Sobolev inequality

Formalisation of `lem:hc-lsi` of the hypercontractivity manuscript copy
(`GaussianZEnlargedCapacity_HC.tex`, lines 762--815).

The file defines the Ornstein--Uhlenbeck semigroup on functions,
`P_t f(x) = ∫ f(e^{-t} x + √(1 - e^{-2t}) y) dγ(y)`, and Nelson's
hypercontractivity `eq:nelson` as a proposition `NelsonHypercontractivity E`.
From it we prove:

* `moment_le_one_of_nelson`: for `g ≥ 0` with `∫ g² dγ = 1` and `t ≥ 0`,
  `∫ (P_t g)^{1+e^{2t}} dγ ≤ 1`;
* `nelson_hypercontractivity_implies_gaussian_lsi`: if `g > 0`, `∫ g² dγ = 1`,
  and `t ↦ ∫ (P_t g)^{1+e^{2t}} dγ` has right derivative at `0` equal to
  `2∫ g² log g - 2∫ ‖∇g‖²` (the derivative computed in the source proof at
  `p = 2`), then `∫ g² log g² dγ ≤ 2 ∫ ‖∇g‖² dγ`;
* the Gaussian integration by parts `integral_ouGenerator_mul`:
  `∫ g Lg dγ = -∫ ‖∇g‖² dγ`, where `L g = Δ g - x · ∇g` is the
  Ornstein--Uhlenbeck generator;
* the reduction `hasDerivWithinAt_moment_of_generator` of the moment
  differentiability hypothesis to the pointwise generator identity
  `∂_t P_t g(x)|_{t=0} = L g(x)` together with a dominated-convergence bound;
* the Fisher form `nelson_hypercontractivity_implies_gaussian_lsi_fisher`:
  `∫ g² log g² dγ ≤ ½ ∫ ‖∇ log g²‖² g² dγ`, using
  `integral_gradient_log_sq_mul_eq_four`.
-/
import GaussianZ.Analysis.OUDissipationVolume
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace GaussianZ.ITANelsonLSI
open GaussianZ.OUModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Euclidean gradient through Fréchet--Riesz duality. -/
noncomputable def gradient (f : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)

omit [MeasurableSpace E] [BorelSpace E] in
lemma inner_gradient (f : E → ℝ) (x w : E) :
    inner ℝ (gradient f x) w = fderiv ℝ f x w :=
  InnerProductSpace.toDual_symm_apply

/-! ## The Ornstein--Uhlenbeck semigroup on functions -/

/-- The Ornstein--Uhlenbeck semigroup on functions on `E`:
`P_t f(x) = ∫ f(e^{-t} x + √(1 - e^{-2t}) y) dγ(y)`. -/
noncomputable def ouSemigroup (t : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ y : E, f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y)
    ∂(stdGaussian E)

omit [BorelSpace E] in
@[simp] lemma ouSemigroup_zero (f : E → ℝ) (x : E) :
    ouSemigroup (E := E) 0 f x = f x := by
  simp [ouSemigroup]

omit [BorelSpace E] in
lemma ouSemigroup_nonneg {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) (t : ℝ) (x : E) :
    0 ≤ ouSemigroup (E := E) t f x :=
  integral_nonneg fun _ => hf _

/-! ## Nelson hypercontractivity -/

/-- Nelson's hypercontractivity of the Ornstein--Uhlenbeck semigroup on `E`
(the manuscript's `eq:nelson`): for every `p > 1`, `t ≥ 0`, nonnegative
measurable `f` and `0 < q ≤ 1 + (p - 1) exp(2t)`,
`‖P_t f‖_{q,γ} ≤ ‖f‖_{p,γ}`. -/
def NelsonHypercontractivity (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : Prop :=
  ∀ (p : ℝ), 1 < p → ∀ (t : ℝ), 0 ≤ t → ∀ (f : E → ℝ), (∀ x, 0 ≤ f x) →
    AEStronglyMeasurable f (stdGaussian E) → ∀ (q : ℝ), 0 < q →
      q ≤ 1 + (p - 1) * Real.exp (2 * t) →
      eLpNorm (ouSemigroup t f) (ENNReal.ofReal q) (stdGaussian E) ≤
        eLpNorm f (ENNReal.ofReal p) (stdGaussian E)

omit [BorelSpace E] in
lemma lintegral_enorm_rpow_eq_one {g : E → ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable (fun x => (g x) ^ 2) (stdGaussian E))
    (hg_norm : ∫ x, (g x) ^ 2 ∂(stdGaussian E) = 1) :
    (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂(stdGaussian E)) = 1 := by
  have hcongr : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂(stdGaussian E)) =
      ∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂(stdGaussian E) := by
    apply lintegral_congr
    intro x
    rw [Real.enorm_eq_ofReal (hg_nonneg x)]
    rw [ENNReal.ofReal_rpow_of_nonneg (hg_nonneg x) (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    exact Real.rpow_two (g x)
  rw [hcongr]
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun x => by positivity)]
  rw [hg_norm]
  simp

omit [BorelSpace E] in
lemma eLpNorm_ofReal_two_eq_one {g : E → ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_meas : AEStronglyMeasurable g (stdGaussian E))
    (hg_int : Integrable (fun x => (g x) ^ 2) (stdGaussian E))
    (hg_norm : ∫ x, (g x) ^ 2 ∂(stdGaussian E) = 1) :
    eLpNorm g (ENNReal.ofReal 2) (stdGaussian E) = 1 := by
  let γ := stdGaussian E
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (μ := γ) (f := g) (p := 2) (by norm_num) hg_meas
  have h2 : ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have hr2 : (((2 : ℝ≥0) : ℝ)) = (2 : ℝ) := by norm_num
  rw [h2, hr2] at hpow
  have hrhs : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂γ) = 1 :=
    lintegral_enorm_rpow_eq_one hg_nonneg hg_int hg_norm
  rw [hrhs] at hpow
  have hne : eLpNorm g (ENNReal.ofReal 2) γ ≠ ∞ := by
    intro h; rw [h] at hpow; simp at hpow
  have htoReal : (eLpNorm g (ENNReal.ofReal 2) γ).toReal ^ (2:ℝ) = 1 := by
    have := congrArg ENNReal.toReal hpow
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_one] at this
    exact this
  have hreal : (eLpNorm g (ENNReal.ofReal 2) γ).toReal = 1 := by
    have h2' : (eLpNorm g (ENNReal.ofReal 2) γ).toReal ^ 2 = 1 := by
      simpa using htoReal
    have hnn : 0 ≤ (eLpNorm g (ENNReal.ofReal 2) γ).toReal := ENNReal.toReal_nonneg
    have hfac : ((eLpNorm g (ENNReal.ofReal 2) γ).toReal - 1) *
        ((eLpNorm g (ENNReal.ofReal 2) γ).toReal + 1) = 0 := by
      calc ((eLpNorm g (ENNReal.ofReal 2) γ).toReal - 1) *
            ((eLpNorm g (ENNReal.ofReal 2) γ).toReal + 1)
          = (eLpNorm g (ENNReal.ofReal 2) γ).toReal ^ 2 - 1 := by ring
        _ = 0 := by rw [h2']; norm_num
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · linarith
  rw [← ENNReal.ofReal_toReal hne, hreal]
  simp

open Classical in
lemma moment_le_one_of_nelson (hNelson : NelsonHypercontractivity E)
    {g : E → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_meas : AEStronglyMeasurable g (stdGaussian E))
    (hg_int : Integrable (fun x => (g x) ^ 2) (stdGaussian E))
    (hg_norm : ∫ x, (g x) ^ 2 ∂(stdGaussian E) = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, (ouSemigroup t g x) ^ (1 + Real.exp (2 * t)) ∂(stdGaussian E) ≤ 1 := by
  let γ := stdGaussian E
  let q : ℝ := 1 + Real.exp (2 * t)
  have hq : 0 < q := by dsimp [q]; positivity
  have hN := hNelson 2 (by norm_num) t ht g hg_nonneg hg_meas q hq (by
    dsimp [q]; norm_num)
  have hg2 : eLpNorm g (ENNReal.ofReal 2) γ = 1 :=
    eLpNorm_ofReal_two_eq_one hg_nonneg hg_meas hg_int hg_norm
  rw [hg2] at hN
  have hMem : MemLp (ouSemigroup t g) (ENNReal.ofReal q) γ :=
    lt_of_le_of_lt hN (by simp)
  have hmeas : AEStronglyMeasurable (ouSemigroup t g) γ := hMem.aestronglyMeasurable
  have hO : ∀ x, 0 ≤ ouSemigroup t g x := fun x => ouSemigroup_nonneg hg_nonneg t x
  let qn : ℝ≥0 := ⟨q, hq.le⟩
  have hqn : ((qn : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal q := by
    rw [ENNReal.ofReal_eq_coe_nnreal hq.le]
    rfl
  have hqr : (qn : ℝ) = q := rfl
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (μ := γ) (f := ouSemigroup t g)
    (p := qn) (by
      have hq' : (qn : ℝ) ≠ 0 := by
        change q ≠ 0
        exact hq.ne'
      intro h
      exact hq' (by rw [h]; simp)) hmeas
  rw [hqn, hqr] at hpow
  have hpow_le : eLpNorm (ouSemigroup t g) (ENNReal.ofReal q) γ ^ q ≤ 1 := by
    calc eLpNorm (ouSemigroup t g) (ENNReal.ofReal q) γ ^ q
        ≤ 1 ^ q := ENNReal.rpow_le_rpow hN (by positivity)
      _ = 1 := ENNReal.one_rpow q
  rw [hpow] at hpow_le
  have hcongr : (∫⁻ x, ‖ouSemigroup t g x‖ₑ ^ q ∂γ) =
      ∫⁻ x, ENNReal.ofReal ((ouSemigroup t g x) ^ q) ∂γ := by
    apply lintegral_congr
    intro x
    rw [Real.enorm_eq_ofReal (hO x)]
    exact ENNReal.ofReal_rpow_of_nonneg (hO x) hq.le
  rw [hcongr] at hpow_le
  have hInt : Integrable (fun x => (ouSemigroup t g x) ^ q) γ := by
    have h := hMem.integrable_norm_rpow' (μ := γ)
    have h' : (fun x => ‖ouSemigroup t g x‖ ^ (ENNReal.ofReal q).toReal) =
        fun x => (ouSemigroup t g x) ^ q := by
      funext x
      rw [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs, abs_of_nonneg (hO x)]
    rw [h'] at h
    exact h
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (ae_of_all _ fun x => Real.rpow_nonneg (hO x) q)] at hpow_le
  exact ENNReal.ofReal_le_one.mp hpow_le

/-! ## The one-sided derivative inequality -/

/-- A real function with value `1` at `0`, right derivative `D` at `0` and
`f ≤ 1` immediately to the right of `0` has `D ≤ 0`. -/
lemma derivWithin_nonpos_of_le_one {N : ℝ → ℝ} {D : ℝ} (hN0 : N 0 = 1)
    (hD : HasDerivWithinAt N D (Set.Ici (0:ℝ)) 0)
    (hle : ∀ᶠ t in 𝓝[>] (0:ℝ), N t ≤ 1) : D ≤ 0 := by
  have hset : (Set.Ici (0:ℝ)) \ {0} = Set.Ioi 0 := by
    ext t; simp [Set.mem_Ioi, lt_iff_le_and_ne]
  have ht : Tendsto (slope N 0) (𝓝[>] (0:ℝ)) (𝓝 D) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope).1 hD
    rwa [hset] at h
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), slope N 0 t ≤ 0 := by
    filter_upwards [hle, self_mem_nhdsWithin] with t htle htpos
    rw [slope_def_field, hN0]
    have hinv : 0 ≤ t⁻¹ := inv_nonneg.mpr (le_of_lt htpos)
    have hsub : t⁻¹ * (N t - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hinv (by linarith)
    simpa [div_eq_mul_inv, mul_comm] using hsub
  exact le_of_tendsto ht hev

/-! ## Gaussian integration by parts for the Ornstein--Uhlenbeck generator -/

/-- The standard Gaussian density on `E`. -/
noncomputable def rho : E → ℝ := vectorGaussianDensity (1 : ℝ≥0) 0

lemma rho_pos (x : E) : 0 < rho x :=
  vectorGaussianDensity_pos one_ne_zero 0 x

lemma integral_stdGaussian_eq_integral_volume (f : E → ℝ) :
    ∫ x, f x ∂(stdGaussian E) = ∫ x, f x * rho x ∂volume := by
  rw [GaussianZ.OUModel.Dissipation.stdGaussian_eq_volume_withDensity_unit]
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_vectorGaussianDensity (1 : ℝ≥0) 0).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (vectorGaussianDensity_nonneg 1 0 x)]
  simp [rho, smul_eq_mul, mul_comm]

lemma integrable_stdGaussian_iff_integrable_mul_rho {f : E → ℝ} :
    Integrable f (stdGaussian E) ↔ Integrable (fun x => f x * rho x) volume := by
  rw [GaussianZ.OUModel.Dissipation.stdGaussian_eq_volume_withDensity_unit]
  rw [integrable_withDensity_iff_integrable_smul'
    ((measurable_vectorGaussianDensity (1 : ℝ≥0) 0).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (vectorGaussianDensity_nonneg 1 0 x)]
  simp [rho, smul_eq_mul, mul_comm]

lemma hasFDerivAt_rho (x : E) :
    HasFDerivAt (rho (E := E)) (-(rho x) • innerSL ℝ x) x := by
  have h := hasFDerivAt_vectorGaussianDensity (E := E) (v := 1) one_ne_zero 0 x
  have hcoef : ((1 : ℝ≥0) : ℝ)⁻¹ • ((0 : E) - x) = -x := by
    simp
  rw [hcoef] at h
  have hneg : innerSL ℝ (-x) = -innerSL ℝ x := by ext z; simp
  rw [hneg, smul_neg] at h
  simpa [rho] using h

lemma fderiv_rho_apply (x w : E) :
    fderiv ℝ (rho (E := E)) x w = -(inner ℝ x w) * rho x := by
  rw [(hasFDerivAt_rho x).fderiv]
  simp [smul_eq_mul]
  ring

lemma differentiable_rho : Differentiable ℝ (rho (E := E)) := fun x =>
  (hasFDerivAt_rho x).differentiableAt

lemma gaussian_ibp_coordinate {g : E → ℝ} (hg : ContDiff ℝ 2 g)
    (i : Fin (Module.finrank ℝ E))
    (hint_gg : Integrable (fun x => (fderiv ℝ g x (stdOrthonormalBasis ℝ E i)) ^ 2
      * rho x) volume)
    (hint_gDD : Integrable (fun x => g x * fderiv ℝ
      (fun z => fderiv ℝ g z (stdOrthonormalBasis ℝ E i)) x
      (stdOrthonormalBasis ℝ E i) * rho x) volume)
    (hint_gxg : Integrable (fun x => g x * inner ℝ x (stdOrthonormalBasis ℝ E i)
      * fderiv ℝ g x (stdOrthonormalBasis ℝ E i) * rho x) volume)
    (hint_gDg : Integrable (fun x => g x * fderiv ℝ g x
      (stdOrthonormalBasis ℝ E i) * rho x) volume) :
    (∫ x, g x * fderiv ℝ (fun z => fderiv ℝ g z
        (stdOrthonormalBasis ℝ E i)) x (stdOrthonormalBasis ℝ E i) * rho x ∂volume)
      = - (∫ x, (fderiv ℝ g x (stdOrthonormalBasis ℝ E i)) ^ 2 * rho x ∂volume)
        + (∫ x, g x * inner ℝ x (stdOrthonormalBasis ℝ E i)
          * fderiv ℝ g x (stdOrthonormalBasis ℝ E i) * rho x ∂volume) := by
  let b := stdOrthonormalBasis ℝ E
  let Di : (E → ℝ) → E → ℝ := fun f x => fderiv ℝ f x (b i)
  let h : E → ℝ := fun x => Di g x * rho x
  have hdiff_g : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hDi_diff : Differentiable ℝ (fun x => Di g x) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
    have h2 : Differentiable ℝ (fderiv ℝ g) := h1.differentiable one_ne_zero
    exact h2.clm_apply (differentiable_const (b i))
  have hh_diff : Differentiable ℝ h := by
    intro x
    exact (hDi_diff x).mul (differentiable_rho x)
  have hf'g : Integrable (fun x => fderiv ℝ g x (b i) * h x) volume := by
    apply hint_gg.congr
    filter_upwards with x
    dsimp [h, Di]
    ring
  have hfg : Integrable (fun x => g x * h x) volume := by
    apply hint_gDg.congr
    filter_upwards with x
    dsimp [h, Di]
    ring
  have hfg' : Integrable (fun x => g x * fderiv ℝ h x (b i)) volume := by
    have hderiv : (fun x => g x * fderiv ℝ h x (b i)) =
        fun x => g x * (fderiv ℝ (fun z => Di g z) x (b i) * rho x
          + Di g x * fderiv ℝ rho x (b i)) := by
      funext x
      congr 1
      have hmul : HasFDerivAt h
          (Di g x • fderiv ℝ rho x + rho x • fderiv ℝ (fun z => Di g z) x) x := by
        have h1 := (hDi_diff x).hasFDerivAt
        have h2 := (differentiable_rho x).hasFDerivAt
        exact h1.mul h2
      rw [hmul.fderiv]
      simp [add_apply, smul_apply, smul_eq_mul, Di]
      ring
    rw [hderiv]
    have hsplit : (fun x => g x * (fderiv ℝ (fun z => Di g z) x (b i) * rho x
          + Di g x * fderiv ℝ rho x (b i))) =
        fun x => g x * fderiv ℝ (fun z => Di g z) x (b i) * rho x
          - g x * inner ℝ x (b i) * Di g x * rho x := by
      funext x
      rw [fderiv_rho_apply x (b i)]
      ring
    rw [hsplit]
    exact hint_gDD.sub hint_gxg
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := g) (g := h) (v := b i) (μ := volume)
    hf'g hfg' hfg (fun x _ => hdiff_g x) (fun x _ => hh_diff x)
  have hleft : (∫ x, g x * fderiv ℝ h x (b i) ∂volume) =
      (∫ x, g x * fderiv ℝ (fun z => Di g z) x (b i) * rho x ∂volume)
        - (∫ x, g x * inner ℝ x (b i) * Di g x * rho x ∂volume) := by
    have hderiv : (fun x => g x * fderiv ℝ h x (b i)) =
        fun x => g x * fderiv ℝ (fun z => Di g z) x (b i) * rho x
          - g x * inner ℝ x (b i) * Di g x * rho x := by
      funext x
      have hmul : HasFDerivAt h
          (Di g x • fderiv ℝ rho x + rho x • fderiv ℝ (fun z => Di g z) x) x := by
        have h1 := (hDi_diff x).hasFDerivAt
        have h2 := (differentiable_rho x).hasFDerivAt
        exact h1.mul h2
      rw [hmul.fderiv]
      simp [add_apply, smul_apply, smul_eq_mul, Di]
      rw [fderiv_rho_apply x (b i)]
      ring
    rw [hderiv]
    rw [integral_sub hint_gDD hint_gxg]
  have hright : (∫ x, fderiv ℝ g x (b i) * h x ∂volume) =
      ∫ x, (fderiv ℝ g x (b i)) ^ 2 * rho x ∂volume := by
    apply integral_congr_ae
    filter_upwards with x
    dsimp [h, Di]
    ring
  rw [hleft, hright] at hibp
  linarith

/-- The Laplacian of `f` at `x`, as the trace of the second derivative in the
standard orthonormal basis. -/
noncomputable def laplacian (f : E → ℝ) (x : E) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    fderiv ℝ (fun z => fderiv ℝ f z (stdOrthonormalBasis ℝ E i)) x
      (stdOrthonormalBasis ℝ E i)

/-- The Ornstein--Uhlenbeck generator `L f = Δf - x · ∇f`. -/
noncomputable def ouGenerator (f : E → ℝ) (x : E) : ℝ :=
  laplacian f x - inner ℝ x (gradient f x)

omit [MeasurableSpace E] [BorelSpace E] in
lemma inner_eq_sum_basis (x v : E) :
    inner ℝ x v = ∑ i : Fin (Module.finrank ℝ E),
      inner ℝ x (stdOrthonormalBasis ℝ E i) *
        inner ℝ (stdOrthonormalBasis ℝ E i) v := by
  let b := stdOrthonormalBasis ℝ E
  calc inner ℝ x v = inner ℝ x (∑ i, b.repr v i • (b i : E)) := by
        rw [b.sum_repr v]
    _ = ∑ i, b.repr v i * inner ℝ x (b i) := by
        rw [inner_sum]; apply Finset.sum_congr rfl; intro i _; rw [inner_smul_right]
    _ = ∑ i, inner ℝ x (b i) * inner ℝ (b i) v := by
        apply Finset.sum_congr rfl; intro i _
        rw [OrthonormalBasis.repr_apply_apply, mul_comm]

omit [MeasurableSpace E] [BorelSpace E] in
lemma norm_gradient_sq_eq_sum (f : E → ℝ) (x : E) :
    ‖gradient f x‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ E),
      (fderiv ℝ f x (stdOrthonormalBasis ℝ E i)) ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [← b.sum_sq_inner_right (gradient f x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm, inner_gradient]

omit [MeasurableSpace E] [BorelSpace E] in
lemma ouGenerator_eq_sum_coordinates (g : E → ℝ) (x : E) :
    ouGenerator g x =
      ∑ i, (fderiv ℝ (fun z => fderiv ℝ g z (stdOrthonormalBasis ℝ E i)) x
          (stdOrthonormalBasis ℝ E i)
        - inner ℝ x (stdOrthonormalBasis ℝ E i) *
          fderiv ℝ g x (stdOrthonormalBasis ℝ E i)) := by
  unfold ouGenerator laplacian
  rw [inner_eq_sum_basis x (gradient g x)]
  have hinner : ∀ i, inner ℝ (stdOrthonormalBasis ℝ E i) (gradient g x) =
      fderiv ℝ g x (stdOrthonormalBasis ℝ E i) := by
    intro i; rw [real_inner_comm, inner_gradient]
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib]

lemma integrable_mul_ouGenerator {g : E → ℝ}
    (hint_gDD : ∀ i : Fin (Module.finrank ℝ E), Integrable (fun x => g x *
      fderiv ℝ (fun z => fderiv ℝ g z (stdOrthonormalBasis ℝ E i)) x
        (stdOrthonormalBasis ℝ E i) * rho x) volume)
    (hint_gxg : ∀ i : Fin (Module.finrank ℝ E), Integrable (fun x => g x *
      inner ℝ x (stdOrthonormalBasis ℝ E i) *
        fderiv ℝ g x (stdOrthonormalBasis ℝ E i) * rho x) volume) :
    Integrable (fun x => g x * ouGenerator g x) (stdGaussian E) := by
  rw [integrable_stdGaussian_iff_integrable_mul_rho]
  have hfun : (fun x => g x * ouGenerator g x * rho x) =
      fun x => ∑ i, (g x * fderiv ℝ (fun z => fderiv ℝ g z
          (stdOrthonormalBasis ℝ E i)) x (stdOrthonormalBasis ℝ E i) * rho x
        - g x * inner ℝ x (stdOrthonormalBasis ℝ E i) *
          fderiv ℝ g x (stdOrthonormalBasis ℝ E i) * rho x) := by
    funext x
    rw [ouGenerator_eq_sum_coordinates]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hfun]
  apply integrable_finsetSum
  intro i _
  exact (hint_gDD i).sub (hint_gxg i)

/-- Gaussian integration by parts for the OU generator:
`∫ g Lg dγ = -∫ ‖∇g‖² dγ`, where `L g = Δg - x·∇g`. -/
theorem integral_ouGenerator_mul {g : E → ℝ} (hg : ContDiff ℝ 2 g)
    (hint_gg : ∀ i : Fin (Module.finrank ℝ E), Integrable (fun x =>
      (fderiv ℝ g x (stdOrthonormalBasis ℝ E i)) ^ 2 * rho x) volume)
    (hint_gDD : ∀ i : Fin (Module.finrank ℝ E), Integrable (fun x => g x *
      fderiv ℝ (fun z => fderiv ℝ g z (stdOrthonormalBasis ℝ E i)) x
        (stdOrthonormalBasis ℝ E i) * rho x) volume)
    (hint_gxg : ∀ i : Fin (Module.finrank ℝ E), Integrable (fun x => g x *
      inner ℝ x (stdOrthonormalBasis ℝ E i) *
        fderiv ℝ g x (stdOrthonormalBasis ℝ E i) * rho x) volume)
    (hint_gDg : ∀ i : Fin (Module.finrank ℝ E), Integrable (fun x => g x *
      fderiv ℝ g x (stdOrthonormalBasis ℝ E i) * rho x) volume) :
    (∫ x, g x * ouGenerator g x ∂(stdGaussian E))
      = - ∫ x, ‖gradient g x‖ ^ 2 ∂(stdGaussian E) := by
  let b := stdOrthonormalBasis ℝ E
  rw [integral_stdGaussian_eq_integral_volume (fun x => g x * ouGenerator g x),
    integral_stdGaussian_eq_integral_volume (fun x => ‖gradient g x‖ ^ 2)]
  have hgen : ∀ x, ouGenerator g x =
      ∑ i, (fderiv ℝ (fun z => fderiv ℝ g z (b i)) x (b i)
        - inner ℝ x (b i) * fderiv ℝ g x (b i)) := by
    intro x
    exact ouGenerator_eq_sum_coordinates g x
  have hsplit : (∫ x, g x * ouGenerator g x * rho x ∂volume) =
      ∑ i, ∫ x, g x * (fderiv ℝ (fun z => fderiv ℝ g z (b i)) x (b i)
        - inner ℝ x (b i) * fderiv ℝ g x (b i)) * rho x ∂volume := by
    have hcongr : (fun x => g x * ouGenerator g x * rho x) =
        fun x => ∑ i, g x * (fderiv ℝ (fun z => fderiv ℝ g z (b i)) x (b i)
          - inner ℝ x (b i) * fderiv ℝ g x (b i)) * rho x := by
      funext x
      rw [hgen x, Finset.mul_sum, Finset.sum_mul]
    rw [hcongr]
    apply integral_finsetSum
    intro i _
    exact ((hint_gDD i).sub (hint_gxg i)).congr
      (ae_of_all _ fun x => by dsimp [b]; ring)
  have hterm : ∀ i, (∫ x, g x * (fderiv ℝ (fun z => fderiv ℝ g z (b i)) x (b i)
        - inner ℝ x (b i) * fderiv ℝ g x (b i)) * rho x ∂volume) =
      - (∫ x, (fderiv ℝ g x (b i)) ^ 2 * rho x ∂volume) := by
    intro i
    have h1 : (fun x => g x * (fderiv ℝ (fun z => fderiv ℝ g z (b i)) x (b i)
        - inner ℝ x (b i) * fderiv ℝ g x (b i)) * rho x) =
        fun x => g x * fderiv ℝ (fun z => fderiv ℝ g z (b i)) x (b i) * rho x
          - g x * inner ℝ x (b i) * fderiv ℝ g x (b i) * rho x := by
      funext x; ring
    rw [h1, integral_sub (hint_gDD i) (hint_gxg i)]
    have hcoord := gaussian_ibp_coordinate (g := g) hg i (hint_gg i)
      (hint_gDD i) (hint_gxg i) (hint_gDg i)
    linarith
  rw [hsplit]
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib]
  congr 1
  rw [show (∫ x, ‖gradient g x‖ ^ 2 * rho x ∂volume) =
      ∫ x, (∑ i, (fderiv ℝ g x (b i)) ^ 2) * rho x ∂volume by
        apply integral_congr_ae
        filter_upwards with x
        rw [norm_gradient_sq_eq_sum]]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with x
    rw [Finset.sum_mul]
  · intro i _
    exact hint_gg i


/-! ## Nelson hypercontractivity implies the Gaussian log-Sobolev inequality -/

open Classical in
/-- **Nelson hypercontractivity implies the Gaussian log-Sobolev inequality**
(`lem:hc-lsi`, `eq:hc-lsi`).  This is the `p = 2` specialisation of the
source proof: `q(t) = 1 + e^{2t}` has `q(0) = 2`, `q'(0) = 2`, and the
manuscript's differentiability hypothesis on `t ↦ ∫ (P_t g)^{q(t)} dγ` is
taken in the evaluated form supplied by the source proof,
`2∫ g² log g - 2∫ ‖∇g‖²`. -/
theorem nelson_hypercontractivity_implies_gaussian_lsi
    (hNelson : NelsonHypercontractivity E) {g : E → ℝ}
    (hg_pos : ∀ x, 0 < g x)
    (hg_meas : AEStronglyMeasurable g (stdGaussian E))
    (hg_sq_int : Integrable (fun x => (g x) ^ 2) (stdGaussian E))
    (hg_norm : ∫ x, (g x) ^ 2 ∂(stdGaussian E) = 1)
    (hg_log_int : Integrable (fun x => (g x) ^ 2 * Real.log ((g x) ^ 2))
      (stdGaussian E))
    (hg_grad_int : Integrable (fun x => ‖gradient g x‖ ^ 2) (stdGaussian E))
    (hD : HasDerivWithinAt
      (fun t => ∫ x, (ouSemigroup t g x) ^ (1 + Real.exp (2 * t)) ∂(stdGaussian E))
      (2 * (∫ x, (g x) ^ 2 * Real.log (g x) ∂(stdGaussian E)) -
        2 * ∫ x, ‖gradient g x‖ ^ 2 ∂(stdGaussian E)) (Set.Ici 0) 0) :
    ∫ x, (g x) ^ 2 * Real.log ((g x) ^ 2) ∂(stdGaussian E) ≤
      2 * ∫ x, ‖gradient g x‖ ^ 2 ∂(stdGaussian E) := by
  let γ := stdGaussian E
  let A : ℝ := ∫ x, (g x) ^ 2 * Real.log (g x) ∂γ
  let B : ℝ := ∫ x, ‖gradient g x‖ ^ 2 ∂γ
  have hlog_int : Integrable (fun x => (g x) ^ 2 * Real.log (g x)) γ := by
    have h := hg_log_int.const_mul (1 / 2 : ℝ)
    refine h.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Real.log_pow]
    norm_num
    ring
  have hBg : Integrable (fun x => ‖gradient g x‖ ^ 2) γ := hg_grad_int
  have hN0 : (fun t => ∫ x, (ouSemigroup t g x) ^ (1 + Real.exp (2 * t)) ∂γ) 0 = 1 := by
    change (∫ x, (ouSemigroup 0 g x) ^ (1 + Real.exp (2 * 0)) ∂γ) = 1
    have hexp : (1 + Real.exp (2 * 0) : ℝ) = 2 := by norm_num
    have hcongr : (fun x => (ouSemigroup 0 g x) ^ (1 + Real.exp (2 * 0)))
        = fun x => (g x) ^ 2 := by
      funext x
      rw [ouSemigroup_zero, hexp, Real.rpow_two]
    rw [hcongr, hg_norm]
  have hle : ∀ᶠ t in 𝓝[>] (0:ℝ),
      (fun t => ∫ x, (ouSemigroup t g x) ^ (1 + Real.exp (2 * t)) ∂γ) t ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact moment_le_one_of_nelson hNelson (fun x => (hg_pos x).le) hg_meas hg_sq_int hg_norm
      (le_of_lt ht)
  have hD' : HasDerivWithinAt
      (fun t => ∫ x, (ouSemigroup t g x) ^ (1 + Real.exp (2 * t)) ∂γ)
      (2 * (A - B)) (Set.Ici 0) 0 := by
    convert hD using 2
    ring
  have hnonpos : 2 * (A - B) ≤ 0 := derivWithin_nonpos_of_le_one hN0 hD' hle
  have hAB : A ≤ B := by linarith
  have hlog : (∫ x, (g x) ^ 2 * Real.log ((g x) ^ 2) ∂γ) = 2 * A := by
    have heq : (fun x => (g x) ^ 2 * Real.log ((g x) ^ 2)) =
        fun x => 2 * ((g x) ^ 2 * Real.log (g x)) := by
      funext x
      rw [Real.log_pow]
      norm_num
      ring
    rw [heq, integral_const_mul]
  rw [hlog]
  linarith


/-! ## Differentiating the moment function -/

/-- One-sided dominated differentiation under the integral sign at `0`:
if the difference quotients `(F t x - F 0 x)/t` converge pointwise as `t ↓ 0`
and are dominated by a fixed integrable function, then the derivatives at `0`
pass through the integral. -/
lemma hasDerivWithinAt_integral_of_slope_dominated {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℝ → α → ℝ} {F' : α → ℝ} {bound : α → ℝ}
    (hbound : Integrable bound μ)
    (hF0 : Integrable (F 0) μ)
    (hFt : ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (F t) μ)
    (hmeas : ∀ᶠ t in 𝓝[>] (0:ℝ), AEStronglyMeasurable (F t) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun t => (F t x - F 0 x) / t) (𝓝[>] (0:ℝ))
      (𝓝 (F' x)))
    (hdom : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᵐ x ∂μ, ‖(F t x - F 0 x) / t‖ ≤ bound x) :
    HasDerivWithinAt (fun t => ∫ x, F t x ∂μ) (∫ x, F' x ∂μ) (Set.Ici (0:ℝ)) 0 := by
  have hset : (Set.Ici (0:ℝ)) \ {0} = Set.Ioi 0 := by
    ext t; simp [Set.mem_Ioi, lt_iff_le_and_ne]
  rw [hasDerivWithinAt_iff_tendsto_slope, hset]
  have hslope : ∀ᶠ t in 𝓝[>] (0:ℝ),
      slope (fun s => ∫ x, F s x ∂μ) 0 t = ∫ x, (F t x - F 0 x) / t ∂μ := by
    filter_upwards [hFt, self_mem_nhdsWithin] with t ht htpos
    rw [slope_def_field]
    have h1 : (∫ x, F t x ∂μ) - (∫ x, F 0 x ∂μ) = ∫ x, (F t x - F 0 x) ∂μ := by
      rw [integral_sub ht hF0]
    rw [h1, ← integral_div]
    congr 1
    funext x
    simp [sub_zero, div_eq_inv_mul]
  have hmeas' : ∀ᶠ t in 𝓝[>] (0:ℝ),
      AEStronglyMeasurable (fun x => (F t x - F 0 x) / t) μ := by
    filter_upwards [hmeas] with t ht
    have := (ht.sub hF0.aestronglyMeasurable).mul_const t⁻¹
    simpa [div_eq_mul_inv] using this
  have hconv : Tendsto (fun t => ∫ x, (F t x - F 0 x) / t ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x, F' x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence bound hmeas' hdom hbound hlim
  refine hconv.congr' ?_
  filter_upwards [hslope] with t ht
  exact ht.symm

/-- The difference quotients of a function with right derivative at `0`
converge to that derivative. -/
lemma tendsto_slope_zero_right_of_hasDerivWithinAt_Ici {f : ℝ → ℝ} {f' : ℝ}
    (h : HasDerivWithinAt f f' (Set.Ici (0:ℝ)) 0) :
    Tendsto (fun t => (f t - f 0) / t) (𝓝[>] (0:ℝ)) (𝓝 f') := by
  have hset : (Set.Ici (0:ℝ)) \ {0} = Set.Ioi 0 := by
    ext t; simp [Set.mem_Ioi, lt_iff_le_and_ne]
  have h' := (hasDerivWithinAt_iff_tendsto_slope).1 h
  rw [hset] at h'
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field]
  simp [sub_zero, div_eq_inv_mul]

omit [BorelSpace E] in
/-- The pointwise chain rule along `t ↦ (P_t g(x))^{1 + e^{2t}}` at `t = 0`:
if `P_t g(x)` has right derivative `L g(x)` at `0`, then
`(P_t g(x))^{1+e^{2t}}` has right derivative
`2 g(x)^2 log g(x) + 2 g(x) L g(x)`. -/
lemma hasDerivWithinAt_rpow_moment {g : E → ℝ} (x : E) (hgx : 0 < g x)
    (hgen : HasDerivWithinAt (fun t => ouSemigroup t g x) (ouGenerator g x)
      (Set.Ici (0:ℝ)) 0) :
    HasDerivWithinAt
      (fun t => (ouSemigroup t g x) ^ (1 + Real.exp (2 * t)))
      (2 * (g x) ^ 2 * Real.log (g x) + 2 * g x * ouGenerator g x)
      (Set.Ici (0:ℝ)) 0 := by
  have hq : HasDerivWithinAt (fun t : ℝ => 1 + Real.exp (2 * t)) 2 (Set.Ici (0:ℝ)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_mul 2
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (Real.exp (2 * 0) * 2) 0 :=
      hlin.exp
    have hq' : HasDerivAt (fun t : ℝ => 1 + Real.exp (2 * t)) (Real.exp (2 * 0) * 2) 0 :=
      hexp.const_add 1
    have h' : HasDerivAt (fun t : ℝ => 1 + Real.exp (2 * t)) 2 0 := by
      convert hq' using 1
      simp
    exact h'.hasDerivWithinAt
  have h0 : ouSemigroup 0 g x = g x := ouSemigroup_zero g x
  have hpow := hgen.rpow hq (by rw [h0]; exact hgx)
  convert hpow using 1
  rw [h0]
  have hq0 : (1 + Real.exp (2 * (0:ℝ))) = 2 := by norm_num
  rw [hq0]
  norm_num
  ring

omit [BorelSpace E] in
/-- **Differentiation of the moment function from the pointwise generator
identity.**  If `P_t g(x)` has right derivative `L g(x)` at `0` for every `x`,
and the difference quotients of `(P_t g)^{1+e^{2t}}` are dominated by an
integrable function, then
`t ↦ ∫ (P_t g)^{1+e^{2t}} dγ` has right derivative
`∫ (2 g² log g + 2 g Lg) dγ` at `0`. -/
theorem hasDerivWithinAt_moment_of_generator {g : E → ℝ} (hg_pos : ∀ x, 0 < g x)
    (hgen : ∀ x, HasDerivWithinAt (fun t => ouSemigroup t g x) (ouGenerator g x)
      (Set.Ici (0:ℝ)) 0)
    (bound : E → ℝ) (hbound : Integrable bound (stdGaussian E))
    (hF0 : Integrable (fun x => (g x) ^ 2) (stdGaussian E))
    (hFt : ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable
      (fun x => (ouSemigroup t g x) ^ (1 + Real.exp (2 * t))) (stdGaussian E))
    (hmeas : ∀ᶠ t in 𝓝[>] (0:ℝ), AEStronglyMeasurable
      (fun x => (ouSemigroup t g x) ^ (1 + Real.exp (2 * t))) (stdGaussian E))
    (hdom : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᵐ x ∂(stdGaussian E),
      ‖((ouSemigroup t g x) ^ (1 + Real.exp (2 * t)) - (g x) ^ 2) / t‖ ≤ bound x) :
    HasDerivWithinAt
      (fun t => ∫ x, (ouSemigroup t g x) ^ (1 + Real.exp (2 * t)) ∂(stdGaussian E))
      (∫ x, (2 * (g x) ^ 2 * Real.log (g x) + 2 * g x * ouGenerator g x)
        ∂(stdGaussian E))
      (Set.Ici (0:ℝ)) 0 := by
  let F : ℝ → E → ℝ := fun t x => (ouSemigroup t g x) ^ (1 + Real.exp (2 * t))
  let F' : E → ℝ := fun x => 2 * (g x) ^ 2 * Real.log (g x) + 2 * g x * ouGenerator g x
  have hF0' : Integrable (F 0) (stdGaussian E) := by
    refine hF0.congr (ae_of_all _ fun x => ?_)
    dsimp [F]
    rw [ouSemigroup_zero]
    have hexp : (1 + Real.exp (2 * 0) : ℝ) = 2 := by norm_num
    rw [hexp, Real.rpow_two]
  have hlim : ∀ᵐ x ∂(stdGaussian E), Tendsto (fun t => (F t x - F 0 x) / t)
      (𝓝[>] (0:ℝ)) (𝓝 (F' x)) := by
    filter_upwards with x
    exact tendsto_slope_zero_right_of_hasDerivWithinAt_Ici
      (hasDerivWithinAt_rpow_moment (g := g) x (hg_pos x) (hgen x))
  have hF0x : ∀ x : E, F 0 x = (g x) ^ 2 := by
    intro x
    dsimp [F]
    rw [ouSemigroup_zero]
    have hexp : (1 + Real.exp (2 * 0) : ℝ) = 2 := by norm_num
    rw [hexp, Real.rpow_two]
  have hdom' : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᵐ x ∂(stdGaussian E),
      ‖(F t x - F 0 x) / t‖ ≤ bound x := by
    filter_upwards [hdom] with t ht
    filter_upwards [ht] with x hx
    rw [hF0x x]
    exact hx
  exact hasDerivWithinAt_integral_of_slope_dominated hbound hF0' hFt hmeas hlim hdom'


/-- **Nelson ⇒ Gaussian log-Sobolev, from the pointwise OU generator identity
and Gaussian integration by parts.**  The moment-differentiability hypothesis of
`nelson_hypercontractivity_implies_gaussian_lsi` is derived from the pointwise
right derivative `∂_t P_t g(x)|_{t=0} = L g(x)` plus an integrable domination
bound on the difference quotients, and the `∫ g Lg` term is replaced by
`-∫ ‖∇g‖²` via `integral_ouGenerator_mul`. -/
theorem nelson_hypercontractivity_implies_gaussian_lsi_of_generator
    (hNelson : NelsonHypercontractivity E) {g : E → ℝ}
    (hg_pos : ∀ x, 0 < g x)
    (hg_smooth : ContDiff ℝ 2 g)
    (hg_meas : AEStronglyMeasurable g (stdGaussian E))
    (hg_sq_int : Integrable (fun x => (g x) ^ 2) (stdGaussian E))
    (hg_norm : ∫ x, (g x) ^ 2 ∂(stdGaussian E) = 1)
    (hg_log_int : Integrable (fun x => (g x) ^ 2 * Real.log ((g x) ^ 2))
      (stdGaussian E))
    (hg_grad_int : Integrable (fun x => ‖gradient g x‖ ^ 2) (stdGaussian E))
    (hgen : ∀ x, HasDerivWithinAt (fun t => ouSemigroup t g x) (ouGenerator g x)
      (Set.Ici (0:ℝ)) 0)
    (bound : E → ℝ) (hbound : Integrable bound (stdGaussian E))
    (hFt : ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable
      (fun x => (ouSemigroup t g x) ^ (1 + Real.exp (2 * t))) (stdGaussian E))
    (hmeas : ∀ᶠ t in 𝓝[>] (0:ℝ), AEStronglyMeasurable
      (fun x => (ouSemigroup t g x) ^ (1 + Real.exp (2 * t))) (stdGaussian E))
    (hdom : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᵐ x ∂(stdGaussian E),
      ‖((ouSemigroup t g x) ^ (1 + Real.exp (2 * t)) - (g x) ^ 2) / t‖ ≤ bound x)
    (hint_gg : ∀ i : Fin (Module.finrank ℝ E), Integrable (fun x =>
      (fderiv ℝ g x (stdOrthonormalBasis ℝ E i)) ^ 2 * rho x) volume)
    (hint_gDD : ∀ i : Fin (Module.finrank ℝ E), Integrable (fun x => g x *
      fderiv ℝ (fun z => fderiv ℝ g z (stdOrthonormalBasis ℝ E i)) x
        (stdOrthonormalBasis ℝ E i) * rho x) volume)
    (hint_gxg : ∀ i : Fin (Module.finrank ℝ E), Integrable (fun x => g x *
      inner ℝ x (stdOrthonormalBasis ℝ E i) *
        fderiv ℝ g x (stdOrthonormalBasis ℝ E i) * rho x) volume)
    (hint_gDg : ∀ i : Fin (Module.finrank ℝ E), Integrable (fun x => g x *
      fderiv ℝ g x (stdOrthonormalBasis ℝ E i) * rho x) volume) :
    ∫ x, (g x) ^ 2 * Real.log ((g x) ^ 2) ∂(stdGaussian E) ≤
      2 * ∫ x, ‖gradient g x‖ ^ 2 ∂(stdGaussian E) := by
  let γ := stdGaussian E
  let A : ℝ := ∫ x, (g x) ^ 2 * Real.log (g x) ∂γ
  let B : ℝ := ∫ x, ‖gradient g x‖ ^ 2 ∂γ
  have hlog_int : Integrable (fun x => (g x) ^ 2 * Real.log (g x)) γ := by
    have h := hg_log_int.const_mul (1 / 2 : ℝ)
    refine h.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Real.log_pow]
    norm_num
    ring
  have hderivM := hasDerivWithinAt_moment_of_generator (E := E) hg_pos hgen bound
    hbound hg_sq_int hFt hmeas hdom
  have hgLg_int : Integrable (fun x => g x * ouGenerator g x) γ :=
    integrable_mul_ouGenerator hint_gDD hint_gxg
  have h1 : Integrable (fun x => 2 * (g x) ^ 2 * Real.log (g x)) γ := by
    have := hlog_int.const_mul (2 : ℝ)
    refine this.congr (ae_of_all _ fun x => ?_)
    dsimp only
    ring
  have h2 : Integrable (fun x => 2 * g x * ouGenerator g x) γ := by
    have := hgLg_int.const_mul (2 : ℝ)
    refine this.congr (ae_of_all _ fun x => ?_)
    dsimp only
    ring
  have hFint : Integrable (fun x => 2 * (g x) ^ 2 * Real.log (g x) +
      2 * g x * ouGenerator g x) γ := by
    refine (h1.add h2).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]
  have hsplit : (∫ x, (2 * (g x) ^ 2 * Real.log (g x) +
      2 * g x * ouGenerator g x) ∂γ) = 2 * A + 2 * (∫ x, g x * ouGenerator g x ∂γ) := by
    rw [integral_add h1 h2]
    have e1 : (∫ x, 2 * (g x) ^ 2 * Real.log (g x) ∂γ) = 2 * A := by
      rw [show (fun x => 2 * (g x) ^ 2 * Real.log (g x)) =
        fun x => 2 * ((g x) ^ 2 * Real.log (g x)) by funext x; ring]
      rw [integral_const_mul]
    have e2 : (∫ x, 2 * g x * ouGenerator g x ∂γ) =
        2 * ∫ x, g x * ouGenerator g x ∂γ := by
      rw [show (fun x => 2 * g x * ouGenerator g x) =
        fun x => 2 * (g x * ouGenerator g x) by funext x; ring]
      rw [integral_const_mul]
    rw [e1, e2]
  have hibp := integral_ouGenerator_mul (g := g) hg_smooth hint_gg hint_gDD
    hint_gxg hint_gDg
  have hEq : (∫ x, (2 * (g x) ^ 2 * Real.log (g x) +
      2 * g x * ouGenerator g x) ∂γ) = 2 * (A - B) := by
    rw [hsplit, hibp]
    ring
  rw [hEq] at hderivM
  have hderivM' : HasDerivWithinAt
      (fun t => ∫ x, (ouSemigroup t g x) ^ (1 + Real.exp (2 * t)) ∂γ)
      (2 * (∫ x, (g x) ^ 2 * Real.log (g x) ∂γ) -
        2 * ∫ x, ‖gradient g x‖ ^ 2 ∂γ) (Set.Ici 0) 0 := by
    convert hderivM using 1
    dsimp [A, B]
    ring
  exact nelson_hypercontractivity_implies_gaussian_lsi hNelson hg_pos hg_meas
    hg_sq_int hg_norm hg_log_int hg_grad_int hderivM'


/-! ## The Fisher-information form of the right-hand side -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- The gradient of `log g²` is `2 g⁻¹ ∇g`. -/
lemma gradient_log_sq {g : E → ℝ} {x : E} (hgx : 0 < g x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => Real.log ((g y) ^ 2)) x = (2 * (g x)⁻¹) • gradient g x := by
  have hlog2 : HasFDerivAt (fun y => Real.log ((g y) ^ 2))
      ((2 * (g x)⁻¹) • fderiv ℝ g x) x := by
    have h1 : HasFDerivAt (fun y => Real.log (g y)) ((g x)⁻¹ • fderiv ℝ g x) x :=
      (hg.hasFDerivAt).log hgx.ne'
    have h2 : HasFDerivAt (fun y => (2 : ℝ) * Real.log (g y))
        ((2 : ℝ) • ((g x)⁻¹ • fderiv ℝ g x)) x := h1.const_mul 2
    have heq : (fun y => Real.log ((g y) ^ 2)) = fun y => (2 : ℝ) * Real.log (g y) := by
      funext y
      rw [Real.log_pow]
      norm_num
    rw [heq]
    convert h2 using 1
    rw [smul_smul]
  rw [gradient, hlog2.fderiv]
  have hsmul : (InnerProductSpace.toDual ℝ E).symm
      ((2 * (g x)⁻¹) • fderiv ℝ g x) =
      (2 * (g x)⁻¹) • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g x) := by
    exact (InnerProductSpace.toDual ℝ E).symm.map_smul _ _
  rw [hsmul]
  rfl

omit [BorelSpace E] in
/-- The Gaussian Fisher information of the density `g²`,
`∫ ‖∇ log g²‖² g² dγ`, equals `4 ∫ ‖∇g‖² dγ` (the `½ I_F(g²γ‖γ)` of
`eq:hc-lsi`). -/
lemma integral_gradient_log_sq_mul_eq_four {g : E → ℝ} (hg_pos : ∀ x, 0 < g x)
    (hg_diff : Differentiable ℝ g) :
    (∫ x, ‖gradient (fun y => Real.log ((g y) ^ 2)) x‖ ^ 2 * (g x) ^ 2
        ∂(stdGaussian E))
      = 4 * ∫ x, ‖gradient g x‖ ^ 2 ∂(stdGaussian E) := by
  have hpt : ∀ x, ‖gradient (fun y => Real.log ((g y) ^ 2)) x‖ ^ 2 * (g x) ^ 2
      = 4 * ‖gradient g x‖ ^ 2 := by
    intro x
    rw [gradient_log_sq (hg_pos x) (hg_diff x)]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hgx : g x ≠ 0 := (hg_pos x).ne'
    field_simp [hgx]
    ring
  calc (∫ x, ‖gradient (fun y => Real.log ((g y) ^ 2)) x‖ ^ 2 * (g x) ^ 2
        ∂(stdGaussian E))
      = ∫ x, 4 * ‖gradient g x‖ ^ 2 ∂(stdGaussian E) := by
        apply integral_congr_ae
        filter_upwards with x
        exact hpt x
    _ = 4 * ∫ x, ‖gradient g x‖ ^ 2 ∂(stdGaussian E) := integral_const_mul 4 _

/-- `eq:hc-lsi` in its Fisher-information form:
`∫ g² log g² dγ ≤ ½ ∫ ‖∇ log g²‖² g² dγ`. -/
theorem nelson_hypercontractivity_implies_gaussian_lsi_fisher
    (hNelson : NelsonHypercontractivity E) {g : E → ℝ}
    (hg_pos : ∀ x, 0 < g x) (hg_diff : Differentiable ℝ g)
    (hg_meas : AEStronglyMeasurable g (stdGaussian E))
    (hg_sq_int : Integrable (fun x => (g x) ^ 2) (stdGaussian E))
    (hg_norm : ∫ x, (g x) ^ 2 ∂(stdGaussian E) = 1)
    (hg_log_int : Integrable (fun x => (g x) ^ 2 * Real.log ((g x) ^ 2))
      (stdGaussian E))
    (hg_grad_int : Integrable (fun x => ‖gradient g x‖ ^ 2) (stdGaussian E))
    (hD : HasDerivWithinAt
      (fun t => ∫ x, (ouSemigroup t g x) ^ (1 + Real.exp (2 * t)) ∂(stdGaussian E))
      (2 * (∫ x, (g x) ^ 2 * Real.log (g x) ∂(stdGaussian E)) -
        2 * ∫ x, ‖gradient g x‖ ^ 2 ∂(stdGaussian E)) (Set.Ici 0) 0) :
    ∫ x, (g x) ^ 2 * Real.log ((g x) ^ 2) ∂(stdGaussian E) ≤
      (1 / 2) * ∫ x, ‖gradient (fun y => Real.log ((g y) ^ 2)) x‖ ^ 2 * (g x) ^ 2
        ∂(stdGaussian E) := by
  have hmain := nelson_hypercontractivity_implies_gaussian_lsi hNelson hg_pos hg_meas
    hg_sq_int hg_norm hg_log_int hg_grad_int hD
  rw [integral_gradient_log_sq_mul_eq_four hg_pos hg_diff]
  linarith

end GaussianZ.ITANelsonLSI
