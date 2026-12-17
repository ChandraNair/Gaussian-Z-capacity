import GaussianZ.Analysis.FisherInterface
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Boundary-free moment consequences of finite relative Fisher information

This file develops the smooth compact-cutoff Stein identity.  It does not
assume a second moment or finite classical Fisher information in advance.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Euclidean gradient of `log p`, using Fréchet--Riesz duality. -/
def logDensityGradient (p : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y ↦ Real.log (p y)) x)

lemma inner_logDensityGradient (p : E → ℝ) (x v : E) :
    inner ℝ (logDensityGradient p x) v = fderiv ℝ (fun y ↦ Real.log (p y)) x v := by
  exact InnerProductSpace.toDual_symm_apply

lemma contDiff_log_density {p : E → ℝ} (hp : ContDiff ℝ ∞ p)
    (hpos : ∀ x, 0 < p x) : ContDiff ℝ ∞ (fun x ↦ Real.log (p x)) :=
  hp.log fun x ↦ (hpos x).ne'

lemma continuous_logDensityGradient {p : E → ℝ} (hp : ContDiff ℝ ∞ p)
    (hpos : ∀ x, 0 < p x) : Continuous (logDensityGradient p) := by
  unfold logDensityGradient
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    ((contDiff_log_density hp hpos).continuous_fderiv (by simp))

lemma continuous_fderiv_log_density_apply {p : E → ℝ} (hp : ContDiff ℝ ∞ p)
    (hpos : ∀ x, 0 < p x) (v : E) :
    Continuous (fun x ↦ fderiv ℝ (fun y ↦ Real.log (p y)) x v) := by
  exact ((contDiff_log_density hp hpos).continuous_fderiv (by simp)).clm_apply
    continuous_const

lemma fderiv_log_density_apply {p : E → ℝ} (hp : ContDiff ℝ ∞ p)
    (hpos : ∀ x, 0 < p x) (x v : E) :
    fderiv ℝ (fun y ↦ Real.log (p y)) x v = (p x)⁻¹ * fderiv ℝ p x v := by
  have h := (hp.differentiable (by simp) x).hasFDerivAt.log (hpos x).ne'
  rw [h.fderiv]
  rfl

lemma fderiv_density_eq_mul_fderiv_log {p : E → ℝ} (hp : ContDiff ℝ ∞ p)
    (hpos : ∀ x, 0 < p x) (x v : E) :
    fderiv ℝ p x v = p x * fderiv ℝ (fun y ↦ Real.log (p y)) x v := by
  rw [fderiv_log_density_apply hp hpos]
  field_simp [(hpos x).ne']

lemma logDensityGradient_norm_sq_eq_sum (p : E → ℝ) (x : E) :
    ‖logDensityGradient p x‖ ^ 2 =
      ∑ i : Fin (Module.finrank ℝ E),
        (fderiv ℝ (fun y ↦ Real.log (p y)) x (stdOrthonormalBasis ℝ E i)) ^ 2 := by
  rw [← (stdOrthonormalBasis ℝ E).sum_sq_inner_left (logDensityGradient p x)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_logDensityGradient]

lemma inner_logDensityGradient_eq_sum (p : E → ℝ) (x : E) :
    inner ℝ (logDensityGradient p x) x =
      ∑ i : Fin (Module.finrank ℝ E),
        fderiv ℝ (fun y ↦ Real.log (p y)) x (stdOrthonormalBasis ℝ E i) *
          inner ℝ (stdOrthonormalBasis ℝ E i) x := by
  rw [← (stdOrthonormalBasis ℝ E).sum_inner_mul_inner (logDensityGradient p x) x]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_logDensityGradient]

/-- A smooth radial cutoff, equal to one on the radius-`n` closed ball. -/
def fisherCutoff (n : ℕ) (x : E) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) ^ 2 + 1 - ‖x‖ ^ 2)

lemma fisherCutoff_contDiff (n : ℕ) : ContDiff ℝ ∞ (fisherCutoff (E := E) n) := by
  unfold fisherCutoff
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.norm_sq ℝ))

lemma fisherCutoff_nonneg (n : ℕ) (x : E) : 0 ≤ fisherCutoff (E := E) n x :=
  Real.smoothTransition.nonneg _

lemma fisherCutoff_le_one (n : ℕ) (x : E) : fisherCutoff (E := E) n x ≤ 1 :=
  Real.smoothTransition.le_one _

lemma fisherCutoff_eq_one_of_mem_closedBall (n : ℕ) {x : E}
    (hx : x ∈ Metric.closedBall 0 (n : ℝ)) : fisherCutoff n x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [mem_closedBall_zero_iff] at hx
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  nlinarith

lemma fisherCutoff_hasCompactSupport (n : ℕ) :
    HasCompactSupport (fisherCutoff (E := E) n) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E) ((n : ℝ) + 2))
  intro x hx
  apply Real.smoothTransition.zero_of_nonpos
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpos : 0 < ‖x‖ + ((n : ℝ) + 2) := by positivity
  have hdiff : 0 < ‖x‖ - ((n : ℝ) + 2) := by linarith
  have hprod := mul_pos hpos hdiff
  nlinarith

lemma fderiv_fisherCutoff_apply (n : ℕ) (x v : E) :
    fderiv ℝ (fisherCutoff (E := E) n) x v =
      deriv Real.smoothTransition (((n : ℝ) + 1) ^ 2 + 1 - ‖x‖ ^ 2) *
        (-2 * inner ℝ x v) := by
  have hnorm : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasFDerivAt_id x).norm_sq
  have harg : HasFDerivAt (fun y : E ↦ ((n : ℝ) + 1) ^ 2 + 1 - ‖y‖ ^ 2)
      (-(2 • innerSL ℝ x)) x := hnorm.const_sub (((n : ℝ) + 1) ^ 2 + 1)
  have hs : HasFDerivAt Real.smoothTransition
      (fderiv ℝ Real.smoothTransition (((n : ℝ) + 1) ^ 2 + 1 - ‖x‖ ^ 2))
      (((n : ℝ) + 1) ^ 2 + 1 - ‖x‖ ^ 2) :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasFDerivAt
  have hcomp := hs.comp x harg
  change fderiv ℝ (Real.smoothTransition ∘
    (fun y : E ↦ ((n : ℝ) + 1) ^ 2 + 1 - ‖y‖ ^ 2)) x v = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [fderiv_eq_deriv_mul]
  ring

lemma fisherCutoff_cutoffDerivative_sum_nonpos (n : ℕ) (x : E) :
    (∑ i : Fin (Module.finrank ℝ E),
      inner ℝ (stdOrthonormalBasis ℝ E i) x *
        fderiv ℝ (fisherCutoff (E := E) n) x (stdOrthonormalBasis ℝ E i)) ≤ 0 := by
  let b := stdOrthonormalBasis ℝ E
  let c := deriv Real.smoothTransition (((n : ℝ) + 1) ^ 2 + 1 - ‖x‖ ^ 2)
  have hc : 0 ≤ c := Real.smoothTransition.monotone.deriv_nonneg
  have heq :
      (∑ i : Fin (Module.finrank ℝ E), inner ℝ (b i) x *
        fderiv ℝ (fisherCutoff (E := E) n) x (b i)) = -2 * c * ‖x‖ ^ 2 := by
    simp_rw [fderiv_fisherCutoff_apply]
    calc
      (∑ i : Fin (Module.finrank ℝ E), inner ℝ (b i) x *
          (c * (-2 * inner ℝ x (b i)))) =
          -2 * c * ∑ i : Fin (Module.finrank ℝ E),
            inner ℝ x (b i) * inner ℝ (b i) x := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = -2 * c * ‖x‖ ^ 2 := by
            rw [b.sum_inner_mul_inner x x, real_inner_self_eq_norm_sq]
  change (∑ i : Fin (Module.finrank ℝ E), inner ℝ (b i) x *
    fderiv ℝ (fisherCutoff (E := E) n) x (b i)) ≤ 0
  rw [heq]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg ‖x‖)

lemma integrable_continuous_compact_mul_density {p f : E → ℝ}
    (hp : ContDiff ℝ ∞ p) (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun x ↦ f x * p x) volume := by
  exact (hf.mul hp.continuous).integrable_of_hasCompactSupport hfc.mul_right

lemma fderiv_mul_inner_apply {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (i : Fin (Module.finrank ℝ E)) (x v : E) :
    fderiv ℝ (fun y ↦ χ y * inner ℝ (b i) y) x v =
      fderiv ℝ χ x v * inner ℝ (b i) x + χ x * inner ℝ (b i) v := by
  have h := (hχ.differentiable (by simp) x).hasFDerivAt.mul
    (innerSL ℝ (b i)).hasFDerivAt (x := x)
  change fderiv ℝ (χ * (innerSL ℝ (b i) : E → ℝ)) x v = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply, smul_eq_mul]
  ring

lemma cutoff_coordinate_integration_by_parts {p χ : E → ℝ}
    (hp : ContDiff ℝ ∞ p) (hpos : ∀ x, 0 < p x)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (i : Fin (Module.finrank ℝ E)) :
    (∫ x, χ x * inner ℝ (b i) x *
        fderiv ℝ (fun y ↦ Real.log (p y)) x (b i) * p x) =
      -(∫ x, χ x * p x) -
        ∫ x, inner ℝ (b i) x * fderiv ℝ χ x (b i) * p x := by
  let f : E → ℝ := fun x ↦ χ x * inner ℝ (b i) x
  have hfc : HasCompactSupport f := hχc.mul_right
  have hfcont : Continuous f := hχ.continuous.mul
    ((innerSL ℝ (b i)).continuous)
  have hderivp : Continuous (fun x ↦ fderiv ℝ p x (b i)) :=
    (hp.continuous_fderiv (by simp)).clm_apply continuous_const
  have hderivχ : Continuous (fun x ↦ fderiv ℝ χ x (b i)) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hderivf : Continuous (fun x ↦ fderiv ℝ f x (b i)) := by
    have hf : ContDiff ℝ ∞ f := hχ.mul (contDiff_const.inner ℝ contDiff_id)
    exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfg : Integrable (fun x ↦ f x * p x) volume :=
    integrable_continuous_compact_mul_density hp hfcont hfc
  have hfg' : Integrable (fun x ↦ f x * fderiv ℝ p x (b i)) volume := by
    exact (hfcont.mul hderivp).integrable_of_hasCompactSupport hfc.mul_right
  have hf'g : Integrable (fun x ↦ fderiv ℝ f x (b i) * p x) volume := by
    exact (hderivf.mul hp.continuous).integrable_of_hasCompactSupport
      (hfc.fderiv_apply ℝ (b i)).mul_right
  have hdiff_f : ∀ x ∈ tsupport p, DifferentiableAt ℝ f x := by
    intro x hx
    exact (hχ.mul (contDiff_const.inner ℝ contDiff_id)).differentiable (by simp) x
  have hdiff_p : ∀ x ∈ tsupport f, DifferentiableAt ℝ p x := by
    intro x hx
    exact hp.differentiable (by simp) x
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    hf'g hfg' hfg hdiff_f hdiff_p
  have hleft : (fun x ↦ f x * fderiv ℝ p x (b i)) = (fun x ↦
      χ x * inner ℝ (b i) x *
        fderiv ℝ (fun y ↦ Real.log (p y)) x (b i) * p x) := by
    funext x
    dsimp [f]
    rw [fderiv_density_eq_mul_fderiv_log hp hpos]
    ring
  have hfderiv (x : E) : fderiv ℝ f x (b i) =
      inner ℝ (b i) x * fderiv ℝ χ x (b i) + χ x := by
    dsimp [f]
    rw [fderiv_mul_inner_apply hχ b]
    have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
    rw [real_inner_self_eq_norm_sq, hnorm]
    ring
  have hright : (fun x ↦ fderiv ℝ f x (b i) * p x) = (fun x ↦
      (inner ℝ (b i) x * fderiv ℝ χ x (b i) + χ x) * p x) := by
    funext x
    rw [hfderiv]
  rw [hleft, hright] at hibp
  have hadd : (fun x ↦ (inner ℝ (b i) x * fderiv ℝ χ x (b i) + χ x) * p x) =
      (fun x ↦ inner ℝ (b i) x * fderiv ℝ χ x (b i) * p x + χ x * p x) := by
    funext x
    ring
  rw [hadd] at hibp
  have hintχ : Integrable (fun x ↦ χ x * p x) volume :=
    integrable_continuous_compact_mul_density hp hχ.continuous hχc
  have hintcoord : Integrable
      (fun x ↦ inner ℝ (b i) x * fderiv ℝ χ x (b i) * p x) volume := by
    have hc : HasCompactSupport (fun x ↦ inner ℝ (b i) x * fderiv ℝ χ x (b i)) :=
      (hχc.fderiv_apply ℝ (b i)).mul_left
    exact integrable_continuous_compact_mul_density hp
      ((innerSL ℝ (b i)).continuous.mul hderivχ) hc
  rw [integral_add hintcoord hintχ] at hibp
  linarith

/-- The divergence of `χ x`, written in the standard orthonormal basis. -/
def cutoffDerivative (χ : E → ℝ) (x : E) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    inner ℝ (stdOrthonormalBasis ℝ E i) x * fderiv ℝ χ x (stdOrthonormalBasis ℝ E i)

lemma cutoffDerivative_nonpos_fisherCutoff (n : ℕ) (x : E) :
    cutoffDerivative (fisherCutoff (E := E) n) x ≤ 0 := by
  exact fisherCutoff_cutoffDerivative_sum_nonpos n x

lemma cutoffDerivative_continuous {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    Continuous (cutoffDerivative (E := E) χ) := by
  unfold cutoffDerivative
  apply continuous_finsetSum
  intro i hi
  exact (innerSL ℝ (stdOrthonormalBasis ℝ E i)).continuous.mul
    ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const)

lemma cutoffDerivative_hasCompactSupport {χ : E → ℝ}
    (hχc : HasCompactSupport χ) : HasCompactSupport (cutoffDerivative (E := E) χ) := by
  apply hχc.mono'
  intro x hTx
  by_contra hx
  have hzero : fderiv ℝ χ x = 0 := by
    by_contra hne
    exact hx (support_fderiv_subset ℝ hne)
  apply hTx
  simp [cutoffDerivative, hzero]

lemma cutoff_cross_integration_by_parts {p χ : E → ℝ}
    (hp : ContDiff ℝ ∞ p) (hpos : ∀ x, 0 < p x)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    (∫ x, χ x * inner ℝ (logDensityGradient p x) x * p x) =
      -(Module.finrank ℝ E : ℝ) * (∫ x, χ x * p x) -
        ∫ x, cutoffDerivative χ x * p x := by
  let b := stdOrthonormalBasis ℝ E
  have hleftint (i : Fin (Module.finrank ℝ E)) : Integrable (fun x ↦
      χ x * inner ℝ (b i) x * fderiv ℝ (fun y ↦ Real.log (p y)) x (b i) * p x)
      volume := by
    have hc : HasCompactSupport (fun x ↦
        χ x * inner ℝ (b i) x * fderiv ℝ (fun y ↦ Real.log (p y)) x (b i)) :=
      hχc.mul_right.mul_right
    exact integrable_continuous_compact_mul_density hp
      ((hχ.continuous.mul (innerSL ℝ (b i)).continuous).mul
        (continuous_fderiv_log_density_apply hp hpos (b i))) hc
  have hrightint (i : Fin (Module.finrank ℝ E)) : Integrable
      (fun x ↦ inner ℝ (b i) x * fderiv ℝ χ x (b i) * p x) volume := by
    have hc : HasCompactSupport (fun x ↦ inner ℝ (b i) x * fderiv ℝ χ x (b i)) :=
      (hχc.fderiv_apply ℝ (b i)).mul_left
    exact integrable_continuous_compact_mul_density hp
      ((innerSL ℝ (b i)).continuous.mul
        ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const)) hc
  have hleft : (fun x ↦ χ x * inner ℝ (logDensityGradient p x) x * p x) =
      (fun x ↦ ∑ i : Fin (Module.finrank ℝ E),
        χ x * inner ℝ (b i) x * fderiv ℝ (fun y ↦ Real.log (p y)) x (b i) * p x) := by
    funext x
    rw [inner_logDensityGradient_eq_sum]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hright : (fun x ↦ cutoffDerivative χ x * p x) =
      (fun x ↦ ∑ i : Fin (Module.finrank ℝ E),
        inner ℝ (b i) x * fderiv ℝ χ x (b i) * p x) := by
    funext x
    simp only [cutoffDerivative, Finset.sum_mul, b]
  have hleftsum := integral_finsetSum Finset.univ (fun i hi ↦ hleftint i)
  have hrightsum := integral_finsetSum Finset.univ (fun i hi ↦ hrightint i)
  rw [hleft, hleftsum, hright, hrightsum]
  simp_rw [cutoff_coordinate_integration_by_parts hp hpos hχ hχc b]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

lemma continuous_densityRelativeScore {p : E → ℝ} (hp : ContDiff ℝ ∞ p)
    (hpos : ∀ x, 0 < p x) : Continuous (densityRelativeScore p) := by
  exact (continuous_logDensityGradient hp hpos).add continuous_id

lemma cutoff_fisher_moment_identity {p χ : E → ℝ}
    (hp : ContDiff ℝ ∞ p) (hpos : ∀ x, 0 < p x)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    (∫ x, χ x * (‖logDensityGradient p x‖ ^ 2 + ‖x‖ ^ 2) * p x) =
      (∫ x, χ x * ‖densityRelativeScore p x‖ ^ 2 * p x) +
        2 * (Module.finrank ℝ E : ℝ) * (∫ x, χ x * p x) +
        2 * ∫ x, cutoffDerivative χ x * p x := by
  have hGint : Integrable
      (fun x ↦ χ x * (‖logDensityGradient p x‖ ^ 2 + ‖x‖ ^ 2) * p x) volume := by
    have hc : HasCompactSupport
        (fun x ↦ χ x * (‖logDensityGradient p x‖ ^ 2 + ‖x‖ ^ 2)) := hχc.mul_right
    exact integrable_continuous_compact_mul_density hp
      (hχ.continuous.mul (((continuous_logDensityGradient hp hpos).norm.pow 2).add
        (continuous_id.norm.pow 2))) hc
  have hFint : Integrable (fun x ↦ χ x * ‖densityRelativeScore p x‖ ^ 2 * p x)
      volume := by
    have hc : HasCompactSupport (fun x ↦ χ x * ‖densityRelativeScore p x‖ ^ 2) :=
      hχc.mul_right
    exact integrable_continuous_compact_mul_density hp
      (hχ.continuous.mul ((continuous_densityRelativeScore hp hpos).norm.pow 2)) hc
  have hCint : Integrable (fun x ↦ χ x * inner ℝ (logDensityGradient p x) x * p x)
      volume := by
    have hc : HasCompactSupport (fun x ↦ χ x * inner ℝ (logDensityGradient p x) x) :=
      hχc.mul_right
    exact integrable_continuous_compact_mul_density hp
      (hχ.continuous.mul ((continuous_logDensityGradient hp hpos).inner continuous_id)) hc
  have hpoint : (fun x ↦ χ x * ‖densityRelativeScore p x‖ ^ 2 * p x) = (fun x ↦
      χ x * (‖logDensityGradient p x‖ ^ 2 + ‖x‖ ^ 2) * p x +
        2 * (χ x * inner ℝ (logDensityGradient p x) x * p x)) := by
    funext x
    change χ x * ‖logDensityGradient p x + x‖ ^ 2 * p x = _
    rw [norm_add_sq_real]
    ring
  have hexpand :
      (∫ x, χ x * ‖densityRelativeScore p x‖ ^ 2 * p x) =
        (∫ x, χ x * (‖logDensityGradient p x‖ ^ 2 + ‖x‖ ^ 2) * p x) +
          2 * ∫ x, χ x * inner ℝ (logDensityGradient p x) x * p x := by
    rw [hpoint, integral_add hGint (hCint.const_mul 2), integral_const_mul]
  have hcross := cutoff_cross_integration_by_parts hp hpos hχ hχc
  rw [hcross] at hexpand
  linarith

lemma fisherCutoff_moment_bound_on_ball {p : E → ℝ}
    (hp : ContDiff ℝ ∞ p) (hpos : ∀ x, 0 < p x)
    (hF : Integrable (fun x ↦ ‖densityRelativeScore p x‖ ^ 2 * p x) volume)
    (hpint : Integrable p volume) (hprob : ∫ x, p x = 1) (n : ℕ) :
    (∫ x in Metric.closedBall 0 (n : ℝ),
      (‖logDensityGradient p x‖ ^ 2 + ‖x‖ ^ 2) * p x) ≤
        (∫ x, ‖densityRelativeScore p x‖ ^ 2 * p x) +
          2 * (Module.finrank ℝ E : ℝ) := by
  let χ := fisherCutoff (E := E) n
  have hχ : ContDiff ℝ ∞ χ := fisherCutoff_contDiff n
  have hχc : HasCompactSupport χ := fisherCutoff_hasCompactSupport n
  have hGint : Integrable
      (fun x ↦ χ x * (‖logDensityGradient p x‖ ^ 2 + ‖x‖ ^ 2) * p x) volume := by
    have hc : HasCompactSupport
        (fun x ↦ χ x * (‖logDensityGradient p x‖ ^ 2 + ‖x‖ ^ 2)) := hχc.mul_right
    exact integrable_continuous_compact_mul_density hp
      (hχ.continuous.mul (((continuous_logDensityGradient hp hpos).norm.pow 2).add
        (continuous_id.norm.pow 2))) hc
  have hFint : Integrable (fun x ↦ χ x * ‖densityRelativeScore p x‖ ^ 2 * p x)
      volume := by
    have hc : HasCompactSupport (fun x ↦ χ x * ‖densityRelativeScore p x‖ ^ 2) :=
      hχc.mul_right
    exact integrable_continuous_compact_mul_density hp
      (hχ.continuous.mul ((continuous_densityRelativeScore hp hpos).norm.pow 2)) hc
  have hχpint : Integrable (fun x ↦ χ x * p x) volume :=
    integrable_continuous_compact_mul_density hp hχ.continuous hχc
  have hF_le : (∫ x, χ x * ‖densityRelativeScore p x‖ ^ 2 * p x) ≤
      ∫ x, ‖densityRelativeScore p x‖ ^ 2 * p x := by
    apply integral_mono_ae hFint hF
    filter_upwards with x
    have hn : 0 ≤ ‖densityRelativeScore p x‖ ^ 2 * p x :=
      mul_nonneg (sq_nonneg _) (hpos x).le
    calc
      χ x * ‖densityRelativeScore p x‖ ^ 2 * p x =
          χ x * (‖densityRelativeScore p x‖ ^ 2 * p x) := by ring
      _ ≤ 1 * (‖densityRelativeScore p x‖ ^ 2 * p x) :=
        mul_le_mul_of_nonneg_right (fisherCutoff_le_one n x) hn
      _ = ‖densityRelativeScore p x‖ ^ 2 * p x := one_mul _
  have hp_le : (∫ x, χ x * p x) ≤ 1 := by
    have hle : (∫ x, χ x * p x) ≤ ∫ x, p x := by
      apply integral_mono_ae hχpint hpint
      filter_upwards with x
      have hn : 0 ≤ p x := (hpos x).le
      calc
        χ x * p x ≤ 1 * p x := mul_le_mul_of_nonneg_right (fisherCutoff_le_one n x) hn
        _ = p x := one_mul _
    rw [hprob] at hle
    exact hle
  have hT_le : (∫ x, cutoffDerivative χ x * p x) ≤ 0 := by
    apply integral_nonpos
    intro x
    exact mul_nonpos_of_nonpos_of_nonneg (cutoffDerivative_nonpos_fisherCutoff n x) (hpos x).le
  have hid := cutoff_fisher_moment_identity hp hpos hχ hχc
  have hdim : 2 * (Module.finrank ℝ E : ℝ) * (∫ x, χ x * p x) ≤
      2 * (Module.finrank ℝ E : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  have hmain : (∫ x, χ x * (‖logDensityGradient p x‖ ^ 2 + ‖x‖ ^ 2) * p x) ≤
      (∫ x, ‖densityRelativeScore p x‖ ^ 2 * p x) +
        2 * (Module.finrank ℝ E : ℝ) := by
    rw [hid]
    linarith
  have hballEq : (∫ x in Metric.closedBall 0 (n : ℝ),
      (‖logDensityGradient p x‖ ^ 2 + ‖x‖ ^ 2) * p x) =
      ∫ x in Metric.closedBall 0 (n : ℝ),
        χ x * (‖logDensityGradient p x‖ ^ 2 + ‖x‖ ^ 2) * p x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with x hx
    rw [show χ x = 1 from fisherCutoff_eq_one_of_mem_closedBall n hx]
    simp
  rw [hballEq]
  apply le_trans _ hmain
  apply integral_mono_measure Measure.restrict_le_self
  · filter_upwards with x
    exact mul_nonneg (mul_nonneg (fisherCutoff_nonneg n x)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) (hpos x).le
  · exact hGint

lemma integrable_weighted_fisher_moment {p : E → ℝ}
    (hp : ContDiff ℝ ∞ p) (hpos : ∀ x, 0 < p x)
    (hF : Integrable (fun x ↦ ‖densityRelativeScore p x‖ ^ 2 * p x) volume)
    (hpint : Integrable p volume) (hprob : ∫ x, p x = 1) :
    Integrable (fun x ↦ (‖logDensityGradient p x‖ ^ 2 + ‖x‖ ^ 2) * p x) volume := by
  have hcont : Continuous (fun x ↦ (‖logDensityGradient p x‖ ^ 2 + ‖x‖ ^ 2) * p x) :=
    (((continuous_logDensityGradient hp hpos).norm.pow 2).add
      (continuous_id.norm.pow 2)).mul hp.continuous
  have hcover := aecover_closedBall (μ := (volume : Measure E)) (x := (0 : E))
    (r := fun n : ℕ ↦ (n : ℝ)) tendsto_natCast_atTop_atTop
  apply hcover.integrable_of_integral_bounded_of_nonneg_ae
    ((∫ x, ‖densityRelativeScore p x‖ ^ 2 * p x) + 2 * (Module.finrank ℝ E : ℝ))
  · intro n
    exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (n : ℝ))
  · filter_upwards with x
    exact mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hpos x).le
  · filter_upwards with n
    exact fisherCutoff_moment_bound_on_ball hp hpos hF hpint hprob n

lemma weighted_fisher_moment_le {p : E → ℝ}
    (hp : ContDiff ℝ ∞ p) (hpos : ∀ x, 0 < p x)
    (hF : Integrable (fun x ↦ ‖densityRelativeScore p x‖ ^ 2 * p x) volume)
    (hpint : Integrable p volume) (hprob : ∫ x, p x = 1) :
    (∫ x, (‖logDensityGradient p x‖ ^ 2 + ‖x‖ ^ 2) * p x) ≤
      (∫ x, ‖densityRelativeScore p x‖ ^ 2 * p x) + 2 * (Module.finrank ℝ E : ℝ) := by
  have hGint := integrable_weighted_fisher_moment hp hpos hF hpint hprob
  have hcover := aecover_closedBall (μ := (volume : Measure E)) (x := (0 : E))
    (r := fun n : ℕ ↦ (n : ℝ)) tendsto_natCast_atTop_atTop
  apply le_of_tendsto (hcover.integral_tendsto_of_countably_generated hGint)
  filter_upwards with n
  exact fisherCutoff_moment_bound_on_ball hp hpos hF hpint hprob n

lemma integrable_weighted_norm_sq_and_logGradient_sq {p : E → ℝ}
    (hp : ContDiff ℝ ∞ p) (hpos : ∀ x, 0 < p x)
    (hF : Integrable (fun x ↦ ‖densityRelativeScore p x‖ ^ 2 * p x) volume)
    (hpint : Integrable p volume) (hprob : ∫ x, p x = 1) :
    Integrable (fun x ↦ ‖x‖ ^ 2 * p x) volume ∧
      Integrable (fun x ↦ ‖logDensityGradient p x‖ ^ 2 * p x) volume := by
  have hGint := integrable_weighted_fisher_moment hp hpos hF hpint hprob
  constructor
  · refine hGint.mono' (f := fun x ↦ ‖x‖ ^ 2 * p x) (by fun_prop) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hpos x).le)]
    apply mul_le_mul_of_nonneg_right _ (hpos x).le
    exact le_add_of_nonneg_left (sq_nonneg _)
  · refine hGint.mono' (f := fun x ↦ ‖logDensityGradient p x‖ ^ 2 * p x)
      (by
        have hc : Continuous (fun x : E ↦ ‖logDensityGradient p x‖ ^ 2 * p x) := by
          apply Continuous.mul
          · apply Continuous.pow
            exact (continuous_logDensityGradient hp hpos).norm
          · exact hp.continuous
        exact hc.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hpos x).le)]
    apply mul_le_mul_of_nonneg_right _ (hpos x).le
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Finite relative Fisher gives a finite second moment and finite classical
Fisher integrability, with no separate moment premise. -/
theorem smoothFiniteRelativeFisherSetting_integrable_moments
    (μ : Measure E) [IsProbabilityMeasure μ]
    (h : SmoothFiniteRelativeFisherSetting μ) :
    Integrable (fun x ↦ ‖x‖ ^ 2) μ ∧
      Integrable (fun x ↦ ‖logDensityGradient h.density x‖ ^ 2) μ ∧
      ((∫ x, ‖logDensityGradient h.density x‖ ^ 2 + ‖x‖ ^ 2 ∂μ) ≤
        (∫ x, ‖densityRelativeScore h.density x‖ ^ 2 ∂μ) +
          2 * (Module.finrank ℝ E : ℝ)) := by
  let p := h.density
  have hp : ContDiff ℝ ∞ p := h.density_contDiff
  have hpos : ∀ x, 0 < p x := h.density_positive
  have hmeas : Measurable (fun x ↦ ENNReal.ofReal (p x)) :=
    hp.continuous.measurable.ennreal_ofReal
  have hfinite : ∀ᵐ x ∂(volume : Measure E), ENNReal.ofReal (p x) < (⊤ : ℝ≥0∞) :=
    Filter.Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top
  have hFμ : Integrable (fun x ↦ ‖densityRelativeScore p x‖ ^ 2) μ :=
    h.finiteRelativeFisher
  rw [h.density_law, integrable_withDensity_iff hmeas hfinite] at hFμ
  have hF : Integrable (fun x ↦ ‖densityRelativeScore p x‖ ^ 2 * p x) volume := by
    simpa [ENNReal.toReal_ofReal (hpos _).le] using hFμ
  have hone : Integrable (fun _ : E ↦ (1 : ℝ)) μ := integrable_const 1
  rw [h.density_law, integrable_withDensity_iff hmeas hfinite] at hone
  have hpint : Integrable p volume := by
    simpa [ENNReal.toReal_ofReal (hpos _).le] using hone
  have honeint : (∫ _ : E, (1 : ℝ) ∂μ) = 1 := by simp
  rw [h.density_law, integral_withDensity_eq_integral_toReal_smul hmeas hfinite] at honeint
  have hprob : (∫ x, p x) = 1 := by
    simpa [ENNReal.toReal_ofReal (hpos _).le] using honeint
  have hparts := integrable_weighted_norm_sq_and_logGradient_sq hp hpos hF hpint hprob
  have hbound := weighted_fisher_moment_le hp hpos hF hpint hprob
  have hIntEq (f : E → ℝ) : (∫ x, f x ∂μ) = ∫ x, f x * p x := by
    rw [h.density_law, integral_withDensity_eq_integral_toReal_smul hmeas hfinite]
    apply integral_congr_ae
    filter_upwards with x
    simp [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul, mul_comm]
  have hnorm : Integrable (fun x ↦ ‖x‖ ^ 2) μ := by
    rw [h.density_law, integrable_withDensity_iff hmeas hfinite]
    simpa [ENNReal.toReal_ofReal (hpos _).le] using hparts.1
  have hgrad : Integrable (fun x ↦ ‖logDensityGradient p x‖ ^ 2) μ := by
    rw [h.density_law, integrable_withDensity_iff hmeas hfinite]
    simpa [ENNReal.toReal_ofReal (hpos _).le] using hparts.2
  refine ⟨hnorm, hgrad, ?_⟩
  rw [hIntEq, hIntEq]
  exact hbound

theorem integrable_norm_sq_of_smoothFiniteRelativeFisherSetting
    (μ : Measure E) [IsProbabilityMeasure μ]
    (h : SmoothFiniteRelativeFisherSetting μ) : Integrable (fun x ↦ ‖x‖ ^ 2) μ :=
  (smoothFiniteRelativeFisherSetting_integrable_moments μ h).1

theorem integrable_logDensityGradient_sq_of_smoothFiniteRelativeFisherSetting
    (μ : Measure E) [IsProbabilityMeasure μ]
    (h : SmoothFiniteRelativeFisherSetting μ) :
    Integrable (fun x ↦ ‖logDensityGradient h.density x‖ ^ 2) μ :=
  (smoothFiniteRelativeFisherSetting_integrable_moments μ h).2.1

#print axioms GaussianZ.OUModel.smoothFiniteRelativeFisherSetting_integrable_moments
#print axioms GaussianZ.OUModel.integrable_norm_sq_of_smoothFiniteRelativeFisherSetting
#print axioms GaussianZ.OUModel.integrable_logDensityGradient_sq_of_smoothFiniteRelativeFisherSetting

end
end GaussianZ.OUModel
