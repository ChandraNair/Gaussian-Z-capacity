import GaussianZ.Analysis.FiniteKLEntropyBridge
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Global `W¹,¹` Sobolev control through uniform-gradient cutoffs

Mathlib's Sobolev theorem is compactly-supported.  This file extends the
needed positive scalar case by monotone exhaustion, assuming a cutoff family
which is one on balls, has compact support, and has uniformly bounded
Fréchet derivatives.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Global Sobolev integrability for a nonnegative `C¹` function, using a
uniform-gradient compact-cutoff family. -/
theorem integrable_rpow_of_fderiv_of_cutoff {p : E → ℝ} {r : ℝ}
    (hr : Real.HolderConjugate (Module.finrank ℝ E) r)
    (hp : ContDiff ℝ 1 p) (hpnonneg : ∀ x, 0 ≤ p x)
    (hpint : Integrable p volume)
    (hpder : Integrable (fun x ↦ ‖fderiv ℝ p x‖) volume)
    (χ : ℕ → E → ℝ)
    (hχdiff : ∀ n, ContDiff ℝ 1 (χ n))
    (hχcompact : ∀ n, HasCompactSupport (χ n))
    (hχnonneg : ∀ n x, 0 ≤ χ n x) (hχle : ∀ n x, χ n x ≤ 1)
    (hχone : ∀ n : ℕ, ∀ x : E, x ∈ Metric.closedBall (0 : E) (n : ℝ) → χ n x = 1)
    (B : ℝ) (hB : 0 ≤ B) (hχder : ∀ n x, ‖fderiv ℝ (χ n) x‖ ≤ B) :
    Integrable (fun x ↦ p x ^ r) volume := by
  have hrpos : 0 < r := hr.right_pos
  let A : ℝ := B * (∫ x, p x) + ∫ x, ‖fderiv ℝ p x‖
  have hA : 0 ≤ A := by
    dsimp only [A]
    have hp0 : 0 ≤ ∫ x, p x := integral_nonneg hpnonneg
    have hd0 : 0 ≤ ∫ x, ‖fderiv ℝ p x‖ := integral_nonneg fun x ↦ norm_nonneg _
    positivity
  have hAint : Integrable (fun x ↦ B * p x + ‖fderiv ℝ p x‖) volume :=
    (hpint.const_mul B).add hpder
  have hprodint (n : ℕ) : Integrable (fun x ↦ fderiv ℝ (fun y ↦ χ n y * p y) x)
      volume := by
    apply Integrable.mono' hAint
    · exact (((hχdiff n).mul hp).continuous_fderiv one_ne_zero).aestronglyMeasurable
    filter_upwards with x
    change ‖fderiv ℝ (χ n * p) x‖ ≤ B * p x + ‖fderiv ℝ p x‖
    rw [fderiv_mul ((hχdiff n).differentiable one_ne_zero x)
      (hp.differentiable one_ne_zero x)]
    calc
      ‖χ n x • fderiv ℝ p x + p x • fderiv ℝ (χ n) x‖ ≤
          ‖p x • fderiv ℝ (χ n) x‖ + ‖χ n x • fderiv ℝ p x‖ := by
          simpa only [add_comm] using
            (norm_add_le (χ n x • fderiv ℝ p x) (p x • fderiv ℝ (χ n) x))
      _ = p x * ‖fderiv ℝ (χ n) x‖ + χ n x * ‖fderiv ℝ p x‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hpnonneg x),
          Real.norm_of_nonneg (hχnonneg n x)]
      _ ≤ p x * B + 1 * ‖fderiv ℝ p x‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hχder n x) (hpnonneg x))
          (mul_le_mul_of_nonneg_right (hχle n x) (norm_nonneg _))
      _ = B * p x + ‖fderiv ℝ p x‖ := by ring
  have hderivlin (n : ℕ) : (∫⁻ x, ‖fderiv ℝ (fun y ↦ χ n y * p y) x‖ₑ) ≤
      ENNReal.ofReal A := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hprodint n)]
    apply ENNReal.ofReal_le_ofReal
    calc
      (∫ x, ‖fderiv ℝ (fun y ↦ χ n y * p y) x‖) ≤
          ∫ x, (B * p x + ‖fderiv ℝ p x‖) :=
        integral_mono_ae (hprodint n).norm hAint (ae_of_all _ fun x ↦ by
          change ‖fderiv ℝ (χ n * p) x‖ ≤ B * p x + ‖fderiv ℝ p x‖
          rw [fderiv_mul ((hχdiff n).differentiable one_ne_zero x)
            (hp.differentiable one_ne_zero x)]
          calc
            ‖χ n x • fderiv ℝ p x + p x • fderiv ℝ (χ n) x‖ ≤
                ‖p x • fderiv ℝ (χ n) x‖ + ‖χ n x • fderiv ℝ p x‖ := by
                simpa only [add_comm] using
                  (norm_add_le (χ n x • fderiv ℝ p x) (p x • fderiv ℝ (χ n) x))
            _ = p x * ‖fderiv ℝ (χ n) x‖ + χ n x * ‖fderiv ℝ p x‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (hpnonneg x),
                Real.norm_of_nonneg (hχnonneg n x)]
            _ ≤ B * p x + ‖fderiv ℝ p x‖ := by
              have h1 : p x * ‖fderiv ℝ (χ n) x‖ ≤ B * p x := by
                rw [mul_comm B]
                exact mul_le_mul_of_nonneg_left (hχder n x) (hpnonneg x)
              have h2 : χ n x * ‖fderiv ℝ p x‖ ≤ ‖fderiv ℝ p x‖ := by
                simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχle n x)
                  (norm_nonneg (fderiv ℝ p x))
              exact add_le_add h1 h2)
      _ = A := by rw [integral_add (hpint.const_mul B) hpder, integral_const_mul]
  have hcompact (n : ℕ) : HasCompactSupport (fun x ↦ χ n x * p x) :=
    (hχcompact n).mul_right
  have hsob (n : ℕ) : (∫⁻ x in Metric.closedBall (0 : E) (n : ℝ), ‖p x ^ r‖ₑ) ≤
      (lintegralPowLePowLIntegralFDerivConst (volume : Measure E) r : ℝ≥0∞) *
        (ENNReal.ofReal A) ^ r := by
    calc
      (∫⁻ x in Metric.closedBall (0 : E) (n : ℝ), ‖p x ^ r‖ₑ) =
          ∫⁻ x in Metric.closedBall (0 : E) (n : ℝ), ‖(χ n x * p x) ^ r‖ₑ := by
        apply setLIntegral_congr_fun_ae Metric.isClosed_closedBall.measurableSet
        filter_upwards with x
        intro hx
        rw [show χ n x = 1 from hχone n x hx, one_mul]
      _ ≤ ∫⁻ x, ‖(χ n x * p x) ^ r‖ₑ := setLIntegral_le_lintegral _ _
      _ ≤ (lintegralPowLePowLIntegralFDerivConst (volume : Measure E) r : ℝ≥0∞) *
          (∫⁻ x, ‖fderiv ℝ (fun y ↦ χ n y * p y) x‖ₑ) ^ r := by
        simpa only [Real.enorm_rpow_of_nonneg
          (mul_nonneg (hχnonneg n _) (hpnonneg _)) hrpos.le] using
          (lintegral_pow_le_pow_lintegral_fderiv (volume : Measure E)
            ((hχdiff n).mul hp) (hcompact n) hr)
      _ ≤ (lintegralPowLePowLIntegralFDerivConst (volume : Measure E) r : ℝ≥0∞) *
          (ENNReal.ofReal A) ^ r :=
        by gcongr; exact hderivlin n
  have hcover := aecover_closedBall (μ := (volume : Measure E)) (x := (0 : E))
    (r := fun n : ℕ ↦ (n : ℝ)) tendsto_natCast_atTop_atTop
  apply hcover.integrable_of_lintegral_enorm_bounded
    ((lintegralPowLePowLIntegralFDerivConst (volume : Measure E) r : ℝ) * A ^ r)
  · exact (hp.continuous.rpow_const (fun x ↦ Or.inr hrpos.le)).aestronglyMeasurable
  filter_upwards with n
  calc
    (∫⁻ x in Metric.closedBall (0 : E) (n : ℝ), ‖p x ^ r‖ₑ) ≤
        (lintegralPowLePowLIntegralFDerivConst (volume : Measure E) r : ℝ≥0∞) *
          (ENNReal.ofReal A) ^ r := hsob n
    _ = ENNReal.ofReal
        ((lintegralPowLePowLIntegralFDerivConst (volume : Measure E) r : ℝ) * A ^ r) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg hA hrpos.le]
      simp only [ENNReal.ofReal_coe_nnreal]


/-- The fixed default bump dilated so that its derivative loses the inverse
scale. -/
def sobolevCutoff (n : ℕ) (x : E) : ℝ :=
  (default : ContDiffBump (0 : E)) (((n : ℝ) + 1)⁻¹ • x)

lemma sobolevCutoff_contDiff (n : ℕ) : ContDiff ℝ 1 (sobolevCutoff (E := E) n) := by
  exact (default : ContDiffBump (0 : E)).contDiff.comp (contDiff_const.smul contDiff_id)

lemma sobolevCutoff_hasCompactSupport (n : ℕ) :
    HasCompactSupport (sobolevCutoff (E := E) n) := by
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E) (2 * N))
  intro x hx
  apply (default : ContDiffBump (0 : E)).zero_of_le_dist
  rw [Metric.mem_closedBall, not_le] at hx
  change 2 ≤ dist (((n : ℝ) + 1)⁻¹ • x) 0
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
  have hxnorm : 2 * N < ‖x‖ := by simpa only [dist_zero_right] using hx
  change 2 ≤ (n + 1 : ℝ)⁻¹ * ‖x‖
  rw [inv_mul_eq_div, le_div_iff₀ hN]
  exact hxnorm.le

lemma sobolevCutoff_nonneg (n : ℕ) (x : E) : 0 ≤ sobolevCutoff (E := E) n x :=
  (default : ContDiffBump (0 : E)).nonneg

lemma sobolevCutoff_le_one (n : ℕ) (x : E) : sobolevCutoff (E := E) n x ≤ 1 :=
  (default : ContDiffBump (0 : E)).le_one

lemma sobolevCutoff_eq_one_of_mem_closedBall (n : ℕ) {x : E}
    (hx : x ∈ Metric.closedBall 0 (n : ℝ)) : sobolevCutoff n x = 1 := by
  apply (default : ContDiffBump (0 : E)).one_of_mem_closedBall
  change dist (((n : ℝ) + 1)⁻¹ • x) 0 ≤ 1
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (by positivity : 0 < (n : ℝ) + 1), inv_mul_eq_div, div_le_one (by positivity)]
  rw [mem_closedBall_zero_iff] at hx
  linarith

lemma sobolevCutoff_exists_deriv_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n x, ‖fderiv ℝ (sobolevCutoff (E := E) n) x‖ ≤ B := by
  let b : ContDiffBump (0 : E) := default
  have hbdd : BddAbove (Set.range fun x : E ↦ ‖fderiv ℝ b x‖) := by
    apply ((b.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
    exact HasCompactSupport.comp_left (b.hasCompactSupport.fderiv ℝ) norm_zero
  rcases hbdd with ⟨B, hB⟩
  have hBval : ∀ x, ‖fderiv ℝ b x‖ ≤ B := fun x ↦ hB (Set.mem_range_self x)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hBval 0)
  refine ⟨B, hB0, fun n x ↦ ?_⟩
  have hN : 1 ≤ (n : ℝ) + 1 := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hinv : ‖((n : ℝ) + 1)⁻¹‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
    exact inv_le_one_of_one_le₀ hN
  change ‖fderiv ℝ (fun x : E ↦ b (((n : ℝ) + 1)⁻¹ • x)) x‖ ≤ B
  rw [fderiv_comp_smul, norm_smul]
  calc
    ‖((n : ℝ) + 1)⁻¹‖ * ‖fderiv ℝ b (((n : ℝ) + 1)⁻¹ • x)‖ ≤
        1 * ‖fderiv ℝ b (((n : ℝ) + 1)⁻¹ • x)‖ :=
      mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    _ ≤ B := by simpa only [one_mul] using hBval (((n : ℝ) + 1)⁻¹ • x)

/-- The global Sobolev theorem with the concrete cutoff family. -/
theorem integrable_rpow_of_fderiv {p : E → ℝ} {r : ℝ}
    (hr : Real.HolderConjugate (Module.finrank ℝ E) r)
    (hp : ContDiff ℝ 1 p) (hpnonneg : ∀ x, 0 ≤ p x)
    (hpint : Integrable p volume)
    (hpder : Integrable (fun x ↦ ‖fderiv ℝ p x‖) volume) :
    Integrable (fun x ↦ p x ^ r) volume := by
  obtain ⟨B, hB0, hB⟩ := sobolevCutoff_exists_deriv_bound (E := E)
  exact integrable_rpow_of_fderiv_of_cutoff hr hp hpnonneg hpint hpder
    (sobolevCutoff (E := E)) sobolevCutoff_contDiff sobolevCutoff_hasCompactSupport
    sobolevCutoff_nonneg sobolevCutoff_le_one
    (fun n x hx ↦ sobolevCutoff_eq_one_of_mem_closedBall n hx) B hB0 hB

end
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.integrable_rpow_of_fderiv_of_cutoff
#print axioms GaussianZ.OUModel.sobolevCutoff_exists_deriv_bound
#print axioms GaussianZ.OUModel.integrable_rpow_of_fderiv
