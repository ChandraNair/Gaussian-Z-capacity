import GaussianZ.V11.ScoreChannel
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Time differentiation of the Ornstein–Uhlenbeck Gaussian kernel

At time t, the OU gain is exp(-t) and the independent Gaussian noise has
variance 1-exp(-2t). This module differentiates the genuine transition
density at each positive time, without assumptions on the input distribution.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace GaussianZ.V11.OUKernelTime

/-- OU gain as a function of smoothing time. -/
def gain (t : ℝ) : ℝ := Real.exp (-t)

/-- OU noise variance as a function of smoothing time. -/
def variance (t : ℝ) : ℝ := 1 - gain t ^ 2

/-- The exact transition density at observation y from input x. -/
def kernelDensity {n : ℕ} (t : ℝ) (y x : Block n) : ℝ :=
  Score.gaussianNormFactor n (variance t) * Score.weight (variance t) (gain t) y x

/-- The (logarithmic) time derivative coefficient for the Gaussian kernel. -/
def timeDerivativeCoeff {n : ℕ} (t : ℝ) (y x : Block n) : ℝ :=
  -(n : ℝ) * gain t ^ 2 / variance t -
    gain t / variance t * ⟪y - gain t • x, x⟫ +
    gain t ^ 2 * ‖y - gain t • x‖ ^ 2 / variance t ^ 2

lemma gain_pos (t : ℝ) : 0 < gain t := Real.exp_pos _

lemma gain_lt_one {t : ℝ} (ht : 0 < t) : gain t < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)

lemma variance_pos {t : ℝ} (ht : 0 < t) : 0 < variance t := by
  unfold variance
  nlinarith [gain_pos t, gain_lt_one ht]

theorem hasDerivAt_gain (t : ℝ) : HasDerivAt gain (-gain t) t := by
  unfold gain
  simpa only [Pi.neg_apply, id_eq, mul_neg, mul_one] using (hasDerivAt_id t).neg.exp

theorem hasDerivAt_variance (t : ℝ) :
    HasDerivAt variance (2 * gain t ^ 2) t := by
  have h := ((hasDerivAt_gain t).pow 2).const_sub 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  change HasDerivAt variance (-(2 * gain t * -gain t)) t at h
  rw [show -(2 * gain t * -gain t) = 2 * gain t ^ 2 by ring] at h
  exact h

/-- Exponent of the OU kernel; this form makes chain/quotient differentiation
transparent. -/
def kernelLog {n : ℕ} (t : ℝ) (y x : Block n) : ℝ :=
  -(n : ℝ) * Real.log (2 * Real.pi * variance t) / 2 -
    ‖y - gain t • x‖ ^ 2 / (2 * variance t)

theorem kernelDensity_eq_exp_kernelLog {n : ℕ} (t : ℝ) (y x : Block n) :
    kernelDensity t y x = Real.exp (kernelLog t y x) := by
  unfold kernelDensity Score.gaussianNormFactor Score.weight kernelLog
  rw [← Real.exp_add]
  congr 1
  ring

/-- The logarithm of the Gaussian transition density has the exact time
derivative used in the Fokker–Planck equation. -/
theorem hasDerivAt_kernelLog {n : ℕ} (t : ℝ) (ht : 0 < t) (y x : Block n) :
    HasDerivAt (fun r => kernelLog r y x) (timeDerivativeCoeff t y x) t := by
  have hv := variance_pos ht
  have hGain := hasDerivAt_gain t
  have hVar := hasDerivAt_variance t
  have hShift : HasDerivAt (fun r => y - gain r • x) (gain t • x) t := by
    simpa using (hGain.smul_const x).const_sub y
  have hNorm := hShift.norm_sq
  have hLog := (hVar.const_mul (2 * Real.pi)).log (by positivity)
  have hNormLog := (hLog.const_mul (-(n : ℝ))).div_const 2
  have hWeight := hNorm.neg.fun_div (hVar.const_mul 2) (by positivity)
  have h := hNormLog.add hWeight
  have hCoeff :
      -↑n * (2 * Real.pi * (2 * gain t ^ 2) / (2 * Real.pi * variance t)) / 2 +
      (-(2 * ⟪y - gain t • x, gain t • x⟫) * (2 * variance t) -
        (-‖y - gain t • x‖ ^ 2) * (2 * (2 * gain t ^ 2))) /
        (2 * variance t) ^ 2 = timeDerivativeCoeff t y x := by
    unfold timeDerivativeCoeff
    rw [real_inner_smul_right]
    field_simp [hv.ne', Real.pi_ne_zero]
    ring
  have hFun :
      ((fun r : ℝ => -(n : ℝ) * Real.log (2 * Real.pi * variance r) / 2) +
        fun r : ℝ => (-fun w : ℝ => ‖y - gain w • x‖ ^ 2) r / (2 * variance r)) =
        (fun r => kernelLog r y x) := by
    funext r
    simp only [Pi.add_apply, Pi.neg_apply, kernelLog]
    ring
  rw [hFun] at h
  simp only [Pi.neg_apply] at h
  rw [hCoeff] at h
  exact h

/-- Time derivative of the actual OU Gaussian transition density. -/
theorem hasDerivAt_kernelDensity {n : ℕ} (t : ℝ) (ht : 0 < t) (y x : Block n) :
    HasDerivAt (fun r => kernelDensity r y x)
      (kernelDensity t y x * timeDerivativeCoeff t y x) t := by
  have h := (hasDerivAt_kernelLog t ht y x).exp
  simpa only [kernelDensity_eq_exp_kernelLog] using h

end GaussianZ.V11.OUKernelTime
