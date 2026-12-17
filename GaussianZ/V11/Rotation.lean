import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Gaussian-Z: rotation argument (Part 3)

This module isolates the real-valued argument of equations (12)–(17) and the
subsequent exponential decay in the Gaussian-Z proof. The analytic input
identities (Gaussian score differentiation, entropy dissipation, the rotation
chain rule and the subgaussian information bound) are explicit hypotheses.
No axioms or placeholders are introduced here.
-/

open Set MeasureTheory

namespace GaussianZ.V11.Rotation

/-- Equation (13), together with the conditional score bound `M ≤ I`, gives
the ordinary Gaussian logarithmic Sobolev estimate. -/
theorem ordinary_lsi_of_dissipation
    (D_H I : ℝ) (M : ℝ → ℝ)
    (hM_int : IntervalIntegrable M volume 0 1)
    (hM : ∀ x ∈ Ioo (0 : ℝ) 1, M x ≤ I)
    (hD_H : D_H = (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, M x)) :
    2 * D_H ≤ I := by
  have hint :
      (∫ x in (0 : ℝ)..1, M x) ≤ ∫ _ in (0 : ℝ)..1, I :=
    intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hM_int
      intervalIntegrable_const hM
  rw [intervalIntegral.integral_const] at hint
  simp at hint
  linarith

/-- Equation (15): the rotation information `J` is bounded above by the
logarithmic Sobolev deficit, using the dissipation identity (13) and the
rotation chain rule (14).

The only pointwise bound required is the score bound inside the open
interval, so values at the endpoints need not be defined by the analytic
formula. -/
theorem deficit_ge_rotation_information
    (D_H D_half J I : ℝ) (M : ℝ → ℝ)
    (hM_left : IntervalIntegrable M volume 0 (1 / 2))
    (hM_right : IntervalIntegrable M volume (1 / 2) 1)
    (hM : ∀ x ∈ Ioo (1 / 2 : ℝ) 1, M x ≤ I)
    (hD_H : D_H = (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, M x))
    (hD_half : D_half = (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(1 / 2), M x))
    (hrot : D_H = 2 * D_half + J) :
    J ≤ I / 2 - D_H := by
  have hadd : ((∫ x in (0 : ℝ)..(1 / 2), M x) +
      (∫ x in (1 / 2 : ℝ)..1, M x)) = ∫ x in (0 : ℝ)..1, M x :=
    intervalIntegral.integral_add_adjacent_intervals hM_left hM_right
  have hright :
      (∫ x in (1 / 2 : ℝ)..1, M x) ≤ ∫ _ in (1 / 2 : ℝ)..1, I :=
    intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hM_right
      intervalIntegrable_const hM
  rw [intervalIntegral.integral_const] at hright
  change (∫ x in (1 / 2 : ℝ)..1, M x) ≤ (1 - 1 / 2) * I at hright
  linarith

open scoped RealInnerProductSpace

/-- The variational test with the optimal linear function, used in (17).
This works in every real inner-product space (in particular, for every
Euclidean blocklength). The hypothesis is the result of testing the relative
entropy against linear functions and using the subgaussian mgf bound. -/
theorem variational_subgaussian_information_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K J : ℝ) (m : E) (hK : 1 ≤ K)
    (htest : ∀ t : E, ⟪t, m⟫ - (K + 1) / 4 * ‖t‖ ^ 2 ≤ J) :
    ‖m‖ ^ 2 ≤ (K + 1) * J := by
  have hKpos : 0 < K + 1 := by linarith
  have hcoeff : 0 ≤ 2 / (K + 1) := by positivity
  have h := htest ((2 / (K + 1)) • m)
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hcoeff] at h
  have heq : 2 / (K + 1) * ‖m‖ ^ 2 -
      (K + 1) / 4 * (2 / (K + 1) * ‖m‖) ^ 2 =
      ‖m‖ ^ 2 / (K + 1) := by
    field_simp
    ring
  rw [heq] at h
  simpa only [mul_comm] using (div_le_iff₀ hKpos).1 h

/-- Integrating the preceding pointwise test gives the second inequality in
(17), after identifying the expected squared conditional mean with `I_plus`
and the expected conditional divergence with `J`. -/
theorem integrated_variational_subgaussian_information_bound
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure Ω)
    (K : ℝ) (m : Ω → E) (D_cond : Ω → ℝ) (hK : 1 ≤ K)
    (hm : Integrable (fun y => ‖m y‖ ^ 2) μ)
    (hD : Integrable D_cond μ)
    (htest : ∀ᵐ y ∂μ, ∀ t : E, ⟪t, m y⟫ - (K + 1) / 4 * ‖t‖ ^ 2 ≤ D_cond y) :
    (∫ y, ‖m y‖ ^ 2 ∂μ) ≤ (K + 1) * (∫ y, D_cond y ∂μ) := by
  have hae : ∀ᵐ y ∂μ, ‖m y‖ ^ 2 ≤ (K + 1) * D_cond y := by
    filter_upwards [htest] with y hy
    exact variational_subgaussian_information_bound K (D_cond y) (m y) hK hy
  have h := integral_mono_ae hm (hD.const_mul (K + 1)) hae
  simpa only [integral_const_mul] using h

/-- Equations (14), (15), and (17) imply the improved logarithmic Sobolev
bound (12). `I_plus` denotes the relative Fisher information at the rotated
Gaussian-smoothed output. -/
theorem improved_lsi_of_rotation
    (K D_H D_half J I I_plus : ℝ)
    (hK : 1 ≤ K)
    (hrot : D_H = 2 * D_half + J)
    (hdeficit : J ≤ I / 2 - D_H)
    (hlsi : 2 * D_half ≤ I_plus)
    (hinfo : I_plus ≤ (K + 1) * J) :
    2 * (1 + 1 / (K + 2)) * D_H ≤ I := by
  have hKpos : 0 < K + 2 := by linarith
  have hD_J : D_H ≤ (K + 2) * J := by
    calc
      D_H = 2 * D_half + J := hrot
      _ ≤ (K + 1) * J + J := add_le_add_left (hlsi.trans hinfo) J
      _ = (K + 2) * J := by ring
  have hD_def : D_H ≤ (K + 2) * (I / 2 - D_H) :=
    hD_J.trans (mul_le_mul_of_nonneg_left hdeficit hKpos.le)
  have hdiv : D_H / (K + 2) ≤ I / 2 - D_H := by
    apply (div_le_iff₀ hKpos).2
    simpa only [mul_comm] using hD_def
  have heq : (1 + 1 / (K + 2)) * D_H = D_H + D_H / (K + 2) := by ring
  rw [mul_assoc, heq]
  linarith

/-- The strengthened LSI follows directly when the deficit premise is obtained
from the interval-integrated entropy dissipation identity. -/
theorem improved_lsi_of_dissipation
    (K D_H D_half J I I_plus : ℝ) (M : ℝ → ℝ)
    (hK : 1 ≤ K)
    (hM_left : IntervalIntegrable M volume 0 (1 / 2))
    (hM_right : IntervalIntegrable M volume (1 / 2) 1)
    (hM : ∀ x ∈ Ioo (1 / 2 : ℝ) 1, M x ≤ I)
    (hD_H : D_H = (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, M x))
    (hD_half : D_half = (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(1 / 2), M x))
    (hrot : D_H = 2 * D_half + J)
    (hlsi : 2 * D_half ≤ I_plus)
    (hinfo : I_plus ≤ (K + 1) * J) :
    2 * (1 + 1 / (K + 2)) * D_H ≤ I :=
  improved_lsi_of_rotation K D_H D_half J I I_plus hK hrot
    (deficit_ge_rotation_information D_H D_half J I M hM_left hM_right hM hD_H hD_half hrot)
    hlsi hinfo

/-- The integrating-factor argument used after (12). This lemma allows
continuity, but not necessarily differentiability, at the two endpoints. -/
theorem exponential_decay_on
    (D D' : ℝ → ℝ) (c t₀ t₁ : ℝ) (ht : t₀ ≤ t₁)
    (hcont : ContinuousOn D (Icc t₀ t₁))
    (hderiv : ∀ s ∈ Ioo t₀ t₁, HasDerivAt D (D' s) s)
    (hineq : ∀ s ∈ Ioo t₀ t₁, D' s ≤ -c * D s) :
    D t₁ ≤ Real.exp (-c * (t₁ - t₀)) * D t₀ := by
  let g : ℝ → ℝ := fun s => Real.exp (c * s) * D s
  let g' : ℝ → ℝ := fun s => Real.exp (c * s) * (D' s + c * D s)
  have hg : ContinuousOn g (Icc t₀ t₁) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont
  have hg' : ∀ s ∈ interior (Icc t₀ t₁),
      HasDerivWithinAt g (g' s) (interior (Icc t₀ t₁)) s := by
    intro s hs
    have hs' : s ∈ Ioo t₀ t₁ := by simpa only [interior_Icc] using hs
    have hlinear : HasDerivAt (fun r : ℝ => c * r) c s := by
      simpa only [mul_one, id] using (hasDerivAt_id s).const_mul c
    have he := hlinear.exp
    have hp := he.mul (hderiv s hs')
    have hdeq : Real.exp (c * s) * c * D s + Real.exp (c * s) * D' s = g' s := by
      dsimp [g']
      ring
    rw [hdeq] at hp
    exact hp.hasDerivWithinAt
  have hg'₀ : ∀ s ∈ interior (Icc t₀ t₁), g' s ≤ 0 := by
    intro s hs
    have hs' : s ∈ Ioo t₀ t₁ := by simpa only [interior_Icc] using hs
    have hsum : D' s + c * D s ≤ 0 := by
      have := hineq s hs'
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsum
  have hganti : AntitoneOn g (Icc t₀ t₁) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁) hg hg' hg'₀
  have hgt : g t₁ ≤ g t₀ := hganti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (c * t₁))).mp
  calc
    Real.exp (c * t₁) * D t₁ = g t₁ := rfl
    _ ≤ g t₀ := hgt
    _ = Real.exp (c * t₁) * (Real.exp (-c * (t₁ - t₀)) * D t₀) := by
      dsimp [g]
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- Entropy dissipation `D' = -I` and the improved LSI imply exponential
decay, written using the Ornstein–Uhlenbeck attenuation coefficient.
For `t₀ = 0` and `z = exp (-2*t₁)`, this is the inequality in (11).
The entropy dissipation and smooth-time LSI hypotheses must be established
separately for the actual distributions. -/
theorem ou_decay_of_lsi
    (D I : ℝ → ℝ) (K t₀ t₁ : ℝ) (ht : t₀ ≤ t₁)
    (hcont : ContinuousOn D (Icc t₀ t₁))
    (hdiss : ∀ s ∈ Ioo t₀ t₁, HasDerivAt D (-I s) s)
    (hlsi : ∀ s ∈ Ioo t₀ t₁, 2 * (1 + 1 / (K + 2)) * D s ≤ I s) :
    D t₁ ≤
      (Real.exp (-2 * (t₁ - t₀))) ^ (1 + 1 / (K + 2)) * D t₀ := by
  have h := exponential_decay_on D (fun s => -I s) (2 * (1 + 1 / (K + 2)))
    t₀ t₁ ht hcont hdiss (by
      intro s hs
      have := hlsi s hs
      linarith)
  have heq : -(2 * (1 + 1 / (K + 2))) * (t₁ - t₀) =
      (-2 * (t₁ - t₀)) * (1 + 1 / (K + 2)) := by ring
  rw [heq, Real.exp_mul] at h
  exact h

end GaussianZ.V11.Rotation
