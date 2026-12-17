import GaussianZ.Hypercontractivity.ExtremalScalar

/-!
# ITA 2014 Theorem 3, from the verified scalar lemma

The ITA 2014 route to Gaussian hypercontractivity is

* Theorem 1: the hypercontractive ratio `r_p` equals the infimum over auxiliary variables of
  the priced entropy functional (`r_p = λ_p`).  Now proved in this project;
* Theorem 2: Gaussian optimality — the envelope over all laws with covariance at most `K` is
  attained by a Gaussian with some covariance `K' ⪯ K`.  This is reference [2] of the ITA
  note, namely Y. Geng and C. Nair, *The capacity region of the two-receiver vector Gaussian
  broadcast channel with private and common messages*, IEEE Trans. Inf. Theory 60 (2014),
  whose **Proposition 8** gives, for the doubled variables, the conditional independence of
  `(X_+ ,Y_+ )` and `(X_- ,Y_- )` given the pair of auxiliary indices, and whose
  **Corollary 3** (Skitovic's theorem) then gives that the two conditional laws are Gaussian
  **with identical covariances** - which is exactly the "no dependence of `u` for `K'`" step.
  The minimiser exists with the standard cardinality bound (`|V| <= t(t+1)/2 + 1` there);
* Theorem 3: among Gaussians with covariance `⪯ K`, the priced functional is minimised at `K`
  exactly when `λ = ((p-1) α² + 1)/p`.

This module formalises Theorem 3: the paper's equations (13)--(14) reduce it to the scalar
Lemma 1, which is `critical_power_le` of `ExtremalScalar.lean`.  Both halves are here, so the
admissible set is `[λ_c, 1)` and `r_p = λ_c`, given Theorem 2.
-/

namespace GaussianZ.Hypercontractivity

open Real

noncomputable section


/-- **The determinant identity behind ITA (14).**  The interpolated covariance
`C = [[cos²(θ-β)+γ sin²(θ-β), cos(θ-β)cos θ + γ sin(θ-β)sin θ],[·, cos²θ+γ sin²θ]]`
has `det C = γ sin²β`, because `cos(θ-β) sin θ - sin(θ-β) cos θ = sin β`.  This is the step
by which equation (14) of the paper turns the joint entropy into `log(2πe)² μ² γ sin²β`. -/
theorem ita_det_identity {β θ γ : ℝ} :
    (Real.cos (θ - β) ^ 2 + γ * Real.sin (θ - β) ^ 2) *
        (Real.cos θ ^ 2 + γ * Real.sin θ ^ 2)
      - (Real.cos (θ - β) * Real.cos θ + γ * Real.sin (θ - β) * Real.sin θ) ^ 2
      = γ * Real.sin β ^ 2 := by
  have h : Real.cos (θ - β) * Real.sin θ - Real.sin (θ - β) * Real.cos θ = Real.sin β := by
    have hs := Real.sin_sub θ (θ - β)
    rw [show θ - (θ - β) = β by ring] at hs
    linarith [hs]
  have e : (Real.cos (θ - β) ^ 2 + γ * Real.sin (θ - β) ^ 2) *
        (Real.cos θ ^ 2 + γ * Real.sin θ ^ 2)
      - (Real.cos (θ - β) * Real.cos θ + γ * Real.sin (θ - β) * Real.sin θ) ^ 2
      = γ * (Real.cos (θ - β) * Real.sin θ - Real.sin (θ - β) * Real.cos θ) ^ 2 := by ring
  rw [e, h]

/-- At the critical `λ` the pricing coefficient `λ p + λ - 1` is positive. -/
lemma criticalLambda_pricing_pos {p β : ℝ} (hp : 1 < p) :
    0 < criticalLambda p β * p + criticalLambda p β - 1 := by
  have hl : 0 < criticalLambda p β := criticalLambda_pos hp
  have hpp : 1 ≤ criticalLambda p β * p := by
    have hsq := Real.sin_sq_add_cos_sq β
    have hle : (1 : ℝ) ≤ p * Real.cos β ^ 2 + Real.sin β ^ 2 := by nlinarith [sq_nonneg (Real.cos β)]
    have h : criticalLambda p β * p = p * Real.cos β ^ 2 + Real.sin β ^ 2 := by
      rw [criticalLambda]; field_simp
    rw [h]; exact hle
  linarith

/-- Strict positivity of the two quadratic forms `cos² + γ sin²`. -/
lemma cos_sq_add_mul_sin_sq_pos {φ γ : ℝ} (hγ : 0 < γ) :
    0 < Real.cos φ ^ 2 + γ * Real.sin φ ^ 2 := by
  have hsq := Real.sin_sq_add_cos_sq φ
  rcases eq_or_lt_of_le (sq_nonneg (Real.sin φ)) with h | h
  · have hc : Real.cos φ ^ 2 = 1 := by linarith
    rw [← h, mul_zero, hc]; norm_num
  · nlinarith [mul_pos hγ h]

/-- **ITA 2014, Theorem 3, minimising half.**  At `λ = λ_c` the priced Gaussian functional at
the covariance `K' = μ C` (with `0 < μ ≤ 1`, `0 < γ ≤ 1`) is at least the one at `K`; twice
the difference is the displayed expression, which is nonnegative.  This is equations (13)--(14)
of the paper combined with Lemma 1. -/
theorem ita_theorem3_core {p β θ γ μ : ℝ}
    (hp : 1 < p) (hβ : β ∈ Set.Ioo 0 Real.pi) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    0 ≤ -(criticalLambda p β * p) * Real.log γ
        - (criticalLambda p β * p + criticalLambda p β - 1) * Real.log μ
        + Real.log (Real.cos (θ - β) ^ 2 + γ * Real.sin (θ - β) ^ 2)
        + criticalLambda p β * (p - 1) *
            Real.log (Real.cos θ ^ 2 + γ * Real.sin θ ^ 2) := by
  have hlpos : 0 < criticalLambda p β := criticalLambda_pos hp
  have hb1 : 0 < Real.cos (θ - β) ^ 2 + γ * Real.sin (θ - β) ^ 2 :=
    cos_sq_add_mul_sin_sq_pos hγ
  have hb2 : 0 < Real.cos θ ^ 2 + γ * Real.sin θ ^ 2 := cos_sq_add_mul_sin_sq_pos hγ
  -- Lemma 1 in logarithmic form
  have hkey : γ ^ (criticalLambda p β * p) ≤
      (Real.cos (θ - β) ^ 2 + γ * Real.sin (θ - β) ^ 2) *
        (Real.cos θ ^ 2 + γ * Real.sin θ ^ 2) ^ (criticalLambda p β * (p - 1)) :=
    critical_power_le hp hβ hγ hγ1
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hγ _) hkey
  rw [Real.log_rpow hγ,
    Real.log_mul hb1.ne' (Real.rpow_pos_of_pos hb2 _).ne', Real.log_rpow hb2] at hlog
  -- the `μ` term is nonnegative
  have hcoef : 0 < criticalLambda p β * p + criticalLambda p β - 1 :=
    criticalLambda_pricing_pos hp
  have hlogμ : Real.log μ ≤ 0 := Real.log_nonpos hμ.le hμ1
  have hterm : 0 ≤ -(criticalLambda p β * p + criticalLambda p β - 1) * Real.log μ := by
    nlinarith
  linarith

/-- **ITA 2014, Theorem 3, strict half.**  For `1/p < l < λ_c` there are `θ` and `0 < γ < 1`
for which the reverse inequality is strict, so `l` cannot be admissible. -/
theorem ita_theorem3_converse {p β l : ℝ}
    (hp : 1 < p) (hβ : β ∈ Set.Ioo 0 Real.pi) (_hl : 1 / p < l) (hlt : l < criticalLambda p β) :
    ∃ θ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      (Real.cos (θ - β) ^ 2 + γ * Real.sin (θ - β) ^ 2) *
          (Real.cos θ ^ 2 + γ * Real.sin θ ^ 2) ^ (l * (p - 1)) < γ ^ (l * p) := by
  obtain ⟨γ, hγ0, hγ1, h⟩ := exists_subcritical_power_gt hp hβ hlt
  exact ⟨_, γ, hγ0, hγ1, h⟩

end

end GaussianZ.Hypercontractivity

#print axioms GaussianZ.Hypercontractivity.ita_det_identity
#print axioms GaussianZ.Hypercontractivity.criticalLambda_pricing_pos
#print axioms GaussianZ.Hypercontractivity.ita_theorem3_core
#print axioms GaussianZ.Hypercontractivity.ita_theorem3_converse
