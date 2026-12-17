import GaussianZ.Analysis.Intermediate.Parameters
import GaussianZ.Analysis.Intermediate.TiltedLog

/-!
# The `A^θ B^(1-θ)` split after noise averaging

These are the actual exponential kernels in `lem:rho7`, expressed through the
tilted-kernel API.  The split is an identity of real-valued functions, not a
new abstract information axiom.  Integrability of `A` follows for every
positive `ℓ`; integrability of `B` follows exactly from the source hypothesis
that also proves `v>0`.
-/

namespace GaussianZ.Analysis.Intermediate

noncomputable section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `A_j = exp(-‖q-j‖²/(2ℓ) - ⟪z,q-j⟫/ℓ)`. -/
def intermediateA (ℓ : ℝ) (q z j : E) : ℝ :=
  tiltedKernel ℓ 1 1 q z j

/-- `B_j` with the source coefficients `v` and `u₀`. -/
def intermediateB (ℓ θ α : ℝ) (q z j : E) : ℝ :=
  tiltedKernel ℓ (vCoeff θ α) (uZero θ α) q z j

/-- The exponential integrand after the independent Gaussian-noise MGF step. -/
def postNoiseKernel (ℓ θ α : ℝ) (q z j : E) : ℝ :=
  tiltedKernel ℓ (rStar θ α - α * (rStar θ α)^2) (rStar θ α) q z j

lemma intermediateA_pos (ℓ : ℝ) (q z j : E) : 0 < intermediateA ℓ q z j :=
  tiltedKernel_pos _ _ _ _ _ _

lemma intermediateB_pos (ℓ θ α : ℝ) (q z j : E) : 0 < intermediateB ℓ θ α q z j :=
  tiltedKernel_pos _ _ _ _ _ _

/-- Exact pointwise split used immediately before fixed-`ν` Hölder. -/
theorem postNoiseKernel_eq_rpow (ℓ θ α : ℝ) (hθ : θ ≠ 1) (q z j : E) :
    postNoiseKernel ℓ θ α q z j =
      intermediateA ℓ q z j ^ θ * intermediateB ℓ θ α q z j ^ (1 - θ) := by
  rw [postNoiseKernel, intermediateA, intermediateB, tiltedKernel, tiltedKernel,
    tiltedKernel, Real.rpow_def_of_pos (Real.exp_pos _) θ,
    Real.rpow_def_of_pos (Real.exp_pos _) (1 - θ)]
  simp only [Real.log_exp, ← Real.exp_add]
  rw [quadratic_eq θ α hθ, rStar_eq θ α hθ]
  congr 1
  ring

lemma integrable_intermediateA (ν : Measure E) [IsProbabilityMeasure ν]
    {ℓ : ℝ} (hℓ : 0 < ℓ) (q z : E) :
    Integrable (fun j => intermediateA ℓ q z j) ν := by
  exact integrable_tiltedKernel ν hℓ zero_lt_one q z

/-- All positivity/integrability premises for `B` are discharged by the same
physical parameter hypothesis as in the frozen proof. -/
lemma integrable_intermediateB_of_source (ν : Measure E) [IsProbabilityMeasure ν]
    {θ α ℓ w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 ≤ α) (hℓ : 0 < ℓ) (hw : 0 < w)
    (h : 4 * α * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ))
    (q z : E) :
    Integrable (fun j => intermediateB ℓ θ α q z j) ν := by
  exact integrable_tiltedKernel ν hℓ
    (v_pos_of_source_hypothesis hθ0 hθ1 hα hℓ hw h) q z

lemma integrable_intermediateA_log (ν : Measure E) [IsProbabilityMeasure ν]
    {ℓ : ℝ} (hℓ : 0 < ℓ) (q z : E)
    (hsecond : Integrable (fun j : E => ‖j‖^2) ν) :
    Integrable (fun j => Real.log (intermediateA ℓ q z j)) ν := by
  have hdist := integrable_norm_sub_sq ν hsecond q
  have hinner := integrable_inner_of_secondMoment ν hsecond q z
  have hi := ((hdist.const_mul (-1)).div_const (2 * ℓ)).sub
    ((hinner.const_mul 1).div_const ℓ)
  apply hi.congr
  filter_upwards [] with j
  simp only [Pi.sub_apply, intermediateA, tiltedKernel, Real.log_exp]

lemma integrable_intermediateB_log (ν : Measure E) [IsProbabilityMeasure ν]
    (ℓ θ α : ℝ) (hsecond : Integrable (fun j : E => ‖j‖^2) ν) (q z : E) :
    Integrable (fun j => Real.log (intermediateB ℓ θ α q z j)) ν := by
  have hdist := integrable_norm_sub_sq ν hsecond q
  have hinner := integrable_inner_of_secondMoment ν hsecond q z
  have hi := ((hdist.const_mul (-vCoeff θ α)).div_const (2 * ℓ)).sub
    ((hinner.const_mul (uZero θ α)).div_const ℓ)
  apply hi.congr
  filter_upwards [] with j
  simp only [Pi.sub_apply, intermediateB, tiltedKernel, Real.log_exp]

#print axioms GaussianZ.Analysis.Intermediate.intermediateA_pos
#print axioms GaussianZ.Analysis.Intermediate.intermediateB_pos
#print axioms GaussianZ.Analysis.Intermediate.postNoiseKernel_eq_rpow
#print axioms GaussianZ.Analysis.Intermediate.integrable_intermediateA
#print axioms GaussianZ.Analysis.Intermediate.integrable_intermediateB_of_source
#print axioms GaussianZ.Analysis.Intermediate.integrable_intermediateA_log
#print axioms GaussianZ.Analysis.Intermediate.integrable_intermediateB_log

end
end GaussianZ.Analysis.Intermediate
