import GaussianZ.Hypercontractivity.ITAScore
import GaussianZ.V11.SmoothedProjection
import GaussianZ.V11.ActualDissipation
import GaussianZ.V11.OUProof

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal
open GaussianZ.V11

namespace GaussianZ.ITAFisher

variable {d : ℕ}

/-- The relative Fisher information `F(z)` of the OU-smoothed law `P_z`. -/
def relativeFisher (P : Measure (Block d)) (z : ℝ) : ℝ :=
  ouFisher P z

/-- The divergence profile `D(z) = D(P_z ‖ gamma)`. -/
def entropyProfile (P : Measure (Block d)) (z : ℝ) : ℝ :=
  ouD P z

lemma hasDirectionalMGF (P : Measure (Block d)) (K : ℝ) (hK : 0 ≤ K)
    (hSub : DirectionalSubgaussian K P) :
    Rotation.HasDirectionalSubgaussianMGF (id : Block d → Block d) K.toNNReal P := by
  apply Rotation.HasDirectionalSubgaussianMGF.of_exp_bound
  · exact fun t => (hSub t).1
  · intro t
    simpa [Real.coe_toNNReal K hK] using (hSub t).2

/-- **Stam's identity under a further OU step**: for `0 ≤ w < 1`, `0 ≤ r < 1`,
the relative score of `H_{wr}` at `y` is `√r` times the posterior mean of the score of
`H_w` given `√r X + √(1-r) G = y`. -/
theorem gaussian_score_identity
    (P : Measure (Block d)) [IsProbabilityMeasure P] (hP : HasFiniteSecondMoment P)
    (w r : ℝ) (hw₀ : 0 ≤ w) (hw : w < 1) (hr₀ : 0 ≤ r) (hr : r < 1) :
    ∀ᵐ y ∂(ouSmoothing P (w * r)),
      Score.ouRelativeScore P (w * r) y =
        Real.sqrt r • (∫ x, Score.ouRelativeScore P w x
          ∂Score.posteriorKernel (ouSmoothing P w) (1 - r) (Real.sqrt r) y) := by
  have hsem := OUEndpoints.ouSmoothing_semigroup P w r hw₀ (le_of_lt hw) hr₀ (le_of_lt hr)
  have hwr : w * r < 1 := by
    calc w * r ≤ w * 1 := mul_le_mul_of_nonneg_left (le_of_lt hr) hw₀
      _ = w := mul_one w
      _ < 1 := hw
  have hscore := ouRelativeScore_eq_of_measure_eq (ouSmoothing P w) P
    (ouSmoothing_finiteMoment P hP w) hP r (w * r) hr hwr hsem
  have h := smoothed_score_projection P hP w hw r hr₀ hr
  rw [hsem, hscore] at h
  exact h

/-- Monotonicity of the normalized relative Fisher information `F(z)/z` on `(0,1)`. -/
theorem fisher_ratio_monotone
    (P : Measure (Block d)) [IsProbabilityMeasure P] (hP : HasFiniteSecondMoment P)
    {z w : ℝ} (hz : 0 < z) (hzw : z ≤ w) (hw : w < 1) :
    relativeFisher P z / z ≤ relativeFisher P w / w :=
  ouFisher_div_mono P hP z w hz hzw hw

/-- The entropy derivative identity `D'(z) = F(z)/(2z)` for a directionally
`K`-subgaussian input law. -/
theorem hasDerivAt_entropyProfile
    (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 0 ≤ K) (hSub : DirectionalSubgaussian K P)
    {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) :
    HasDerivAt (fun z => entropyProfile P z) (relativeFisher P z / (2 * z)) z := by
  have hMGF := hasDirectionalMGF P K hK hSub
  have htime : ∀ t : ℝ, 0 < t → HasDerivAt
      (fun s => entropyProfile P (Real.exp (-2 * s))) (-relativeFisher P (Real.exp (-2 * t))) t := by
    intro t ht
    have h := Dissipation.actual_ou_dissipation P K.toNNReal hMGF t ht
    have hgain (s : ℝ) : OUKernelTime.gain s ^ 2 = Real.exp (-2 * s) := by
      unfold OUKernelTime.gain
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    simp_rw [hgain] at h
    simpa [entropyProfile, ouD, relativeFisher] using h
  have h := ouD_derivative_of_time P htime z ⟨hz₀, hz₁⟩
  simpa only [entropyProfile, relativeFisher] using h

end GaussianZ.ITAFisher
