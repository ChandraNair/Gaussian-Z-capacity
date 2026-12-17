import LayeredPower

/-!
# Operational rate/power semantics audit

Two finite-code bookkeeping facts used by the superposition assembly.

* The receiver-two cloud rate really is below receiver one's successive
  cloud-decoding ceiling on the frozen parameter range `0 < a < 1`.
* Independence of product cloud/private messages does not by itself make the
  expected power additive.  It leaves the inner product of the two empirical
  codebook means.  An explicit two-message example shows that separate layer
  energy bounds cannot imply the summed-codeword energy bound.

No codebook existence or error-vanishing assertion is made here.
-/

namespace GaussianZ.OperationalRatePowerAudit

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ GaussianZ.FiniteCode GaussianZ.PositiveRateBase
open GaussianZ.LayeredAchievability

/-- Receiver one's cloud ceiling after treating the private layer as noise. -/
def receiverOneCloudCeiling (p : GaussianZ.Region.Params) (v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + p.P₁) / (1 + v))

/-- The polynomial difference behind the two cloud-decoding constraints. -/
lemma cloud_ceiling_sub_numerator (p : GaussianZ.Region.Params) (v : ℝ) :
    (1 + p.P₁) * (1 + p.P₂ + p.a ^ 2 * v) -
      (1 + v) * (1 + p.P₂ + p.a ^ 2 * p.P₁) =
        (p.P₁ - v) * (p.P₂ + 1 - p.a ^ 2) := by
  ring

/-- The receiver-two cloud rate is feasible for receiver one's successive
cloud decoder.  This is a rate inequality only, not an error estimate. -/
lemma gaussianCloudRate_le_receiverOneCloudCeiling
    (p : GaussianZ.Region.Params) {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ p.P₁) :
    gaussianCloudRate p v ≤ receiverOneCloudCeiling p v := by
  have ha_sq : p.a ^ 2 < 1 := by
    nlinarith [mul_pos p.ha (sub_pos.mpr p.ha_one)]
  have hP₂a : 0 < p.P₂ + 1 - p.a ^ 2 := by linarith [p.hP₂]
  have hA : 0 < 1 + p.P₂ + p.a ^ 2 * p.P₁ := by
    nlinarith [mul_pos (sq_pos_of_pos p.ha) p.hP₁]
  have hB : 0 < 1 + p.P₂ + p.a ^ 2 * v := by
    nlinarith [mul_nonneg (sq_nonneg p.a) hv₀]
  have hD : 0 < 1 + v := by linarith
  have hcross :
      (1 + p.P₂ + p.a ^ 2 * p.P₁) * (1 + v) ≤
        (1 + p.P₁) * (1 + p.P₂ + p.a ^ 2 * v) := by
    have hprod : 0 ≤ (p.P₁ - v) * (p.P₂ + 1 - p.a ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hv₁) hP₂a.le
    nlinarith [cloud_ceiling_sub_numerator p v]
  have hfrac :
      (1 + p.P₂ + p.a ^ 2 * p.P₁) / (1 + p.P₂ + p.a ^ 2 * v) ≤
        (1 + p.P₁) / (1 + v) :=
    (div_le_div_iff₀ hB hD).2 hcross
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos hA hB) hfrac) (by norm_num)

/-- Away from the all-private endpoint, receiver one's cloud constraint has
strict positive logarithmic slack. -/
lemma gaussianCloudRate_lt_receiverOneCloudCeiling
    (p : GaussianZ.Region.Params) {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v < p.P₁) :
    gaussianCloudRate p v < receiverOneCloudCeiling p v := by
  have ha_sq : p.a ^ 2 < 1 := by
    nlinarith [mul_pos p.ha (sub_pos.mpr p.ha_one)]
  have hP₂a : 0 < p.P₂ + 1 - p.a ^ 2 := by linarith [p.hP₂]
  have hA : 0 < 1 + p.P₂ + p.a ^ 2 * p.P₁ := by
    nlinarith [mul_pos (sq_pos_of_pos p.ha) p.hP₁]
  have hB : 0 < 1 + p.P₂ + p.a ^ 2 * v := by
    nlinarith [mul_nonneg (sq_nonneg p.a) hv₀]
  have hD : 0 < 1 + v := by linarith
  have hcross :
      (1 + p.P₂ + p.a ^ 2 * p.P₁) * (1 + v) <
        (1 + p.P₁) * (1 + p.P₂ + p.a ^ 2 * v) := by
    have hprod : 0 < (p.P₁ - v) * (p.P₂ + 1 - p.a ^ 2) :=
      mul_pos (sub_pos.mpr hv₁) hP₂a
    nlinarith [cloud_ceiling_sub_numerator p v]
  have hfrac :
      (1 + p.P₂ + p.a ^ 2 * p.P₁) / (1 + p.P₂ + p.a ^ 2 * v) <
        (1 + p.P₁) / (1 + v) :=
    (div_lt_div_iff₀ hB hD).2 hcross
  exact mul_lt_mul_of_pos_left
    (Real.log_lt_log (div_pos hA hB) hfrac) (by norm_num)

@[simp] lemma receiverOneCloudCeiling_top (p : GaussianZ.Region.Params) :
    receiverOneCloudCeiling p p.P₁ = 0 := by
  have h : 1 + p.P₁ ≠ 0 := by linarith [p.hP₁]
  simp [receiverOneCloudCeiling, h]

/-- Both cloud rates collapse to zero at the all-private endpoint. -/
lemma gaussianCloudRate_eq_ceiling_at_privatePower (p : GaussianZ.Region.Params) :
    gaussianCloudRate p p.P₁ = receiverOneCloudCeiling p p.P₁ := by
  simp

/-- Integrability of a cloud-layer energy on the actual finite-message and
Gaussian-noise experiment. -/
lemma integrable_cloud_energy {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (u : Fin Mc → Block n) :
    Integrable (fun ω : CodingExperiment (Mc * Mp) M₂ n ↦
      ‖u (cloudMessage ω)‖ ^ 2) (codingLaw (Mc * Mp) M₂ n) := by
  simpa only [input₁, cloudMessage, Function.comp_def] using
    (integrable_input₁ (M₂ := M₂) (u ∘ cloudIndex))

/-- Integrability of a private-layer energy on the same experiment. -/
lemma integrable_private_energy {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (v : Fin Mp → Block n) :
    Integrable (fun ω : CodingExperiment (Mc * Mp) M₂ n ↦
      ‖v (privateMessage ω)‖ ^ 2) (codingLaw (Mc * Mp) M₂ n) := by
  simpa only [input₁, privateMessage, Function.comp_def] using
    (integrable_input₁ (M₂ := M₂) (v ∘ privateIndex))

/-- The exact expected sender-one power.  The last-but-one term is the inner
product of codebook means, so message independence alone does not erase it. -/
lemma integral_layered_power {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (u : Fin Mc → Block n) (v : Fin Mp → Block n) :
    (∫ ω : CodingExperiment (Mc * Mp) M₂ n,
        ‖layeredCodeword u v (message₁ ω)‖ ^ 2 ∂codingLaw (Mc * Mp) M₂ n) =
      (∫ ω, ‖u (cloudMessage ω)‖ ^ 2 ∂codingLaw (Mc * Mp) M₂ n) +
      2 * ⟪∫ ω, u (cloudMessage ω) ∂codingLaw (Mc * Mp) M₂ n,
          ∫ ω, v (privateMessage ω) ∂codingLaw (Mc * Mp) M₂ n⟫_ℝ +
      (∫ ω, ‖v (privateMessage ω)‖ ^ 2 ∂codingLaw (Mc * Mp) M₂ n) := by
  let μ := codingLaw (Mc * Mp) M₂ n
  let U : CodingExperiment (Mc * Mp) M₂ n → Block n := fun ω ↦ u (cloudMessage ω)
  let V : CodingExperiment (Mc * Mp) M₂ n → Block n := fun ω ↦ v (privateMessage ω)
  have hu : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ := integrable_cloud_energy u
  have hv : Integrable (fun ω ↦ ‖V ω‖ ^ 2) μ := integrable_private_energy v
  have hsum : Integrable (fun ω ↦ ‖U ω + V ω‖ ^ 2) μ := by
    simpa only [U, V, input₁, layeredCodeword, cloudMessage, privateMessage] using
      (integrable_input₁ (M₂ := M₂) (layeredCodeword u v))
  have htwo : Integrable (fun ω ↦ 2 * ⟪U ω, V ω⟫_ℝ) μ := by
    have h := (hsum.sub hu).sub hv
    convert h using 1
    ext ω
    change 2 * ⟪U ω, V ω⟫_ℝ = ‖U ω + V ω‖ ^ 2 - ‖U ω‖ ^ 2 - ‖V ω‖ ^ 2
    rw [norm_add_sq_real]
    ring
  have hq : Integrable (fun ω ↦ ⟪U ω, V ω⟫_ℝ) μ := by
    have h := htwo.const_mul (1 / 2 : ℝ)
    convert h using 1
    ext ω
    ring
  change (∫ ω, ‖U ω + V ω‖ ^ 2 ∂μ) =
    (∫ ω, ‖U ω‖ ^ 2 ∂μ) + 2 * ⟪∫ ω, U ω ∂μ, ∫ ω, V ω ∂μ⟫_ℝ +
      (∫ ω, ‖V ω‖ ^ 2 ∂μ)
  simp_rw [norm_add_sq_real]
  calc
    (∫ ω, ‖U ω‖ ^ 2 + 2 * ⟪U ω, V ω⟫_ℝ + ‖V ω‖ ^ 2 ∂μ) =
        (∫ ω, ‖U ω‖ ^ 2 + 2 * ⟪U ω, V ω⟫_ℝ ∂μ) +
          (∫ ω, ‖V ω‖ ^ 2 ∂μ) := integral_add (hu.add (hq.const_mul 2)) hv
    _ = ((∫ ω, ‖U ω‖ ^ 2 ∂μ) + (∫ ω, 2 * ⟪U ω, V ω⟫_ℝ ∂μ)) +
          (∫ ω, ‖V ω‖ ^ 2 ∂μ) := by rw [integral_add hu (hq.const_mul 2)]
    _ = _ := by rw [integral_const_mul, integral_inner_cloud_private]

/-- The same identity for the actual operational code's `power₁` field. -/
lemma layeredSuperpositionCode_power₁_eq {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (c₂ : Fin M₂ → Block n) (D : LayeredDecoders Mc Mp M₂ n) :
    (layeredSuperpositionCode a u v c₂ D).power₁ =
      (∫ ω : CodingExperiment (Mc * Mp) M₂ n,
        ‖u (cloudMessage ω)‖ ^ 2 ∂codingLaw (Mc * Mp) M₂ n) +
      2 * ⟪∫ ω : CodingExperiment (Mc * Mp) M₂ n,
          u (cloudMessage ω) ∂codingLaw (Mc * Mp) M₂ n,
        ∫ ω : CodingExperiment (Mc * Mp) M₂ n,
          v (privateMessage ω) ∂codingLaw (Mc * Mp) M₂ n⟫_ℝ +
      (∫ ω : CodingExperiment (Mc * Mp) M₂ n,
        ‖v (privateMessage ω)‖ ^ 2 ∂codingLaw (Mc * Mp) M₂ n) := by
  exact integral_layered_power u v

/-- The operational power constraint needs only expectation over the actual
message/noise law, not a codeword-wise energy bound. -/
lemma layeredSuperpositionCode_powerConstrained_of_expected_bounds
    {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] [NeZero M₂] {P₁ P₂ : ℝ}
    (a : ℝ) (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (c₂ : Fin M₂ → Block n) (D : LayeredDecoders Mc Mp M₂ n)
    (h₁ : (∫ ω : CodingExperiment (Mc * Mp) M₂ n,
      ‖layeredCodeword u v (message₁ ω)‖ ^ 2 ∂codingLaw (Mc * Mp) M₂ n) ≤
        (n : ℝ) * P₁)
    (h₂ : (∫ ω : CodingExperiment (Mc * Mp) M₂ n,
      ‖c₂ (message₂ ω)‖ ^ 2 ∂codingLaw (Mc * Mp) M₂ n) ≤ (n : ℝ) * P₂) :
    (layeredSuperpositionCode a u v c₂ D).PowerConstrained P₁ P₂ := by
  exact ⟨h₁, h₂⟩

/-- If the two empirical codebook means are orthogonal (in particular if one
is zero), separate expected energy control does imply the required summed
expected-power bound.  No pathwise energy hypothesis is needed. -/
lemma layeredSuperpositionCode_powerConstrained_of_centered_means
    {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] [NeZero M₂] {P₁ P₂ : ℝ}
    (a : ℝ) (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (c₂ : Fin M₂ → Block n) (D : LayeredDecoders Mc Mp M₂ n)
    (hmean : ⟪∫ ω : CodingExperiment (Mc * Mp) M₂ n,
        u (cloudMessage ω) ∂codingLaw (Mc * Mp) M₂ n,
      ∫ ω : CodingExperiment (Mc * Mp) M₂ n,
        v (privateMessage ω) ∂codingLaw (Mc * Mp) M₂ n⟫_ℝ = 0)
    (h₁ : (∫ ω : CodingExperiment (Mc * Mp) M₂ n,
        ‖u (cloudMessage ω)‖ ^ 2 ∂codingLaw (Mc * Mp) M₂ n) +
      (∫ ω : CodingExperiment (Mc * Mp) M₂ n,
        ‖v (privateMessage ω)‖ ^ 2 ∂codingLaw (Mc * Mp) M₂ n) ≤ (n : ℝ) * P₁)
    (h₂ : (∫ ω : CodingExperiment (Mc * Mp) M₂ n,
      ‖c₂ (message₂ ω)‖ ^ 2 ∂codingLaw (Mc * Mp) M₂ n) ≤ (n : ℝ) * P₂) :
    (layeredSuperpositionCode a u v c₂ D).PowerConstrained P₁ P₂ := by
  apply layeredSuperpositionCode_powerConstrained_of_expected_bounds a u v c₂ D _ h₂
  rw [integral_layered_power, hmean]
  simpa using h₁

/-- A unit vector in the one-dimensional operational block. -/
noncomputable def unitBlock : Block 1 := EuclideanSpace.single (0 : Fin 1) 1

@[simp] lemma norm_unitBlock : ‖unitBlock‖ = 1 := by
  simp [unitBlock]

/-- Separate unit energy bounds on both layers are compatible with summed
energy four, not two.  The books are constant; this is a genuine finite book. -/
lemma aligned_layers_counterexample :
    let u : Fin 2 → Block 1 := fun _ ↦ unitBlock
    let v : Fin 2 → Block 1 := fun _ ↦ unitBlock
    (∀ i, ‖u i‖ ^ 2 ≤ (1 : ℝ)) ∧ (∀ i, ‖v i‖ ^ 2 ≤ (1 : ℝ)) ∧
      ∀ w : Fin (2 * 2), ‖layeredCodeword u v w‖ ^ 2 = 4 := by
  dsimp only
  refine ⟨fun i ↦ by simp, fun i ↦ by simp, fun w ↦ ?_⟩
  norm_num [layeredCodeword, norm_add_sq_real]

/-- Consequently the separate-layer energy implication sometimes proposed for
`layeredSuperpositionCode_powerConstrained_of_energy_bounds` is false. -/
theorem separate_energy_bounds_do_not_imply_layered_bound :
    ¬ ∀ (u v : Fin 2 → Block 1),
      (∀ i, ‖u i‖ ^ 2 ≤ (1 : ℝ)) → (∀ i, ‖v i‖ ^ 2 ≤ (1 : ℝ)) →
        ∀ w : Fin (2 * 2), ‖layeredCodeword u v w‖ ^ 2 ≤ 2 := by
  intro h
  have hc := h (fun _ ↦ unitBlock) (fun _ ↦ unitBlock)
    (fun i ↦ by simp) (fun i ↦ by simp) 0
  rw [aligned_layers_counterexample.2.2 0] at hc
  norm_num at hc

end
end GaussianZ.OperationalRatePowerAudit

#print axioms GaussianZ.OperationalRatePowerAudit.cloud_ceiling_sub_numerator
#print axioms GaussianZ.OperationalRatePowerAudit.gaussianCloudRate_le_receiverOneCloudCeiling
#print axioms GaussianZ.OperationalRatePowerAudit.gaussianCloudRate_lt_receiverOneCloudCeiling
#print axioms GaussianZ.OperationalRatePowerAudit.receiverOneCloudCeiling_top
#print axioms GaussianZ.OperationalRatePowerAudit.gaussianCloudRate_eq_ceiling_at_privatePower
#print axioms GaussianZ.OperationalRatePowerAudit.integral_layered_power
#print axioms GaussianZ.OperationalRatePowerAudit.layeredSuperpositionCode_power₁_eq
#print axioms GaussianZ.OperationalRatePowerAudit.layeredSuperpositionCode_powerConstrained_of_expected_bounds
#print axioms GaussianZ.OperationalRatePowerAudit.layeredSuperpositionCode_powerConstrained_of_centered_means
#print axioms GaussianZ.OperationalRatePowerAudit.aligned_layers_counterexample
#print axioms GaussianZ.OperationalRatePowerAudit.separate_energy_bounds_do_not_imply_layered_bound
