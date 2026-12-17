import LayeredAssembly
import GaussianZ.Extensions.Support
import GaussianZ.OperationalGeometry

/-!
# Superposition-coding audit: exact rates and residual error events

This file supplies the deterministic part of the Gaussian-superposition
achievability argument. It does not assert the AWGN coding theorem.
-/

namespace GaussianZ.LayeredAchievability

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.FiniteCode.TimeSharing
open GaussianZ.PositiveRateBase

/-- Receiver two's cloud rate is no greater than receiver one's cloud rate.
The cross-product difference is exactly `(P₁-v)(P₂+1-a²)`. -/
lemma gaussianCloudRate_le_receiverOne (p : GaussianZ.Region.Params) {v : ℝ}
    (hv₀ : 0 ≤ v) (hv₁ : v ≤ p.P₁) :
    gaussianCloudRate p v ≤
      (1 / 2 : ℝ) * Real.log ((1 + p.P₁) / (1 + v)) := by
  have ha2 : 0 < p.a ^ 2 := sq_pos_of_pos p.ha
  have ha21 : p.a ^ 2 < 1 := by
    nlinarith [mul_pos p.ha (sub_pos.mpr p.ha_one)]
  have hA : 0 < 1 + v := by linarith
  have hB : 0 < 1 + p.P₂ + p.a ^ 2 * v := by
    nlinarith [mul_nonneg ha2.le hv₀, p.hP₂]
  have hQ : 0 < 1 + p.P₂ + p.a ^ 2 * p.P₁ := by
    nlinarith [mul_pos ha2 p.hP₁, p.hP₂]
  have hfrac : (1 + p.P₂ + p.a ^ 2 * p.P₁) / (1 + p.P₂ + p.a ^ 2 * v) ≤
      (1 + p.P₁) / (1 + v) := by
    apply (div_le_div_iff₀ hB hA).2
    have hnonneg : 0 ≤ (p.P₁ - v) * (p.P₂ + 1 - p.a ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hv₁) (by linarith [p.hP₂.le])
    nlinarith [hnonneg]
  unfold gaussianCloudRate
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos hQ hB) hfrac) (by norm_num)

/-- Receiver one's second-stage error on the true residual channel, after a
correct cloud estimate. This event does not depend on the private decoder's
behaviour after a wrong cloud estimate. -/
def receiverOnePrivateResidualError {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (D : LayeredDecoders Mc Mp M₂ n) (v : Fin Mp → Block n) :
    Set (CodingExperiment (Mc * Mp) M₂ n) :=
  {ω | D.private₁ (v (privateMessage ω) + noise₁ ω) ≠ privateMessage ω}

/-- Receiver two's sender-two error on the true residual channel after a
correct cloud estimate. The private layer remains additive interference. -/
def receiverTwoMessageResidualError {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (D : LayeredDecoders Mc Mp M₂ n)
    (v : Fin Mp → Block n) (c₂ : Fin M₂ → Block n) :
    Set (CodingExperiment (Mc * Mp) M₂ n) :=
  {ω | D.message₂ (a • v (privateMessage ω) + c₂ (message₂ ω) + noise₂ ω) ≠
    message₂ ω}

lemma receiverOne_subtract_true_cloud {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (D : LayeredDecoders Mc Mp M₂ n) (u : Fin Mc → Block n)
    (v : Fin Mp → Block n) {ω : CodingExperiment (Mc * Mp) M₂ n}
    (hc : D.cloud₁ (receiverOutput₁ (layeredCodeword u v) ω) = cloudMessage ω) :
    receiverOutput₁ (layeredCodeword u v) ω -
        u (D.cloud₁ (receiverOutput₁ (layeredCodeword u v) ω)) =
      v (privateMessage ω) + noise₁ ω := by
  rw [hc]
  simp only [receiverOutput₁, layeredCodeword, cloudMessage, privateMessage]
  abel

lemma receiverTwo_subtract_true_cloud {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (D : LayeredDecoders Mc Mp M₂ n) (u : Fin Mc → Block n)
    (v : Fin Mp → Block n) (c₂ : Fin M₂ → Block n)
    {ω : CodingExperiment (Mc * Mp) M₂ n}
    (hc : D.cloud₂ (receiverOutput₂ a (layeredCodeword u v) c₂ ω) = cloudMessage ω) :
    receiverOutput₂ a (layeredCodeword u v) c₂ ω -
        a • u (D.cloud₂ (receiverOutput₂ a (layeredCodeword u v) c₂ ω)) =
      a • v (privateMessage ω) + c₂ (message₂ ω) + noise₂ ω := by
  rw [hc]
  simp only [receiverOutput₂, layeredCodeword, cloudMessage, privateMessage, smul_add]
  abel

/-- Sharper receiver-one union bound: cloud failure, or failure on the true
private AWGN residual. No private error is charged when the cloud was wrong. -/
lemma layeredSuperpositionCode_error₁_le_residual {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (c₂ : Fin M₂ → Block n) (D : LayeredDecoders Mc Mp M₂ n) :
    (layeredSuperpositionCode a u v c₂ D).error₁ ≤
      (layeredSuperpositionCode a u v c₂ D).law.real
        (receiverOneCloudError D u v) +
      (layeredSuperpositionCode a u v c₂ D).law.real
        (receiverOnePrivateResidualError D v) := by
  apply (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro ω hω
  by_cases hc : D.cloud₁ (receiverOutput₁ (layeredCodeword u v) ω) = cloudMessage ω
  · right
    change D.private₁ (v (privateMessage ω) + noise₁ ω) ≠ privateMessage ω
    intro hp
    apply hω
    have hsub := receiverOne_subtract_true_cloud D u v hc
    simp only [layeredSuperpositionCode, superpositionCode, firstLayeredDecoder, W₁]
    change finProdFinEquiv (D.cloud₁ (receiverOutput₁ (layeredCodeword u v) ω),
      D.private₁ (receiverOutput₁ (layeredCodeword u v) ω -
        u (D.cloud₁ (receiverOutput₁ (layeredCodeword u v) ω)))) = message₁ ω
    rw [hsub, hp, hc]
    exact finProdFinEquiv.apply_symm_apply (message₁ ω)
  · exact Or.inl hc

/-- Receiver two's error is contained in cloud failure or sender-two failure
on the true residual channel. There is no private-recovery event. -/
lemma layeredSuperpositionCode_error₂_le_residual {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (c₂ : Fin M₂ → Block n) (D : LayeredDecoders Mc Mp M₂ n) :
    (layeredSuperpositionCode a u v c₂ D).error₂ ≤
      (layeredSuperpositionCode a u v c₂ D).law.real
        (receiverTwoCloudError a D u v c₂) +
      (layeredSuperpositionCode a u v c₂ D).law.real
        (receiverTwoMessageResidualError a D v c₂) := by
  apply (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro ω hω
  by_cases hc : D.cloud₂ (receiverOutput₂ a (layeredCodeword u v) c₂ ω) = cloudMessage ω
  · right
    change D.message₂ (a • v (privateMessage ω) + c₂ (message₂ ω) + noise₂ ω) ≠
      message₂ ω
    intro hp
    apply hω
    have hsub := receiverTwo_subtract_true_cloud a D u v c₂ hc
    simp only [layeredSuperpositionCode, superpositionCode, secondLayeredDecoder, W₂]
    change D.message₂ (receiverOutput₂ a (layeredCodeword u v) c₂ ω -
      a • u (D.cloud₂ (receiverOutput₂ a (layeredCodeword u v) c₂ ω))) = message₂ ω
    rw [hsub]
    exact hp
  · exact Or.inl hc

/-- Receiver one's cloud capacity while treating the private layer as noise. -/
def receiverOneCloudRate (p : GaussianZ.Region.Params) (v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + p.P₁) / (1 + v))

/-- Receiver-one cloud rate as the ordinary AWGN capacity at the received
cloud SNR. -/
lemma receiverOneCloudRate_eq_capacity_div (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : 0 ≤ v) :
    receiverOneCloudRate p v =
      GaussianZ.Support.gaussianCapacity ((p.P₁ - v) / (1 + v)) := by
  have hA : 1 + v ≠ 0 := by positivity
  unfold receiverOneCloudRate GaussianZ.Support.gaussianCapacity
  congr 2
  field_simp [hA]
  ring

/-- Receiver-two cloud rate as the ordinary AWGN capacity with sender two and
the private layer treated as additive Gaussian interference. -/
lemma gaussianCloudRate_eq_capacity_div (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : 0 ≤ v) :
    gaussianCloudRate p v = GaussianZ.Support.gaussianCapacity
      (p.a ^ 2 * (p.P₁ - v) / (1 + p.P₂ + p.a ^ 2 * v)) := by
  have hB : 1 + p.P₂ + p.a ^ 2 * v ≠ 0 := by
    have hnonneg : 0 ≤ p.a ^ 2 * v := mul_nonneg (sq_nonneg p.a) hv
    exact ne_of_gt (by linarith [p.hP₂])
  unfold gaussianCloudRate GaussianZ.Support.gaussianCapacity
  congr 2
  field_simp [hB]
  ring

@[simp] lemma gaussianPrivateRate_eq_capacity (v : ℝ) :
    gaussianPrivateRate v = GaussianZ.Support.gaussianCapacity v := rfl

/-- The receiver-two second-stage rate is an AWGN capacity on the true
residual, with the private layer still present as interference. -/
lemma gaussianR₂_eq_capacity_div (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : 0 ≤ v) :
    GaussianZ.Region.gaussianR₂ p v =
      GaussianZ.Support.gaussianCapacity (p.P₂ / (1 + p.a ^ 2 * v)) := by
  rw [gaussianR₂_eq_second_stage p hv]
  rfl

/-- Receiver one's two perfect-successive-cancellation stages sum to its
point-to-point AWGN capacity. -/
lemma receiverOneCloudRate_add_private (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : 0 ≤ v) :
    receiverOneCloudRate p v + gaussianPrivateRate v = GaussianZ.Region.C₁ p := by
  have hA : 1 + v ≠ 0 := by positivity
  have hP : 1 + p.P₁ ≠ 0 := ne_of_gt (by linarith [p.hP₁])
  unfold receiverOneCloudRate gaussianPrivateRate GaussianZ.Region.C₁
  rw [← mul_add, ← Real.log_mul (div_ne_zero hP hA) hA]
  have hcancel : (1 + p.P₁) / (1 + v) * (1 + v) = 1 + p.P₁ := by
    field_simp [hA]
  rw [hcancel]

/-- The receiver-two cloud rate can also be decoded at receiver one.
Consequently the support rate satisfies receiver one's total joint constraint. -/
lemma gaussianR₁_le_C₁ (p : GaussianZ.Region.Params) {v : ℝ}
    (hv₀ : 0 ≤ v) (hv₁ : v ≤ p.P₁) :
    GaussianZ.Region.gaussianR₁ p v ≤ GaussianZ.Region.C₁ p := by
  rw [gaussianR₁_eq_cloud_add_private p hv₀, ← receiverOneCloudRate_add_private p hv₀]
  exact add_le_add (gaussianCloudRate_le_receiverOne p hv₀ hv₁) le_rfl

/-- **True-residual layered assembly.** Finite codebooks, codeword energy
bounds, rate convergence, and vanishing error on the four physical AWGN stages
suffice for an actual public achievable sequence. Receiver two never decodes
the private layer. The four probability limits remain explicit hypotheses;
this declaration is not an AWGN coding theorem. -/
def achievableGaussianZSequence_of_true_residual_errors
    (p : GaussianZParameters) (rc rp r₂ : ℝ)
    (Mc Mp M₂ : ℕ → ℕ) [∀ n, NeZero (Mc n)] [∀ n, NeZero (Mp n)]
    [∀ n, NeZero (M₂ n)]
    (u : ∀ n, Fin (Mc n) → Block n) (v : ∀ n, Fin (Mp n) → Block n)
    (c₂ : ∀ n, Fin (M₂ n) → Block n)
    (D : ∀ n, LayeredDecoders (Mc n) (Mp n) (M₂ n) n)
    (henergy₁ : ∀ n w, ‖layeredCodeword (u n) (v n) w‖ ^ 2 ≤ (n : ℝ) * p.P₁)
    (henergy₂ : ∀ n w, ‖c₂ n w‖ ^ 2 ≤ (n : ℝ) * p.P₂)
    (hratec : Tendsto (fun n ↦ Real.log (Mc n) / (n : ℝ)) atTop (nhds rc))
    (hratep : Tendsto (fun n ↦ Real.log (Mp n) / (n : ℝ)) atTop (nhds rp))
    (hrate₂ : Tendsto (fun n ↦ Real.log (M₂ n) / (n : ℝ)) atTop (nhds r₂))
    (hcloud₁ : Tendsto (fun n ↦
      (layeredSuperpositionCode p.a (u n) (v n) (c₂ n) (D n)).law.real
        (receiverOneCloudError (D n) (u n) (v n))) atTop (nhds 0))
    (hprivate₁ : Tendsto (fun n ↦
      (layeredSuperpositionCode p.a (u n) (v n) (c₂ n) (D n)).law.real
        (receiverOnePrivateResidualError (D n) (v n))) atTop (nhds 0))
    (hcloud₂ : Tendsto (fun n ↦
      (layeredSuperpositionCode p.a (u n) (v n) (c₂ n) (D n)).law.real
        (receiverTwoCloudError p.a (D n) (u n) (v n) (c₂ n))) atTop (nhds 0))
    (hmessage₂ : Tendsto (fun n ↦
      (layeredSuperpositionCode p.a (u n) (v n) (c₂ n) (D n)).law.real
        (receiverTwoMessageResidualError p.a (D n) (v n) (c₂ n))) atTop (nhds 0)) :
    AchievableGaussianZSequence p (rc + rp, r₂) where
  codes :=
    { code := fun n ↦ layeredSuperpositionCode p.a (u n) (v n) (c₂ n) (D n)
      power := fun n ↦ layeredSuperpositionCode_powerConstrained_of_energy_bounds
        p.a (u n) (v n) (c₂ n) (D n) (henergy₁ n) (henergy₂ n)
      rate₁_tendsto := by
        simp only [layeredSuperpositionCode_rate₁]
        convert hratec.add hratep using 1
        funext n
        rw [Real.log_mul, add_div]
        · exact_mod_cast NeZero.ne (Mc n)
        · exact_mod_cast NeZero.ne (Mp n)
      rate₂_tendsto := hrate₂
      error₁_tendsto := by
        have hsum : Tendsto (fun n ↦
            (layeredSuperpositionCode p.a (u n) (v n) (c₂ n) (D n)).law.real
              (receiverOneCloudError (D n) (u n) (v n)) +
            (layeredSuperpositionCode p.a (u n) (v n) (c₂ n) (D n)).law.real
              (receiverOnePrivateResidualError (D n) (v n))) atTop (nhds 0) := by
          simpa only [zero_add] using hcloud₁.add hprivate₁
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
        · exact Eventually.of_forall fun n ↦
            (layeredSuperpositionCode p.a (u n) (v n) (c₂ n) (D n)).error₁_nonneg
        · exact Eventually.of_forall fun n ↦
            layeredSuperpositionCode_error₁_le_residual p.a (u n) (v n) (c₂ n) (D n)
      error₂_tendsto := by
        have hsum : Tendsto (fun n ↦
            (layeredSuperpositionCode p.a (u n) (v n) (c₂ n) (D n)).law.real
              (receiverTwoCloudError p.a (D n) (u n) (v n) (c₂ n)) +
            (layeredSuperpositionCode p.a (u n) (v n) (c₂ n) (D n)).law.real
              (receiverTwoMessageResidualError p.a (D n) (v n) (c₂ n))) atTop (nhds 0) := by
          simpa only [zero_add] using hcloud₂.add hmessage₂
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
        · exact Eventually.of_forall fun n ↦
            (layeredSuperpositionCode p.a (u n) (v n) (c₂ n) (D n)).error₂_nonneg
        · exact Eventually.of_forall fun n ↦
            layeredSuperpositionCode_error₂_le_residual p.a (u n) (v n) (c₂ n) (D n) }
  physical := fun n ↦ layeredSuperpositionPhysicalCode p.a (u n) (v n) (c₂ n) (D n)


/-- Exact Gaussian-support specialization of true-residual assembly. The
remaining hypotheses are genuine finite codebooks and four vanishing AWGN
stage errors at the displayed support rates; none is inferred here. -/
def gaussianSupportSequence_of_true_residual_errors
    (p : GaussianZ.Region.Params) {v : ℝ} (hv : 0 ≤ v)
    (Mc Mp M₂ : ℕ → ℕ) [∀ n, NeZero (Mc n)] [∀ n, NeZero (Mp n)]
    [∀ n, NeZero (M₂ n)]
    (u : ∀ n, Fin (Mc n) → Block n) (vp : ∀ n, Fin (Mp n) → Block n)
    (c₂ : ∀ n, Fin (M₂ n) → Block n)
    (D : ∀ n, LayeredDecoders (Mc n) (Mp n) (M₂ n) n)
    (henergy₁ : ∀ n w, ‖layeredCodeword (u n) (vp n) w‖ ^ 2 ≤ (n : ℝ) * p.P₁)
    (henergy₂ : ∀ n w, ‖c₂ n w‖ ^ 2 ≤ (n : ℝ) * p.P₂)
    (hratec : Tendsto (fun n ↦ Real.log (Mc n) / (n : ℝ)) atTop
      (nhds (gaussianCloudRate p v)))
    (hratep : Tendsto (fun n ↦ Real.log (Mp n) / (n : ℝ)) atTop
      (nhds (gaussianPrivateRate v)))
    (hrate₂ : Tendsto (fun n ↦ Real.log (M₂ n) / (n : ℝ)) atTop
      (nhds (GaussianZ.Region.gaussianR₂ p v)))
    (hcloud₁ : Tendsto (fun n ↦
      (layeredSuperpositionCode p.a (u n) (vp n) (c₂ n) (D n)).law.real
        (receiverOneCloudError (D n) (u n) (vp n))) atTop (nhds 0))
    (hprivate₁ : Tendsto (fun n ↦
      (layeredSuperpositionCode p.a (u n) (vp n) (c₂ n) (D n)).law.real
        (receiverOnePrivateResidualError (D n) (vp n))) atTop (nhds 0))
    (hcloud₂ : Tendsto (fun n ↦
      (layeredSuperpositionCode p.a (u n) (vp n) (c₂ n) (D n)).law.real
        (receiverTwoCloudError p.a (D n) (u n) (vp n) (c₂ n))) atTop (nhds 0))
    (hmessage₂ : Tendsto (fun n ↦
      (layeredSuperpositionCode p.a (u n) (vp n) (c₂ n) (D n)).law.real
        (receiverTwoMessageResidualError p.a (D n) (vp n) (c₂ n))) atTop (nhds 0)) :
    AchievableGaussianZSequence (GaussianZ.OperationalGeometry.toFiniteParams p)
      (GaussianZ.Region.gaussianPoint p v) := by
  simpa only [GaussianZ.Region.gaussianPoint, gaussianR₁_eq_cloud_add_private p hv] using
    (achievableGaussianZSequence_of_true_residual_errors
      (GaussianZ.OperationalGeometry.toFiniteParams p)
      (gaussianCloudRate p v) (gaussianPrivateRate v) (GaussianZ.Region.gaussianR₂ p v)
      Mc Mp M₂ u vp c₂ D henergy₁ henergy₂ hratec hratep hrate₂
      hcloud₁ hprivate₁ hcloud₂ hmessage₂)

end
end GaussianZ.LayeredAchievability
