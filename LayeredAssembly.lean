import GaussianZ.Coding.AsymptoticAssembly
import GaussianZ.Extensions.Region

/-!
# The actual cloud/private decoding interface

The receiver-two decoder in `Coding/AsymptoticAssembly.lean` reconstructs the
whole product message. This module exposes the two-layer experiment used by
the frozen Gaussian-superposition achievability argument. The public first
message is the product of a cloud and a private message. Receiver 1 decodes
both layers; receiver 2 decodes only the cloud and its own message. The
private codeword remains in both received signals as interference.

No codebook-existence or rate claim is made here.
-/

namespace GaussianZ.LayeredAchievability

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.FiniteCode.TimeSharing
open GaussianZ.PositiveRateBase

/-- The cloud coordinate of a public product message. -/
def cloudIndex {Mc Mp : ℕ} [NeZero Mc] [NeZero Mp] (w : Fin (Mc * Mp)) : Fin Mc :=
  (finProdFinEquiv.symm w).1

/-- The private coordinate of a public product message. -/
def privateIndex {Mc Mp : ℕ} [NeZero Mc] [NeZero Mp] (w : Fin (Mc * Mp)) : Fin Mp :=
  (finProdFinEquiv.symm w).2

/-- A sender-one codeword is the sum of its independent cloud and private
layers. -/
def layeredCodeword {Mc Mp n : ℕ} [NeZero Mc] [NeZero Mp]
    (u : Fin Mc → Block n) (v : Fin Mp → Block n) (w : Fin (Mc * Mp)) : Block n :=
  u (cloudIndex w) + v (privateIndex w)

/-- The four physical decoders needed by superposition coding. -/
structure LayeredDecoders (Mc Mp M₂ n : ℕ) where
  cloud₁ : Block n → Fin Mc
  private₁ : Block n → Fin Mp
  cloud₂ : Block n → Fin Mc
  message₂ : Block n → Fin M₂
  cloud₁_measurable : Measurable cloud₁
  private₁_measurable : Measurable private₁
  cloud₂_measurable : Measurable cloud₂
  message₂_measurable : Measurable message₂

/-- Receiver 1 estimates the cloud, subtracts it, and estimates the private
layer. Its public output is the product message. -/
def firstLayeredDecoder {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp]
    (D : LayeredDecoders Mc Mp M₂ n) (u : Fin Mc → Block n) (y : Block n) :
    Fin (Mc * Mp) :=
  finProdFinEquiv (D.cloud₁ y, D.private₁ (y - u (D.cloud₁ y)))

/-- Receiver 2 estimates only the cloud, subtracts its scaled contribution,
and estimates sender 2's message. There is deliberately no private-layer
decoder at this receiver. -/
def secondLayeredDecoder {Mc M₂ n : ℕ} (D : LayeredDecoders Mc Mp M₂ n)
    (a : ℝ) (u : Fin Mc → Block n) (y : Block n) : Fin M₂ :=
  D.message₂ (y - a • u (D.cloud₂ y))

lemma measurable_firstLayeredDecoder {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp]
    (D : LayeredDecoders Mc Mp M₂ n) (u : Fin Mc → Block n) :
    Measurable (firstLayeredDecoder D u) := by
  apply (measurable_of_finite finProdFinEquiv).comp
  exact D.cloud₁_measurable.prodMk (D.private₁_measurable.comp
    (measurable_id.sub ((measurable_of_finite u).comp D.cloud₁_measurable)))

lemma measurable_secondLayeredDecoder {Mc Mp M₂ n : ℕ}
    (D : LayeredDecoders Mc Mp M₂ n) (a : ℝ) (u : Fin Mc → Block n) :
    Measurable (secondLayeredDecoder D a u) := by
  exact D.message₂_measurable.comp (measurable_id.sub
    ((measurable_const_smul a).comp ((measurable_of_finite u).comp D.cloud₂_measurable)))

/-- The exact finite code behind the frozen decoding scheme. Only the two
public decoders differ from `superpositionCode`; its messages, inputs, laws,
outputs, information fields and power are unchanged. -/
noncomputable def layeredSuperpositionCode {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (c₂ : Fin M₂ → Block n) (D : LayeredDecoders Mc Mp M₂ n) :
    FiniteTwoUserBlockCode n :=
  { superpositionCode a (layeredCodeword u v) c₂ with
    decoder₁ := firstLayeredDecoder D u
    decoder₂ := secondLayeredDecoder D a u
    decoder₁_measurable := measurable_firstLayeredDecoder D u
    decoder₂_measurable := measurable_secondLayeredDecoder D a u }

/-- The unchanged physical Gaussian-Z realization of the layered finite code. -/
noncomputable def layeredSuperpositionPhysicalCode {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (c₂ : Fin M₂ → Block n) (D : LayeredDecoders Mc Mp M₂ n) :
    GaussianZPhysicalCode (layeredSuperpositionCode a u v c₂ D) a where
  Z₁ := noise₁
  Z₂ := noise₂
  Z₁_measurable := measurable_fst.comp measurable_snd
  Z₂_measurable := measurable_snd.comp measurable_snd
  noise₁_law := map_noise₁ (Mc * Mp) M₂ n
  noise₂_law := map_noise₂ (Mc * Mp) M₂ n
  independent_senders_noises := independent_senders_noises_raw (Mc * Mp) M₂ n
  independent_noises := independent_noises_raw (Mc * Mp) M₂ n
  channel₁ := Filter.Eventually.of_forall fun ω ↦ rfl
  channel₂ := Filter.Eventually.of_forall fun ω ↦ rfl

/-- Cloud message on the original finite coding experiment. -/
def cloudMessage {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp]
    (ω : CodingExperiment (Mc * Mp) M₂ n) : Fin Mc :=
  cloudIndex (message₁ ω)

/-- Private message on the original finite coding experiment. -/
def privateMessage {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp]
    (ω : CodingExperiment (Mc * Mp) M₂ n) : Fin Mp :=
  privateIndex (message₁ ω)

/-- Receiver 1's cloud-error event. -/
def receiverOneCloudError {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (D : LayeredDecoders Mc Mp M₂ n) (u : Fin Mc → Block n) (v : Fin Mp → Block n) :
    Set (CodingExperiment (Mc * Mp) M₂ n) :=
  {ω | D.cloud₁ (receiverOutput₁ (layeredCodeword u v) ω) ≠ cloudMessage ω}

/-- Receiver 1's second-stage error event, including its actual estimated-cloud
subtraction. -/
def receiverOnePrivateError {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (D : LayeredDecoders Mc Mp M₂ n) (u : Fin Mc → Block n) (v : Fin Mp → Block n) :
    Set (CodingExperiment (Mc * Mp) M₂ n) :=
  {ω | D.private₁ (receiverOutput₁ (layeredCodeword u v) ω -
      u (D.cloud₁ (receiverOutput₁ (layeredCodeword u v) ω))) ≠ privateMessage ω}

/-- Receiver 2's cloud-only error event. -/
def receiverTwoCloudError {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (D : LayeredDecoders Mc Mp M₂ n) (u : Fin Mc → Block n)
    (v : Fin Mp → Block n) (c₂ : Fin M₂ → Block n) :
    Set (CodingExperiment (Mc * Mp) M₂ n) :=
  {ω | D.cloud₂ (receiverOutput₂ a (layeredCodeword u v) c₂ ω) ≠ cloudMessage ω}

/-- Receiver 2's sender-two second-stage error event. Again, no recovery of the
private sender-one message appears. -/
def receiverTwoMessageError {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (D : LayeredDecoders Mc Mp M₂ n) (u : Fin Mc → Block n)
    (v : Fin Mp → Block n) (c₂ : Fin M₂ → Block n) :
    Set (CodingExperiment (Mc * Mp) M₂ n) :=
  {ω | D.message₂ (receiverOutput₂ a (layeredCodeword u v) c₂ ω -
      a • u (D.cloud₂ (receiverOutput₂ a (layeredCodeword u v) c₂ ω))) ≠ message₂ ω}

/-- The public receiver-one error is controlled by the two actual layered
errors, with no full-pair condition at receiver 2. -/
lemma layeredSuperpositionCode_error₁_le {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (c₂ : Fin M₂ → Block n) (D : LayeredDecoders Mc Mp M₂ n) :
    (layeredSuperpositionCode a u v c₂ D).error₁ ≤
      (layeredSuperpositionCode a u v c₂ D).law.real (receiverOneCloudError D u v) +
      (layeredSuperpositionCode a u v c₂ D).law.real (receiverOnePrivateError D u v) := by
  apply (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro ω hω
  by_cases hc : D.cloud₁ (receiverOutput₁ (layeredCodeword u v) ω) = cloudMessage ω
  · right
    change D.private₁ (receiverOutput₁ (layeredCodeword u v) ω -
      u (D.cloud₁ (receiverOutput₁ (layeredCodeword u v) ω))) ≠ privateMessage ω
    intro hp
    apply hω
    simp only [layeredSuperpositionCode, superpositionCode, firstLayeredDecoder, Y₁, W₁]
    change finProdFinEquiv (D.cloud₁ (receiverOutput₁ (layeredCodeword u v) ω),
      D.private₁ (receiverOutput₁ (layeredCodeword u v) ω -
        u (D.cloud₁ (receiverOutput₁ (layeredCodeword u v) ω)))) = message₁ ω
    rw [hc] at hp ⊢
    rw [hp]
    exact finProdFinEquiv.apply_symm_apply (message₁ ω)
  · exact Or.inl hc

/-- The public receiver-two error is controlled by cloud recovery and sender-2
recovery after cloud subtraction. The private sender-one layer need not be
recovered. -/
lemma layeredSuperpositionCode_error₂_le {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (c₂ : Fin M₂ → Block n) (D : LayeredDecoders Mc Mp M₂ n) :
    (layeredSuperpositionCode a u v c₂ D).error₂ ≤
      (layeredSuperpositionCode a u v c₂ D).law.real
        (receiverTwoCloudError a D u v c₂) +
      (layeredSuperpositionCode a u v c₂ D).law.real
        (receiverTwoMessageError a D u v c₂) := by
  apply (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro ω hω
  by_cases hc : D.cloud₂ (receiverOutput₂ a (layeredCodeword u v) c₂ ω) = cloudMessage ω
  · right
    change D.message₂ (receiverOutput₂ a (layeredCodeword u v) c₂ ω -
      a • u (D.cloud₂ (receiverOutput₂ a (layeredCodeword u v) c₂ ω))) ≠ message₂ ω
    exact hω
  · exact Or.inl hc

/-- Codeword energy bounds on the *sum* of the layers imply the public expected
power constraints. Separate energy bounds alone are not silently added: the
finite-code cross term must already be accounted for in `h₁`. -/
lemma layeredSuperpositionCode_powerConstrained_of_energy_bounds
    {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] [NeZero M₂] {P₁ P₂ : ℝ}
    (a : ℝ) (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (c₂ : Fin M₂ → Block n) (D : LayeredDecoders Mc Mp M₂ n)
    (h₁ : ∀ w, ‖layeredCodeword u v w‖ ^ 2 ≤ (n : ℝ) * P₁)
    (h₂ : ∀ w, ‖c₂ w‖ ^ 2 ≤ (n : ℝ) * P₂) :
    (layeredSuperpositionCode a u v c₂ D).PowerConstrained P₁ P₂ := by
  exact superpositionCode_powerConstrained_of_energy_bounds a
    (layeredCodeword u v) c₂ h₁ h₂

@[simp] lemma layeredSuperpositionCode_rate₁ {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (c₂ : Fin M₂ → Block n) (D : LayeredDecoders Mc Mp M₂ n) :
    (layeredSuperpositionCode a u v c₂ D).rate₁ = Real.log (Mc * Mp) / (n : ℝ) := by
  simp [FiniteTwoUserBlockCode.rate₁, layeredSuperpositionCode, superpositionCode,
    Nat.cast_mul]

@[simp] lemma layeredSuperpositionCode_rate₂ {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (c₂ : Fin M₂ → Block n) (D : LayeredDecoders Mc Mp M₂ n) :
    (layeredSuperpositionCode a u v c₂ D).rate₂ = Real.log M₂ / (n : ℝ) := by
  rfl

/-- **Layered assembly.** Given actual finite cloud/private/sender-two
codebooks and their four physical decoding errors, the public achievable
sequence follows from rate convergence, error convergence and bounds on the
energy of the actual summed codewords. Unlike
`achievableGaussianZSequence_of_pairwise_vanishing`, receiver 2 is never asked
to decode sender 1's private layer.

This theorem does not construct the codebooks and does not assert any Gaussian
capacity rate. -/
def achievableGaussianZSequence_of_layered_errors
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
        (receiverOnePrivateError (D n) (u n) (v n))) atTop (nhds 0))
    (hcloud₂ : Tendsto (fun n ↦
      (layeredSuperpositionCode p.a (u n) (v n) (c₂ n) (D n)).law.real
        (receiverTwoCloudError p.a (D n) (u n) (v n) (c₂ n))) atTop (nhds 0))
    (hmessage₂ : Tendsto (fun n ↦
      (layeredSuperpositionCode p.a (u n) (v n) (c₂ n) (D n)).law.real
        (receiverTwoMessageError p.a (D n) (u n) (v n) (c₂ n))) atTop (nhds 0)) :
    AchievableGaussianZSequence p (rc + rp, r₂) where
  codes :=
    { code := fun n ↦ layeredSuperpositionCode p.a (u n) (v n) (c₂ n) (D n)
      power := fun n ↦ layeredSuperpositionCode_powerConstrained_of_energy_bounds
        p.a (u n) (v n) (c₂ n) (D n) (henergy₁ n) (henergy₂ n)
      rate₁_tendsto := by
        simp only [layeredSuperpositionCode_rate₁, Prod.fst]
        change Tendsto (fun n ↦ Real.log (Mc n * Mp n) / (n : ℝ)) atTop
          (nhds (rc + rp))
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
              (receiverOnePrivateError (D n) (u n) (v n))) atTop (nhds 0) := by
          simpa only [zero_add] using hcloud₁.add hprivate₁
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
        · exact Eventually.of_forall fun n ↦
            (layeredSuperpositionCode p.a (u n) (v n) (c₂ n) (D n)).error₁_nonneg
        · exact Eventually.of_forall fun n ↦
            layeredSuperpositionCode_error₁_le p.a (u n) (v n) (c₂ n) (D n)
      error₂_tendsto := by
        have hsum : Tendsto (fun n ↦
            (layeredSuperpositionCode p.a (u n) (v n) (c₂ n) (D n)).law.real
              (receiverTwoCloudError p.a (D n) (u n) (v n) (c₂ n)) +
            (layeredSuperpositionCode p.a (u n) (v n) (c₂ n) (D n)).law.real
              (receiverTwoMessageError p.a (D n) (u n) (v n) (c₂ n))) atTop (nhds 0) := by
          simpa only [zero_add] using hcloud₂.add hmessage₂
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
        · exact Eventually.of_forall fun n ↦
            (layeredSuperpositionCode p.a (u n) (v n) (c₂ n) (D n)).error₂_nonneg
        · exact Eventually.of_forall fun n ↦
            layeredSuperpositionCode_error₂_le p.a (u n) (v n) (c₂ n) (D n) }
  physical := fun n ↦ layeredSuperpositionPhysicalCode p.a (u n) (v n) (c₂ n) (D n)

/-- Receiver 2's required cloud rate: it decodes the cloud while treating the
private and sender-two codewords as interference. -/
def gaussianCloudRate (p : GaussianZ.Region.Params) (v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log
    ((1 + p.P₂ + p.a ^ 2 * p.P₁) / (1 + p.P₂ + p.a ^ 2 * v))

/-- Receiver 1's required private rate after exact cloud subtraction. -/
def gaussianPrivateRate (v : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (1 + v)

/-- The public sender-one support rate is exactly the sum of the two layered
codebook rates, not the message rate that receiver 2 must recover. -/
lemma gaussianR₁_eq_cloud_add_private (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : 0 ≤ v) : GaussianZ.Region.gaussianR₁ p v =
      gaussianCloudRate p v + gaussianPrivateRate v := by
  have hA : 0 < 1 + v := by linarith
  have ha : 0 < p.a ^ 2 := sq_pos_of_pos p.ha
  have hT : 0 < 1 + p.P₂ + p.a ^ 2 * p.P₁ := by
    nlinarith [mul_pos ha p.hP₁, p.hP₂]
  have hB : 0 < 1 + p.P₂ + p.a ^ 2 * v := by
    nlinarith [mul_nonneg ha.le hv, p.hP₂]
  unfold GaussianZ.Region.gaussianR₁ gaussianCloudRate gaussianPrivateRate
  rw [show ((1 + v) * (1 + p.P₂ + p.a ^ 2 * p.P₁)) /
      (1 + p.P₂ + p.a ^ 2 * v) =
      ((1 + p.P₂ + p.a ^ 2 * p.P₁) / (1 + p.P₂ + p.a ^ 2 * v)) * (1 + v) by ring,
    Real.log_mul (div_ne_zero hT.ne' hB.ne') hA.ne']
  ring

/-- Sender 2's support rate is exactly its second-stage rate after cloud
subtraction, with the private layer remaining as interference. -/
lemma gaussianR₂_eq_second_stage (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : 0 ≤ v) : GaussianZ.Region.gaussianR₂ p v =
      (1 / 2 : ℝ) * Real.log (1 + p.P₂ / (1 + p.a ^ 2 * v)) := by
  have hD : 1 + p.a ^ 2 * v ≠ 0 := by
    nlinarith [sq_nonneg p.a, mul_nonneg (sq_nonneg p.a) hv]
  unfold GaussianZ.Region.gaussianR₂
  congr 2
  field_simp [hD]
  ring

@[simp] lemma gaussianPrivateRate_zero : gaussianPrivateRate 0 = 0 := by
  simp [gaussianPrivateRate]

lemma gaussianPrivateRate_top (p : GaussianZ.Region.Params) :
    gaussianPrivateRate p.P₁ = GaussianZ.Region.C₁ p := rfl

@[simp] lemma gaussianCloudRate_top (p : GaussianZ.Region.Params) :
    gaussianCloudRate p p.P₁ = 0 := by
  have hT : 1 + p.P₂ + p.a ^ 2 * p.P₁ ≠ 0 := by
    nlinarith [sq_nonneg p.a, p.hP₁, p.hP₂]
  simp [gaussianCloudRate, hT]

lemma gaussianCloudRate_zero (p : GaussianZ.Region.Params) :
    gaussianCloudRate p 0 = GaussianZ.Region.R₁star p := by
  have hP₂ : 1 + p.P₂ ≠ 0 := by linarith [p.hP₂]
  unfold gaussianCloudRate GaussianZ.Region.R₁star
  congr 2
  field_simp [hP₂]
  ring

end
end GaussianZ.LayeredAchievability
