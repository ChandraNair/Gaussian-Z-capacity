import GaussianZ.Coding.NearestDecoder
import GaussianZ.PhysicalConcat

/-!
# Finite operational Gaussian-superposition codebooks

This module assembles the explicit nearest-neighbour analysis into the public
finite two-user code model.  It proves no asymptotic achievability claim: a
sequence of codebooks with exponentially controlled pairwise distances and the
required rates remains a separate obligation.
-/

namespace GaussianZ.PositiveRateBase

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.RegularChannel

/-- The outer (non-`FanoCore`) uniform message law is a probability law. -/
instance finiteCode_uniformMessageLaw_isProbability (M : ℕ) [NeZero M] :
    IsProbabilityMeasure (uniformMessageLaw M) where
  measure_univ := by
    have hM : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne M
    simpa [uniformMessageLaw, Measure.uniformOfFinset_apply] using
      (ENNReal.div_self hM (by simp : (M : ℝ≥0∞) ≠ ∞))

/-- Independent messages followed by independent receiver noises. -/
abbrev CodingExperiment (M₁ M₂ n : ℕ) :=
  (Fin M₁ × Fin M₂) × (GaussianZ.FiniteCode.Block n × GaussianZ.FiniteCode.Block n)

noncomputable def codingLaw (M₁ M₂ n : ℕ) [NeZero M₁] [NeZero M₂] :
    Measure (CodingExperiment M₁ M₂ n) :=
  ((uniformMessageLaw M₁).prod (uniformMessageLaw M₂)).prod
    ((stdGaussian (GaussianZ.FiniteCode.Block n)).prod
      (stdGaussian (GaussianZ.FiniteCode.Block n)))

instance codingLaw_isProbability (M₁ M₂ n : ℕ) [NeZero M₁] [NeZero M₂] :
    IsProbabilityMeasure (codingLaw M₁ M₂ n) := by
  unfold codingLaw
  infer_instance

def message₁ {M₁ M₂ n : ℕ} : CodingExperiment M₁ M₂ n → Fin M₁ := fun ω ↦ ω.1.1
def message₂ {M₁ M₂ n : ℕ} : CodingExperiment M₁ M₂ n → Fin M₂ := fun ω ↦ ω.1.2
def noise₁ {M₁ M₂ n : ℕ} : CodingExperiment M₁ M₂ n → GaussianZ.FiniteCode.Block n :=
  fun ω ↦ ω.2.1
def noise₂ {M₁ M₂ n : ℕ} : CodingExperiment M₁ M₂ n → GaussianZ.FiniteCode.Block n :=
  fun ω ↦ ω.2.2

lemma map_message₁ (M₁ M₂ n : ℕ) [NeZero M₁] [NeZero M₂] :
    (codingLaw M₁ M₂ n).map (message₁ (M₂ := M₂) (n := n)) = uniformMessageLaw M₁ := by
  unfold message₁ codingLaw
  change Measure.map ((Prod.fst : Fin M₁ × Fin M₂ → Fin M₁) ∘
    (Prod.fst : CodingExperiment M₁ M₂ n → Fin M₁ × Fin M₂))
    (((uniformMessageLaw M₁).prod (uniformMessageLaw M₂)).prod
      ((stdGaussian (GaussianZ.FiniteCode.Block n)).prod
        (stdGaussian (GaussianZ.FiniteCode.Block n)))) = uniformMessageLaw M₁
  rw [← Measure.map_map measurable_fst measurable_fst]
  simp

lemma map_message₂ (M₁ M₂ n : ℕ) [NeZero M₁] [NeZero M₂] :
    (codingLaw M₁ M₂ n).map (message₂ (M₁ := M₁) (n := n)) = uniformMessageLaw M₂ := by
  unfold message₂ codingLaw
  change Measure.map ((Prod.snd : Fin M₁ × Fin M₂ → Fin M₂) ∘
    (Prod.fst : CodingExperiment M₁ M₂ n → Fin M₁ × Fin M₂))
    (((uniformMessageLaw M₁).prod (uniformMessageLaw M₂)).prod
      ((stdGaussian (GaussianZ.FiniteCode.Block n)).prod
        (stdGaussian (GaussianZ.FiniteCode.Block n)))) = uniformMessageLaw M₂
  rw [← Measure.map_map measurable_snd measurable_fst]
  simp

lemma map_noise₁ (M₁ M₂ n : ℕ) [NeZero M₁] [NeZero M₂] :
    (codingLaw M₁ M₂ n).map (noise₁ (M₁ := M₁) (M₂ := M₂)) =
      stdGaussian (GaussianZ.FiniteCode.Block n) := by
  unfold noise₁ codingLaw
  change Measure.map ((Prod.fst : GaussianZ.FiniteCode.Block n ×
      GaussianZ.FiniteCode.Block n → GaussianZ.FiniteCode.Block n) ∘
    (Prod.snd : CodingExperiment M₁ M₂ n → GaussianZ.FiniteCode.Block n ×
      GaussianZ.FiniteCode.Block n))
    (((uniformMessageLaw M₁).prod (uniformMessageLaw M₂)).prod
      ((stdGaussian (GaussianZ.FiniteCode.Block n)).prod
        (stdGaussian (GaussianZ.FiniteCode.Block n)))) = _
  rw [← Measure.map_map measurable_fst measurable_snd]
  simp

lemma map_noise₂ (M₁ M₂ n : ℕ) [NeZero M₁] [NeZero M₂] :
    (codingLaw M₁ M₂ n).map (noise₂ (M₁ := M₁) (M₂ := M₂)) =
      stdGaussian (GaussianZ.FiniteCode.Block n) := by
  unfold noise₂ codingLaw
  change Measure.map ((Prod.snd : GaussianZ.FiniteCode.Block n ×
      GaussianZ.FiniteCode.Block n → GaussianZ.FiniteCode.Block n) ∘
    (Prod.snd : CodingExperiment M₁ M₂ n → GaussianZ.FiniteCode.Block n ×
      GaussianZ.FiniteCode.Block n))
    (((uniformMessageLaw M₁).prod (uniformMessageLaw M₂)).prod
      ((stdGaussian (GaussianZ.FiniteCode.Block n)).prod
        (stdGaussian (GaussianZ.FiniteCode.Block n)))) = _
  rw [← Measure.map_map measurable_snd measurable_snd]
  simp

/-- Independence on a left factor survives adjoining an independent experiment. -/
lemma indepFun_lift_left {Ω₁ Ω₂ A B : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Ω₁ → A) (g : Ω₁ → B) (hf : Measurable f) (hg : Measurable g)
    (hfg : IndepFun f g μ) :
    IndepFun (fun ω ↦ f ω.1) (fun ω ↦ g ω.1) (μ.prod ν) := by
  have hc : IndepFun (fun _ : Ω₂ ↦ ()) (fun _ : Ω₂ ↦ ()) ν :=
    indepFun_const_left () (fun _ : Ω₂ ↦ ())
  exact GaussianZ.FiniteCode.TimeSharing.indepFun_prod_experiment_comp μ ν f g
    (fun _ ↦ ()) (fun _ ↦ ()) hf hg measurable_const measurable_const hfg hc
    Prod.fst Prod.fst measurable_fst measurable_fst

/-- Independence on a right factor survives adjoining an independent experiment. -/
lemma indepFun_lift_right {Ω₁ Ω₂ A B : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Ω₂ → A) (g : Ω₂ → B) (hf : Measurable f) (hg : Measurable g)
    (hfg : IndepFun f g ν) :
    IndepFun (fun ω ↦ f ω.2) (fun ω ↦ g ω.2) (μ.prod ν) := by
  have hc : IndepFun (fun _ : Ω₁ ↦ ()) (fun _ : Ω₁ ↦ ()) μ :=
    indepFun_const_left () (fun _ : Ω₁ ↦ ())
  exact GaussianZ.FiniteCode.TimeSharing.indepFun_prod_experiment_comp μ ν
    (fun _ ↦ ()) (fun _ ↦ ()) f g measurable_const measurable_const hf hg hc hfg
    Prod.snd Prod.snd measurable_snd measurable_snd

/-- Joint superposed codeword indexed by the public finite product-message equivalence. -/
def superposedCodeword {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂] (a : ℝ)
    (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block n) (w : Fin (M₁ * M₂)) :
    GaussianZ.FiniteCode.Block n :=
  let u := finProdFinEquiv.symm w
  a • c₁ u.1 + c₂ u.2

/-- Receiver 2 jointly decodes the superposed cloud and returns only its own message. -/
noncomputable def jointSecondDecoder {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂] (a : ℝ)
    (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block n) :
    GaussianZ.FiniteCode.Block n → Fin M₂ := fun y ↦
      (finProdFinEquiv.symm (nearestDecoder (superposedCodeword a c₁ c₂) y)).2

lemma measurable_jointSecondDecoder {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂] (a : ℝ)
    (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block n) :
    Measurable (jointSecondDecoder a c₁ c₂) := by
  exact measurable_snd.comp ((measurable_of_finite _).comp
    (measurable_nearestDecoder (superposedCodeword a c₁ c₂)))

def senderSource₁ {M₁ M₂ n : ℕ} : CodingExperiment M₁ M₂ n → Fin M₁ × Unit :=
  fun ω ↦ (message₁ ω, ())
def senderSource₂ {M₁ M₂ n : ℕ} : CodingExperiment M₁ M₂ n → Fin M₂ × Unit :=
  fun ω ↦ (message₂ ω, ())

/-- Receiver 1's actual output. -/
def receiverOutput₁ {M₁ M₂ n : ℕ} (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n) :
    CodingExperiment M₁ M₂ n → GaussianZ.FiniteCode.Block n :=
  fun ω ↦ c₁ (message₁ ω) + noise₁ ω

/-- Receiver 2's original, unsubtracted Gaussian-Z output. -/
def receiverOutput₂ {M₁ M₂ n : ℕ} (a : ℝ)
    (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block n) :
    CodingExperiment M₁ M₂ n → GaussianZ.FiniteCode.Block n :=
  fun ω ↦ a • c₁ (message₁ ω) + c₂ (message₂ ω) + noise₂ ω

lemma independent_messages_raw (M₁ M₂ n : ℕ) [NeZero M₁] [NeZero M₂] :
    IndepFun (message₁ (M₂ := M₂) (n := n)) (message₂ (M₁ := M₁) (n := n))
      (codingLaw M₁ M₂ n) := by
  unfold message₁ message₂ codingLaw
  have hm : IndepFun (fun u : Fin M₁ × Fin M₂ ↦ u.1) (fun u ↦ u.2)
      ((uniformMessageLaw M₁).prod (uniformMessageLaw M₂)) :=
    indepFun_prod measurable_id measurable_id
  exact indepFun_lift_left ((uniformMessageLaw M₁).prod (uniformMessageLaw M₂))
      ((stdGaussian (GaussianZ.FiniteCode.Block n)).prod
        (stdGaussian (GaussianZ.FiniteCode.Block n)))
      (fun u : Fin M₁ × Fin M₂ ↦ u.1) (fun u ↦ u.2) measurable_fst measurable_snd hm

lemma independent_senders_raw (M₁ M₂ n : ℕ) [NeZero M₁] [NeZero M₂] :
    IndepFun (senderSource₁ (M₁ := M₁) (M₂ := M₂) (n := n)) senderSource₂
      (codingLaw M₁ M₂ n) := by
  exact (independent_messages_raw M₁ M₂ n).comp
    (φ := fun w ↦ (w, ())) (ψ := fun w ↦ (w, ()))
    (measurable_of_finite _) (measurable_of_finite _)

lemma independent_senders_noises_raw (M₁ M₂ n : ℕ) [NeZero M₁] [NeZero M₂] :
    IndepFun (fun ω : CodingExperiment M₁ M₂ n ↦ (senderSource₁ ω, senderSource₂ ω))
      (fun ω ↦ (noise₁ ω, noise₂ ω)) (codingLaw M₁ M₂ n) := by
  have hsrc : Measurable (fun u : Fin M₁ × Fin M₂ ↦ ((u.1, ()), (u.2, ()))) :=
    (measurable_fst.prodMk measurable_const).prodMk
      (measurable_snd.prodMk measurable_const)
  have h := indepFun_prod (μ := (uniformMessageLaw M₁).prod (uniformMessageLaw M₂))
    (ν := (stdGaussian (GaussianZ.FiniteCode.Block n)).prod
      (stdGaussian (GaussianZ.FiniteCode.Block n)))
    (X := fun u : Fin M₁ × Fin M₂ ↦ ((u.1, ()), (u.2, ())))
    (Y := fun z : GaussianZ.FiniteCode.Block n × GaussianZ.FiniteCode.Block n ↦ z)
    hsrc measurable_id
  · simpa only [senderSource₁, senderSource₂, message₁, message₂,
      noise₁, noise₂, codingLaw] using h

lemma independent_noises_raw (M₁ M₂ n : ℕ) [NeZero M₁] [NeZero M₂] :
    IndepFun (noise₁ (M₁ := M₁) (M₂ := M₂)) (noise₂ (M₁ := M₁) (M₂ := M₂))
      (codingLaw M₁ M₂ n) := by
  unfold noise₁ noise₂ codingLaw
  have hz : IndepFun (fun z : GaussianZ.FiniteCode.Block n ×
      GaussianZ.FiniteCode.Block n ↦ z.1) (fun z ↦ z.2)
      ((stdGaussian (GaussianZ.FiniteCode.Block n)).prod
        (stdGaussian (GaussianZ.FiniteCode.Block n))) :=
    indepFun_prod measurable_id measurable_id
  exact indepFun_lift_right ((uniformMessageLaw M₁).prod (uniformMessageLaw M₂))
      ((stdGaussian (GaussianZ.FiniteCode.Block n)).prod
        (stdGaussian (GaussianZ.FiniteCode.Block n)))
      (fun z : GaussianZ.FiniteCode.Block n × GaussianZ.FiniteCode.Block n ↦ z.1)
      (fun z ↦ z.2) measurable_fst measurable_snd hz

def input₁ {M₁ M₂ n : ℕ} (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n) :
    CodingExperiment M₁ M₂ n → GaussianZ.FiniteCode.Block n :=
  fun ω ↦ c₁ (message₁ ω)

def input₂ {M₁ M₂ n : ℕ} (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block n) :
    CodingExperiment M₁ M₂ n → GaussianZ.FiniteCode.Block n :=
  fun ω ↦ c₂ (message₂ ω)

lemma independent_senderInput₁_noise₁ {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂]
    (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n) :
    IndepFun (fun ω : CodingExperiment M₁ M₂ n ↦ (message₁ ω, c₁ (message₁ ω)))
      (noise₁ (M₁ := M₁) (M₂ := M₂)) (codingLaw M₁ M₂ n) := by
  unfold message₁ noise₁ codingLaw
  exact indepFun_prod (X := fun u : Fin M₁ × Fin M₂ ↦ (u.1, c₁ u.1))
    (Y := fun z : GaussianZ.FiniteCode.Block n × GaussianZ.FiniteCode.Block n ↦ z.1)
    (measurable_of_finite _) measurable_fst

lemma independent_inputs_noise₂ {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂]
    (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block n) :
    IndepFun (fun ω : CodingExperiment M₁ M₂ n ↦ (input₁ c₁ ω, input₂ c₂ ω)) noise₂
      (codingLaw M₁ M₂ n) := by
  unfold input₁ input₂ message₁ message₂ noise₂ codingLaw
  exact indepFun_prod (X := fun u : Fin M₁ × Fin M₂ ↦ (c₁ u.1, c₂ u.2))
    (Y := fun z : GaussianZ.FiniteCode.Block n × GaussianZ.FiniteCode.Block n ↦ z.2)
    (measurable_of_finite _) measurable_snd

/-- Sender 2 is independent of its total disturbance `a X₁ + Z₂`; the
cross-sender term is not silently dropped or assumed independent. -/
lemma independent_senderInput₂_effectiveNoise {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂]
    (a : ℝ) (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block n) :
    IndepFun (fun ω : CodingExperiment M₁ M₂ n ↦ (message₂ ω, c₂ (message₂ ω)))
      (fun ω ↦ a • c₁ (message₁ ω) + noise₂ ω) (codingLaw M₁ M₂ n) := by
  have hmsg : IndepFun (fun u : Fin M₁ × Fin M₂ ↦ (u.2, c₂ u.2))
      (fun u ↦ u.1) ((uniformMessageLaw M₁).prod (uniformMessageLaw M₂)) := by
    have h := (indepFun_prod (μ := uniformMessageLaw M₁) (ν := uniformMessageLaw M₂)
      (X := fun w : Fin M₁ ↦ w) (Y := fun w : Fin M₂ ↦ w) measurable_id measurable_id).symm
    exact h.comp (φ := fun w : Fin M₂ ↦ (w, c₂ w)) (ψ := fun w : Fin M₁ ↦ w)
      (measurable_of_finite _) measurable_id
  have hc : IndepFun (fun _ : GaussianZ.FiniteCode.Block n ×
      GaussianZ.FiniteCode.Block n ↦ ())
      (fun z : GaussianZ.FiniteCode.Block n × GaussianZ.FiniteCode.Block n ↦ z.2)
      ((stdGaussian (GaussianZ.FiniteCode.Block n)).prod
        (stdGaussian (GaussianZ.FiniteCode.Block n))) :=
    indepFun_const_left () (fun z : GaussianZ.FiniteCode.Block n ×
      GaussianZ.FiniteCode.Block n ↦ z.2)
  have hψ : Measurable (fun p : Fin M₁ × GaussianZ.FiniteCode.Block n ↦
      a • c₁ p.1 + p.2) :=
    ((measurable_const_smul a).comp ((measurable_of_finite c₁).comp measurable_fst)).add
      measurable_snd
  exact GaussianZ.FiniteCode.TimeSharing.indepFun_prod_experiment_comp
    ((uniformMessageLaw M₁).prod (uniformMessageLaw M₂))
    ((stdGaussian (GaussianZ.FiniteCode.Block n)).prod
      (stdGaussian (GaussianZ.FiniteCode.Block n)))
    (fun u : Fin M₁ × Fin M₂ ↦ (u.2, c₂ u.2)) (fun u ↦ u.1)
    (fun _ ↦ ()) (fun z : GaussianZ.FiniteCode.Block n ×
      GaussianZ.FiniteCode.Block n ↦ z.2)
    (measurable_of_finite _) (measurable_of_finite _) measurable_const measurable_snd
    hmsg hc Prod.fst (fun p : Fin M₁ × GaussianZ.FiniteCode.Block n ↦
      a • c₁ p.1 + p.2) measurable_fst hψ

lemma integrable_input₁ {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂]
    (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n) :
    Integrable (fun ω : CodingExperiment M₁ M₂ n ↦ ‖input₁ c₁ ω‖ ^ 2)
      (codingLaw M₁ M₂ n) := by
  have hm : Measurable (fun ω : CodingExperiment M₁ M₂ n ↦ ‖input₁ c₁ ω‖ ^ 2) :=
    ((measurable_of_finite c₁).comp (measurable_fst.comp measurable_fst)).norm.pow
      measurable_const
  apply Integrable.of_bound hm.aestronglyMeasurable (∑ w : Fin M₁, ‖c₁ w‖ ^ 2)
  filter_upwards [] with ω
  rw [Real.norm_of_nonneg (sq_nonneg ‖input₁ c₁ ω‖)]
  change ‖c₁ (message₁ ω)‖ ^ 2 ≤ _
  exact Finset.single_le_sum (fun w _ ↦ sq_nonneg ‖c₁ w‖) (Finset.mem_univ (message₁ ω))

lemma integrable_input₂ {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂]
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block n) :
    Integrable (fun ω : CodingExperiment M₁ M₂ n ↦ ‖input₂ c₂ ω‖ ^ 2)
      (codingLaw M₁ M₂ n) := by
  have hm : Measurable (fun ω : CodingExperiment M₁ M₂ n ↦ ‖input₂ c₂ ω‖ ^ 2) :=
    ((measurable_of_finite c₂).comp (measurable_snd.comp measurable_fst)).norm.pow
      measurable_const
  apply Integrable.of_bound hm.aestronglyMeasurable (∑ w : Fin M₂, ‖c₂ w‖ ^ 2)
  filter_upwards [] with ω
  rw [Real.norm_of_nonneg (sq_nonneg ‖input₂ c₂ ω‖)]
  change ‖c₂ (message₂ ω)‖ ^ 2 ≤ _
  exact Finset.single_le_sum (fun w _ ↦ sq_nonneg ‖c₂ w‖) (Finset.mem_univ (message₂ ω))

lemma markov_sender₁ {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂]
    (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n) :
    (fun ω : CodingExperiment M₁ M₂ n ↦ message₁ ω) ⟂ᵢ[
      (fun ω ↦ c₁ (message₁ ω)),
      ((measurable_of_finite c₁).comp (measurable_fst.comp measurable_fst));
      codingLaw M₁ M₂ n] receiverOutput₁ c₁ := by
  let u : CodingExperiment M₁ M₂ n → Fin M₁ × GaussianZ.FiniteCode.Block n :=
    fun ω ↦ (message₁ ω, c₁ (message₁ ω))
  have hu : Measurable u := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_of_finite c₁).comp (measurable_fst.comp measurable_fst))
  have hn : Measurable (noise₁ (M₁ := M₁) (M₂ := M₂) (n := n)) := by
    exact measurable_fst.comp measurable_snd
  have hm := condIndepFun_of_indepFun_sender_noise (codingLaw M₁ M₂ n) u
    Prod.snd Prod.fst noise₁ (fun p : GaussianZ.FiniteCode.Block n ×
      GaussianZ.FiniteCode.Block n ↦ p.1 + p.2)
    hu measurable_snd measurable_fst hn measurable_add (independent_senderInput₁_noise₁ c₁)
  exact hm

lemma markov_sender₂ {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂] (a : ℝ)
    (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block n) :
    (fun ω : CodingExperiment M₁ M₂ n ↦ message₂ ω) ⟂ᵢ[
      (fun ω ↦ c₂ (message₂ ω)),
      ((measurable_of_finite c₂).comp (measurable_snd.comp measurable_fst));
      codingLaw M₁ M₂ n] receiverOutput₂ a c₁ c₂ := by
  let u : CodingExperiment M₁ M₂ n → Fin M₂ × GaussianZ.FiniteCode.Block n :=
    fun ω ↦ (message₂ ω, c₂ (message₂ ω))
  have hu : Measurable u := (measurable_snd.comp measurable_fst).prodMk
    ((measurable_of_finite c₂).comp (measurable_snd.comp measurable_fst))
  have hn : Measurable (fun ω : CodingExperiment M₁ M₂ n ↦
      a • c₁ (message₁ ω) + noise₂ ω) := by
    exact (((measurable_const_smul a).comp ((measurable_of_finite c₁).comp
      (measurable_fst.comp measurable_fst))).add (measurable_snd.comp measurable_snd))
  have hm := condIndepFun_of_indepFun_sender_noise (codingLaw M₁ M₂ n) u
    Prod.snd Prod.fst (fun ω ↦ a • c₁ (message₁ ω) + noise₂ ω)
    (fun p : GaussianZ.FiniteCode.Block n × GaussianZ.FiniteCode.Block n ↦ p.1 + p.2)
    hu measurable_snd measurable_fst hn measurable_add
    (independent_senderInput₂_effectiveNoise a c₁ c₂)
  have hY : (fun ω : CodingExperiment M₁ M₂ n ↦
      c₂ (message₂ ω) + (a • c₁ (message₁ ω) + noise₂ ω)) = receiverOutput₂ a c₁ c₂ := by
    funext ω
    simp only [receiverOutput₂]
    abel
  rw [← hY]
  exact hm

lemma information₁_ne_top {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂]
    (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n) :
    mutualInformation (codingLaw M₁ M₂ n) (input₁ c₁) (receiverOutput₁ c₁) ≠ ∞ := by
  apply GaussianZ.BlockGaussian.rawAWGN_mi_ne_top_of_add_ae
    (codingLaw M₁ M₂ n) (input₁ c₁) noise₁ (receiverOutput₁ c₁)
    ((measurable_of_finite c₁).comp (measurable_fst.comp measurable_fst))
    (measurable_fst.comp measurable_snd)
    ((measurable_of_finite c₁).comp (measurable_fst.comp measurable_fst) |>.add
      (measurable_fst.comp measurable_snd))
  · exact (independent_senderInput₁_noise₁ c₁).comp measurable_snd measurable_id
  · exact map_noise₁ M₁ M₂ n
  · exact Filter.Eventually.of_forall fun ω ↦ rfl
  · exact (integrable_input₁ c₁).div_const 2

lemma information₂_ne_top {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂] (a : ℝ)
    (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block n) :
    mutualInformation (codingLaw M₁ M₂ n) (input₂ c₂) (receiverOutput₂ a c₁ c₂) ≠ ∞ := by
  exact GaussianZ.OriginalInformation.originalInformation₂_ne_top_of_raw
    (codingLaw M₁ M₂ n) a (input₁ c₁) (input₂ c₂) noise₂ (receiverOutput₂ a c₁ c₂)
    ((measurable_of_finite c₁).comp (measurable_fst.comp measurable_fst))
    ((measurable_of_finite c₂).comp (measurable_snd.comp measurable_fst))
    (measurable_snd.comp measurable_snd)
    (((measurable_const_smul a).comp ((measurable_of_finite c₁).comp
      (measurable_fst.comp measurable_fst))).add
      ((measurable_of_finite c₂).comp (measurable_snd.comp measurable_fst)) |>.add
      (measurable_snd.comp measurable_snd))
    (independent_inputs_noise₂ c₁ c₂) (map_noise₂ M₁ M₂ n)
    (Filter.Eventually.of_forall fun ω ↦ rfl) (integrable_input₁ c₁) (integrable_input₂ c₂)

/-- A finite Gaussian-superposition code in the public operational model.
This definition does not assert that its message error is small. -/
noncomputable def superpositionCode {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂]
    (a : ℝ) (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block n) : FiniteTwoUserBlockCode n where
  M₁ := M₁
  M₂ := M₂
  Ω := CodingExperiment M₁ M₂ n
  law := codingLaw M₁ M₂ n
  R₁ := Unit
  R₂ := Unit
  source₁ := senderSource₁
  source₂ := senderSource₂
  source₁_measurable := (measurable_fst.comp measurable_fst).prodMk measurable_const
  source₂_measurable := (measurable_snd.comp measurable_fst).prodMk measurable_const
  encoder₁ := fun q ↦ c₁ q.1
  encoder₂ := fun q ↦ c₂ q.1
  encoder₁_measurable := (measurable_of_finite c₁).comp measurable_fst
  encoder₂_measurable := (measurable_of_finite c₂).comp measurable_fst
  Y₁ := receiverOutput₁ c₁
  Y₂ := receiverOutput₂ a c₁ c₂
  Y₁_measurable := ((measurable_of_finite c₁).comp
    (measurable_fst.comp measurable_fst)).add (measurable_fst.comp measurable_snd)
  Y₂_measurable := (((measurable_const_smul a).comp ((measurable_of_finite c₁).comp
    (measurable_fst.comp measurable_fst))).add
    ((measurable_of_finite c₂).comp (measurable_snd.comp measurable_fst))).add
    (measurable_snd.comp measurable_snd)
  decoder₁ := nearestDecoder c₁
  decoder₂ := jointSecondDecoder a c₁ c₂
  decoder₁_measurable := measurable_nearestDecoder c₁
  decoder₂_measurable := measurable_jointSecondDecoder a c₁ c₂
  uniform₁ := map_message₁ M₁ M₂ n
  uniform₂ := map_message₂ M₁ M₂ n
  independent_senders := independent_senders_raw M₁ M₂ n
  integrable_X₁ := integrable_input₁ c₁
  integrable_X₂ := integrable_input₂ c₂
  markov₁ := markov_sender₁ c₁
  markov₂ := markov_sender₂ a c₁ c₂
  information₁_finite := information₁_ne_top c₁
  information₂_finite := information₂_ne_top a c₁ c₂

/-- The same code with its two independent standard-Gaussian noise realizations
and the original channel equations. -/
noncomputable def superpositionPhysicalCode {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂]
    (a : ℝ) (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block n) :
    GaussianZPhysicalCode (superpositionCode a c₁ c₂) a where
  Z₁ := noise₁
  Z₂ := noise₂
  Z₁_measurable := measurable_fst.comp measurable_snd
  Z₂_measurable := measurable_snd.comp measurable_snd
  noise₁_law := map_noise₁ M₁ M₂ n
  noise₂_law := map_noise₂ M₁ M₂ n
  independent_senders_noises := independent_senders_noises_raw M₁ M₂ n
  independent_noises := independent_noises_raw M₁ M₂ n
  channel₁ := Filter.Eventually.of_forall fun ω ↦ rfl
  channel₂ := Filter.Eventually.of_forall fun ω ↦ rfl

/-- Codeword-wise energy bounds imply the public *expected total-block* power
constraints.  The conclusion is not a pathwise or arbitrary-fiber constraint. -/
lemma superpositionCode_powerConstrained_of_energy_bounds
    {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂] {P₁ P₂ : ℝ}
    (a : ℝ) (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block n)
    (h₁ : ∀ w, ‖c₁ w‖ ^ 2 ≤ (n : ℝ) * P₁)
    (h₂ : ∀ w, ‖c₂ w‖ ^ 2 ≤ (n : ℝ) * P₂) :
    (superpositionCode a c₁ c₂).PowerConstrained P₁ P₂ := by
  constructor
  · change (∫ ω : CodingExperiment M₁ M₂ n, ‖input₁ c₁ ω‖ ^ 2 ∂codingLaw M₁ M₂ n) ≤ _
    calc
      (∫ ω : CodingExperiment M₁ M₂ n, ‖input₁ c₁ ω‖ ^ 2 ∂codingLaw M₁ M₂ n)
          ≤ ∫ _ : CodingExperiment M₁ M₂ n, (n : ℝ) * P₁ ∂codingLaw M₁ M₂ n :=
        integral_mono (integrable_input₁ c₁) (integrable_const _) (fun ω ↦ h₁ (message₁ ω))
      _ = (n : ℝ) * P₁ := by simp
  · change (∫ ω : CodingExperiment M₁ M₂ n, ‖input₂ c₂ ω‖ ^ 2 ∂codingLaw M₁ M₂ n) ≤ _
    calc
      (∫ ω : CodingExperiment M₁ M₂ n, ‖input₂ c₂ ω‖ ^ 2 ∂codingLaw M₁ M₂ n)
          ≤ ∫ _ : CodingExperiment M₁ M₂ n, (n : ℝ) * P₂ ∂codingLaw M₁ M₂ n :=
        integral_mono (integrable_input₂ c₂) (integrable_const _) (fun ω ↦ h₂ (message₂ ω))
      _ = (n : ℝ) * P₂ := by simp

end
end GaussianZ.PositiveRateBase
