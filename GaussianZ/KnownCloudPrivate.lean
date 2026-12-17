import LayeredAssembly

/-!
# Receiver 1: the exact known-cloud private AWGN experiment
-/

namespace GaussianZ.LayeredAchievability.ReceiverOneAWGN

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.FiniteCode.TimeSharing
open GaussianZ.PositiveRateBase
open GaussianZ.LayeredAchievability

/-- Install the explicit measurable nearest-codeword private decoder. -/
noncomputable def nearestPrivateDecoders {Mc Mp M₂ n : ℕ} [NeZero Mp]
    (D : LayeredDecoders Mc Mp M₂ n) (v : Fin Mp → Block n) :
    LayeredDecoders Mc Mp M₂ n :=
  { D with
    private₁ := nearestDecoder v
    private₁_measurable := measurable_nearestDecoder v }

@[simp] lemma nearestPrivateDecoders_cloud₁ {Mc Mp M₂ n : ℕ} [NeZero Mp]
    (D : LayeredDecoders Mc Mp M₂ n) (v : Fin Mp → Block n) :
    (nearestPrivateDecoders D v).cloud₁ = D.cloud₁ := rfl

@[simp] lemma nearestPrivateDecoders_private₁ {Mc Mp M₂ n : ℕ} [NeZero Mp]
    (D : LayeredDecoders Mc Mp M₂ n) (v : Fin Mp → Block n) :
    (nearestPrivateDecoders D v).private₁ = nearestDecoder v := rfl

lemma measurable_cloudMessage' {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] :
    Measurable (cloudMessage (Mc := Mc) (Mp := Mp) (M₂ := M₂) (n := n)) := by
  exact (measurable_of_finite (cloudIndex (Mc := Mc) (Mp := Mp))).comp
    (measurable_fst.comp measurable_fst)

lemma measurable_privateMessage' {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] :
    Measurable (privateMessage (Mc := Mc) (Mp := Mp) (M₂ := M₂) (n := n)) := by
  exact (measurable_of_finite (privateIndex (Mc := Mc) (Mp := Mp))).comp
    (measurable_fst.comp measurable_fst)

lemma map_symm_uniformMessageLaw' {Mc Mp : ℕ} [NeZero Mc] [NeZero Mp] :
    Measure.map finProdFinEquiv.symm (uniformMessageLaw (Mc * Mp)) =
      (uniformMessageLaw Mc).prod (uniformMessageLaw Mp) := by
  rw [← map_finProdFinEquiv_uniformMessageLaw]
  rw [Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  simp

lemma map_cloud_private' {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] [NeZero M₂] :
    (codingLaw (Mc * Mp) M₂ n).map
        (fun ω ↦ (cloudMessage ω, privateMessage ω)) =
      (uniformMessageLaw Mc).prod (uniformMessageLaw Mp) := by
  have hcomp : (fun ω : CodingExperiment (Mc * Mp) M₂ n ↦
      (cloudMessage ω, privateMessage ω)) = finProdFinEquiv.symm ∘ message₁ := rfl
  rw [hcomp]
  calc
    (codingLaw (Mc * Mp) M₂ n).map (finProdFinEquiv.symm ∘ message₁) =
        ((codingLaw (Mc * Mp) M₂ n).map message₁).map finProdFinEquiv.symm := by
      exact (Measure.map_map (μ := codingLaw (Mc * Mp) M₂ n)
        (g := finProdFinEquiv.symm) (f := message₁)
        (measurable_of_finite _) (measurable_fst.comp measurable_fst)).symm
    _ = (uniformMessageLaw Mc).prod (uniformMessageLaw Mp) := by
      rw [map_message₁, map_symm_uniformMessageLaw']

lemma map_privateMessage' {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] [NeZero M₂] :
    (codingLaw (Mc * Mp) M₂ n).map privateMessage = uniformMessageLaw Mp := by
  have hcomp : (privateMessage (Mc := Mc) (Mp := Mp) (M₂ := M₂) (n := n)) =
      Prod.snd ∘ (fun ω ↦ (cloudMessage ω, privateMessage ω)) := rfl
  rw [hcomp]
  calc
    (codingLaw (Mc * Mp) M₂ n).map
        (Prod.snd ∘ (fun ω ↦ (cloudMessage ω, privateMessage ω))) =
        ((codingLaw (Mc * Mp) M₂ n).map
          (fun ω ↦ (cloudMessage ω, privateMessage ω))).map Prod.snd := by
      exact (Measure.map_map (μ := codingLaw (Mc * Mp) M₂ n)
        (g := Prod.snd) (f := fun ω ↦ (cloudMessage ω, privateMessage ω)) measurable_snd
        (measurable_cloudMessage'.prodMk measurable_privateMessage')).symm
    _ = uniformMessageLaw Mp := by
      rw [map_cloud_private' (Mc := Mc) (Mp := Mp) (M₂ := M₂) (n := n)]
      simpa using (Measure.map_snd_prod
        (μ := uniformMessageLaw Mc) (ν := uniformMessageLaw Mp))

/-- Private message and receiver-one noise have the exact product law. -/
lemma map_privateMessageNoise₁ {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂] :
    (codingLaw (Mc * Mp) M₂ n).map (fun ω ↦ (privateMessage ω, noise₁ ω)) =
      (uniformMessageLaw Mp).prod (stdGaussian (Block n)) := by
  let pm : CodingExperiment (Mc * Mp) M₂ n → Fin Mp := privateMessage
  let z : CodingExperiment (Mc * Mp) M₂ n → Block n := noise₁
  have hpm : Measurable pm := measurable_privateMessage'
  have hz : Measurable z := measurable_fst.comp measurable_snd
  have hind : IndepFun pm z (codingLaw (Mc * Mp) M₂ n) := by
    exact (independent_senders_noises_raw (Mc * Mp) M₂ n).comp
      (φ := fun p : (Fin (Mc * Mp) × Unit) × (Fin M₂ × Unit) ↦ privateIndex p.1.1)
      (ψ := fun z : Block n × Block n ↦ z.1) (measurable_of_finite _) measurable_fst
  apply (indepFun_iff_map_prod_eq_prod_map_map hpm.aemeasurable hz.aemeasurable).1 at hind
  simpa only [pm, z, map_privateMessage', map_noise₁] using hind

/-- Private decoding error after revelation and subtraction of the true cloud. -/
def knownCloudPrivateError {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂] (v : Fin Mp → Block n) :
    Set (CodingExperiment (Mc * Mp) M₂ n) :=
  {ω | nearestDecoder v (v (privateMessage ω) + noise₁ ω) ≠ privateMessage ω}

lemma subtract_true_cloud {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (ω : CodingExperiment (Mc * Mp) M₂ n) :
    receiverOutput₁ (layeredCodeword u v) ω - u (cloudMessage ω) =
      v (privateMessage ω) + noise₁ ω := by
  simp only [receiverOutput₁, layeredCodeword, cloudMessage, privateMessage]
  abel

/-- The known-cloud private error is exactly the actual uniform-private-message
and independent standard-Gaussian noise average error. -/
lemma knownCloudPrivateError_eq_averageError {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂] (v : Fin Mp → Block n) :
    (codingLaw (Mc * Mp) M₂ n).real (knownCloudPrivateError v) =
      averageError v (nearestDecoder v) := by
  let Q : CodingExperiment (Mc * Mp) M₂ n → Fin Mp × Block n :=
    fun ω ↦ (privateMessage ω, noise₁ ω)
  let S : Set (Fin Mp × Block n) :=
    {p | nearestDecoder v (v p.1 + p.2) ≠ p.1}
  have hQ : Measurable Q := measurable_privateMessage'.prodMk
    (measurable_fst.comp measurable_snd)
  have hS : MeasurableSet S := measurableSet_averageError v (nearestDecoder v)
    (measurable_nearestDecoder v)
  have hset : knownCloudPrivateError v = Q ⁻¹' S := rfl
  rw [hset]
  change (codingLaw (Mc * Mp) M₂ n).real (Q ⁻¹' S) =
    ((uniformMessageLaw Mp).prod (stdGaussian (Block n))).real S
  rw [measureReal_def, measureReal_def, ← Measure.map_apply hQ hS,
    map_privateMessageNoise₁]

lemma knownCloudPrivateError_le_firstPairwiseBound {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂] (v : Fin Mp → Block n) :
    (codingLaw (Mc * Mp) M₂ n).real (knownCloudPrivateError v) ≤
      firstPairwiseBound v := by
  rw [knownCloudPrivateError_eq_averageError]
  exact averageError_nearestDecoder_le v

/-- Receiver-one error stopping: cloud failure, or private AWGN failure after
correct cloud recovery. -/
lemma layered_error₁_le_cloud_add_knownPrivate {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (c₂ : Fin M₂ → Block n) (D : LayeredDecoders Mc Mp M₂ n) :
    (layeredSuperpositionCode a u v c₂ (nearestPrivateDecoders D v)).error₁ ≤
      (codingLaw (Mc * Mp) M₂ n).real (receiverOneCloudError D u v) +
        (codingLaw (Mc * Mp) M₂ n).real (knownCloudPrivateError v) := by
  apply (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro ω hω
  by_cases hc : D.cloud₁ (receiverOutput₁ (layeredCodeword u v) ω) = cloudMessage ω
  · right
    change nearestDecoder v (v (privateMessage ω) + noise₁ ω) ≠ privateMessage ω
    intro hp
    apply hω
    simp only [layeredSuperpositionCode, superpositionCode, firstLayeredDecoder,
      nearestPrivateDecoders_private₁, nearestPrivateDecoders_cloud₁, Y₁, W₁]
    change finProdFinEquiv (D.cloud₁ (receiverOutput₁ (layeredCodeword u v) ω),
      nearestDecoder v (receiverOutput₁ (layeredCodeword u v) ω -
        u (D.cloud₁ (receiverOutput₁ (layeredCodeword u v) ω)))) = message₁ ω
    rw [hc]
    have hres := subtract_true_cloud (Mc := Mc) (Mp := Mp) (M₂ := M₂) (n := n) u v
      (show CodingExperiment (Mc * Mp) M₂ n from ω)
    rw [hres, hp]
    exact finProdFinEquiv.apply_symm_apply (message₁ ω)
  · exact Or.inl hc

set_option maxHeartbeats 800000 in
lemma layered_error₁_le_cloud_add_firstPairwiseBound {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (c₂ : Fin M₂ → Block n) (D : LayeredDecoders Mc Mp M₂ n) :
    (layeredSuperpositionCode a u v c₂ (nearestPrivateDecoders D v)).error₁ ≤
      (codingLaw (Mc * Mp) M₂ n).real (receiverOneCloudError D u v) +
        firstPairwiseBound v :=
  (layered_error₁_le_cloud_add_knownPrivate a u v c₂ D).trans
    (add_le_add le_rfl (knownCloudPrivateError_le_firstPairwiseBound v))

/-- If genuine cloud errors and the selected private packing majorants vanish,
then the actual public receiver-one errors vanish. -/
lemma layered_error₁_tendsto {Mc Mp M₂ : ℕ → ℕ}
    [∀ n, NeZero (Mc n)] [∀ n, NeZero (Mp n)] [∀ n, NeZero (M₂ n)]
    (a : ℝ) (u : ∀ n, Fin (Mc n) → Block n) (v : ∀ n, Fin (Mp n) → Block n)
    (c₂ : ∀ n, Fin (M₂ n) → Block n)
    (D : ∀ n, LayeredDecoders (Mc n) (Mp n) (M₂ n) n)
    (hcloud : Tendsto (fun n ↦ (codingLaw (Mc n * Mp n) (M₂ n) n).real
      (receiverOneCloudError (D n) (u n) (v n))) atTop (nhds 0))
    (hprivate : Tendsto (fun n ↦ firstPairwiseBound (v n)) atTop (nhds 0)) :
    Tendsto (fun n ↦ (layeredSuperpositionCode a (u n) (v n) (c₂ n)
      (nearestPrivateDecoders (D n) (v n))).error₁) atTop (nhds 0) := by
  have hsum : Tendsto (fun n ↦ (codingLaw (Mc n * Mp n) (M₂ n) n).real
      (receiverOneCloudError (D n) (u n) (v n)) + firstPairwiseBound (v n))
      atTop (nhds 0) := by simpa using hcloud.add hprivate
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · exact Eventually.of_forall fun n ↦
      (layeredSuperpositionCode a (u n) (v n) (c₂ n)
        (nearestPrivateDecoders (D n) (v n))).error₁_nonneg
  · exact Eventually.of_forall fun n ↦
      layered_error₁_le_cloud_add_firstPairwiseBound a (u n) (v n) (c₂ n) (D n)

/-- The zero private codebook has an empty competing-message sum, so its
conservative pairwise majorant is exactly zero at every blocklength. -/
@[simp] lemma firstPairwiseBound_zero_singleton (n : ℕ) :
    firstPairwiseBound (fun _ : Fin 1 ↦ (0 : Block n)) = 0 := by
  simp [firstPairwiseBound]

/-- In particular, with one private message and the zero private codeword the
known-cloud private error is exactly zero, not merely asymptotically small. -/
lemma knownCloudPrivateError_zero_singleton {Mc M₂ n : ℕ}
    [NeZero Mc] [NeZero M₂] :
    (codingLaw (Mc * 1) M₂ n).real
      (knownCloudPrivateError (fun _ : Fin 1 ↦ (0 : Block n))) = 0 := by
  apply le_antisymm
  · simpa using (knownCloudPrivateError_le_firstPairwiseBound
      (Mc := Mc) (Mp := 1) (M₂ := M₂) (n := n) (fun _ : Fin 1 ↦ (0 : Block n)))
  · exact measureReal_nonneg

end
end GaussianZ.LayeredAchievability.ReceiverOneAWGN

#print axioms GaussianZ.LayeredAchievability.ReceiverOneAWGN.map_privateMessageNoise₁
#print axioms GaussianZ.LayeredAchievability.ReceiverOneAWGN.knownCloudPrivateError_eq_averageError
#print axioms GaussianZ.LayeredAchievability.ReceiverOneAWGN.layered_error₁_le_cloud_add_firstPairwiseBound
#print axioms GaussianZ.LayeredAchievability.ReceiverOneAWGN.layered_error₁_tendsto
#print axioms GaussianZ.LayeredAchievability.ReceiverOneAWGN.knownCloudPrivateError_zero_singleton
