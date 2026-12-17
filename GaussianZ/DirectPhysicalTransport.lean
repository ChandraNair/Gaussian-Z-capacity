import GaussianZ.GaussianBlockThreshold
import GaussianZ.ExpectedResidualAssembly

/-!
# Exact transport of direct Gaussian threshold coding to physical blocks

The direct threshold theorem uses raw coordinates `Fin n → ℝ`, whereas the
operational layered model uses `EuclideanSpace ℝ (Fin n)`.  This file changes
the book and decoder together by `WithLp.toLp`/`WithLp.ofLp` and proves exact
average-error equalities using the actual product AWGN law.  In particular,
`map_pi_eq_stdGaussian` supplies the physical standard-Gaussian block law.

For `0 ≤ R < T < (1/2) log (1+v)`, the selected finite physical book has rate
`R` and vanishing public standard-AWGN residual error.  The corresponding
threshold decoder can be installed in the private field of any supplied
`LayeredDecoders`, without modifying its other three decoders.

This is a transport component, not a cloud/private common-book theorem.  It
asserts no expected-power bound, no mixed-interference result and no
`GaussianSupportAchievable` conclusion.
-/

namespace GaussianZ.DirectPhysicalTransport

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open GaussianZ FiniteCode
open GaussianZ.LayeredAchievability
open GaussianZ.LayeredAchievability.ReceiverTwoResidual
open GaussianZ.DirectGaussianBlock
open GaussianZ.ProductGaussian

/-- Put a coordinate book in the inner-product block used by the public
physical code. `WithLp.toLp` changes only the normed-space representation. -/
noncomputable def liftBook {M n : ℕ} (c : Fin M → (Fin n → ℝ)) :
    Fin M → FiniteCode.Block n :=
  fun w ↦ WithLp.toLp 2 (c w)

/-- Pull a decoder on raw coordinates back along the same representation
change used for the book. -/
noncomputable def liftDecoder {M n : ℕ} (d : (Fin n → ℝ) → Fin M) :
    FiniteCode.Block n → Fin M :=
  fun y ↦ d (WithLp.ofLp y)

lemma measurable_liftDecoder {M n : ℕ} {d : (Fin n → ℝ) → Fin M}
    (hd : Measurable d) : Measurable (liftDecoder d : FiniteCode.Block n → Fin M) :=
  hd.comp (WithLp.measurable_ofLp _ _)

/-- Exact probability transport for any finite-message average AWGN error.
The decoder is changed together with the book; no decoding event is altered. -/
lemma noisyAverageError_liftBook {M n : ℕ} [NeZero M]
    (c : Fin M → (Fin n → ℝ)) (d : (Fin n → ℝ) → Fin M) (hd : Measurable d) :
    noisyAverageError (stdGaussian (FiniteCode.Block n)) (liftBook c) (liftDecoder d) =
      noisyAverageError (noiseLaw n) c d := by
  rw [noisyAverageError_eq_sum _ _ _ (measurable_liftDecoder hd),
    noisyAverageError_eq_sum _ _ _ hd]
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  let S : Set (FiniteCode.Block n) :=
    {z | liftDecoder d (liftBook c w + z) ≠ w}
  have hS : MeasurableSet S := by
    apply MeasurableSet.compl
    apply measurableSet_eq_fun _ measurable_const
    exact (measurable_liftDecoder hd).comp (measurable_const.add measurable_id)
  change (stdGaussian (FiniteCode.Block n)).real S = _
  rw [← map_pi_eq_stdGaussian]
  rw [map_measureReal_apply (WithLp.measurable_toLp _ _) hS]
  apply measureReal_congr
  filter_upwards with z
  rfl

/-- The coordinate AWGN threshold error is exactly the public finite
message/noise experiment, before the final `WithLp` transport. -/
lemma averageThresholdError_eq_noisyAverageError (v : ℝ≥0) (n : ℕ) (r : ℝ≥0)
    {M : ℕ} [NeZero M] (c : Fin M → (Fin n → ℝ)) :
    RealMeasureCoding.averageThresholdError (inputLaw v n) piAWGNKernel r c =
      noisyAverageError (noiseLaw n) c
        (RealMeasureCoding.thresholdDecoder
          (RealMeasureCoding.likelihood (inputLaw v n) piAWGNKernel) r c) := by
  let d := RealMeasureCoding.thresholdDecoder
    (RealMeasureCoding.likelihood (inputLaw v n) piAWGNKernel) r c
  have hd : Measurable d := RealMeasureCoding.measurable_thresholdDecoder
    (Measure.measurable_rnDeriv _ _) r c
  rw [noisyAverageError_eq_sum _ _ _ hd]
  unfold RealMeasureCoding.averageThresholdError
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  unfold RealMeasureCoding.messageThresholdError
  change (piAWGNKernel (c w)).real {y | d y ≠ w} = _
  have hK : piAWGNKernel (c w) = (noiseLaw n).map (fun z ↦ c w + z) := by
    exact RegularChannel.memorylessKernel_apply_measure (noiseLaw n)
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 + p.2) measurable_add (c w)
  have hS : MeasurableSet {y : (Fin n → ℝ) | d y ≠ w} :=
    (measurableSet_eq_fun hd measurable_const).compl
  have hmeas : Measurable (fun z : (Fin n → ℝ) ↦ c w + z) := by fun_prop
  rw [hK, map_measureReal_apply hmeas hS]
  rfl

end
end GaussianZ.DirectPhysicalTransport

namespace GaussianZ.DirectPhysicalTransport

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open GaussianZ FiniteCode
open GaussianZ.LayeredAchievability
open GaussianZ.LayeredAchievability.ReceiverTwoResidual
open GaussianZ.LayeredAchievability.ReceiverOneAWGN
open GaussianZ.LayeredAchievability.ExpectedResidualAssembly
open GaussianZ.DirectGaussianBlock
open GaussianZ.ProductGaussian
open GaussianZ.PositiveRateBase

/-- The selected finite book, represented in the public inner-product block. -/
noncomputable def selectedBlockBelow (v : ℝ≥0) (R T : ℝ) (n : ℕ) :
    Fin (floorPowTwoCard (R / Real.log 2) n) → FiniteCode.Block n :=
  liftBook (selectedBelow v R T n)

/-- The exact likelihood-threshold decoder pulled back to the public block.
It is not a nearest-neighbour or quantized-output surrogate. -/
noncomputable def selectedBlockDecoderBelow (v : ℝ≥0) (R T : ℝ) (n : ℕ) :
    FiniteCode.Block n → Fin (floorPowTwoCard (R / Real.log 2) n) :=
  liftDecoder (RealMeasureCoding.thresholdDecoder
    (RealMeasureCoding.likelihood (inputLaw v n) piAWGNKernel)
    (gaussianThreshold T n) (selectedBelow v R T n))

lemma measurable_selectedBlockDecoderBelow (v : ℝ≥0) (R T : ℝ) (n : ℕ) :
    Measurable (selectedBlockDecoderBelow v R T n) := by
  apply measurable_liftDecoder
  exact RealMeasureCoding.measurable_thresholdDecoder
    (Measure.measurable_rnDeriv _ _) _ _

/-- The selected public-block error is *equal*, for every blocklength, to the
threshold error furnished by the direct Gaussian packing theorem. -/
lemma selectedBlockBelow_noisyAverageError (v : ℝ≥0) (R T : ℝ) (n : ℕ) :
    noisyAverageError (stdGaussian (FiniteCode.Block n))
      (selectedBlockBelow v R T n) (selectedBlockDecoderBelow v R T n) =
    RealMeasureCoding.averageThresholdError (inputLaw v n) piAWGNKernel
      (gaussianThreshold T n) (selectedBelow v R T n) := by
  apply (noisyAverageError_liftBook (selectedBelow v R T n) _
    (RealMeasureCoding.measurable_thresholdDecoder
      (Measure.measurable_rnDeriv _ _) _ _)).trans
  exact (averageThresholdError_eq_noisyAverageError v n _ _).symm

/-- The older public `averageError` is the same finite message/noise
experiment, so it transports exactly as well. -/
lemma selectedBlockBelow_averageError (v : ℝ≥0) (R T : ℝ) (n : ℕ) :
    PositiveRateBase.averageError (selectedBlockBelow v R T n)
      (selectedBlockDecoderBelow v R T n) =
    RealMeasureCoding.averageThresholdError (inputLaw v n) piAWGNKernel
      (gaussianThreshold T n) (selectedBelow v R T n) := by
  change noisyAverageError (stdGaussian (FiniteCode.Block n))
    (selectedBlockBelow v R T n) (selectedBlockDecoderBelow v R T n) = _
  exact selectedBlockBelow_noisyAverageError v R T n

/-- At every strict rate below the AWGN mutual information, the actual public
physical-block residual error vanishes. -/
lemma tendsto_selectedBlockBelow_noisyAverageError (v : ℝ≥0) {R T : ℝ}
    (hR : 0 ≤ R) (hRT : R < T)
    (hTC : T < (1 / 2 : ℝ) * Real.log (1 + (v : ℝ))) :
    Tendsto (fun n : ℕ ↦ noisyAverageError (stdGaussian (FiniteCode.Block n))
      (selectedBlockBelow v R T n) (selectedBlockDecoderBelow v R T n))
      atTop (nhds 0) := by
  have h := tendsto_selectedBelow_error_zero v hR hRT hTC
  apply h.congr'
  exact Eventually.of_forall fun n ↦ (selectedBlockBelow_noisyAverageError v R T n).symm

/-- Transport does not change message cardinality or the natural-log rate. -/
lemma tendsto_selectedBlockBelow_rate (v : ℝ≥0) {R : ℝ} (hR : 0 ≤ R) (T : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.log (floorPowTwoCard (R / Real.log 2) n) / (n : ℝ))
      atTop (nhds R) :=
  tendsto_selectedBelow_rate v hR T

/-- Combined strict-rate, vanishing-physical-error statement.  This is only the
ordinary standard-AWGN residual branch; it asserts neither a power bound nor
any cloud/mixture decoding theorem. -/
lemma selectedBlockBelow_strict_rate_and_error (v : ℝ≥0) {R T : ℝ}
    (hR : 0 ≤ R) (hRT : R < T)
    (hTC : T < (1 / 2 : ℝ) * Real.log (1 + (v : ℝ))) :
    Tendsto (fun n : ℕ ↦ Real.log (floorPowTwoCard (R / Real.log 2) n) / (n : ℝ))
      atTop (nhds R) ∧
    Tendsto (fun n : ℕ ↦ noisyAverageError (stdGaussian (FiniteCode.Block n))
      (selectedBlockBelow v R T n) (selectedBlockDecoderBelow v R T n))
      atTop (nhds 0) :=
  ⟨tendsto_selectedBlockBelow_rate v hR T,
    tendsto_selectedBlockBelow_noisyAverageError v hR hRT hTC⟩

/-- Install the transported threshold decoder in the private field of an
actual layered decoder tuple, preserving all three decoders for other stages. -/
noncomputable def selectedPrivateDecoders {Mc M₂ n : ℕ} (v : ℝ≥0) (R T : ℝ)
    (D : LayeredDecoders Mc (floorPowTwoCard (R / Real.log 2) n) M₂ n) :
    LayeredDecoders Mc (floorPowTwoCard (R / Real.log 2) n) M₂ n :=
  { D with
    private₁ := selectedBlockDecoderBelow v R T n
    private₁_measurable := measurable_selectedBlockDecoderBelow v R T n }

@[simp] lemma selectedPrivateDecoders_private₁ {Mc M₂ n : ℕ} (v : ℝ≥0) (R T : ℝ)
    (D : LayeredDecoders Mc (floorPowTwoCard (R / Real.log 2) n) M₂ n) :
    (selectedPrivateDecoders v R T D).private₁ = selectedBlockDecoderBelow v R T n := rfl

@[simp] lemma selectedPrivateDecoders_cloud₁ {Mc M₂ n : ℕ} (v : ℝ≥0) (R T : ℝ)
    (D : LayeredDecoders Mc (floorPowTwoCard (R / Real.log 2) n) M₂ n) :
    (selectedPrivateDecoders v R T D).cloud₁ = D.cloud₁ := rfl

@[simp] lemma selectedPrivateDecoders_cloud₂ {Mc M₂ n : ℕ} (v : ℝ≥0) (R T : ℝ)
    (D : LayeredDecoders Mc (floorPowTwoCard (R / Real.log 2) n) M₂ n) :
    (selectedPrivateDecoders v R T D).cloud₂ = D.cloud₂ := rfl

@[simp] lemma selectedPrivateDecoders_message₂ {Mc M₂ n : ℕ} (v : ℝ≥0) (R T : ℝ)
    (D : LayeredDecoders Mc (floorPowTwoCard (R / Real.log 2) n) M₂ n) :
    (selectedPrivateDecoders v R T D).message₂ = D.message₂ := rfl

/-- Exact transport into the public receiver-one *true residual* experiment.
The hypotheses on the other books/decoders remain those of the supplied `D`;
none is synthesized or assigned a Gaussian law here. -/
lemma receiverOnePrivateResidualError_selectedPrivateDecoders
    {Mc M₂ n : ℕ} [NeZero Mc] [NeZero M₂] (v : ℝ≥0) (R T : ℝ)
    (D : LayeredDecoders Mc (floorPowTwoCard (R / Real.log 2) n) M₂ n) :
    (codingLaw (Mc * floorPowTwoCard (R / Real.log 2) n) M₂ n).real
      (receiverOnePrivateResidualError (selectedPrivateDecoders v R T D)
        (selectedBlockBelow v R T n)) =
    RealMeasureCoding.averageThresholdError (inputLaw v n) piAWGNKernel
      (gaussianThreshold T n) (selectedBelow v R T n) := by
  rw [receiverOnePrivateResidualError_eq_noisyAverageError]
  exact selectedBlockBelow_noisyAverageError v R T n

/-- Consequently the exact public receiver-one residual error vanishes at the
same strict rate. -/
lemma tendsto_receiverOnePrivateResidualError_selectedPrivateDecoders
    (v : ℝ≥0) {R T : ℝ} (hR : 0 ≤ R) (hRT : R < T)
    (hTC : T < (1 / 2 : ℝ) * Real.log (1 + (v : ℝ)))
    {Mc M₂ : ℕ → ℕ} [∀ n, NeZero (Mc n)] [∀ n, NeZero (M₂ n)]
    (D : ∀ n, LayeredDecoders (Mc n) (floorPowTwoCard (R / Real.log 2) n) (M₂ n) n) :
    Tendsto (fun n : ℕ ↦
      (codingLaw (Mc n * floorPowTwoCard (R / Real.log 2) n) (M₂ n) n).real
        (receiverOnePrivateResidualError (selectedPrivateDecoders v R T (D n))
          (selectedBlockBelow v R T n))) atTop (nhds 0) := by
  have h := tendsto_selectedBlockBelow_noisyAverageError v hR hRT hTC
  apply h.congr'
  exact Eventually.of_forall fun n ↦
    (selectedBlockBelow_noisyAverageError v R T n).trans
      (receiverOnePrivateResidualError_selectedPrivateDecoders v R T (D n)).symm

end
end GaussianZ.DirectPhysicalTransport

#print axioms GaussianZ.DirectPhysicalTransport.noisyAverageError_liftBook
#print axioms GaussianZ.DirectPhysicalTransport.averageThresholdError_eq_noisyAverageError
#print axioms GaussianZ.DirectPhysicalTransport.selectedBlockBelow_noisyAverageError
#print axioms GaussianZ.DirectPhysicalTransport.selectedBlockBelow_averageError
#print axioms GaussianZ.DirectPhysicalTransport.tendsto_selectedBlockBelow_noisyAverageError
#print axioms GaussianZ.DirectPhysicalTransport.selectedBlockBelow_strict_rate_and_error
#print axioms GaussianZ.DirectPhysicalTransport.receiverOnePrivateResidualError_selectedPrivateDecoders
#print axioms GaussianZ.DirectPhysicalTransport.tendsto_receiverOnePrivateResidualError_selectedPrivateDecoders
