import GaussianZ.ResidualGaussianBlockThreshold
import GaussianZ.SuperpositionInformation

/-!
# Exact pre-selection Gaussian residual ensembles

The interference laws here are built from independent Gaussian drawing laws,
not from selected finite books.  Their sums are identified exactly with the
block AWGN kernels used by `ResidualGaussianBlockThreshold`.  No output
quantization occurs anywhere in this file.
-/

namespace GaussianZ.ResidualGaussianEnsembles

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal
open GaussianZ.ResidualGaussianBlock
open GaussianZ.PositiveRateBase

/-- Multiplication by a nonnegative real gain has the actual variance-square law. -/
lemma map_gaussian_gain (a p : ℝ≥0) :
    (gaussianReal 0 p).map (fun x : ℝ ↦ (a : ℝ) * x) = gaussianReal 0 (a ^ 2 * p) := by
  have ha : NNReal.mk ((a : ℝ) ^ 2) (sq_nonneg (a : ℝ)) = a ^ 2 := by
    apply NNReal.eq
    simp
  simpa [ha] using (gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := p) (a : ℝ))

/-- The scalar target/two-interference drawing experiment, before any selection. -/
noncomputable def twoInterferenceJoint (p s t : ℝ≥0) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 p).prod ((gaussianReal 0 s).prod (gaussianReal 0 t))).map
    (fun q ↦ (q.1, q.1 + (q.2.1 + q.2.2)))

/-- The actual scalar mixture is AWGN with the sum of the interference powers. -/
lemma twoInterferenceJoint_eq (p s t : ℝ≥0) :
    twoInterferenceJoint p s t = ResidualGaussian.joint p (s + t) := by
  rw [twoInterferenceJoint,
    GaussianZ.SuperpositionInformation.map_superposition_joint,
    GaussianZ.SuperpositionInformation.map_gaussian_sum]
  rfl

/-- Summing independent Gaussian block drawing laws adds their coordinate powers. -/
lemma map_block_gaussian_sum (s t : ℝ≥0) (n : ℕ) :
    ((noiseLaw s n).prod (noiseLaw t n)).map (fun q ↦ q.1 + q.2) = noiseLaw (s + t) n := by
  let S : Fin n → Measure (ℝ × ℝ) := fun _ ↦ (gaussianReal 0 s).prod (gaussianReal 0 t)
  let F : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun q i ↦ (q i).1 + (q i).2
  let A : ((Fin n → ℝ) × (Fin n → ℝ)) → (Fin n → ℝ) := fun q ↦ q.1 + q.2
  have hA : Measurable A := measurable_add
  have hpi : (Measure.pi S).map F = noiseLaw (s + t) n := by
    calc
      (Measure.pi S).map F = Measure.pi (fun i ↦ (S i).map (fun q : ℝ × ℝ ↦ q.1 + q.2)) :=
        Measure.pi_map_pi (fun _ ↦ measurable_add.aemeasurable)
      _ = noiseLaw (s + t) n := by
        congr 1
        funext i
        exact GaussianZ.SuperpositionInformation.map_gaussian_sum s t
  have harr := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ ↦ gaussianReal 0 s) (fun _ ↦ gaussianReal 0 t)
  have hcomm : A ∘ (pairEquiv n) = F := by
    funext q
    rfl
  calc
    ((noiseLaw s n).prod (noiseLaw t n)).map A =
        (((Measure.pi S).map (pairEquiv n)).map A) := by rw [harr.map_eq]
    _ = (Measure.pi S).map (A ∘ (pairEquiv n)) :=
      Measure.map_map hA (pairEquiv n).measurable
    _ = (Measure.pi S).map F := by rw [hcomm]
    _ = noiseLaw (s + t) n := hpi

/-- Actual additive channel obtained by marginalizing two independent Gaussian
interference drawing laws. -/
noncomputable def twoInterferenceKernel (s t : ℝ≥0) {n : ℕ} :
    Kernel (Fin n → ℝ) (Fin n → ℝ) :=
  GaussianZ.RegularChannel.memorylessKernel ((noiseLaw s n).prod (noiseLaw t n))
    (fun q ↦ q.1 + (q.2.1 + q.2.2)) (by fun_prop)

instance twoInterferenceKernel.instIsMarkovKernel (s t : ℝ≥0) {n : ℕ} :
    IsMarkovKernel (twoInterferenceKernel s t (n := n)) := by
  rw [twoInterferenceKernel]
  infer_instance

/-- Marginalizing the two actual interference laws is exactly residual AWGN. -/
lemma twoInterferenceKernel_eq (s t : ℝ≥0) {n : ℕ} :
    twoInterferenceKernel s t (n := n) = residualPiAWGNKernel (s + t) := by
  apply Kernel.ext
  intro x
  rw [twoInterferenceKernel, residualPiAWGNKernel,
    GaussianZ.RegularChannel.memorylessKernel_apply_measure,
    GaussianZ.RegularChannel.memorylessKernel_apply_measure]
  let raw : Measure ((Fin n → ℝ) × (Fin n → ℝ)) := (noiseLaw s n).prod (noiseLaw t n)
  let sumNoise : ((Fin n → ℝ) × (Fin n → ℝ)) → (Fin n → ℝ) := fun q ↦ q.1 + q.2
  have hsum : raw.map sumNoise = noiseLaw (s + t) n := map_block_gaussian_sum s t n
  change raw.map (fun z ↦ x + (z.1 + z.2)) = (noiseLaw (s + t) n).map (fun z ↦ x + z)
  rw [← hsum, Measure.map_map (measurable_const_add x) measurable_add]
  rfl

lemma averageThresholdError_twoInterferenceKernel (p s t : ℝ≥0) {M : ℕ} [NeZero M]
    (r : ℝ≥0) (n : ℕ) (c : Fin M → (Fin n → ℝ)) :
    RealMeasureCoding.averageThresholdError (inputLaw p n) (twoInterferenceKernel s t) r c =
      RealMeasureCoding.averageThresholdError (inputLaw p n)
        (residualPiAWGNKernel (s + t)) r c := by
  rw [twoInterferenceKernel_eq]

/-- Finite real threshold packing against the exact two-interference ensemble. -/
lemma tendsto_twoInterference_selectedBelow_error_zero (p s t : ℝ≥0) (hst : s + t ≠ 0)
    {R T : ℝ} (hR : 0 ≤ R) (hRT : R < T)
    (hTC : T < (1 / 2 : ℝ) * Real.log (1 + (p : ℝ) / ((s : ℝ) + (t : ℝ)))) :
    Tendsto (fun n : ℕ ↦ RealMeasureCoding.averageThresholdError (inputLaw p n)
      (twoInterferenceKernel s t) (DirectGaussianBlock.gaussianThreshold T n)
      (selectedBelow p (s + t) hst R T n)) atTop (nhds 0) := by
  simp_rw [twoInterferenceKernel_eq]
  apply tendsto_selectedBelow_error_zero p (s + t) hst hR hRT
  simpa using hTC

/-- Receiver-one cloud: private Gaussian drawing power `pv` and unit receiver
noise are the actual two interference factors. -/
lemma receiverOneCloud_tendsto_selectedBelow_error_zero (pc pv : ℝ≥0)
    {R T : ℝ} (hR : 0 ≤ R) (hRT : R < T)
    (hTC : T < (1 / 2 : ℝ) * Real.log (1 + (pc : ℝ) / (1 + (pv : ℝ)))) :
    Tendsto (fun n : ℕ ↦ RealMeasureCoding.averageThresholdError (inputLaw pc n)
      (twoInterferenceKernel pv 1) (DirectGaussianBlock.gaussianThreshold T n)
      (selectedBelow pc (pv + 1) (by positivity) R T n)) atTop (nhds 0) := by
  apply tendsto_twoInterference_selectedBelow_error_zero pc pv 1 (by positivity) hR hRT
  simpa [add_comm] using hTC

/-- Receiver-one private residual after subtracting the true cloud: unit AWGN. -/
lemma receiverOnePrivate_tendsto_selectedBelow_error_zero (pv : ℝ≥0)
    {R T : ℝ} (hR : 0 ≤ R) (hRT : R < T)
    (hTC : T < (1 / 2 : ℝ) * Real.log (1 + (pv : ℝ))) :
    Tendsto (fun n : ℕ ↦ RealMeasureCoding.averageThresholdError (inputLaw pv n)
      (residualPiAWGNKernel 1) (DirectGaussianBlock.gaussianThreshold T n)
      (selectedBelow pv 1 one_ne_zero R T n)) atTop (nhds 0) := by
  exact tendsto_selectedBelow_error_zero pv 1 one_ne_zero hR hRT (by simpa using hTC)

/-- Receiver-two cloud: the scaled private and sender-two drawing powers are
summed exactly, then unit receiver noise is added. -/
lemma receiverTwoCloud_tendsto_selectedBelow_error_zero (a pc pv p₂ : ℝ≥0)
    {R T : ℝ} (hR : 0 ≤ R) (hRT : R < T)
    (hTC : T < (1 / 2 : ℝ) * Real.log (1 +
      ((a : ℝ) ^ 2 * (pc : ℝ)) / (1 + (p₂ : ℝ) + (a : ℝ) ^ 2 * (pv : ℝ)))) :
    Tendsto (fun n : ℕ ↦ RealMeasureCoding.averageThresholdError (inputLaw (a ^ 2 * pc) n)
      (twoInterferenceKernel (a ^ 2 * pv + p₂) 1)
      (DirectGaussianBlock.gaussianThreshold T n)
      (selectedBelow (a ^ 2 * pc) (a ^ 2 * pv + p₂ + 1) (by positivity) R T n))
      atTop (nhds 0) := by
  apply tendsto_twoInterference_selectedBelow_error_zero
    (a ^ 2 * pc) (a ^ 2 * pv + p₂) 1 (by positivity) hR hRT
  push_cast
  convert hTC using 1 <;> ring

/-- Sender two on the receiver-two residual after true cloud subtraction:
scaled private interference plus unit Gaussian noise. -/
lemma senderTwoResidual_tendsto_selectedBelow_error_zero (a pv p₂ : ℝ≥0)
    {R T : ℝ} (hR : 0 ≤ R) (hRT : R < T)
    (hTC : T < (1 / 2 : ℝ) * Real.log (1 +
      (p₂ : ℝ) / (1 + (a : ℝ) ^ 2 * (pv : ℝ)))) :
    Tendsto (fun n : ℕ ↦ RealMeasureCoding.averageThresholdError (inputLaw p₂ n)
      (twoInterferenceKernel (a ^ 2 * pv) 1) (DirectGaussianBlock.gaussianThreshold T n)
      (selectedBelow p₂ (a ^ 2 * pv + 1) (by positivity) R T n)) atTop (nhds 0) := by
  apply tendsto_twoInterference_selectedBelow_error_zero p₂ (a ^ 2 * pv) 1
    (by positivity) hR hRT
  push_cast
  convert hTC using 1 <;> ring

/-- Every specialization uses the same exact finite-cardinality rate, in nats
per channel use; there is no additional joint cloud/private ceiling hypothesis. -/
lemma residualBook_exact_rate (p : ℝ≥0) {R : ℝ} (hR : 0 ≤ R) (T : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.log (floorPowTwoCard (R / Real.log 2) n) / (n : ℝ))
      atTop (nhds R) :=
  tendsto_selectedBelow_rate p hR T

end
end GaussianZ.ResidualGaussianEnsembles

#print axioms GaussianZ.ResidualGaussianEnsembles.map_gaussian_gain
#print axioms GaussianZ.ResidualGaussianEnsembles.twoInterferenceJoint_eq
#print axioms GaussianZ.ResidualGaussianEnsembles.map_block_gaussian_sum
#print axioms GaussianZ.ResidualGaussianEnsembles.twoInterferenceKernel_eq
#print axioms GaussianZ.ResidualGaussianEnsembles.tendsto_twoInterference_selectedBelow_error_zero
#print axioms GaussianZ.ResidualGaussianEnsembles.receiverOneCloud_tendsto_selectedBelow_error_zero
#print axioms GaussianZ.ResidualGaussianEnsembles.receiverOnePrivate_tendsto_selectedBelow_error_zero
#print axioms GaussianZ.ResidualGaussianEnsembles.receiverTwoCloud_tendsto_selectedBelow_error_zero
#print axioms GaussianZ.ResidualGaussianEnsembles.senderTwoResidual_tendsto_selectedBelow_error_zero
#print axioms GaussianZ.ResidualGaussianEnsembles.residualBook_exact_rate
