import GaussianZ.PhysicalRealQuantization
import GaussianZ.FiniteDMCPacking
import GaussianZ.FiniteDMCInformation

/-! Aggregated verbatim implementation from `FinitePMFRelativeEntropy.lean`. -/


/-!
# Relative entropy between finite probability mass functions

A support-safe measure/PMF bridge, used to turn finite real quantization into
an actual finite-DMC information statement.
-/

namespace GaussianZ.InformationApproximation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators

/-- Finite-sum Kullback--Leibler divergence in nats.  Zero-mass conventions
are inherited from `Real.log`; the support hypothesis in the theorem below
ensures that they occur only with vanishing coefficients. -/
noncomputable def pmfRealKLDivergence {α : Type*} [Fintype α] (P R : PMF α) : ℝ :=
  ∑ x, (P x).toReal * Real.log ((P x).toReal / (R x).toReal)

lemma withDensity_pmf_ratio {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P R : PMF α)
    (hPR : ∀ x, R x = 0 → P x = 0) :
    R.toMeasure.withDensity (fun x ↦ P x / R x) = P.toMeasure := by
  classical
  apply Measure.ext_of_singleton
  intro x
  rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
  by_cases hR : R x = 0
  · simp [hR, hPR x hR]
  · exact ENNReal.div_mul_cancel hR (PMF.apply_ne_top R x)

lemma pmf_absolutelyContinuous_toMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P R : PMF α)
    (hPR : ∀ x, R x = 0 → P x = 0) :
    P.toMeasure ≪ R.toMeasure := by
  rw [← withDensity_pmf_ratio P R hPR]
  exact withDensity_absolutelyContinuous _ _

lemma rnDeriv_pmf_ratio {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P R : PMF α)
    (hPR : ∀ x, R x = 0 → P x = 0) :
    P.toMeasure.rnDeriv R.toMeasure =ᵐ[R.toMeasure] fun x ↦ P x / R x := by
  rw [← withDensity_pmf_ratio P R hPR]
  exact Measure.rnDeriv_withDensity _ (measurable_of_finite _)

/-- Exact measure-theoretic/finite-PMF relative entropy identity. -/
theorem toReal_klDiv_pmf {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P R : PMF α)
    (hPR : ∀ x, R x = 0 → P x = 0) :
    (klDiv P.toMeasure R.toMeasure).toReal = pmfRealKLDivergence P R := by
  classical
  have hAC := pmf_absolutelyContinuous_toMeasure P R hPR
  have hllr : llr P.toMeasure R.toMeasure =ᵐ[P.toMeasure]
      fun x ↦ Real.log ((P x).toReal / (R x).toReal) := by
    filter_upwards [hAC.ae_le (rnDeriv_pmf_ratio P R hPR)] with x hx
    rw [llr, hx, ENNReal.toReal_div]
  rw [toReal_klDiv_of_measure_eq hAC (by simp), integral_congr_ae hllr,
    integral_fintype Integrable.of_finite]
  unfold pmfRealKLDivergence
  apply Finset.sum_congr rfl
  intro x _
  simp [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    smul_eq_mul]



open GaussianZ.FiniteDMC

lemma outputPMF_dominates_aux {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W : X → PMF Y) (x : X) (y : Y) :
    p x * W x y ≤ outputPMF p W y := by
  classical
  rw [outputPMF_apply, tsum_fintype]
  exact Finset.single_le_sum
    (fun b _ ↦ (show (0 : ℝ≥0∞) ≤ p b * W b y from bot_le)) (Finset.mem_univ x)

lemma outputPMF_nonzero_aux {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W : X → PMF Y) {x : X} {y : Y}
    (hp : p x ≠ 0) (hW : W x y ≠ 0) : outputPMF p W y ≠ 0 := by
  have hpos : 0 < p x * W x y := bot_lt_iff_ne_bot.mpr (mul_ne_zero hp hW)
  exact ne_of_gt (hpos.trans_le (outputPMF_dominates_aux p W x y))

/-- One-letter mutual information of a finite channel, written directly as a
finite sum in nats. -/
noncomputable def pmfChannelInformation {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W : X → PMF Y) : ℝ :=
  ∑ z : X × Y, (jointPMF p W z).toReal *
    Real.log ((W z.1 z.2).toReal / (outputPMF p W z.2).toReal)

lemma jointPMF_absolutelyContinuous_pairPMF {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (p : PMF X) (W : X → PMF Y) :
    ∀ z, pairPMF p (outputPMF p W) z = 0 → jointPMF p W z = 0 := by
  classical
  rintro ⟨x, y⟩ hzero
  rw [pairPMF_apply, mul_eq_zero] at hzero
  rcases hzero with hp | hout
  · simp [jointPMF_apply, hp]
  · rw [jointPMF_apply]
    exact le_antisymm ((outputPMF_dominates_aux p W x y).trans_eq hout) bot_le

lemma jointPMF_map_fst {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W : X → PMF Y) :
    (jointPMF p W).map Prod.fst = p := by
  classical
  unfold jointPMF
  rw [PMF.map_bind]
  simp [PMF.map_comp]

lemma pmfRealKLDivergence_jointPMF {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W : X → PMF Y) :
    pmfRealKLDivergence (jointPMF p W) (pairPMF p (outputPMF p W)) =
      pmfChannelInformation p W := by
  classical
  unfold pmfRealKLDivergence pmfChannelInformation
  apply Finset.sum_congr rfl
  rintro ⟨x, y⟩ _
  by_cases hp : p x = 0
  · simp [jointPMF_apply, hp]
  by_cases hW : W x y = 0
  · simp [jointPMF_apply, hW]
  have hratio : ((jointPMF p W (x, y)).toReal /
      (pairPMF p (outputPMF p W) (x, y)).toReal) =
      (W x y).toReal / (outputPMF p W y).toReal := by
    have hout := outputPMF_nonzero_aux p W hp hW
    have hpR : (p x).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hp, PMF.apply_ne_top p x⟩
    have houtR : (outputPMF p W y).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hout, PMF.apply_ne_top (outputPMF p W) y⟩
    rw [jointPMF_apply, pairPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]
    field_simp
  rw [hratio]

/-- The finite channel sum is exactly the real part of the measure-theoretic
mutual information of its genuine joint PMF. -/
theorem toReal_jointMutualInformation_jointPMF {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (p : PMF X) (W : X → PMF Y) :
    (GaussianZ.jointMutualInformation (jointPMF p W).toMeasure).toReal =
      pmfChannelInformation p W := by
  have hfst : (jointPMF p W).toMeasure.map Prod.fst = p.toMeasure := by
    rw [PMF.toMeasure_map Prod.fst _ (measurable_of_finite _), jointPMF_map_fst]
  have hsnd : (jointPMF p W).toMeasure.map Prod.snd = (outputPMF p W).toMeasure := by
    rw [PMF.toMeasure_map Prod.snd _ (measurable_of_finite _), jointPMF_map_snd]
  rw [GaussianZ.jointMutualInformation, hfst, hsnd, ← pairPMF_toMeasure,
    toReal_klDiv_pmf _ _ (jointPMF_absolutelyContinuous_pairPMF p W),
    pmfRealKLDivergence_jointPMF]

#print axioms GaussianZ.InformationApproximation.pmfRealKLDivergence_jointPMF
#print axioms GaussianZ.InformationApproximation.toReal_jointMutualInformation_jointPMF

#print axioms GaussianZ.InformationApproximation.pmfRealKLDivergence
#print axioms GaussianZ.InformationApproximation.withDensity_pmf_ratio
#print axioms GaussianZ.InformationApproximation.toReal_klDiv_pmf

end

end GaussianZ.InformationApproximation

/-! Aggregated verbatim implementation from `PhysicalChannelJoint.lean`. -/


/-!
# Independent-noise channel joints as finite DMC joints

The adapter identifies the actual product/shear measure with `jointPMF`; it
contains no packing or rate assertion.
-/

namespace GaussianZ.InformationApproximation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators
open GaussianZ.FiniteDMC

universe u v w

/-- Exact independent-noise shear form of a finite DMC joint law. -/
theorem jointPMF_toMeasure_eq_independent_additive_map
    {A : Type u} {E : Type v} {B : Type w}
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (P : PMF A) (W : A → PMF B) (ν : Measure E) [IsProbabilityMeasure ν]
    (s : A → E) (q : E → B) (hs : Measurable s) (hq : Measurable q)
    (hW : ∀ x, W x = (ν.map (fun z ↦ q (s x + z))).toPMF) :
    (jointPMF P W).toMeasure =
      (P.toMeasure.prod ν).map (fun p : A × E ↦ (p.1, q (s p.1 + p.2))) := by
  classical
  apply Measure.ext_of_singleton
  rintro ⟨a, b⟩
  have hf (x : A) : Measurable (fun z ↦ q (s x + z)) :=
    hq.comp (measurable_const.add measurable_id)
  have hmap : Measurable (fun p : A × E ↦ (p.1, q (s p.1 + p.2))) :=
    measurable_fst.prodMk (hq.comp ((hs.comp measurable_fst).add measurable_snd))
  have hpre : (fun p : A × E ↦ (p.1, q (s p.1 + p.2))) ⁻¹' {(a, b)} =
      {a} ×ˢ ((fun z ↦ q (s a + z)) ⁻¹' {b}) := by
    ext ⟨x, z⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
      Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h⟩
  have hfiber : W a b = ν ((fun z ↦ q (s a + z)) ⁻¹' {b}) := by
    rw [hW a]
    rw [← PMF.toMeasure_apply_singleton ((ν.map (fun z ↦ q (s a + z))).toPMF) b
      (measurableSet_singleton b), Measure.toPMF_toMeasure,
      Measure.map_apply (hf a) (measurableSet_singleton b)]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (a, b)),
    jointPMF_apply, Measure.map_apply hmap (measurableSet_singleton (a, b)),
    hpre, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), hfiber]

#print axioms GaussianZ.InformationApproximation.jointPMF_toMeasure_eq_independent_additive_map

end

end GaussianZ.InformationApproximation

/-! Aggregated verbatim implementation from `DMCInformationBridge.lean`. -/


namespace GaussianZ.InformationApproximation

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators
open GaussianZ.FiniteDMC

/-- The finite-DMC information used by the operational integer-rate theorem is
exactly the real part of the measure-theoretic joint mutual information. -/
theorem dmcMutualInformation_eq_toReal_jointMutualInformation
    {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (p : PMF X) (W : X → PMF Y) :
    dmcMutualInformation p W =
      (GaussianZ.jointMutualInformation (jointPMF p W).toMeasure).toReal := by
  rw [toReal_jointMutualInformation_jointPMF]
  rfl



/-- A finite limiting joint MI gives convergence of the real DMC information
used by the operational rate theorem. -/
theorem tendsto_dmcMutualInformation_of_tendsto_jointMutualInformation
    {X Y : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSpace (Y n)]
    [∀ n, MeasurableSingletonClass (X n)] [∀ n, MeasurableSingletonClass (Y n)]
    (p : ∀ n, PMF (X n)) (W : ∀ n, X n → PMF (Y n)) {L : ℝ≥0∞} (hL : L ≠ ∞)
    (h : Filter.Tendsto (fun n ↦ GaussianZ.jointMutualInformation
      (jointPMF (p n) (W n)).toMeasure) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun n ↦ dmcMutualInformation (p n) (W n)) Filter.atTop
      (nhds L.toReal) := by
  have hr := (ENNReal.tendsto_toReal hL).comp h
  change Filter.Tendsto (fun n ↦ (GaussianZ.jointMutualInformation
    (jointPMF (p n) (W n)).toMeasure).toReal) Filter.atTop (nhds L.toReal) at hr
  simpa only [dmcMutualInformation_eq_toReal_jointMutualInformation] using hr

#print axioms GaussianZ.InformationApproximation.tendsto_dmcMutualInformation_of_tendsto_jointMutualInformation

#print axioms GaussianZ.InformationApproximation.dmcMutualInformation_eq_toReal_jointMutualInformation

end

end GaussianZ.InformationApproximation

/-! Aggregated verbatim implementation from `QuantizedAWGNDMC.lean`. -/


/-!
# Exact finite real-alphabet DMC law after input quantization

The input PMF is the pushforward of the supplied physical input law by the
saturated dyadic map.  The channel sends the selected real value through the
actual independent Gaussian-noise channel and then quantizes the output.  Only
the exact joint law and its finite-DMC information identity are asserted here;
its asymptotic information transport remains a separate problem.
-/

namespace GaussianZ.InformationApproximation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators
open GaussianZ.FiniteDMC

/-- Genuine input PMF on the finite real-valued quantizer alphabet. -/
noncomputable def physicalQuantizedInputPMF (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) : PMF (PhysicalQuantizerAlphabet n) :=
  (μ.map (physicalQuantizerSymbol n)).toPMF

/-- Actual Gaussian-noise channel with real input embedding and finite real
output quantization. -/
noncomputable def physicalQuantizedAWGNChannel (v : ℝ≥0) [NeZero v]
    (n : ℕ) (x : PhysicalQuantizerAlphabet n) : PMF (PhysicalQuantizerAlphabet n) :=
  ((gaussianReal 0 v).map (fun z ↦ physicalQuantizerSymbol n ((x : ℝ) + z))).toPMF

lemma physicalQuantizedInputPMF_toMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) : (physicalQuantizedInputPMF μ n).toMeasure =
      μ.map (physicalQuantizerSymbol n) := Measure.toPMF_toMeasure _

lemma physicalQuantizedAWGNChannel_apply (v : ℝ≥0) [NeZero v]
    (n : ℕ) (x : PhysicalQuantizerAlphabet n) :
    physicalQuantizedAWGNChannel v n x =
      ((gaussianReal 0 v).map
        (fun z ↦ physicalQuantizerSymbol n ((x : ℝ) + z))).toPMF := rfl

/-- Actual joint law after selecting the quantized real input and then passing
it through the physical AWGN channel and output quantizer. -/
noncomputable def physicalPostQuantizedAWGNJoint (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (v : ℝ≥0) [NeZero v] (n : ℕ) :
    Measure (PhysicalQuantizerAlphabet n × PhysicalQuantizerAlphabet n) :=
  (μ.prod (gaussianReal 0 v)).map (fun p ↦
    (physicalQuantizerSymbol n p.1,
      physicalQuantizerSymbol n ((physicalQuantizer n p.1 : ℝ) + p.2)))

/-- The finite DMC joint is the actual channel law after the selected real
quantized input is sent: `(Q X, Q (Q X + Z))`.  This is deliberately not the
different measure `(Q X, Q (X + Z))` used by fixed-joint quantization. -/
theorem jointPMF_physicalQuantizedAWGN (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (v : ℝ≥0) [NeZero v] (n : ℕ) :
    (jointPMF (physicalQuantizedInputPMF μ n)
      (physicalQuantizedAWGNChannel v n)).toMeasure =
      physicalPostQuantizedAWGNJoint μ v n := by
  unfold physicalPostQuantizedAWGNJoint
  have hq := measurable_physicalQuantizerSymbol n
  have hs : Measurable (fun x : PhysicalQuantizerAlphabet n ↦ (x : ℝ)) :=
    measurable_subtype_coe
  rw [jointPMF_toMeasure_eq_independent_additive_map
    (P := physicalQuantizedInputPMF μ n) (W := physicalQuantizedAWGNChannel v n)
    (ν := gaussianReal 0 v) (s := fun x : PhysicalQuantizerAlphabet n ↦ (x : ℝ))
    (q := physicalQuantizerSymbol n) hs hq (fun _ ↦ rfl),
    physicalQuantizedInputPMF_toMeasure]
  have hprod : (μ.map (physicalQuantizerSymbol n)).prod (gaussianReal 0 v) =
      (μ.prod (gaussianReal 0 v)).map
        (Prod.map (physicalQuantizerSymbol n) id) := by
    simpa using Measure.map_prod_map μ (gaussianReal 0 v) hq measurable_id
  have hF : Measurable (fun p : PhysicalQuantizerAlphabet n × ℝ ↦
      (p.1, physicalQuantizerSymbol n ((p.1 : ℝ) + p.2))) :=
    measurable_fst.prodMk (hq.comp ((hs.comp measurable_fst).add measurable_snd))
  rw [hprod, Measure.map_map hF (hq.prodMap measurable_id)]
  congr 1

/-- Exact finite-DMC information of the actual post-input-quantization channel.
No convergence claim is made here: the joint map varies with `n`, so the
fixed-joint filtration theorem does not apply directly. -/
theorem dmcMutualInformation_physicalQuantizedAWGN_eq
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) [NeZero v] (n : ℕ) :
    dmcMutualInformation (physicalQuantizedInputPMF μ n)
      (physicalQuantizedAWGNChannel v n) =
      (GaussianZ.jointMutualInformation (physicalPostQuantizedAWGNJoint μ v n)).toReal := by
  rw [dmcMutualInformation_eq_toReal_jointMutualInformation,
    jointPMF_physicalQuantizedAWGN]

#print axioms GaussianZ.InformationApproximation.jointPMF_physicalQuantizedAWGN
#print axioms GaussianZ.InformationApproximation.dmcMutualInformation_physicalQuantizedAWGN_eq

end

end GaussianZ.InformationApproximation

/-! Aggregated verbatim implementation from `QuantizationTransportCounterexample.lean`. -/


namespace GaussianZ.InformationApproximation

noncomputable section

/-- The actual post-input-quantization output map is not refinement-compatible,
unlike `physicalQuantizer` itself.  At `n = 1`, `x = 3`, `z = -2`, the direct
output is `-1`, while applying `F₁` after `F₂` gives `1`.  Hence the fixed-joint
KL filtration proof cannot simply be applied to `Fₙ(x,z)=(Qₙx,Qₙ(Qₙx+z))`. -/
theorem postQuantization_output_not_refinement_compatible :
    physicalQuantizer 1 (physicalQuantizer 1 3 + -2) ≠
      physicalQuantizer 1 (physicalQuantizer 1 (physicalQuantizer 2 3) +
        physicalQuantizer 2 (physicalQuantizer 2 3 + -2)) := by
  norm_num [physicalQuantizer, physicalQuantizerIndex, gridClamp, towardZero]

#print axioms GaussianZ.InformationApproximation.postQuantization_output_not_refinement_compatible

end

end GaussianZ.InformationApproximation

