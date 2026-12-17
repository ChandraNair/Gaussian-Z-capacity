import GaussianZ.DirectionBTransport
import GaussianZ.RD.Attainment

/-!
# Lower information semicontinuity after physical input quantization

The finite post-input channel sends `Q_n x`, not the original `x`.  Its laws
therefore vary with `n`.  This file proves the achievability-facing one-sided
information statement by weak lower semicontinuity of KL divergence.  No
refinement compatibility of the varying output maps is assumed.
-/

namespace GaussianZ.InformationApproximation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators
open GaussianZ.FiniteDMC

/-- The actual post-input quantized experiment, represented on `ℝ × ℝ`.
The first coordinate is the sent value and the second is the quantized output
of that sent value plus independent Gaussian noise. -/
noncomputable def physicalPostQuantizedAWGNRealJoint
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) (n : ℕ) : Measure (ℝ × ℝ) :=
  (μ.prod (gaussianReal 0 v)).map (fun p ↦
    (physicalQuantizer n p.1, physicalQuantizer n (physicalQuantizer n p.1 + p.2)))

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) (n : ℕ) :
    IsProbabilityMeasure (physicalPostQuantizedAWGNRealJoint μ v n) := by
  unfold physicalPostQuantizedAWGNRealJoint
  infer_instance

private def postInputMap (n : ℕ) : ℝ × ℝ → ℝ × ℝ := fun p ↦
  (physicalQuantizer n p.1, physicalQuantizer n (physicalQuantizer n p.1 + p.2))

private lemma measurable_postInputMap (n : ℕ) : Measurable (postInputMap n) := by
  exact (measurable_physicalQuantizer n).comp measurable_fst |>.prodMk
    ((measurable_physicalQuantizer n).comp
      (((measurable_physicalQuantizer n).comp measurable_fst).add measurable_snd))

private lemma tendsto_physicalQuantizer_comp
    {x : ℕ → ℝ} {a : ℝ} (hx : Tendsto x atTop (nhds a)) :
    Tendsto (fun n ↦ physicalQuantizer n (x n)) atTop (nhds a) := by
  have hev_abs : ∀ᶠ n in atTop, |x n| < |a| + 1 :=
    hx.abs.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))
  have hbound : ∀ᶠ n in atTop,
      ‖physicalQuantizer n (x n) - x n‖ ≤ 1 / ((2 : ℝ) ^ n) := by
    filter_upwards [hev_abs, eventually_ge_atTop ⌈|a| + 1⌉₊] with n hxn hn
    have hceil : |a| + 1 ≤ (n : ℝ) := (Nat.ceil_le).mp hn
    have hxn' : |x n| ≤ (n : ℝ) := (hxn.trans_le hceil).le
    exact (physicalQuantizer_sub_abs_lt n (x n) hxn').le
  have herr : Tendsto (fun n ↦ physicalQuantizer n (x n) - x n) atTop (nhds 0) :=
    squeeze_zero_norm' hbound tendsto_one_div_two_pow
  simpa only [sub_add_cancel, zero_add] using herr.add hx

private lemma tendsto_postInputMap (p : ℝ × ℝ) :
    Tendsto (fun n ↦ postInputMap n p) atTop (nhds (p.1, p.1 + p.2)) := by
  apply Tendsto.prodMk_nhds (tendsto_physicalQuantizer p.1)
  exact tendsto_physicalQuantizer_comp
    ((tendsto_physicalQuantizer p.1).add tendsto_const_nhds)

/-- Weak convergence of the genuine varying post-input laws to the original
AWGN joint law. -/
theorem tendsto_physicalPostQuantizedAWGNRealJoint
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) :
    Tendsto (fun n ↦ (physicalPostQuantizedAWGNRealJoint μ v n).toProbabilityMeasure)
      atTop (nhds (GaussianZ.awgnJoint μ v).toProbabilityMeasure) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hleft (n : ℕ) :
      (∫ p, f p ∂(physicalPostQuantizedAWGNRealJoint μ v n)) =
        ∫ p, f (postInputMap n p) ∂(μ.prod (gaussianReal 0 v)) := by
    change (∫ p, f p ∂(μ.prod (gaussianReal 0 v)).map (postInputMap n)) = _
    exact integral_map (measurable_postInputMap n).aemeasurable
      f.continuous.aestronglyMeasurable
  have hright :
      (∫ p, f p ∂(GaussianZ.awgnJoint μ v)) =
        ∫ p, f (p.1, p.1 + p.2) ∂(μ.prod (gaussianReal 0 v)) := by
    rw [GaussianZ.awgnJoint, integral_map
      (MeasurableEquiv.shearAddRight ℝ).measurable.aemeasurable
      f.continuous.aestronglyMeasurable]
    rfl
  simp only [Measure.coe_toProbabilityMeasure]
  simp_rw [hleft]
  rw [hright]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
  · filter_upwards with n
    exact (f.continuous.measurable.comp (measurable_postInputMap n)).aestronglyMeasurable
  · filter_upwards with n
    filter_upwards with p
    exact f.norm_coe_le_norm _
  · exact integrable_const _
  · filter_upwards with p
    exact f.continuous.continuousAt.tendsto.comp (tendsto_postInputMap p)

/-- One-sided information convergence for the actual post-input channels.
This is the direction needed for strict-sub-capacity coding: every value below
the original AWGN mutual information is eventually exceeded. -/
theorem jointMutualInformation_le_liminf_physicalPostQuantizedAWGNRealJoint
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) :
    GaussianZ.jointMutualInformation (GaussianZ.awgnJoint μ v) ≤
      liminf (fun n ↦ GaussianZ.jointMutualInformation
        (physicalPostQuantizedAWGNRealJoint μ v n)) atTop := by
  have h := GaussianZ.RD.Attainment.mutualInformation_le_liminf_of_tendsto
    (tendsto_physicalPostQuantizedAWGNRealJoint μ v)
  simpa only [GaussianZ.RD.Attainment.mutualInformation,
    GaussianZ.RD.Attainment.productReference, GaussianZ.jointMutualInformation,
    ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_map,
    Measure.coe_toProbabilityMeasure] using h

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) [NeZero v] (n : ℕ) :
    IsProbabilityMeasure (physicalPostQuantizedAWGNJoint μ v n) := by
  unfold physicalPostQuantizedAWGNJoint
  infer_instance

/-- Coercing the finite real-alphabet law into `ℝ × ℝ` gives exactly the
representative used in the weak-convergence theorem. -/
theorem physicalPostQuantizedAWGNJoint_map_coe
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) [NeZero v] (n : ℕ) :
    (physicalPostQuantizedAWGNJoint μ v n).map
      (Prod.map (fun x : PhysicalQuantizerAlphabet n ↦ (x : ℝ))
        (fun y : PhysicalQuantizerAlphabet n ↦ (y : ℝ))) =
      physicalPostQuantizedAWGNRealJoint μ v n := by
  let F : ℝ × ℝ → PhysicalQuantizerAlphabet n × PhysicalQuantizerAlphabet n := fun p ↦
    (physicalQuantizerSymbol n p.1,
      physicalQuantizerSymbol n (physicalQuantizer n p.1 + p.2))
  let e : PhysicalQuantizerAlphabet n × PhysicalQuantizerAlphabet n → ℝ × ℝ :=
    Prod.map (fun x : PhysicalQuantizerAlphabet n ↦ (x : ℝ))
      (fun y : PhysicalQuantizerAlphabet n ↦ (y : ℝ))
  have hF : Measurable F :=
    (measurable_physicalQuantizerSymbol n).comp measurable_fst |>.prodMk
      ((measurable_physicalQuantizerSymbol n).comp
        (((measurable_physicalQuantizer n).comp measurable_fst).add measurable_snd))
  have he : Measurable e := measurable_subtype_coe.prodMap measurable_subtype_coe
  change ((μ.prod (gaussianReal 0 v)).map F).map e = _
  rw [Measure.map_map he hF]
  rfl

/-- The finite-channel information dominates its real representative, by the
ordinary data-processing inequality. -/
theorem jointMutualInformation_real_le_physicalPostQuantizedAWGNJoint
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) [NeZero v] (n : ℕ) :
    GaussianZ.jointMutualInformation (physicalPostQuantizedAWGNRealJoint μ v n) ≤
      GaussianZ.jointMutualInformation (physicalPostQuantizedAWGNJoint μ v n) := by
  rw [← physicalPostQuantizedAWGNJoint_map_coe]
  exact GaussianZ.jointMutualInformation_map_le _ _ _
    measurable_subtype_coe measurable_subtype_coe

/-- One-sided information convergence for the actual finite laws
`(Q_nX, Q_n(Q_nX+Z))`, not for the different fixed-joint quantization. -/
theorem jointMutualInformation_le_liminf_physicalPostQuantizedAWGNJoint
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) [NeZero v] :
    GaussianZ.jointMutualInformation (GaussianZ.awgnJoint μ v) ≤
      liminf (fun n ↦ GaussianZ.jointMutualInformation
        (physicalPostQuantizedAWGNJoint μ v n)) atTop := by
  apply (jointMutualInformation_le_liminf_physicalPostQuantizedAWGNRealJoint μ v).trans
  exact liminf_le_liminf (Filter.Eventually.of_forall fun n ↦
    jointMutualInformation_real_le_physicalPostQuantizedAWGNJoint μ v n)

/-- Every extended-real value strictly below the original channel information
is eventually exceeded by the genuine post-input finite laws. -/
theorem eventually_lt_physicalPostQuantizedAWGNJoint
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) [NeZero v]
    {a : ℝ≥0∞} (ha : a < GaussianZ.jointMutualInformation (GaussianZ.awgnJoint μ v)) :
    ∀ᶠ n in atTop, a < GaussianZ.jointMutualInformation
      (physicalPostQuantizedAWGNJoint μ v n) :=
  eventually_lt_of_lt_liminf
    (ha.trans_le (jointMutualInformation_le_liminf_physicalPostQuantizedAWGNJoint μ v))

/-- Finite joint-PMF mutual information is finite. -/
theorem jointMutualInformation_jointPMF_ne_top
    {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (p : PMF X) (W : X → PMF Y) :
    GaussianZ.jointMutualInformation (jointPMF p W).toMeasure ≠ ∞ := by
  have hfst : (jointPMF p W).toMeasure.map Prod.fst = p.toMeasure := by
    rw [PMF.toMeasure_map Prod.fst _ (measurable_of_finite _), jointPMF_map_fst]
  have hsnd : (jointPMF p W).toMeasure.map Prod.snd = (outputPMF p W).toMeasure := by
    rw [PMF.toMeasure_map Prod.snd _ (measurable_of_finite _), jointPMF_map_snd]
  rw [GaussianZ.jointMutualInformation, hfst, hsnd, ← pairPMF_toMeasure]
  exact klDiv_ne_top
    (pmf_absolutelyContinuous_toMeasure _ _ (jointPMF_absolutelyContinuous_pairPMF p W))
    Integrable.of_finite

/-- Finiteness of the actual post-input finite joint mutual information. -/
theorem jointMutualInformation_physicalPostQuantizedAWGNJoint_ne_top
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) [NeZero v] (n : ℕ) :
    GaussianZ.jointMutualInformation (physicalPostQuantizedAWGNJoint μ v n) ≠ ∞ := by
  rw [← jointPMF_physicalQuantizedAWGN]
  exact jointMutualInformation_jointPMF_ne_top _ _

/-- Real strict-rate form for the exact finite DMC after input quantization. -/
theorem eventually_lt_dmcMutualInformation_physicalQuantizedAWGN
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) [NeZero v]
    {R : ℝ} (hR : ENNReal.ofReal R <
      GaussianZ.jointMutualInformation (GaussianZ.awgnJoint μ v)) :
    ∀ᶠ n in atTop, R < dmcMutualInformation (physicalQuantizedInputPMF μ n)
      (physicalQuantizedAWGNChannel v n) := by
  by_cases hR0 : 0 ≤ R
  · filter_upwards [eventually_lt_physicalPostQuantizedAWGNJoint μ v hR] with n hn
    rw [dmcMutualInformation_physicalQuantizedAWGN_eq]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hR0
      (jointMutualInformation_physicalPostQuantizedAWGNJoint_ne_top μ v n)).mp hn
  · have hRneg : R < 0 := lt_of_not_ge hR0
    filter_upwards with n
    rw [dmcMutualInformation_physicalQuantizedAWGN_eq]
    exact hRneg.trans_le ENNReal.toReal_nonneg

/-- Direction-B achievability input for scalar Gaussian signaling: every real
rate strictly below the Gaussian AWGN information is eventually strictly below
the information of the actual finite post-input channel. -/
theorem eventually_lt_dmcMutualInformation_physicalQuantizedAWGN_gaussian
    (v : ℝ≥0) {R : ℝ}
    (hR : R < (1 / 2 : ℝ) * Real.log (1 + (v : ℝ))) :
    ∀ᶠ n in atTop, R < dmcMutualInformation
      (physicalQuantizedInputPMF (gaussianReal 0 v) n)
      (physicalQuantizedAWGNChannel 1 n) := by
  have hlimit : GaussianZ.jointMutualInformation
      (GaussianZ.awgnJoint (gaussianReal 0 v) 1) =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + (v : ℝ))) := by
    rw [← toReal_jointMutualInformation_awgnJoint_gaussian v,
      ENNReal.ofReal_toReal (jointMutualInformation_awgnJoint_gaussian_ne_top v)]
  by_cases hR0 : 0 ≤ R
  · apply eventually_lt_dmcMutualInformation_physicalQuantizedAWGN
    rw [hlimit]
    exact (ENNReal.ofReal_lt_ofReal_iff (hR0.trans_lt hR)).mpr hR
  · have hRneg : R < 0 := lt_of_not_ge hR0
    filter_upwards with n
    rw [dmcMutualInformation_physicalQuantizedAWGN_eq]
    exact hRneg.trans_le ENNReal.toReal_nonneg

/-- In particular, a suitable finite real input/output quantizer exists at
every strict Gaussian-information gap. -/
theorem exists_physicalQuantizedAWGN_dmcMutualInformation_gt_gaussian
    (v : ℝ≥0) {R : ℝ}
    (hR : R < (1 / 2 : ℝ) * Real.log (1 + (v : ℝ))) :
    ∃ n : ℕ, R < dmcMutualInformation
      (physicalQuantizedInputPMF (gaussianReal 0 v) n)
      (physicalQuantizedAWGNChannel 1 n) := by
  have h := eventually_lt_dmcMutualInformation_physicalQuantizedAWGN_gaussian v hR
  obtain ⟨n, hn⟩ := h.exists
  exact ⟨n, hn⟩

end

end GaussianZ.InformationApproximation

#print axioms GaussianZ.InformationApproximation.tendsto_physicalPostQuantizedAWGNRealJoint
#print axioms GaussianZ.InformationApproximation.jointMutualInformation_le_liminf_physicalPostQuantizedAWGNRealJoint
#print axioms GaussianZ.InformationApproximation.jointMutualInformation_le_liminf_physicalPostQuantizedAWGNJoint
#print axioms GaussianZ.InformationApproximation.eventually_lt_physicalPostQuantizedAWGNJoint
#print axioms GaussianZ.InformationApproximation.jointMutualInformation_jointPMF_ne_top
#print axioms GaussianZ.InformationApproximation.jointMutualInformation_physicalPostQuantizedAWGNJoint_ne_top
#print axioms GaussianZ.InformationApproximation.eventually_lt_dmcMutualInformation_physicalQuantizedAWGN
#print axioms GaussianZ.InformationApproximation.eventually_lt_dmcMutualInformation_physicalQuantizedAWGN_gaussian
#print axioms GaussianZ.InformationApproximation.exists_physicalQuantizedAWGN_dmcMutualInformation_gt_gaussian
