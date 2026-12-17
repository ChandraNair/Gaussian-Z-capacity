import GaussianZ.ResidualGaussianInformationDensity
import GaussianZ.GaussianBlockThreshold
import GaussianZ.ProductGaussian

/-!
# Finite real threshold codes for arbitrary nondegenerate AWGN noise

All Gaussian measures below are the independent codebook-drawing and physical
noise laws before selection.  The resulting books are finite and deterministic.
-/

namespace GaussianZ.ResidualGaussianBlock

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal
open GaussianZ.ProductGaussian

abbrev inputLaw (p : ℝ≥0) (n : ℕ) : Measure (Fin n → ℝ) :=
  DirectGaussianBlock.inputLaw p n

abbrev noiseLaw (s : ℝ≥0) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ gaussianReal 0 s)

/-- Finite-coordinate AWGN kernel with actual noise power `s` in every coordinate. -/
noncomputable def residualPiAWGNKernel (s : ℝ≥0) {n : ℕ} :
    Kernel (Fin n → ℝ) (Fin n → ℝ) :=
  GaussianZ.RegularChannel.memorylessKernel (noiseLaw s n)
    (fun q ↦ q.1 + q.2) measurable_add

instance residualPiAWGNKernel.instIsMarkovKernel (s : ℝ≥0) {n : ℕ} :
    IsMarkovKernel (residualPiAWGNKernel s (n := n)) := by
  rw [residualPiAWGNKernel]
  infer_instance

instance residualPiAWGNKernel.instIsFiniteKernel (s : ℝ≥0) {n : ℕ} :
    IsFiniteKernel (residualPiAWGNKernel s (n := n)) := by
  rw [residualPiAWGNKernel]
  infer_instance

@[simp] lemma residualPiAWGNKernel_apply (s : ℝ≥0) {n : ℕ} (x : Fin n → ℝ) :
    residualPiAWGNKernel s x = Measure.pi (fun i ↦ gaussianReal (x i) s) := by
  rw [residualPiAWGNKernel, GaussianZ.RegularChannel.memorylessKernel_apply_measure]
  have hmap := Measure.pi_map_pi (μ := fun _ : Fin n ↦ gaussianReal 0 s)
    (f := fun i z ↦ x i + z) (fun i ↦ (measurable_const_add (x i)).aemeasurable)
  have hfun : (fun z : Fin n → ℝ ↦ x + z) = fun z i ↦ x i + z i := by
    funext z i
    rfl
  rw [hfun]
  simpa only [zero_add, gaussianReal_map_const_add] using hmap

abbrev pairEquiv (n : ℕ) : (Fin n → ℝ × ℝ) ≃ᵐ (Fin n → ℝ) × (Fin n → ℝ) :=
  DirectGaussianBlock.pairEquiv n

abbrev blockJoint (p s : ℝ≥0) (n : ℕ) : Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  inputLaw p n ⊗ₘ residualPiAWGNKernel s

abbrev blockReference (p s : ℝ≥0) (n : ℕ) : Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  RealMeasureCoding.reference (inputLaw p n) (residualPiAWGNKernel s)

/-- The general-noise block law is exactly the product of the scalar laws. -/
lemma map_pi_joint_pairEquiv (p s : ℝ≥0) (n : ℕ) :
    (Measure.pi (fun _ : Fin n ↦ ResidualGaussian.joint p s)).map (pairEquiv n) =
      blockJoint p s n := by
  let Q : Measure ℝ := gaussianReal 0 p
  let N : Measure ℝ := gaussianReal 0 s
  let S : Fin n → Measure (ℝ × ℝ) := fun _ ↦ Q.prod N
  let F : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun q i ↦
    MeasurableEquiv.shearAddRight ℝ (q i)
  let G := MeasurableEquiv.shearAddRight (Fin n → ℝ)
  have hF : Measurable F := by fun_prop
  have hpi : (Measure.pi (fun _ : Fin n ↦ ResidualGaussian.joint p s)) =
      (Measure.pi S).map F := by
    symm
    exact Measure.pi_map_pi (fun _ ↦ (MeasurableEquiv.shearAddRight ℝ).measurable.aemeasurable)
  have harr := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ ↦ Q) (fun _ ↦ N)
  have hker : GaussianZ.translationKernel (noiseLaw s n) = residualPiAWGNKernel s := by
    apply Kernel.ext
    intro x
    rw [residualPiAWGNKernel, GaussianZ.RegularChannel.memorylessKernel_apply_measure,
      GaussianZ.translationKernel_apply]
  have hcomm : (pairEquiv n ∘ F) = G ∘ pairEquiv n := by
    funext q
    rfl
  calc
    (Measure.pi (fun _ : Fin n ↦ ResidualGaussian.joint p s)).map (pairEquiv n) =
        ((Measure.pi S).map F).map (pairEquiv n) := by rw [← hpi]
    _ = (Measure.pi S).map ((pairEquiv n) ∘ F) :=
      Measure.map_map (pairEquiv n).measurable hF
    _ = (Measure.pi S).map (G ∘ pairEquiv n) := by rw [hcomm]
    _ = ((Measure.pi S).map (pairEquiv n)).map G :=
      (Measure.map_map (MeasurableEquiv.shearAddRight (Fin n → ℝ)).measurable
        (pairEquiv n).measurable).symm
    _ = ((inputLaw p n).prod (noiseLaw s n)).map G := by rw [harr.map_eq]
    _ = GaussianZ.translationJoint (inputLaw p n) (noiseLaw s n) := rfl
    _ = inputLaw p n ⊗ₘ GaussianZ.translationKernel (noiseLaw s n) :=
      (GaussianZ.compProd_translationKernel (inputLaw p n) (noiseLaw s n)).symm
    _ = blockJoint p s n := by rw [hker]

lemma blockJoint_snd (p s : ℝ≥0) (n : ℕ) :
    (blockJoint p s n).snd =
      Measure.pi (fun _ : Fin n ↦ (ResidualGaussian.joint p s).snd) := by
  rw [← map_pi_joint_pairEquiv p s n, Measure.snd,
    Measure.map_map measurable_snd (pairEquiv n).measurable]
  exact Measure.pi_map_pi (fun _ ↦ measurable_snd.aemeasurable)

lemma map_pi_reference_pairEquiv (p s : ℝ≥0) (n : ℕ) :
    (Measure.pi (fun _ : Fin n ↦ ResidualGaussian.reference p s)).map (pairEquiv n) =
      blockReference p s n := by
  let harr := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ ↦ gaussianReal 0 p) (fun _ ↦ (ResidualGaussian.joint p s).snd)
  calc
    _ = (inputLaw p n).prod
        (Measure.pi (fun _ : Fin n ↦ (ResidualGaussian.joint p s).snd)) := harr.map_eq
    _ = (inputLaw p n).prod (blockJoint p s n).snd := by rw [blockJoint_snd]
    _ = blockReference p s n := rfl

lemma blockJoint_absolutelyContinuous_blockReference (p s : ℝ≥0) (hs : s ≠ 0) (n : ℕ) :
    blockJoint p s n ≪ blockReference p s n := by
  have h := ProductInformationDensity.absolutelyContinuous_pi_of_ac
    (fun _ : Fin n ↦ ResidualGaussian.joint p s)
    (fun _ : Fin n ↦ ResidualGaussian.reference p s)
    (fun _ ↦ ResidualGaussian.joint_absolutelyContinuous_reference p s hs)
  have hm := h.map (pairEquiv n).measurable
  rwa [map_pi_joint_pairEquiv, map_pi_reference_pairEquiv] at hm

lemma likelihood_pairEquiv (p s : ℝ≥0) (hs : s ≠ 0) (n : ℕ) :
    (fun q : Fin n → ℝ × ℝ ↦ RealMeasureCoding.likelihood (inputLaw p n)
      (residualPiAWGNKernel s) (pairEquiv n q)) =ᵐ[
        Measure.pi (fun _ : Fin n ↦ ResidualGaussian.reference p s)]
      (fun q ↦ ∏ i, (ResidualGaussian.joint p s).rnDeriv
        (ResidualGaussian.reference p s) (q i)) := by
  have ht := (pairEquiv n).measurableEmbedding.rnDeriv_map
    (Measure.pi (fun _ : Fin n ↦ ResidualGaussian.joint p s))
    (Measure.pi (fun _ : Fin n ↦ ResidualGaussian.reference p s))
  rw [map_pi_joint_pairEquiv, map_pi_reference_pairEquiv] at ht
  have hp := ProductInformationDensity.rnDeriv_pi_of_ac
    (fun _ : Fin n ↦ ResidualGaussian.joint p s)
    (fun _ : Fin n ↦ ResidualGaussian.reference p s)
    (fun _ ↦ ResidualGaussian.joint_absolutelyContinuous_reference p s hs)
  filter_upwards [ht, hp] with q hq hqp
  exact hq.trans hqp

lemma scalarLikelihood_pos_ae (p s : ℝ≥0) (hs : s ≠ 0) (i : Fin n) :
    ∀ᵐ q ∂Measure.pi (fun _ : Fin n ↦ ResidualGaussian.joint p s),
      0 < (ResidualGaussian.joint p s).rnDeriv (ResidualGaussian.reference p s) (q i) := by
  have h := Measure.rnDeriv_pos (ResidualGaussian.joint_absolutelyContinuous_reference p s hs)
  exact (measurePreserving_eval (fun _ : Fin n ↦ ResidualGaussian.joint p s) i).quasiMeasurePreserving.ae h

lemma scalarLikelihood_ne_top_ae (p s : ℝ≥0) (hs : s ≠ 0) (i : Fin n) :
    ∀ᵐ q ∂Measure.pi (fun _ : Fin n ↦ ResidualGaussian.joint p s),
      (ResidualGaussian.joint p s).rnDeriv (ResidualGaussian.reference p s) (q i) ≠ ∞ := by
  have h := (ResidualGaussian.joint_absolutelyContinuous_reference p s hs).ae_le
    (Measure.rnDeriv_ne_top (ResidualGaussian.joint p s) (ResidualGaussian.reference p s))
  exact (measurePreserving_eval (fun _ : Fin n ↦ ResidualGaussian.joint p s) i).quasiMeasurePreserving.ae h

lemma ae_log_product_likelihood (p s : ℝ≥0) (hs : s ≠ 0) (n : ℕ) :
    ∀ᵐ q ∂Measure.pi (fun _ : Fin n ↦ ResidualGaussian.joint p s),
      Real.log ((∏ i, (ResidualGaussian.joint p s).rnDeriv
        (ResidualGaussian.reference p s) (q i)).toReal) =
      ∑ i, ResidualGaussian.informationDensity p s (q i) := by
  have hp : ∀ᵐ q ∂Measure.pi (fun _ : Fin n ↦ ResidualGaussian.joint p s),
      ∀ i, 0 < (ResidualGaussian.joint p s).rnDeriv
        (ResidualGaussian.reference p s) (q i) := by
    exact ae_all_iff.2 fun i ↦ scalarLikelihood_pos_ae p s hs i
  have ht : ∀ᵐ q ∂Measure.pi (fun _ : Fin n ↦ ResidualGaussian.joint p s),
      ∀ i, (ResidualGaussian.joint p s).rnDeriv
        (ResidualGaussian.reference p s) (q i) ≠ ∞ := by
    exact ae_all_iff.2 fun i ↦ scalarLikelihood_ne_top_ae p s hs i
  filter_upwards [hp, ht] with q hq hqt
  rw [ENNReal.toReal_prod, Real.log_prod]
  · rfl
  · intro i _
    exact (ENNReal.toReal_pos (ne_of_gt (hq i)) (hqt i)).ne'

lemma trueThresholdMass_block_eq_log_sum (p s : ℝ≥0) (hs : s ≠ 0) (n : ℕ)
    {r : ℝ≥0} (hr : 0 < r) :
    RealMeasureCoding.trueThresholdMass (inputLaw p n) (residualPiAWGNKernel s) r =
      (Measure.pi (fun _ : Fin n ↦ ResidualGaussian.joint p s))
        {q | ∑ i, ResidualGaussian.informationDensity p s (q i) < Real.log (r : ℝ)} := by
  have hac := ProductInformationDensity.absolutelyContinuous_pi_of_ac
    (fun _ : Fin n ↦ ResidualGaussian.joint p s)
    (fun _ : Fin n ↦ ResidualGaussian.reference p s)
    (fun _ ↦ ResidualGaussian.joint_absolutelyContinuous_reference p s hs)
  have hset : MeasurableSet {q : (Fin n → ℝ) × (Fin n → ℝ) |
      RealMeasureCoding.likelihood (inputLaw p n) (residualPiAWGNKernel s) q <
        (r : ℝ≥0∞)} :=
    measurableSet_lt (Measure.measurable_rnDeriv _ _) measurable_const
  change (blockJoint p s n) {q | RealMeasureCoding.likelihood (inputLaw p n)
    (residualPiAWGNKernel s) q < (r : ℝ≥0∞)} = _
  rw [← map_pi_joint_pairEquiv p s n, Measure.map_apply (pairEquiv n).measurable hset]
  apply measure_congr
  have hl := hac.ae_le (likelihood_pairEquiv p s hs n)
  have hp : ∀ᵐ q ∂Measure.pi (fun _ : Fin n ↦ ResidualGaussian.joint p s),
      ∀ i, 0 < (ResidualGaussian.joint p s).rnDeriv
        (ResidualGaussian.reference p s) (q i) := by
    exact ae_all_iff.2 fun i ↦ scalarLikelihood_pos_ae p s hs i
  have ht : ∀ᵐ q ∂Measure.pi (fun _ : Fin n ↦ ResidualGaussian.joint p s),
      ∀ i, (ResidualGaussian.joint p s).rnDeriv
        (ResidualGaussian.reference p s) (q i) ≠ ∞ := by
    exact ae_all_iff.2 fun i ↦ scalarLikelihood_ne_top_ae p s hs i
  filter_upwards [hl, ae_log_product_likelihood p s hs n, hp, ht] with q hq hlog hqpos hqtop
  apply propext
  change (RealMeasureCoding.likelihood (inputLaw p n) (residualPiAWGNKernel s)
    (pairEquiv n q) < (r : ℝ≥0∞)) ↔ _
  rw [hq, ← hlog]
  have hfin : (∏ i, (ResidualGaussian.joint p s).rnDeriv
      (ResidualGaussian.reference p s) (q i)) ≠ ∞ :=
    ENNReal.prod_ne_top fun i _ ↦ hqtop i
  have hx : 0 < (∏ i, (ResidualGaussian.joint p s).rnDeriv
      (ResidualGaussian.reference p s) (q i)).toReal := by
    rw [ENNReal.toReal_prod]
    exact Finset.prod_pos fun i _ ↦ ENNReal.toReal_pos (ne_of_gt (hqpos i)) (hqtop i)
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [← ENNReal.toReal_lt_toReal hfin ENNReal.coe_ne_top, Real.log_lt_log_iff hx hrR]
  simp only [ENNReal.coe_toReal]

lemma map_infinitePi_project (p s : ℝ≥0) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ ResidualGaussian.joint p s)).map
      (DirectGaussianBlock.project n) =
      Measure.pi (fun _ : Fin n ↦ ResidualGaussian.joint p s) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : ↥(Finset.range n) ↦ ℝ × ℝ)
    (DirectGaussianBlock.finRangeEquiv n)
  have hproj : DirectGaussianBlock.project n = e.symm ∘ (Finset.range n).restrict := by
    funext ω i
    rfl
  rw [hproj, ← Measure.map_map e.symm.measurable (measurable_restrict _),
    Measure.infinitePi_map_restrict]
  have hp := (measurePreserving_piCongrLeft
    (fun _ : ↥(Finset.range n) ↦ ResidualGaussian.joint p s)
    (DirectGaussianBlock.finRangeEquiv n)).symm
  exact hp.map_eq

lemma trueThresholdMass_toReal_eq_infinite_sum (p s : ℝ≥0) (hs : s ≠ 0) (n : ℕ)
    {r : ℝ≥0} (hr : 0 < r) :
    (RealMeasureCoding.trueThresholdMass (inputLaw p n) (residualPiAWGNKernel s) r).toReal =
      (Measure.infinitePi (fun _ : ℕ ↦ ResidualGaussian.joint p s)).real {ω |
        ∑ i ∈ Finset.range n, ResidualGaussian.informationDensity p s (ω i) <
          Real.log (r : ℝ)} := by
  rw [trueThresholdMass_block_eq_log_sum p s hs n hr]
  let S : Set (Fin n → ℝ × ℝ) := {q |
    (∑ i, ResidualGaussian.informationDensity p s (q i)) < Real.log (r : ℝ)}
  have hinfo : Measurable (ResidualGaussian.informationDensity p s) :=
    ResidualGaussian.measurable_informationDensity p s
  have hS : MeasurableSet S := by
    apply measurableSet_lt
    · exact Finset.measurable_sum _ (fun i _ ↦ hinfo.comp (measurable_pi_apply i))
    · exact measurable_const
  change (Measure.pi (fun _ : Fin n ↦ ResidualGaussian.joint p s)).real S = _
  calc
    (Measure.pi (fun _ : Fin n ↦ ResidualGaussian.joint p s)).real S =
        ((Measure.infinitePi (fun _ : ℕ ↦ ResidualGaussian.joint p s)).map
          (DirectGaussianBlock.project n)).real S := by rw [map_infinitePi_project]
    _ = (Measure.infinitePi (fun _ : ℕ ↦ ResidualGaussian.joint p s)).real
        ((DirectGaussianBlock.project n) ⁻¹' S) :=
      map_measureReal_apply (DirectGaussianBlock.measurable_project n) hS
    _ = _ := by
      apply measureReal_congr
      filter_upwards with ω
      apply propext
      change ((∑ i : Fin n, ResidualGaussian.informationDensity p s (ω (i : ℕ))) <
        Real.log (r : ℝ)) ↔ _
      rw [Fin.sum_univ_eq_sum_range
        (fun j : ℕ ↦ ResidualGaussian.informationDensity p s (ω j)) n]

end
end GaussianZ.ResidualGaussianBlock

#print axioms GaussianZ.ResidualGaussianBlock.map_pi_joint_pairEquiv
#print axioms GaussianZ.ResidualGaussianBlock.map_pi_reference_pairEquiv
#print axioms GaussianZ.ResidualGaussianBlock.blockJoint_absolutelyContinuous_blockReference
#print axioms GaussianZ.ResidualGaussianBlock.likelihood_pairEquiv
#print axioms GaussianZ.ResidualGaussianBlock.ae_log_product_likelihood
#print axioms GaussianZ.ResidualGaussianBlock.trueThresholdMass_block_eq_log_sum
#print axioms GaussianZ.ResidualGaussianBlock.map_infinitePi_project
#print axioms GaussianZ.ResidualGaussianBlock.trueThresholdMass_toReal_eq_infinite_sum


namespace GaussianZ.ResidualGaussianBlock

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal
open GaussianZ.PositiveRateBase

/-- The true information-threshold failure vanishes below the exact SNR capacity. -/
lemma tendsto_trueThresholdMass_below_capacity (p s : ℝ≥0) (hs : s ≠ 0) {R : ℝ}
    (hR : 0 < R) (hRC : R < (1 / 2 : ℝ) * Real.log (1 + (p : ℝ) / (s : ℝ))) :
    Tendsto (fun n : ℕ ↦ (RealMeasureCoding.trueThresholdMass (inputLaw p n)
      (residualPiAWGNKernel s) (DirectGaussianBlock.gaussianThreshold R n)).toReal)
      atTop (nhds 0) := by
  let C : ℝ := (1 / 2 : ℝ) * Real.log (1 + (p : ℝ) / (s : ℝ))
  have hmargin : 0 < C - R := sub_pos.mpr hRC
  have htail := ResidualGaussian.tendsto_measureReal_average_informationDensity_below
    p s hs hmargin
  have hcm : C - (C - R) = R := by ring
  rw [hcm] at htail
  apply htail.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [trueThresholdMass_toReal_eq_infinite_sum p s hs n
    (DirectGaussianBlock.gaussianThreshold_pos R n), DirectGaussianBlock.log_gaussianThreshold]
  apply measureReal_congr
  filter_upwards with ω
  apply propext
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  change (∑ i ∈ Finset.range n, ResidualGaussian.informationDensity p s (ω i)) /
      (n : ℝ) < R ↔
    ∑ i ∈ Finset.range n, ResidualGaussian.informationDensity p s (ω i) < (n : ℝ) * R
  constructor
  · intro h
    have h' := (div_lt_iff₀ hnR).mp h
    nlinarith
  · intro h
    apply (div_lt_iff₀ hnR).mpr
    nlinarith

/-- A finite real codebook chosen by actual likelihood-threshold packing. -/
noncomputable def selectedBelow (p s : ℝ≥0) (hs : s ≠ 0) (R T : ℝ) (n : ℕ) :
    Fin (floorPowTwoCard (R / Real.log 2) n) → (Fin n → ℝ) :=
  Classical.choose (RealMeasureCoding.exists_codebook_averageThresholdError_le_inv
    (M := floorPowTwoCard (R / Real.log 2) n)
    (inputLaw p n) (residualPiAWGNKernel s)
    (blockJoint_absolutelyContinuous_blockReference p s hs n)
    (DirectGaussianBlock.gaussianThreshold_pos T n))

lemma selectedBelow_spec (p s : ℝ≥0) (hs : s ≠ 0) (R T : ℝ) (n : ℕ) :
    RealMeasureCoding.averageThresholdError (inputLaw p n) (residualPiAWGNKernel s)
      (DirectGaussianBlock.gaussianThreshold T n) (selectedBelow p s hs R T n) ≤
      (RealMeasureCoding.trueThresholdMass (inputLaw p n) (residualPiAWGNKernel s)
        (DirectGaussianBlock.gaussianThreshold T n)).toReal +
      ((floorPowTwoCard (R / Real.log 2) n - 1 : ℕ) : ℝ) *
        (DirectGaussianBlock.gaussianThreshold T n : ℝ)⁻¹ :=
  Classical.choose_spec (RealMeasureCoding.exists_codebook_averageThresholdError_le_inv
    (M := floorPowTwoCard (R / Real.log 2) n)
    (inputLaw p n) (residualPiAWGNKernel s)
    (blockJoint_absolutelyContinuous_blockReference p s hs n)
    (DirectGaussianBlock.gaussianThreshold_pos T n))

/-- At exact logarithmic cardinality rate `R`, threshold error tends to zero.
This is deliberately not a power-constrained or common-book assertion. -/
lemma tendsto_selectedBelow_error_zero (p s : ℝ≥0) (hs : s ≠ 0) {R T : ℝ}
    (hR : 0 ≤ R) (hRT : R < T)
    (hTC : T < (1 / 2 : ℝ) * Real.log (1 + (p : ℝ) / (s : ℝ))) :
    Tendsto (fun n : ℕ ↦ RealMeasureCoding.averageThresholdError (inputLaw p n)
      (residualPiAWGNKernel s) (DirectGaussianBlock.gaussianThreshold T n)
      (selectedBelow p s hs R T n)) atTop (nhds 0) := by
  have hTpos : 0 < T := lt_of_le_of_lt hR hRT
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα : 0 ≤ R / Real.log 2 := div_nonneg hR hlog2.le
  have hdecay : R / Real.log 2 * Real.log 2 + Real.log (Real.exp (-T)) < 0 := by
    rw [Real.log_exp, div_mul_cancel₀ _ (ne_of_gt hlog2)]
    linarith
  have hwrong := tendsto_floorPowTwoCard_mul_pow_zero hα (Real.exp_pos (-T)) hdecay
  have hwrong' : Tendsto (fun n : ℕ ↦ (floorPowTwoCard (R / Real.log 2) n : ℝ) *
      (DirectGaussianBlock.gaussianThreshold T n : ℝ)⁻¹) atTop (nhds 0) := by
    apply hwrong.congr'
    exact Eventually.of_forall fun n ↦ by
      dsimp only
      rw [DirectGaussianBlock.gaussianThreshold_inv T n]
  have htrue := tendsto_trueThresholdMass_below_capacity p s hs hTpos hTC
  have hsum := htrue.add hwrong'
  rw [add_zero] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · apply Eventually.of_forall
    intro n
    unfold RealMeasureCoding.averageThresholdError RealMeasureCoding.messageThresholdError
    apply mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    exact Finset.sum_nonneg fun m _ ↦ measureReal_nonneg
  · apply Eventually.of_forall
    intro n
    refine (selectedBelow_spec p s hs R T n).trans ?_
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 (by positivity))
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr
      (NeZero.ne (floorPowTwoCard (R / Real.log 2) n)))]
    norm_num

lemma tendsto_selectedBelow_rate (p : ℝ≥0) {R : ℝ} (hR : 0 ≤ R) (T : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.log (floorPowTwoCard (R / Real.log 2) n) / (n : ℝ))
      atTop (nhds R) :=
  DirectGaussianBlock.tendsto_selectedBelow_rate p hR T

end
end GaussianZ.ResidualGaussianBlock

#print axioms GaussianZ.ResidualGaussianBlock.tendsto_trueThresholdMass_below_capacity
#print axioms GaussianZ.ResidualGaussianBlock.selectedBelow_spec
#print axioms GaussianZ.ResidualGaussianBlock.tendsto_selectedBelow_error_zero
#print axioms GaussianZ.ResidualGaussianBlock.tendsto_selectedBelow_rate
