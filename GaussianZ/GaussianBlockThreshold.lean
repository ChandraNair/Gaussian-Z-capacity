import GaussianZ.DirectGaussianInformationDensity
import GaussianZ.RealMeasureThresholdPacking
import GaussianZ.ProductInformationDensity
import GaussianZ.ProductGaussian

namespace GaussianZ.DirectGaussianBlock

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal
open GaussianZ.ProductGaussian

abbrev inputLaw (v : ℝ≥0) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ gaussianReal 0 v)

abbrev noiseLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)

abbrev pairEquiv (n : ℕ) : (Fin n → ℝ × ℝ) ≃ᵐ (Fin n → ℝ) × (Fin n → ℝ) :=
  MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)

abbrev blockJoint (v : ℝ≥0) (n : ℕ) : Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  inputLaw v n ⊗ₘ piAWGNKernel

abbrev blockReference (v : ℝ≥0) (n : ℕ) : Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  RealMeasureCoding.reference (inputLaw v n) piAWGNKernel

/-- The block Gaussian input/noise shear is exactly the finite product of the
scalar joint laws, transported to separate input and output function spaces. -/
lemma map_pi_joint_pairEquiv (v : ℝ≥0) (n : ℕ) :
    (Measure.pi (fun _ : Fin n ↦ DirectGaussian.joint v)).map (pairEquiv n) =
      blockJoint v n := by
  let Q : Measure ℝ := gaussianReal 0 v
  let N : Measure ℝ := gaussianReal 0 1
  let S : Fin n → Measure (ℝ × ℝ) := fun _ ↦ Q.prod N
  let F : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun p i ↦
    MeasurableEquiv.shearAddRight ℝ (p i)
  let G := MeasurableEquiv.shearAddRight (Fin n → ℝ)
  have hF : Measurable F := by fun_prop
  have hpi : (Measure.pi (fun _ : Fin n ↦ DirectGaussian.joint v)) =
      (Measure.pi S).map F := by
    symm
    exact Measure.pi_map_pi (fun _ ↦ (MeasurableEquiv.shearAddRight ℝ).measurable.aemeasurable)
  have harr := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ ↦ Q) (fun _ ↦ N)
  have hker : GaussianZ.translationKernel (noiseLaw n) = piAWGNKernel := by
    apply Kernel.ext
    intro x
    rw [piAWGNKernel, GaussianZ.RegularChannel.memorylessKernel_apply_measure,
      GaussianZ.translationKernel_apply]
  have hcomm : (pairEquiv n ∘ F) = G ∘ pairEquiv n := by
    funext p
    rfl
  calc
    (Measure.pi (fun _ : Fin n ↦ DirectGaussian.joint v)).map (pairEquiv n) =
        ((Measure.pi S).map F).map (pairEquiv n) := by rw [← hpi]
    _ = (Measure.pi S).map ((pairEquiv n) ∘ F) :=
      Measure.map_map (pairEquiv n).measurable hF
    _ = (Measure.pi S).map (G ∘ pairEquiv n) := by rw [hcomm]
    _ = ((Measure.pi S).map (pairEquiv n)).map G :=
      (Measure.map_map (MeasurableEquiv.shearAddRight (Fin n → ℝ)).measurable
        (pairEquiv n).measurable).symm
    _ = ((inputLaw v n).prod (noiseLaw n)).map G := by rw [harr.map_eq]
    _ = GaussianZ.translationJoint (inputLaw v n) (noiseLaw n) := rfl
    _ = inputLaw v n ⊗ₘ GaussianZ.translationKernel (noiseLaw n) :=
      (GaussianZ.compProd_translationKernel (inputLaw v n) (noiseLaw n)).symm
    _ = blockJoint v n := by rw [hker]

lemma blockJoint_snd (v : ℝ≥0) (n : ℕ) :
    (blockJoint v n).snd = Measure.pi (fun _ : Fin n ↦ (DirectGaussian.joint v).snd) := by
  rw [← map_pi_joint_pairEquiv v n, Measure.snd,
    Measure.map_map measurable_snd (pairEquiv n).measurable]
  exact Measure.pi_map_pi (fun _ ↦ measurable_snd.aemeasurable)

/-- The independent block input/output reference is likewise the finite
product of the scalar references. -/
lemma map_pi_reference_pairEquiv (v : ℝ≥0) (n : ℕ) :
    (Measure.pi (fun _ : Fin n ↦ DirectGaussian.reference v)).map (pairEquiv n) =
      blockReference v n := by
  let harr := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ ↦ gaussianReal 0 v) (fun _ ↦ (DirectGaussian.joint v).snd)
  calc
    _ = (inputLaw v n).prod
        (Measure.pi (fun _ : Fin n ↦ (DirectGaussian.joint v).snd)) := harr.map_eq
    _ = (inputLaw v n).prod (blockJoint v n).snd := by rw [blockJoint_snd]
    _ = blockReference v n := rfl

lemma blockJoint_absolutelyContinuous_blockReference (v : ℝ≥0) (n : ℕ) :
    blockJoint v n ≪ blockReference v n := by
  have h := ProductInformationDensity.absolutelyContinuous_pi_of_ac
    (fun _ : Fin n ↦ DirectGaussian.joint v) (fun _ : Fin n ↦ DirectGaussian.reference v)
    (fun _ ↦ DirectGaussian.joint_absolutelyContinuous_reference v)
  have hm := h.map (pairEquiv n).measurable
  rwa [map_pi_joint_pairEquiv, map_pi_reference_pairEquiv] at hm

/-- Block likelihood density is the coordinate product of scalar likelihoods
almost everywhere under the scalar independent reference. -/
lemma likelihood_pairEquiv (v : ℝ≥0) (n : ℕ) :
    (fun q : Fin n → ℝ × ℝ ↦ RealMeasureCoding.likelihood (inputLaw v n)
      piAWGNKernel (pairEquiv n q)) =ᵐ[Measure.pi (fun _ : Fin n ↦ DirectGaussian.reference v)]
      (fun q ↦ ∏ i, (DirectGaussian.joint v).rnDeriv (DirectGaussian.reference v) (q i)) := by
  have ht := (pairEquiv n).measurableEmbedding.rnDeriv_map
    (Measure.pi (fun _ : Fin n ↦ DirectGaussian.joint v))
    (Measure.pi (fun _ : Fin n ↦ DirectGaussian.reference v))
  rw [map_pi_joint_pairEquiv, map_pi_reference_pairEquiv] at ht
  have hp := ProductInformationDensity.rnDeriv_pi_of_ac
    (fun _ : Fin n ↦ DirectGaussian.joint v) (fun _ : Fin n ↦ DirectGaussian.reference v)
    (fun _ ↦ DirectGaussian.joint_absolutelyContinuous_reference v)
  filter_upwards [ht, hp] with q hq hqp
  exact hq.trans hqp


lemma scalarLikelihood_pos_ae (v : ℝ≥0) (i : Fin n) :
    ∀ᵐ q ∂Measure.pi (fun _ : Fin n ↦ DirectGaussian.joint v),
      0 < (DirectGaussian.joint v).rnDeriv (DirectGaussian.reference v) (q i) := by
  have h := Measure.rnDeriv_pos (DirectGaussian.joint_absolutelyContinuous_reference v)
  exact (measurePreserving_eval (fun _ : Fin n ↦ DirectGaussian.joint v) i).quasiMeasurePreserving.ae h

lemma scalarLikelihood_ne_top_ae (v : ℝ≥0) (i : Fin n) :
    ∀ᵐ q ∂Measure.pi (fun _ : Fin n ↦ DirectGaussian.joint v),
      (DirectGaussian.joint v).rnDeriv (DirectGaussian.reference v) (q i) ≠ ∞ := by
  have h := (DirectGaussian.joint_absolutelyContinuous_reference v).ae_le
    (Measure.rnDeriv_ne_top (DirectGaussian.joint v) (DirectGaussian.reference v))
  exact (measurePreserving_eval (fun _ : Fin n ↦ DirectGaussian.joint v) i).quasiMeasurePreserving.ae h

lemma ae_log_product_likelihood (v : ℝ≥0) (n : ℕ) :
    ∀ᵐ q ∂Measure.pi (fun _ : Fin n ↦ DirectGaussian.joint v),
      Real.log ((∏ i, (DirectGaussian.joint v).rnDeriv
        (DirectGaussian.reference v) (q i)).toReal) =
      ∑ i, DirectGaussian.informationDensity v (q i) := by
  have hp : ∀ᵐ q ∂Measure.pi (fun _ : Fin n ↦ DirectGaussian.joint v),
      ∀ i, 0 < (DirectGaussian.joint v).rnDeriv (DirectGaussian.reference v) (q i) := by
    exact ae_all_iff.2 fun i ↦ scalarLikelihood_pos_ae v i
  have ht : ∀ᵐ q ∂Measure.pi (fun _ : Fin n ↦ DirectGaussian.joint v),
      ∀ i, (DirectGaussian.joint v).rnDeriv (DirectGaussian.reference v) (q i) ≠ ∞ := by
    exact ae_all_iff.2 fun i ↦ scalarLikelihood_ne_top_ae v i
  filter_upwards [hp, ht] with q hq hqt
  rw [ENNReal.toReal_prod, Real.log_prod]
  · rfl
  · intro i _
    exact (ENNReal.toReal_pos (ne_of_gt (hq i)) (hqt i)).ne'



lemma trueThresholdMass_block_eq_log_sum (v : ℝ≥0) (n : ℕ)
    {r : ℝ≥0} (hr : 0 < r) :
    RealMeasureCoding.trueThresholdMass (inputLaw v n) piAWGNKernel r =
      (Measure.pi (fun _ : Fin n ↦ DirectGaussian.joint v))
        {q | ∑ i, DirectGaussian.informationDensity v (q i) < Real.log (r : ℝ)} := by
  have hac := ProductInformationDensity.absolutelyContinuous_pi_of_ac
    (fun _ : Fin n ↦ DirectGaussian.joint v) (fun _ : Fin n ↦ DirectGaussian.reference v)
    (fun _ ↦ DirectGaussian.joint_absolutelyContinuous_reference v)
  have hset : MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) |
      RealMeasureCoding.likelihood (inputLaw v n) piAWGNKernel p < (r : ℝ≥0∞)} :=
    measurableSet_lt (Measure.measurable_rnDeriv _ _) measurable_const
  change (blockJoint v n) {p | RealMeasureCoding.likelihood (inputLaw v n)
    piAWGNKernel p < (r : ℝ≥0∞)} = _
  rw [← map_pi_joint_pairEquiv v n, Measure.map_apply (pairEquiv n).measurable hset]
  apply measure_congr
  have hl := hac.ae_le (likelihood_pairEquiv v n)
  have hp : ∀ᵐ q ∂Measure.pi (fun _ : Fin n ↦ DirectGaussian.joint v),
      ∀ i, 0 < (DirectGaussian.joint v).rnDeriv (DirectGaussian.reference v) (q i) := by
    exact ae_all_iff.2 fun i ↦ scalarLikelihood_pos_ae v i
  have ht : ∀ᵐ q ∂Measure.pi (fun _ : Fin n ↦ DirectGaussian.joint v),
      ∀ i, (DirectGaussian.joint v).rnDeriv (DirectGaussian.reference v) (q i) ≠ ∞ := by
    exact ae_all_iff.2 fun i ↦ scalarLikelihood_ne_top_ae v i
  filter_upwards [hl, ae_log_product_likelihood v n, hp, ht] with q hq hlog hqpos hqtop
  apply propext
  change (RealMeasureCoding.likelihood (inputLaw v n) piAWGNKernel (pairEquiv n q) <
    (r : ℝ≥0∞)) ↔ _
  rw [hq, ← hlog]
  have hfin : (∏ i, (DirectGaussian.joint v).rnDeriv (DirectGaussian.reference v) (q i)) ≠ ∞ :=
    ENNReal.prod_ne_top fun i _ ↦ hqtop i
  have hx : 0 < (∏ i, (DirectGaussian.joint v).rnDeriv (DirectGaussian.reference v) (q i)).toReal := by
    rw [ENNReal.toReal_prod]
    exact Finset.prod_pos fun i _ ↦ ENNReal.toReal_pos (ne_of_gt (hqpos i)) (hqtop i)
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [← ENNReal.toReal_lt_toReal hfin ENNReal.coe_ne_top, Real.log_lt_log_iff hx hrR]
  simp only [ENNReal.coe_toReal]


/-- Canonical equivalence between `Fin n` and the finite-range subtype. -/
def finRangeEquiv (n : ℕ) : Fin n ≃ ↥(Finset.range n) where
  toFun i := ⟨i, Finset.mem_range.mpr i.isLt⟩
  invFun i := ⟨i, Finset.mem_range.mp i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- First-`n` coordinates of an infinite sequence. -/
def project (n : ℕ) : (ℕ → ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun ω i ↦ ω i

lemma measurable_project (n : ℕ) : Measurable (project n) := by
  apply measurable_pi_iff.2
  intro i
  exact measurable_pi_apply (i : ℕ)

lemma map_infinitePi_project (v : ℝ≥0) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ DirectGaussian.joint v)).map (project n) =
      Measure.pi (fun _ : Fin n ↦ DirectGaussian.joint v) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : ↥(Finset.range n) ↦ ℝ × ℝ) (finRangeEquiv n)
  have hproj : project n = e.symm ∘ (Finset.range n).restrict := by
    funext ω i
    rfl
  rw [hproj, ← Measure.map_map e.symm.measurable (measurable_restrict _),
    Measure.infinitePi_map_restrict]
  have hp := (measurePreserving_piCongrLeft
    (fun _ : ↥(Finset.range n) ↦ DirectGaussian.joint v) (finRangeEquiv n)).symm
  exact hp.map_eq

/-- Exact finite-range probability of the unnormalised log-sum threshold. -/
lemma trueThresholdMass_toReal_eq_infinite_sum (v : ℝ≥0) (n : ℕ)
    {r : ℝ≥0} (hr : 0 < r) :
    (RealMeasureCoding.trueThresholdMass (inputLaw v n) piAWGNKernel r).toReal =
      (Measure.infinitePi (fun _ : ℕ ↦ DirectGaussian.joint v)).real {ω |
        ∑ i ∈ Finset.range n, DirectGaussian.informationDensity v (ω i) < Real.log (r : ℝ)} := by
  rw [trueThresholdMass_block_eq_log_sum v n hr]
  let S : Set (Fin n → ℝ × ℝ) := {q |
    (∑ i, DirectGaussian.informationDensity v (q i)) < Real.log (r : ℝ)}
  have hinfo : Measurable (DirectGaussian.informationDensity v) :=
    DirectGaussian.measurable_informationDensity v
  have hS : MeasurableSet S := by
    apply measurableSet_lt
    · exact Finset.measurable_sum _ (fun i _ ↦ hinfo.comp (measurable_pi_apply i))
    · exact measurable_const
  change (Measure.pi (fun _ : Fin n ↦ DirectGaussian.joint v)).real S = _
  calc
    (Measure.pi (fun _ : Fin n ↦ DirectGaussian.joint v)).real S =
        ((Measure.infinitePi (fun _ : ℕ ↦ DirectGaussian.joint v)).map (project n)).real S := by
      rw [map_infinitePi_project]
    _ = (Measure.infinitePi (fun _ : ℕ ↦ DirectGaussian.joint v)).real
        ((project n) ⁻¹' S) := map_measureReal_apply (measurable_project n) hS
    _ = _ := by
      apply measureReal_congr
      filter_upwards with ω
      apply propext
      change ((∑ i : Fin n, DirectGaussian.informationDensity v (ω (i : ℕ))) < Real.log (r : ℝ)) ↔ _
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ DirectGaussian.informationDensity v (ω j)) n]


/-- Positive finite exponential threshold used at a strict rate below capacity. -/
noncomputable def gaussianThreshold (R : ℝ) (n : ℕ) : ℝ≥0 :=
  Real.toNNReal (Real.exp ((n : ℝ) * R))

lemma gaussianThreshold_pos (R : ℝ) (n : ℕ) : 0 < gaussianThreshold R n := by
  unfold gaussianThreshold
  exact Real.toNNReal_pos.mpr (Real.exp_pos _)

@[simp] lemma log_gaussianThreshold (R : ℝ) (n : ℕ) :
    Real.log (gaussianThreshold R n : ℝ) = (n : ℝ) * R := by
  unfold gaussianThreshold
  rw [Real.coe_toNNReal _ (Real.exp_nonneg _), Real.log_exp]



/-- The true information-threshold failure probability vanishes at every
strict rate below the exact scalar Gaussian mutual information. -/
lemma tendsto_trueThresholdMass_below_capacity (v : ℝ≥0) {R : ℝ}
    (hR : 0 < R) (hRC : R < (1 / 2 : ℝ) * Real.log (1 + (v : ℝ))) :
    Tendsto (fun n : ℕ ↦ (RealMeasureCoding.trueThresholdMass (inputLaw v n)
      piAWGNKernel (gaussianThreshold R n)).toReal) atTop (nhds 0) := by
  let C : ℝ := (1 / 2 : ℝ) * Real.log (1 + (v : ℝ))
  have hmargin : 0 < C - R := sub_pos.mpr hRC
  have htail := DirectGaussian.tendsto_measureReal_average_informationDensity_below v hmargin
  have hcm : C - (C - R) = R := by ring
  rw [hcm] at htail
  apply htail.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [trueThresholdMass_toReal_eq_infinite_sum v n (gaussianThreshold_pos R n),
    log_gaussianThreshold]
  apply measureReal_congr
  filter_upwards with ω
  apply propext
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  change (∑ i ∈ Finset.range n, DirectGaussian.informationDensity v (ω i)) / (n : ℝ) < R ↔
    ∑ i ∈ Finset.range n, DirectGaussian.informationDensity v (ω i) < (n : ℝ) * R
  constructor
  · intro h
    have h' := (div_lt_iff₀ hnR).mp h
    nlinarith
  · intro h
    apply (div_lt_iff₀ hnR).mpr
    nlinarith



open GaussianZ.PositiveRateBase

/-- A finite real codebook selected by the checked threshold-packing theorem. -/
noncomputable def selectedBelow (v : ℝ≥0) (R T : ℝ) (n : ℕ) :
    Fin (floorPowTwoCard (R / Real.log 2) n) → (Fin n → ℝ) :=
  Classical.choose (RealMeasureCoding.exists_codebook_averageThresholdError_le_inv
    (M := floorPowTwoCard (R / Real.log 2) n)
    (inputLaw v n) piAWGNKernel (blockJoint_absolutelyContinuous_blockReference v n)
    (gaussianThreshold_pos T n))

lemma selectedBelow_spec (v : ℝ≥0) (R T : ℝ) (n : ℕ) :
    RealMeasureCoding.averageThresholdError (inputLaw v n) piAWGNKernel
      (gaussianThreshold T n) (selectedBelow v R T n) ≤
      (RealMeasureCoding.trueThresholdMass (inputLaw v n) piAWGNKernel
        (gaussianThreshold T n)).toReal +
      ((floorPowTwoCard (R / Real.log 2) n - 1 : ℕ) : ℝ) *
        (gaussianThreshold T n : ℝ)⁻¹ :=
  Classical.choose_spec (RealMeasureCoding.exists_codebook_averageThresholdError_le_inv
    (M := floorPowTwoCard (R / Real.log 2) n)
    (inputLaw v n) piAWGNKernel (blockJoint_absolutelyContinuous_blockReference v n)
    (gaussianThreshold_pos T n))

lemma gaussianThreshold_inv (T : ℝ) (n : ℕ) :
    (gaussianThreshold T n : ℝ)⁻¹ = (Real.exp (-T)) ^ n := by
  unfold gaussianThreshold
  rw [Real.coe_toNNReal _ (Real.exp_nonneg _), ← Real.exp_neg,
    show -((n : ℝ) * T) = (n : ℝ) * (-T) by ring, Real.exp_nat_mul]

lemma tendsto_selectedBelow_error_zero (v : ℝ≥0) {R T : ℝ}
    (hR : 0 ≤ R) (hRT : R < T)
    (hTC : T < (1 / 2 : ℝ) * Real.log (1 + (v : ℝ))) :
    Tendsto (fun n : ℕ ↦ RealMeasureCoding.averageThresholdError (inputLaw v n)
      piAWGNKernel (gaussianThreshold T n) (selectedBelow v R T n)) atTop (nhds 0) := by
  have hTpos : 0 < T := lt_of_le_of_lt hR hRT
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα : 0 ≤ R / Real.log 2 := div_nonneg hR hlog2.le
  have hdecay : R / Real.log 2 * Real.log 2 + Real.log (Real.exp (-T)) < 0 := by
    rw [Real.log_exp, div_mul_cancel₀ _ (ne_of_gt hlog2)]
    linarith
  have hwrong := tendsto_floorPowTwoCard_mul_pow_zero hα (Real.exp_pos (-T)) hdecay
  have hwrong' : Tendsto (fun n : ℕ ↦ (floorPowTwoCard (R / Real.log 2) n : ℝ) *
      (gaussianThreshold T n : ℝ)⁻¹) atTop (nhds 0) := by
    apply hwrong.congr'
    exact Eventually.of_forall fun n ↦ by
      dsimp only
      rw [gaussianThreshold_inv T n]
  have htrue := tendsto_trueThresholdMass_below_capacity v hTpos hTC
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
    refine (selectedBelow_spec v R T n).trans ?_
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 (by positivity))
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr
      (NeZero.ne (floorPowTwoCard (R / Real.log 2) n)))]
    norm_num

lemma tendsto_selectedBelow_rate (v : ℝ≥0) {R : ℝ} (hR : 0 ≤ R) (T : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.log (floorPowTwoCard (R / Real.log 2) n) / (n : ℝ))
      atTop (nhds R) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα : 0 ≤ R / Real.log 2 := div_nonneg hR hlog2.le
  have h := floorPowTwoCard_rate (α := R / Real.log 2) hα
  have heq : R / Real.log 2 * Real.log 2 = R := div_mul_cancel₀ _ (ne_of_gt hlog2)
  rw [heq] at h
  exact h


end
end GaussianZ.DirectGaussianBlock

#print axioms GaussianZ.DirectGaussianBlock.map_pi_joint_pairEquiv
#print axioms GaussianZ.DirectGaussianBlock.map_pi_reference_pairEquiv
#print axioms GaussianZ.DirectGaussianBlock.blockJoint_absolutelyContinuous_blockReference
#print axioms GaussianZ.DirectGaussianBlock.likelihood_pairEquiv
#print axioms GaussianZ.DirectGaussianBlock.ae_log_product_likelihood
#print axioms GaussianZ.DirectGaussianBlock.trueThresholdMass_block_eq_log_sum
#print axioms GaussianZ.DirectGaussianBlock.map_infinitePi_project
#print axioms GaussianZ.DirectGaussianBlock.trueThresholdMass_toReal_eq_infinite_sum
#print axioms GaussianZ.DirectGaussianBlock.tendsto_trueThresholdMass_below_capacity
#print axioms GaussianZ.DirectGaussianBlock.tendsto_selectedBelow_error_zero
#print axioms GaussianZ.DirectGaussianBlock.tendsto_selectedBelow_rate
