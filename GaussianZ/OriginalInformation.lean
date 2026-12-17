import GaussianZ.PhysicalCoding

/-!
# Finiteness of the original second-receiver information

This file proves finiteness for the original (not genie-subtracted) output from
raw sender/noise independence and finite block second moments.  The route is a
joint-sender AWGN channel followed by data processing.  No input law is assumed
Gaussian and no information-finiteness field of the code is used.
-/

namespace GaussianZ.OriginalInformation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.RegularChannel GaussianZ.ProductGaussian GaussianZ.BlockGaussian
open GaussianZ.WeightedInformation GaussianZ.InformationFiniteness

abbrev Block (n : ℕ) := GaussianZ.FiniteCode.Block n

/-- Transport a finite-coordinate Gaussian mean shift to the inner-product
block model. -/
theorem map_pi_gaussianReal_mean_shift_toLp {n : ℕ} (x : Fin n → ℝ) :
    let e : (Fin n → ℝ) ≃ᵐ Block n := MeasurableEquiv.toLp 2 (Fin n → ℝ)
    (Measure.pi fun i ↦ gaussianReal (x i) 1).map e = blockAWGNKernel (e x) := by
  let e : (Fin n → ℝ) ≃ᵐ Block n := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have h := congrArg (fun κ : Kernel (Fin n → ℝ) (Block n) ↦ κ x)
    (piAWGNKernel_map_toLp (n := n))
  rw [Kernel.map_apply _ e.measurable, Kernel.comap_apply] at h
  change (Measure.pi fun i ↦ gaussianReal (x i) 1).map e = blockAWGNKernel (e x)
  rw [← h, piAWGNKernel_apply]

/-- Exact KL divergence of a block Gaussian mean shift against the standard
block Gaussian.  The formula includes the zero-dimensional block. -/
theorem klDiv_blockGaussian_mean_shift {n : ℕ} (x : Fin n → ℝ) :
    let e : (Fin n → ℝ) ≃ᵐ Block n := MeasurableEquiv.toLp 2 (Fin n → ℝ)
    InformationTheory.klDiv (blockAWGNKernel (e x)) (stdGaussian (Block n)) =
      ENNReal.ofReal (‖e x‖ ^ 2 / 2) := by
  let e : (Fin n → ℝ) ≃ᵐ Block n := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  change InformationTheory.klDiv (blockAWGNKernel (e x)) (stdGaussian (Block n)) =
    ENNReal.ofReal (‖e x‖ ^ 2 / 2)
  have hstd : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map e =
      stdGaussian (Block n) := map_pi_eq_stdGaussian
  calc
    InformationTheory.klDiv (blockAWGNKernel (e x)) (stdGaussian (Block n)) =
        InformationTheory.klDiv
          ((Measure.pi fun i ↦ gaussianReal (x i) 1).map e)
          ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map e) := by
            rw [map_pi_gaussianReal_mean_shift_toLp x, hstd]
    _ = InformationTheory.klDiv (Measure.pi fun i ↦ gaussianReal (x i) 1)
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
      klDiv_map_measurableEquiv _ _ e
    _ = ∑ i, ENNReal.ofReal (x i ^ 2 / 2) := klDiv_pi_gaussianReal_mean_shift x
    _ = ENNReal.ofReal (∑ i, x i ^ 2 / 2) := by
      symm
      apply ENNReal.ofReal_sum_of_nonneg
      intro i hi
      positivity
    _ = ENNReal.ofReal (‖e x‖ ^ 2 / 2) := congrArg ENNReal.ofReal (norm_sq_toLp x).symm

/-- Every block vector is the image of its coordinate function. -/
theorem klDiv_blockAWGN_apply {n : ℕ} (v : Block n) :
    InformationTheory.klDiv (blockAWGNKernel v) (stdGaussian (Block n)) =
      ENNReal.ofReal (‖v‖ ^ 2 / 2) := by
  let e : (Fin n → ℝ) ≃ᵐ Block n := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let x : Fin n → ℝ := e.symm v
  have hv : e x = v := e.apply_symm_apply v
  rw [← hv]
  exact klDiv_blockGaussian_mean_shift x

end
end GaussianZ.OriginalInformation

namespace GaussianZ.OriginalInformation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.RegularChannel GaussianZ.ProductGaussian GaussianZ.BlockGaussian
open GaussianZ.WeightedInformation GaussianZ.InformationFiniteness

/-- A unit-Gaussian channel with an arbitrary measurable input alphabet and a
measurable block-valued channel input `f`. -/
noncomputable def shiftedAWGNKernel {X : Type*} [MeasurableSpace X] {n : ℕ}
    (f : X → Block n) (hf : Measurable f) : Kernel X (Block n) :=
  memorylessKernel (stdGaussian (Block n)) (fun p ↦ f p.1 + p.2)
    ((hf.comp measurable_fst).add measurable_snd)

instance shiftedAWGNKernel.instIsMarkovKernel {X : Type*} [MeasurableSpace X]
    {n : ℕ} (f : X → Block n) (hf : Measurable f) :
    IsMarkovKernel (shiftedAWGNKernel f hf) := by
  rw [shiftedAWGNKernel]
  infer_instance

instance shiftedAWGNKernel.instIsFiniteKernel {X : Type*} [MeasurableSpace X]
    {n : ℕ} (f : X → Block n) (hf : Measurable f) :
    IsFiniteKernel (shiftedAWGNKernel f hf) := by
  rw [shiftedAWGNKernel]
  infer_instance

@[simp] theorem shiftedAWGNKernel_apply {X : Type*} [MeasurableSpace X] {n : ℕ}
    (f : X → Block n) (hf : Measurable f) (x : X) :
    shiftedAWGNKernel f hf x = blockAWGNKernel (f x) := by
  rw [shiftedAWGNKernel, blockAWGNKernel, memorylessKernel_apply_measure,
    memorylessKernel_apply_measure]

/-- The fiberwise Gaussian channel law is absolutely continuous with respect
to the standard block Gaussian. -/
theorem blockAWGNKernel_absolutelyContinuous {n : ℕ} (v : Block n) :
    blockAWGNKernel v ≪ stdGaussian (Block n) := by
  apply (InformationTheory.klDiv_ne_top_iff.mp ?_).1
  rw [klDiv_blockAWGN_apply]
  exact ENNReal.ofReal_ne_top

/-- Exact averaged reference divergence for the general-input AWGN channel. -/
theorem klDiv_compProd_shiftedAWGN {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → Block n) (hf : Measurable f) :
    InformationTheory.klDiv (μ ⊗ₘ shiftedAWGNKernel f hf)
        (μ.prod (stdGaussian (Block n))) =
      ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / 2) ∂μ := by
  have hfiber : ∀ x, shiftedAWGNKernel f hf x ≪ stdGaussian (Block n) := by
    intro x
    rw [shiftedAWGNKernel_apply]
    exact blockAWGNKernel_absolutelyContinuous (f x)
  have h_ac : μ ⊗ₘ shiftedAWGNKernel f hf ≪
      μ ⊗ₘ Kernel.const X (stdGaussian (Block n)) :=
    Measure.absolutelyContinuous_compProd_right_iff.2 (ae_of_all μ hfiber)
  rw [← Measure.compProd_const,
    GaussianZ.RDAudit.klDiv_compProd_right_eq_lintegral μ
      (shiftedAWGNKernel f hf) (Kernel.const X (stdGaussian (Block n))) h_ac]
  apply lintegral_congr
  intro x
  rw [shiftedAWGNKernel_apply, Kernel.const_apply, klDiv_blockAWGN_apply]

/-- A finite channel-input second moment makes the Gaussian reference
divergence finite. -/
theorem klDiv_compProd_shiftedAWGN_ne_top {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → Block n) (hf : Measurable f)
    (hmoment : Integrable (fun x ↦ ‖f x‖ ^ 2 / 2) μ) :
    InformationTheory.klDiv (μ ⊗ₘ shiftedAWGNKernel f hf)
      (μ.prod (stdGaussian (Block n))) ≠ ∞ := by
  rw [klDiv_compProd_shiftedAWGN μ f hf]
  have hnonneg : 0 ≤ᵐ[μ] fun x ↦ ‖f x‖ ^ 2 / 2 :=
    ae_of_all μ fun x ↦ by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hmoment hnonneg]
  exact ENNReal.ofReal_ne_top

/-- Finite mutual information for an arbitrary measurable input passed through
a block-valued shift and independent standard block Gaussian noise. -/
theorem shiftedAWGN_mi_ne_top {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → Block n) (hf : Measurable f)
    (hmoment : Integrable (fun x ↦ ‖f x‖ ^ 2 / 2) μ) :
    InformationTheory.klDiv (μ ⊗ₘ shiftedAWGNKernel f hf)
      (μ.prod (μ ⊗ₘ shiftedAWGNKernel f hf).snd) ≠ ∞ :=
  (klDiv_mi_ne_top_of_reference_ne_top μ (shiftedAWGNKernel f hf)
    (stdGaussian (Block n))
    (klDiv_compProd_shiftedAWGN_ne_top μ f hf hmoment)).1

/-- Raw independent input/noise realization of the general-input AWGN law. -/
theorem map_shifted_add_of_indepFun_stdGaussian {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → X) (Z : Ω → Block n)
    (f : X → Block n) (hU : Measurable U) (hZ : Measurable Z) (hf : Measurable f)
    (hindep : IndepFun U Z μ) (hnoise : μ.map Z = stdGaussian (Block n)) :
    μ.map (fun ω ↦ (U ω, f (U ω) + Z ω)) = (μ.map U) ⊗ₘ shiftedAWGNKernel f hf := by
  calc
    μ.map (fun ω ↦ (U ω, f (U ω) + Z ω)) =
        ((μ.map U).prod (μ.map Z)).map (fun p : X × Block n ↦
          (p.1, f p.1 + p.2)) :=
      map_of_indepFun_sender_noise μ U Z hU hZ hindep _
        (measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd))
    _ = ((μ.map U).prod (stdGaussian (Block n))).map
        (fun p : X × Block n ↦ (p.1, f p.1 + p.2)) := by rw [hnoise]
    _ = (μ.map U) ⊗ₘ shiftedAWGNKernel f hf := by
      exact map_sender_output_prod (μ.map U) (stdGaussian (Block n))
        (fun p : X × Block n ↦ f p.1 + p.2)
        ((hf.comp measurable_fst).add measurable_snd)

/-- Finiteness of actual mutual information for a raw almost-sure additive
Gaussian channel.  The input itself need not be a vector or a Gaussian. -/
theorem rawShiftedAWGN_mi_ne_top_of_add_ae {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [StandardBorelSpace X] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → X) (Z : Ω → Block n)
    (f : X → Block n) (Y : Ω → Block n)
    (hU : Measurable U) (hZ : Measurable Z) (hf : Measurable f) (_hY : Measurable Y)
    (hindep : IndepFun U Z μ) (hnoise : μ.map Z = stdGaussian (Block n))
    (hchannel : Y =ᵐ[μ] fun ω ↦ f (U ω) + Z ω)
    (hmoment : Integrable (fun ω ↦ ‖f (U ω)‖ ^ 2 / 2) μ) :
    InformationTheory.klDiv (μ.map fun ω ↦ (U ω, Y ω))
      ((μ.map U).prod (μ.map Y)) ≠ ∞ := by
  have hmoment' : Integrable (fun x : X ↦ ‖f x‖ ^ 2 / 2) (μ.map U) := by
    have hiff := integrable_map_measure (μ := μ) (f := U)
      (g := fun x : X ↦ ‖f x‖ ^ 2 / 2) (by fun_prop) hU.aemeasurable
    apply hiff.mpr
    simpa only [Function.comp_def] using hmoment
  have hadd := map_shifted_add_of_indepFun_stdGaussian μ U Z f
    hU hZ hf hindep hnoise
  have hout : μ.map Y = ((μ.map U) ⊗ₘ shiftedAWGNKernel f hf).snd := by
    calc
      μ.map Y = μ.map (fun ω ↦ f (U ω) + Z ω) := Measure.map_congr hchannel
      _ = (μ.map fun ω ↦ (U ω, f (U ω) + Z ω)).map Prod.snd := by
        symm
        simpa only [Function.comp_def, Pi.add_apply] using
          Measure.map_map measurable_snd (hU.prodMk ((hf.comp hU).add hZ))
      _ = ((μ.map U) ⊗ₘ shiftedAWGNKernel f hf).snd := by rw [hadd]; rfl
  have hjoint : μ.map (fun ω ↦ (U ω, Y ω)) = (μ.map U) ⊗ₘ shiftedAWGNKernel f hf := by
    calc
      μ.map (fun ω ↦ (U ω, Y ω)) = μ.map (fun ω ↦ (U ω, f (U ω) + Z ω)) := by
        apply Measure.map_congr
        filter_upwards [hchannel] with ω hω
        rw [hω]
      _ = _ := hadd
  rw [hout, hjoint]
  exact shiftedAWGN_mi_ne_top (μ.map U) f hf hmoment'

end
end GaussianZ.OriginalInformation

namespace GaussianZ.OriginalInformation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.FiniteCode GaussianZ.RegularChannel GaussianZ.BlockGaussian
open GaussianZ.WeightedInformation
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode

/-- Simultaneous deterministic processing of the input and output cannot
increase KL mutual information. -/
theorem mutualInformation_map_le {Ω U V X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → U) (Y₀ : Ω → V)
    (g : U → X) (h : V → Y) (hT : Measurable T) (hY : Measurable Y₀)
    (hg : Measurable g) (hh : Measurable h) :
    GaussianZ.FiniteCode.mutualInformation μ (g ∘ T) (h ∘ Y₀) ≤
      GaussianZ.FiniteCode.mutualInformation μ T Y₀ := by
  let Φ : U × V → X × Y := Prod.map g h
  have hΦ : Measurable Φ := hg.prodMap hh
  have hjoint : μ.map (fun ω ↦ ((g ∘ T) ω, (h ∘ Y₀) ω)) =
      (μ.map fun ω ↦ (T ω, Y₀ ω)).map Φ := by
    rw [Measure.map_map hΦ (hT.prodMk hY)]
    rfl
  have hproduct : (μ.map (g ∘ T)).prod (μ.map (h ∘ Y₀)) =
      ((μ.map T).prod (μ.map Y₀)).map Φ := by
    rw [show μ.map (g ∘ T) = (μ.map T).map g from (Measure.map_map hg hT).symm,
      show μ.map (h ∘ Y₀) = (μ.map Y₀).map h from (Measure.map_map hh hY).symm]
    exact Measure.map_prod_map (μ.map T) (μ.map Y₀) hg hh
  rw [GaussianZ.FiniteCode.mutualInformation,
    GaussianZ.FiniteCode.mutualInformation, hjoint, hproduct]
  exact InformationTheory.klDiv_map_le _ _ hΦ

/-- Finite second moment of a linear combination of two block inputs.  No
cross-moment, independence, centering, or Gaussianity assumption is needed. -/
theorem integrable_add_smul_norm_sq_div_two {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (μ : Measure Ω) (a : ℝ) (X₁ X₂ : Ω → Block n)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hm₁ : Integrable (fun ω ↦ ‖X₁ ω‖ ^ 2) μ)
    (hm₂ : Integrable (fun ω ↦ ‖X₂ ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖a • X₁ ω + X₂ ω‖ ^ 2 / 2) μ := by
  have hmp₁ : MemLp X₁ 2 μ :=
    (memLp_two_iff_integrable_sq_norm hX₁.aestronglyMeasurable).2 hm₁
  have hmp₂ : MemLp X₂ 2 μ :=
    (memLp_two_iff_integrable_sq_norm hX₂.aestronglyMeasurable).2 hm₂
  have hsum := (hmp₁.const_smul a).add hmp₂
  have hsquare : Integrable (fun ω ↦ ‖(a • X₁ + X₂) ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hsum.aestronglyMeasurable).1 hsum
  apply Integrable.div_const _ 2
  simpa only [Pi.add_apply, Pi.smul_apply] using hsquare

/-- Raw original-output finiteness, stated without any code structure or
information-finiteness field. -/
theorem originalInformation₂_ne_top_of_raw {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ)
    (X₁ X₂ Z₂ Y₂ : Ω → Block n)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hZ₂ : Measurable Z₂) (hY₂ : Measurable Y₂)
    (hindep : IndepFun (fun ω ↦ (X₁ ω, X₂ ω)) Z₂ μ)
    (hnoise : μ.map Z₂ = stdGaussian (Block n))
    (hchannel : Y₂ =ᵐ[μ] fun ω ↦ a • X₁ ω + X₂ ω + Z₂ ω)
    (hm₁ : Integrable (fun ω ↦ ‖X₁ ω‖ ^ 2) μ)
    (hm₂ : Integrable (fun ω ↦ ‖X₂ ω‖ ^ 2) μ) :
    GaussianZ.FiniteCode.mutualInformation μ X₂ Y₂ ≠ ∞ := by
  let T : Ω → Block n × Block n := fun ω ↦ (X₁ ω, X₂ ω)
  let f : Block n × Block n → Block n := fun p ↦ a • p.1 + p.2
  have hT : Measurable T := hX₁.prodMk hX₂
  have hf : Measurable f :=
    ((measurable_const_smul a).comp measurable_fst).add measurable_snd
  have hmoment : Integrable (fun ω ↦ ‖f (T ω)‖ ^ 2 / 2) μ := by
    simpa only [T, f] using integrable_add_smul_norm_sq_div_two μ a X₁ X₂
      hX₁ hX₂ hm₁ hm₂
  have hbig : GaussianZ.FiniteCode.mutualInformation μ T Y₂ ≠ ∞ := by
    apply rawShiftedAWGN_mi_ne_top_of_add_ae μ T Z₂ f Y₂
      hT hZ₂ hf hY₂ hindep hnoise _ hmoment
    simpa only [T, f] using hchannel
  have hle : GaussianZ.FiniteCode.mutualInformation μ X₂ Y₂ ≤
      GaussianZ.FiniteCode.mutualInformation μ T Y₂ := by
    have h := mutualInformation_map_le μ T Y₂ Prod.snd (fun y ↦ y)
      hT hY₂ measurable_snd measurable_id
    simpa only [Function.comp_def, id_eq, T] using h
  exact ne_top_of_le_ne_top hbig hle

/-- **Original receiver-2 information is finite.**  This concerns `C.Y₂`
itself, satisfying `Y₂ = aX₁ + X₂ + Z₂`, not the genie-subtracted output.  The
proof uses only raw independence and the finite second moments of the two
codewords; in particular it never invokes `C.information₂_finite`. -/
theorem physical_information₂_ne_top {n : ℕ} (C : FiniteTwoUserBlockCode n)
    {a : ℝ} (P : GaussianZPhysicalCode C a) :
    GaussianZ.FiniteCode.mutualInformation C.law C.X₂ C.Y₂ ≠ ∞ := by
  have hpair : IndepFun (fun ω ↦ (C.source₁ ω, C.source₂ ω)) P.Z₂ C.law := by
    simpa only [Function.comp_def, id_eq] using
      P.independent_senders_noises.comp measurable_id measurable_snd
  have hindep : IndepFun (fun ω ↦ (C.X₁ ω, C.X₂ ω)) P.Z₂ C.law := by
    have hφ : Measurable (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦
        (C.encoder₁ q.1, C.encoder₂ q.2)) :=
      (C.encoder₁_measurable.comp measurable_fst).prodMk
        (C.encoder₂_measurable.comp measurable_snd)
    change IndepFun (fun ω ↦ (C.encoder₁ (C.source₁ ω), C.encoder₂ (C.source₂ ω)))
      P.Z₂ C.law
    simpa only [Function.comp_def, id_eq] using hpair.comp hφ measurable_id
  exact originalInformation₂_ne_top_of_raw C.law a C.X₁ C.X₂ P.Z₂ C.Y₂
    C.X₁_measurable C.X₂_measurable P.Z₂_measurable C.Y₂_measurable
    hindep P.noise₂_law P.channel₂ C.integrable_X₁ C.integrable_X₂

/-- Costa's common nonzero rescaling also has finite original information,
now derived from the physical code rather than from the old finiteness field. -/
theorem physical_information₂_inv_smul_ne_top {n : ℕ}
    (C : FiniteTwoUserBlockCode n) {a : ℝ} (P : GaussianZPhysicalCode C a)
    (ha : a ≠ 0) :
    mi C.law (fun ω ↦ a⁻¹ • C.X₂ ω) (fun ω ↦ a⁻¹ • C.Y₂ ω) ≠ ∞ := by
  rw [mi_inv_smul C.law C.X₂ C.Y₂ C.X₂_measurable C.Y₂_measurable ha]
  exact physical_information₂_ne_top C P

/-- In a zero-dimensional block every variable is constant.  Hence the actual
KL mutual information is exactly zero, with no entropy or `log 0` convention
used to discard a divergence. -/
theorem originalInformation₂_zeroBlock_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X₂ Y₂ : Ω → Block 0) :
    GaussianZ.FiniteCode.mutualInformation μ X₂ Y₂ = 0 := by
  have hX : X₂ = fun _ ↦ (0 : Block 0) := funext fun ω ↦ Subsingleton.elim _ _
  have hY : Y₂ = fun _ ↦ (0 : Block 0) := funext fun ω ↦ Subsingleton.elim _ _
  rw [hX, hY]
  exact GaussianZ.FiniteCode.mutualInformation_const μ 0 0

/-- Explicit zero-blocklength instance of the original-output theorem. -/
theorem physical_information₂_zeroBlock_ne_top (C : FiniteTwoUserBlockCode 0)
    {a : ℝ} (P : GaussianZPhysicalCode C a) :
    GaussianZ.FiniteCode.mutualInformation C.law C.X₂ C.Y₂ ≠ ∞ :=
  physical_information₂_ne_top C P

end
end GaussianZ.OriginalInformation

#print axioms GaussianZ.OriginalInformation.klDiv_blockAWGN_apply
#print axioms GaussianZ.OriginalInformation.shiftedAWGN_mi_ne_top
#print axioms GaussianZ.OriginalInformation.rawShiftedAWGN_mi_ne_top_of_add_ae
#print axioms GaussianZ.OriginalInformation.mutualInformation_map_le
#print axioms GaussianZ.OriginalInformation.integrable_add_smul_norm_sq_div_two
#print axioms GaussianZ.OriginalInformation.originalInformation₂_ne_top_of_raw
#print axioms GaussianZ.OriginalInformation.physical_information₂_ne_top
#print axioms GaussianZ.OriginalInformation.physical_information₂_inv_smul_ne_top
#print axioms GaussianZ.OriginalInformation.physical_information₂_zeroBlock_ne_top
#print axioms GaussianZ.OriginalInformation.originalInformation₂_zeroBlock_eq_zero
