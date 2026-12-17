import GaussianZ.ConditionalInformation
import GaussianZ.VectorConditionalInformation

/-!
# Conditional smoothing by independent additive noise

The input displacement may be an arbitrary measurable function of the input.
In particular it need not be injective (the receiver-2 coefficient may be zero).
All information and entropy terms below are evaluated on explicit measures.
-/

namespace GaussianZ.ConditionalSmoothing

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real InformationTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ GaussianZ.RegularChannel GaussianZ.ConditionalInformation

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G]
  [MeasurableAdd₂ G] [MeasurableNeg G]

/-- Shear `(u,z) ↦ (u, f u + z)`.  This is invertible even when `f` is not. -/
def additiveShear (f : G → G) (hf : Measurable f) : G × G ≃ᵐ G × G where
  toFun p := (p.1, f p.1 + p.2)
  invFun p := (p.1, p.2 - f p.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hf.comp measurable_fst))

/-- Actual joint law of an input `U` and `f(U)+Z`, from independent laws. -/
noncomputable def additiveJoint (μ γ : Measure G) (f : G → G) (hf : Measurable f) :
    Measure (G × G) := (μ.prod γ).map (additiveShear f hf)

instance (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (f : G → G) (hf : Measurable f) : IsProbabilityMeasure (additiveJoint μ γ f hf) := by
  unfold additiveJoint
  infer_instance

/-- The first marginal is the original input law. -/
theorem additiveJoint_fst (μ γ : Measure G) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure γ] (f : G → G) (hf : Measurable f) :
    (additiveJoint μ γ f hf).map Prod.fst = μ := by
  rw [additiveJoint, Measure.map_map measurable_fst (additiveShear f hf).measurable]
  change (μ.prod γ).map Prod.fst = μ
  simp

/-- The output law is the same as for the ordinary translation channel with input
`f(U)`.  No injectivity of `f` is used. -/
theorem additiveJoint_snd (μ γ : Measure G) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure γ] (f : G → G) (hf : Measurable f) :
    (additiveJoint μ γ f hf).snd = (translationJoint (μ.map f) γ).snd := by
  rw [translationJoint_snd, additiveJoint, Measure.snd,
    Measure.map_map measurable_snd (additiveShear f hf).measurable]
  change (μ.prod γ).map (fun p : G × G ↦ f p.1 + p.2) =
    ((μ.map f).prod γ).map (fun p ↦ p.1 + p.2)
  calc
    (μ.prod γ).map (fun p : G × G ↦ f p.1 + p.2) =
        ((μ.prod γ).map (Prod.map f id)).map (fun p ↦ p.1 + p.2) := by
      rw [Measure.map_map measurable_add (hf.prodMap measurable_id)]
      rfl
    _ = ((μ.map f).prod γ).map (fun p ↦ p.1 + p.2) := by
      rw [← Measure.map_prod_map μ γ hf measurable_id, Measure.map_id]

section Density

variable (base : Measure G) [SigmaFinite base] [base.IsAddLeftInvariant]

/-- A variable-displacement shear preserves the product with Haar measure. -/
theorem measurePreserving_additiveShear (μ base : Measure G) [SFinite μ]
    [SigmaFinite base] [base.IsAddLeftInvariant] (f : G → G) (hf : Measurable f) :
    MeasurePreserving (additiveShear f hf) (μ.prod base) (μ.prod base) := by
  have h := (MeasurePreserving.id μ).skew_product
    (g := fun x y ↦ f x + y) ((hf.comp measurable_fst).add measurable_snd)
    (ae_of_all μ fun x ↦ (measurePreserving_add_left base (f x)).map_eq)
  simpa only [additiveShear, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, id_eq] using h

omit [SigmaFinite base] in
theorem additiveJoint_snd_absolutelyContinuous
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (f : G → G) (hf : Measurable f) (hγvol : γ ≪ base) :
    (additiveJoint μ γ f hf).snd ≪ base := by
  rw [additiveJoint_snd]
  exact translationJoint_snd_absolutelyContinuous base (μ.map f) γ hγvol

omit [SigmaFinite base] in
theorem base_absolutelyContinuous_additiveJoint_snd
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (f : G → G) (hf : Measurable f) (hvolγ : base ≪ γ) :
    base ≪ (additiveJoint μ γ f hf).snd := by
  rw [additiveJoint_snd]
  exact base_absolutelyContinuous_translationJoint_snd base (μ.map f) γ hvolγ

theorem additiveJoint_absolutelyContinuous_prod_base
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (f : G → G) (hf : Measurable f) (hγvol : γ ≪ base) :
    additiveJoint μ γ f hf ≪ μ.prod base := by
  let e := additiveShear f hf
  have hB : (μ.prod (base : Measure G)).map e = μ.prod base :=
    (measurePreserving_additiveShear μ base f hf).map_eq
  have hprod : μ.prod γ ≪ μ.prod (base : Measure G) :=
    Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl hγvol
  have hmap := hprod.map e.measurable
  rw [hB] at hmap
  exact hmap

theorem additiveJoint_absolutelyContinuous_prod_marginals
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (f : G → G) (hf : Measurable f) (hγvol : γ ≪ base) (hvolγ : base ≪ γ) :
    additiveJoint μ γ f hf ≪ μ.prod (additiveJoint μ γ f hf).snd := by
  exact (additiveJoint_absolutelyContinuous_prod_base base μ γ f hf hγvol).trans
    (Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
      (base_absolutelyContinuous_additiveJoint_snd base μ γ f hf hvolγ))

/-- Exact joint RN density `q(u,y)=noiseDensity(y-f(u))`. -/
theorem rnDeriv_additiveJoint
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (f : G → G) (hf : Measurable f)
    (noiseDensity : G → ℝ≥0∞) (hmeas : Measurable noiseDensity)
    (hγdensity : γ = base.withDensity noiseDensity) :
    (additiveJoint μ γ f hf).rnDeriv (μ.prod base) =ᵐ[μ.prod base]
      fun p ↦ noiseDensity (p.2 - f p.1) := by
  let e := additiveShear f hf
  let S : Measure (G × G) := μ.prod γ
  let B : Measure (G × G) := μ.prod base
  let P : Measure (G × G) := S.map e
  have hB : B.map e = B := (measurePreserving_additiveShear μ base f hf).map_eq
  have hBsymm : B.map e.symm = B := by
    have hid : (B.map e).map e.symm = B := by
      rw [Measure.map_map e.symm.measurable e.measurable]
      simp
    rwa [hB] at hid
  have hPsymm : P.map e.symm = S := by
    dsimp only [P]
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp
  have hm := e.symm.measurableEmbedding.rnDeriv_map P B
  rw [hPsymm, hBsymm] at hm
  have hsource : S.rnDeriv B =ᵐ[B] fun z ↦ noiseDensity z.2 := by
    have hSdensity : S = B.withDensity (fun z ↦ noiseDensity z.2) := by
      calc
        S = μ.prod (base.withDensity noiseDensity) :=
          congrArg (fun η : Measure G ↦ μ.prod η) hγdensity
        _ = _ := prod_withDensity_right hmeas
    rw [hSdensity]
    exact Measure.rnDeriv_withDensity _ (hmeas.comp measurable_snd)
  have hsourceMap : S.rnDeriv B =ᵐ[B.map e.symm] fun z ↦ noiseDensity z.2 := by
    rwa [hBsymm]
  rw [Filter.EventuallyEq, e.symm.measurableEmbedding.ae_map_iff,
    ← Filter.EventuallyEq] at hsourceMap
  have hq : P.rnDeriv B =ᵐ[B] fun p ↦ noiseDensity (e.symm p).2 :=
    hm.symm.trans hsourceMap
  change (additiveJoint μ γ f hf).rnDeriv B =ᵐ[B] _
  filter_upwards [hq] with p hp
  change P.rnDeriv B p = _
  rw [hp]
  rfl

theorem integrable_log_additiveJoint_density
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (f : G → G) (hf : Measurable f)
    (noiseDensity : G → ℝ≥0∞) (hmeas : Measurable noiseDensity)
    (hlognoise : Integrable (fun z ↦ Real.log ((noiseDensity z).toReal)) γ) :
    Integrable (fun p ↦ Real.log ((noiseDensity (p.2 - f p.1)).toReal))
      (additiveJoint μ γ f hf) := by
  let e := additiveShear f hf
  let S : Measure (G × G) := μ.prod γ
  let g : G × G → ℝ := fun p ↦ Real.log ((noiseDensity (p.2 - f p.1)).toReal)
  have hg : StronglyMeasurable g :=
    (Real.measurable_log.comp
      ((hmeas.comp (measurable_snd.sub (hf.comp measurable_fst))).ennreal_toReal)).stronglyMeasurable
  have hnoise : Integrable (fun z : G × G ↦ Real.log ((noiseDensity z.2).toReal)) S := by
    have hiff := integrable_map_measure (μ := S) (f := Prod.snd)
      (g := fun z ↦ Real.log ((noiseDensity z).toReal))
      ((Real.measurable_log.comp hmeas.ennreal_toReal).stronglyMeasurable.aestronglyMeasurable)
      measurable_snd.aemeasurable
    have hmapsnd : S.map Prod.snd = γ := by simp [S]
    rw [hmapsnd] at hiff
    exact hiff.mp hlognoise
  change Integrable g (S.map e)
  apply (integrable_map_measure hg.aestronglyMeasurable e.measurable.aemeasurable).mpr
  apply Integrable.congr hnoise
  exact ae_of_all _ fun p ↦ by simp [g, e, additiveShear]

omit [base.IsAddLeftInvariant] in
theorem integral_log_additiveJoint_density
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (f : G → G) (hf : Measurable f)
    (noiseDensity : G → ℝ≥0∞) (hmeas : Measurable noiseDensity)
    (hγdensity : γ = base.withDensity noiseDensity)
    (hlognoise : Integrable (fun z ↦ Real.log ((noiseDensity z).toReal)) γ) :
    (∫ p, Real.log ((noiseDensity (p.2 - f p.1)).toReal) ∂(additiveJoint μ γ f hf)) =
      -differentialEntropy γ base := by
  let e := additiveShear f hf
  let S : Measure (G × G) := μ.prod γ
  let g : G × G → ℝ := fun p ↦ Real.log ((noiseDensity (p.2 - f p.1)).toReal)
  let n : G × G → ℝ := fun p ↦ Real.log ((noiseDensity p.2).toReal)
  have hn : Integrable n S := by
    have hiff := integrable_map_measure (μ := S) (f := Prod.snd)
      (g := fun z ↦ Real.log ((noiseDensity z).toReal))
      ((Real.measurable_log.comp hmeas.ennreal_toReal).stronglyMeasurable.aestronglyMeasurable)
      measurable_snd.aemeasurable
    have hmapsnd : S.map Prod.snd = γ := by simp [S]
    rw [hmapsnd] at hiff
    exact hiff.mp hlognoise
  change (∫ p, g p ∂(S.map e)) = _
  rw [integral_map_equiv]
  calc
    (∫ p, g (e p) ∂S) = ∫ p, n p ∂S := by
      apply integral_congr_ae
      exact ae_of_all _ fun p ↦ by simp [g, n, e, additiveShear]
    _ = ∫ z, Real.log ((noiseDensity z).toReal) ∂γ := by
      rw [integral_prod n hn]
      simp [n]
    _ = _ := by
      rw [differentialEntropy]
      simp only [neg_neg]
      apply integral_congr_ae
      filter_upwards [base_absolutelyContinuous_of_withDensity base γ noiseDensity
        hmeas hγdensity] with z hz
      rw [hz]

/-- Information/entropy identity for `Y=f(U)+Z`.  Output log-density
integrability is an explicit premise, not inferred from `integral` conventions. -/
theorem additiveJoint_jointMutualInformation_ne_top_and_toReal_eq
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (f : G → G) (hf : Measurable f)
    (noiseDensity : G → ℝ≥0∞) (hmeas : Measurable noiseDensity)
    (hγdensity : γ = base.withDensity noiseDensity)
    (hvolγ : base ≪ γ)
    (hlognoise : Integrable (fun z ↦ Real.log ((noiseDensity z).toReal)) γ)
    (hlogout : Integrable
      (fun y ↦ Real.log (((additiveJoint μ γ f hf).snd.rnDeriv base y).toReal))
      (additiveJoint μ γ f hf).snd) :
    jointMutualInformation (additiveJoint μ γ f hf) ≠ ∞ ∧
      (jointMutualInformation (additiveJoint μ γ f hf)).toReal =
        differentialEntropy (additiveJoint μ γ f hf).snd base -
          differentialEntropy γ base := by
  have hγvol : γ ≪ base := by
    rw [hγdensity]
    exact withDensity_absolutelyContinuous _ _
  let K : Kernel G G := memorylessKernel γ (fun p ↦ f p.1 + p.2)
    ((hf.comp measurable_fst).add measurable_snd)
  have hlaw : μ ⊗ₘ K = additiveJoint μ γ f hf := by
    exact (map_sender_output_prod μ γ (fun p ↦ f p.1 + p.2)
      ((hf.comp measurable_fst).add measurable_snd)).symm
  have hPbase : μ ⊗ₘ K ≪ μ.prod base := by
    rw [hlaw]
    exact additiveJoint_absolutelyContinuous_prod_base base μ γ f hf hγvol
  have hPR : μ ⊗ₘ K ≪ μ.prod (μ ⊗ₘ K).snd := by
    rw [hlaw]
    exact additiveJoint_absolutelyContinuous_prod_marginals base μ γ f hf hγvol hvolγ
  have hout : (μ ⊗ₘ K).snd ≪ base := by
    rw [hlaw]
    exact additiveJoint_snd_absolutelyContinuous base μ γ f hf hγvol
  have hq : (μ ⊗ₘ K).rnDeriv (μ.prod base) =ᵐ[μ.prod base]
      fun p ↦ noiseDensity (p.2 - f p.1) := by
    rw [hlaw]
    exact rnDeriv_additiveJoint base μ γ f hf noiseDensity hmeas hγdensity
  have hlogq : Integrable (fun p ↦ Real.log ((noiseDensity (p.2 - f p.1)).toReal))
      (μ ⊗ₘ K) := by
    rw [hlaw]
    exact integrable_log_additiveJoint_density μ γ f hf noiseDensity hmeas hlognoise
  have hlogout' : Integrable
      (fun y ↦ Real.log (((μ ⊗ₘ K).snd.rnDeriv base y).toReal)) (μ ⊗ₘ K).snd := by
    rwa [hlaw]
  have H := compProd_jointMutualInformation_ne_top_and_toReal_eq
    μ K base (fun p ↦ noiseDensity (p.2 - f p.1))
    hPbase hPR hout hq hlogq hlogout'
  rw [hlaw, integral_log_additiveJoint_density base μ γ f hf noiseDensity
    hmeas hγdensity hlognoise] at H
  refine ⟨H.1, ?_⟩
  rw [H.2]
  ring

/-- In particular the smoothed output entropy is at least the noise entropy. -/
theorem differentialEntropy_noise_le_additiveJoint_snd
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (f : G → G) (hf : Measurable f)
    (noiseDensity : G → ℝ≥0∞) (hmeas : Measurable noiseDensity)
    (hγdensity : γ = base.withDensity noiseDensity)
    (hvolγ : base ≪ γ)
    (hlognoise : Integrable (fun z ↦ Real.log ((noiseDensity z).toReal)) γ)
    (hlogout : Integrable
      (fun y ↦ Real.log (((additiveJoint μ γ f hf).snd.rnDeriv base y).toReal))
      (additiveJoint μ γ f hf).snd) :
    differentialEntropy γ base ≤
      differentialEntropy (additiveJoint μ γ f hf).snd base := by
  have H := additiveJoint_jointMutualInformation_ne_top_and_toReal_eq base μ γ f hf
    noiseDensity hmeas hγdensity hvolγ hlognoise hlogout
  have hnonneg := ENNReal.toReal_nonneg (a := jointMutualInformation (additiveJoint μ γ f hf))
  rw [H.2] at hnonneg
  linarith

end Density

section Conditional

variable {X : Type*} [MeasurableSpace X]
variable (base : Measure G) [SigmaFinite base] [base.IsAddLeftInvariant]

/-- Conditional smoothing, in genuine regular-kernel form.  If each fiber is
`Y=f(x,U)+Z`, then conditional MI is the integral of the fiber entropy gaps.
The statement permits the total conditional MI to be infinite; no finiteness
claim is hidden in the pointwise identities. -/
theorem condMutualInformation_additiveJoint_eq_lintegral
    [MeasurableSpace.CountableOrCountablyGenerated X (G × G)]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (J : Kernel X (G × G)) [IsMarkovKernel J]
    (κ : Kernel X G) [IsMarkovKernel κ]
    (γ : Measure G) [IsProbabilityMeasure γ]
    (f : X → G → G) (hf : ∀ x, Measurable (f x))
    (hJ : ∀ x, J x = additiveJoint (κ x) γ (f x) (hf x))
    (noiseDensity : G → ℝ≥0∞) (hmeas : Measurable noiseDensity)
    (hγdensity : γ = base.withDensity noiseDensity)
    (hvolγ : base ≪ γ)
    (hlognoise : Integrable (fun z ↦ Real.log ((noiseDensity z).toReal)) γ)
    (hlogout : ∀ x, Integrable
      (fun y ↦ Real.log (((J x).snd.rnDeriv base y).toReal)) (J x).snd) :
    condMutualInformation μ J = ∫⁻ x,
      ENNReal.ofReal (differentialEntropy (J x).snd base -
        differentialEntropy γ base) ∂μ := by
  have hγvol : γ ≪ base := by
    rw [hγdensity]
    exact withDensity_absolutelyContinuous _ _
  have hfiber : ∀ x, J x ≪ conditionalProduct J x := by
    intro x
    rw [conditionalProduct_apply, hJ x, additiveJoint_fst]
    exact additiveJoint_absolutelyContinuous_prod_marginals base (κ x) γ (f x) (hf x)
      hγvol hvolγ
  have hac : μ ⊗ₘ J ≪ μ ⊗ₘ conditionalProduct J :=
    Measure.absolutelyContinuous_compProd_right_iff.mpr (ae_of_all μ hfiber)
  rw [condMutualInformation_eq_averaged μ J hac]
  unfold averagedCondMutualInformation
  apply lintegral_congr
  intro x
  have hout : Integrable
      (fun y ↦ Real.log (((additiveJoint (κ x) γ (f x) (hf x)).snd.rnDeriv base y).toReal))
      (additiveJoint (κ x) γ (f x) (hf x)).snd := by
    rw [← hJ x]
    exact hlogout x
  have H := additiveJoint_jointMutualInformation_ne_top_and_toReal_eq base (κ x) γ
    (f x) (hf x) noiseDensity hmeas hγdensity hvolγ hlognoise hout
  calc
    jointMutualInformation (J x) =
        jointMutualInformation (additiveJoint (κ x) γ (f x) (hf x)) := by rw [hJ x]
    _ = ENNReal.ofReal
        (jointMutualInformation (additiveJoint (κ x) γ (f x) (hf x))).toReal :=
      (ENNReal.ofReal_toReal H.1).symm
    _ = ENNReal.ofReal
        (differentialEntropy (additiveJoint (κ x) γ (f x) (hf x)).snd base -
          differentialEntropy γ base) := by rw [H.2]
    _ = ENNReal.ofReal (differentialEntropy (J x).snd base -
        differentialEntropy γ base) := by rw [hJ x]

/-- Almost everywhere form, appropriate for regular conditional distributions,
which are determined only up to the conditioning-law null sets. -/
theorem condMutualInformation_additiveJoint_eq_lintegral_of_ae
    [MeasurableSpace.CountableOrCountablyGenerated X (G × G)]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (J : Kernel X (G × G)) [IsMarkovKernel J]
    (κ : Kernel X G) [IsMarkovKernel κ]
    (γ : Measure G) [IsProbabilityMeasure γ]
    (f : X → G → G) (hf : ∀ x, Measurable (f x))
    (hJ : ∀ᵐ x ∂μ, J x = additiveJoint (κ x) γ (f x) (hf x))
    (noiseDensity : G → ℝ≥0∞) (hmeas : Measurable noiseDensity)
    (hγdensity : γ = base.withDensity noiseDensity)
    (hvolγ : base ≪ γ)
    (hlognoise : Integrable (fun z ↦ Real.log ((noiseDensity z).toReal)) γ)
    (hlogout : ∀ᵐ x ∂μ, Integrable
      (fun y ↦ Real.log (((J x).snd.rnDeriv base y).toReal)) (J x).snd) :
    condMutualInformation μ J = ∫⁻ x,
      ENNReal.ofReal (differentialEntropy (J x).snd base -
        differentialEntropy γ base) ∂μ := by
  have hγvol : γ ≪ base := by
    rw [hγdensity]
    exact withDensity_absolutelyContinuous _ _
  have hfiber : ∀ᵐ x ∂μ, J x ≪ conditionalProduct J x := by
    filter_upwards [hJ] with x hx
    rw [conditionalProduct_apply, hx, additiveJoint_fst]
    exact additiveJoint_absolutelyContinuous_prod_marginals base (κ x) γ (f x) (hf x)
      hγvol hvolγ
  have hac : μ ⊗ₘ J ≪ μ ⊗ₘ conditionalProduct J :=
    Measure.absolutelyContinuous_compProd_right_iff.mpr hfiber
  rw [condMutualInformation_eq_averaged μ J hac]
  unfold averagedCondMutualInformation
  apply lintegral_congr_ae
  filter_upwards [hJ, hlogout] with x hx houtJ
  have hout : Integrable
      (fun y ↦ Real.log (((additiveJoint (κ x) γ (f x) (hf x)).snd.rnDeriv base y).toReal))
      (additiveJoint (κ x) γ (f x) (hf x)).snd := by
    rw [← hx]
    exact houtJ
  have H := additiveJoint_jointMutualInformation_ne_top_and_toReal_eq base (κ x) γ
    (f x) (hf x) noiseDensity hmeas hγdensity hvolγ hlognoise hout
  calc
    jointMutualInformation (J x) =
        jointMutualInformation (additiveJoint (κ x) γ (f x) (hf x)) := by rw [hx]
    _ = ENNReal.ofReal
        (jointMutualInformation (additiveJoint (κ x) γ (f x) (hf x))).toReal :=
      (ENNReal.ofReal_toReal H.1).symm
    _ = ENNReal.ofReal
        (differentialEntropy (additiveJoint (κ x) γ (f x) (hf x)).snd base -
          differentialEntropy γ base) := by rw [H.2]
    _ = ENNReal.ofReal (differentialEntropy (J x).snd base -
        differentialEntropy γ base) := by rw [hx]

/-- Kernel-form construction of the conditional joint law. -/
noncomputable def conditionalAdditiveKernel (κ : Kernel X G) (γ : Measure G)
    (f : X → G → G) (hf : Measurable (Function.uncurry f)) : Kernel X (G × G) :=
  κ ⊗ₖ memorylessKernel γ (fun q : (X × G) × G ↦ f q.1.1 q.1.2 + q.2) (by fun_prop)

instance (κ : Kernel X G) [IsMarkovKernel κ] (γ : Measure G) [IsProbabilityMeasure γ]
    (f : X → G → G) (hf : Measurable (Function.uncurry f)) :
    IsMarkovKernel (conditionalAdditiveKernel κ γ f hf) := by
  unfold conditionalAdditiveKernel
  infer_instance

/-- Fiberwise formula for the constructed kernel. -/
theorem conditionalAdditiveKernel_apply
    (κ : Kernel X G) [IsMarkovKernel κ] (γ : Measure G) [IsProbabilityMeasure γ]
    (f : X → G → G) (hf : Measurable (Function.uncurry f)) (x : X) :
    conditionalAdditiveKernel κ γ f hf x =
      additiveJoint (κ x) γ (f x) (hf.comp measurable_prodMk_left) := by
  ext s hs
  unfold conditionalAdditiveKernel additiveJoint
  rw [Kernel.compProd_apply hs,
    Measure.map_apply (additiveShear (f x) (hf.comp measurable_prodMk_left)).measurable hs,
    Measure.prod_apply ((additiveShear (f x) (hf.comp measurable_prodMk_left)).measurable hs)]
  apply lintegral_congr
  intro u
  rw [memorylessKernel_apply γ _ _ (x, u) (measurable_prodMk_left hs)]
  congr 1

omit [MeasurableNeg G] in
/-- The raw product realization: the sender law is arbitrary on `X × G`, and the
noise is an independent second product factor. -/
theorem map_pair_additiveJoint
    [StandardBorelSpace G] [Nonempty G]
    (ρ : Measure (X × G)) [IsProbabilityMeasure ρ]
    (γ : Measure G) [IsProbabilityMeasure γ]
    (f : X → G → G) (hf : Measurable (Function.uncurry f)) :
    (ρ.prod γ).map (fun q ↦ (q.1.1, q.1.2, f q.1.1 q.1.2 + q.2)) =
      (ρ.map Prod.fst) ⊗ₘ conditionalAdditiveKernel
        (condDistrib Prod.snd Prod.fst ρ) γ f hf := by
  let κ : Kernel X G := condDistrib Prod.snd Prod.fst ρ
  let F : (X × G) × G → G := fun q ↦ f q.1.1 q.1.2 + q.2
  have hF : Measurable F := by
    dsimp only [F]
    fun_prop
  let K : Kernel (X × G) G := memorylessKernel γ F hF
  have hsender := map_sender_output_prod ρ γ F hF
  have hρ : ρ = (ρ.map Prod.fst) ⊗ₘ κ := by
    simpa only [κ, Prod.mk.eta, Measure.map_id'] using
      (compProd_map_condDistrib (μ := ρ) measurable_fst.aemeasurable
        measurable_snd.aemeasurable).symm
  change (ρ.prod γ).map (fun q ↦ (q.1.1, (q.1.2, F q))) =
    (ρ.map Prod.fst) ⊗ₘ (κ ⊗ₖ K)
  calc
    (ρ.prod γ).map (fun q ↦ (q.1.1, (q.1.2, F q))) =
        ((ρ.prod γ).map (fun q ↦ (q.1, F q))).map MeasurableEquiv.prodAssoc := by
      rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable (measurable_fst.prodMk hF)]
      rfl
    _ = (ρ ⊗ₘ K).map MeasurableEquiv.prodAssoc := by rw [hsender]
    _ = (((ρ.map Prod.fst) ⊗ₘ κ) ⊗ₘ K).map MeasurableEquiv.prodAssoc := by rw [← hρ]
    _ = (ρ.map Prod.fst) ⊗ₘ (κ ⊗ₖ K) := Measure.compProd_assoc'

omit [MeasurableNeg G] in
/-- Regular conditional distributional uniqueness identifies the abstract
conditional kernel from the raw law. -/
theorem condDistrib_pair_eq_conditionalAdditiveKernel
    [StandardBorelSpace G] [Nonempty G]
    (ρ : Measure (X × G)) [IsProbabilityMeasure ρ]
    (γ : Measure G) [IsProbabilityMeasure γ]
    (f : X → G → G) (hf : Measurable (Function.uncurry f)) :
    condDistrib
      (fun q : (X × G) × G ↦ (q.1.2, f q.1.1 q.1.2 + q.2))
      (fun q ↦ q.1.1) (ρ.prod γ) =ᵐ[ρ.map Prod.fst]
      conditionalAdditiveKernel (condDistrib Prod.snd Prod.fst ρ) γ f hf := by
  have hlaw := map_pair_additiveJoint ρ γ f hf
  have hfst : (ρ.prod γ).map (fun q : (X × G) × G ↦ q.1.1) = ρ.map Prod.fst := by
    change (ρ.prod γ).map (Prod.fst ∘ Prod.fst) = ρ.map Prod.fst
    rw [← Measure.map_map measurable_fst measurable_fst]
    simp
  rw [← hfst]
  apply condDistrib_ae_eq_of_measure_eq_compProd (μ := ρ.prod γ)
    (κ := conditionalAdditiveKernel (condDistrib Prod.snd Prod.fst ρ) γ f hf)
    (by fun_prop) (by fun_prop)
  rw [hfst]
  simpa only [Function.comp_def] using hlaw

omit [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] in
/-- Extensionality of conditional MI under equality of kernels almost
everywhere, including its conditional-product reference. -/
theorem condMutualInformation_congr
    (μ : Measure X) [IsProbabilityMeasure μ]
    (J K : Kernel X (G × G)) [IsMarkovKernel J] [IsMarkovKernel K]
    (h : J =ᵐ[μ] K) : condMutualInformation μ J = condMutualInformation μ K := by
  have hc : conditionalProduct J =ᵐ[μ] conditionalProduct K := by
    filter_upwards [h] with x hx
    simp only [conditionalProduct_apply, hx]
  unfold condMutualInformation
  rw [Measure.compProd_congr h, Measure.compProd_congr hc]

omit [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] in
/-- Zero-dimensional/singleton output type: every conditional joint fiber is a
Dirac measure, and its conditional product reference is the same measure. -/
theorem condMutualInformation_of_subsingleton_output
    [Nonempty G] [Subsingleton G]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (J : Kernel X (G × G)) [IsMarkovKernel J] :
    condMutualInformation μ J = 0 := by
  let g : G := Classical.choice (inferInstance : Nonempty G)
  have hk : conditionalProduct J = J := by
    apply Kernel.ext
    intro x
    have hJx : J x = Measure.dirac (g, g) := measure_eq_dirac_of_subsingleton (J x) (g, g)
    have hfst : (J x).map Prod.fst = Measure.dirac g :=
      measure_eq_dirac_of_subsingleton ((J x).map Prod.fst) g
    have hsnd : (J x).map Prod.snd = Measure.dirac g :=
      measure_eq_dirac_of_subsingleton ((J x).map Prod.snd) g
    calc
      conditionalProduct J x = (Measure.dirac g).prod (Measure.dirac g) := by
        rw [conditionalProduct_apply, hfst, hsnd]
      _ = Measure.dirac (g, g) := Measure.dirac_prod_dirac
      _ = J x := hJx.symm
  rw [condMutualInformation, hk]
  exact klDiv_self _

/-- The zero-block additive channel has exactly zero mutual information, without
appealing to `log 0`, a density formula, or a nondegenerate covariance. -/
theorem jointMutualInformation_additiveJoint_of_subsingleton
    [Nonempty G] [Subsingleton G]
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (f : G → G) (hf : Measurable f) :
    jointMutualInformation (additiveJoint μ γ f hf) = 0 := by
  let g : G := Classical.choice (inferInstance : Nonempty G)
  exact jointMutualInformation_of_subsingleton (additiveJoint μ γ f hf) g g

end Conditional

section CmiBridge

variable {Ω 𝒳 𝒰 𝒱 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒰] [StandardBorelSpace 𝒰] [Nonempty 𝒰]
  [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱] [Nonempty 𝒱]

/-- The vector-code CMI definition is the regular composition-product CMI of
the actual pair conditional distribution. -/
theorem cmi_eq_condMutualInformation
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → 𝒳) (U : Ω → 𝒰) (V : Ω → 𝒱)
    (hX : Measurable X) (hU : Measurable U) (hV : Measurable V) :
    cmi μ X U V = condMutualInformation (μ.map X)
      (condDistrib (fun ω ↦ (U ω, V ω)) X μ) := by
  let J : Kernel 𝒳 (𝒰 × 𝒱) := condDistrib (fun ω ↦ (U ω, V ω)) X μ
  have hfst : Kernel.fst J =ᵐ[μ.map X] condDistrib U X μ := by
    rw [Kernel.fst_eq]
    symm
    simpa only [J, Function.comp_def] using
      (condDistrib_comp (μ := μ) (f := Prod.fst) hX.aemeasurable
        (hU.prodMk hV).aemeasurable measurable_fst)
  have hsnd : Kernel.snd J =ᵐ[μ.map X] condDistrib V X μ := by
    rw [Kernel.snd_eq]
    symm
    simpa only [J, Function.comp_def] using
      (condDistrib_comp (μ := μ) (f := Prod.snd) hX.aemeasurable
        (hU.prodMk hV).aemeasurable measurable_snd)
  have hk : (condDistrib U X μ ×ₖ condDistrib V X μ : Kernel 𝒳 (𝒰 × 𝒱)) =ᵐ[μ.map X]
      (Kernel.fst J ×ₖ Kernel.snd J : Kernel 𝒳 (𝒰 × 𝒱)) := by
    filter_upwards [hfst, hsnd] with x hxU hxV
    simp only [Kernel.prod_apply, hxU, hxV]
  unfold cmi condMutualInformation conditionalProduct
  change InformationTheory.klDiv (μ.map fun ω ↦ (X ω, U ω, V ω))
      ((μ.map X) ⊗ₘ (condDistrib U X μ ×ₖ condDistrib V X μ)) =
    InformationTheory.klDiv ((μ.map X) ⊗ₘ J) ((μ.map X) ⊗ₘ (J.fst ×ₖ J.snd))
  rw [compProd_map_condDistrib hX.aemeasurable (hU.prodMk hV).aemeasurable]
  exact congrArg (InformationTheory.klDiv (μ.map fun ω ↦ (X ω, U ω, V ω)))
    (Measure.compProd_congr hk)

end CmiBridge

section RawProduct

variable {X : Type*} [MeasurableSpace X]

omit [MeasurableNeg G] in
/-- Actual vector-code CMI on the independent sender/noise product space is the
regular CMI of the explicitly constructed additive channel. -/
theorem cmi_pair_additiveJoint
    [StandardBorelSpace G] [Nonempty G]
    (ρ : Measure (X × G)) [IsProbabilityMeasure ρ]
    (γ : Measure G) [IsProbabilityMeasure γ]
    (f : X → G → G) (hf : Measurable (Function.uncurry f)) :
    cmi (ρ.prod γ) (fun q ↦ q.1.1) (fun q ↦ q.1.2)
      (fun q ↦ f q.1.1 q.1.2 + q.2) =
      condMutualInformation (ρ.map Prod.fst)
        (conditionalAdditiveKernel (condDistrib Prod.snd Prod.fst ρ) γ f hf) := by
  rw [cmi_eq_condMutualInformation (ρ.prod γ) (fun q ↦ q.1.1) (fun q ↦ q.1.2)
    (fun q ↦ f q.1.1 q.1.2 + q.2) (by fun_prop) (by fun_prop) (by fun_prop)]
  have hfst : (ρ.prod γ).map (fun q : (X × G) × G ↦ q.1.1) = ρ.map Prod.fst := by
    change (ρ.prod γ).map (Prod.fst ∘ Prod.fst) = ρ.map Prod.fst
    rw [← Measure.map_map measurable_fst measurable_fst]
    simp
  rw [hfst]
  exact condMutualInformation_congr _ _ _
    (condDistrib_pair_eq_conditionalAdditiveKernel ρ γ f hf)

/-- Conditional smoothing identity for the actual raw product-model CMI. -/
theorem cmi_pair_additiveJoint_eq_lintegral
    [StandardBorelSpace G] [Nonempty G]
    [MeasurableSpace.CountableOrCountablyGenerated X (G × G)]
    (base : Measure G) [SigmaFinite base] [base.IsAddLeftInvariant]
    (ρ : Measure (X × G)) [IsProbabilityMeasure ρ]
    (γ : Measure G) [IsProbabilityMeasure γ]
    (f : X → G → G) (hf : Measurable (Function.uncurry f))
    (noiseDensity : G → ℝ≥0∞) (hmeas : Measurable noiseDensity)
    (hγdensity : γ = base.withDensity noiseDensity)
    (hvolγ : base ≪ γ)
    (hlognoise : Integrable (fun z ↦ Real.log ((noiseDensity z).toReal)) γ)
    (hlogout : ∀ x, Integrable
      (fun y ↦ Real.log (((conditionalAdditiveKernel
        (condDistrib Prod.snd Prod.fst ρ) γ f hf x).snd.rnDeriv base y).toReal))
      (conditionalAdditiveKernel (condDistrib Prod.snd Prod.fst ρ) γ f hf x).snd) :
    cmi (ρ.prod γ) (fun q ↦ q.1.1) (fun q ↦ q.1.2)
      (fun q ↦ f q.1.1 q.1.2 + q.2) = ∫⁻ x,
      ENNReal.ofReal (differentialEntropy
        (conditionalAdditiveKernel (condDistrib Prod.snd Prod.fst ρ) γ f hf x).snd base -
        differentialEntropy γ base) ∂(ρ.map Prod.fst) := by
  calc
    cmi (ρ.prod γ) (fun q ↦ q.1.1) (fun q ↦ q.1.2)
        (fun q ↦ f q.1.1 q.1.2 + q.2) =
        condMutualInformation (ρ.map Prod.fst)
          (conditionalAdditiveKernel (condDistrib Prod.snd Prod.fst ρ) γ f hf) :=
      cmi_pair_additiveJoint ρ γ f hf
    _ = _ := condMutualInformation_additiveJoint_eq_lintegral base (ρ.map Prod.fst)
      (conditionalAdditiveKernel (condDistrib Prod.snd Prod.fst ρ) γ f hf)
      (condDistrib Prod.snd Prod.fst ρ) γ f
      (fun x ↦ hf.comp measurable_prodMk_left)
      (fun x ↦ conditionalAdditiveKernel_apply
        (condDistrib Prod.snd Prod.fst ρ) γ f hf x)
      noiseDensity hmeas hγdensity hvolγ hlognoise hlogout

omit [MeasurableNeg G] in
/-- Singleton blocks are handled directly, with no Gaussian density or
`log 0` calculation. -/
theorem cmi_pair_additiveJoint_of_subsingleton
    [StandardBorelSpace G] [Nonempty G] [Subsingleton G]
    (ρ : Measure (X × G)) [IsProbabilityMeasure ρ]
    (γ : Measure G) [IsProbabilityMeasure γ]
    (f : X → G → G) (hf : Measurable (Function.uncurry f)) :
    cmi (ρ.prod γ) (fun q ↦ q.1.1) (fun q ↦ q.1.2)
      (fun q ↦ f q.1.1 q.1.2 + q.2) = 0 := by
  rw [cmi_pair_additiveJoint ρ γ f hf]
  exact condMutualInformation_of_subsingleton_output _ _

end RawProduct

section ArbitraryLaw

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

omit [MeasurableNeg G] in
/-- Transport the additive-channel CMI theorem to an arbitrary original law.
The only probabilistic premise is independence of the complete input pair and
noise; the channel equation may hold only almost surely. -/
theorem cmi_eq_condMutualInformation_additiveJoint_of_indepFun
    [StandardBorelSpace G] [Nonempty G]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → 𝒳) (U Z Y : Ω → G)
    (f : 𝒳 → G → G) (hf : Measurable (Function.uncurry f))
    (hX : Measurable X) (hU : Measurable U) (hZ : Measurable Z) (hY : Measurable Y)
    (hindep : IndepFun (fun ω ↦ (X ω, U ω)) Z μ)
    (hchannel : Y =ᵐ[μ] fun ω ↦ f (X ω) (U ω) + Z ω) :
    cmi μ X U Y = condMutualInformation (μ.map X)
      (conditionalAdditiveKernel
        (condDistrib Prod.snd Prod.fst (μ.map fun ω ↦ (X ω, U ω)))
        (μ.map Z) f hf) := by
  let ρ : Measure (𝒳 × G) := μ.map fun ω ↦ (X ω, U ω)
  let γ : Measure G := μ.map Z
  let κ : Kernel 𝒳 G := condDistrib Prod.snd Prod.fst ρ
  let K : Kernel 𝒳 (G × G) := conditionalAdditiveKernel κ γ f hf
  have hpair : Measurable (fun ω ↦ (X ω, U ω)) := hX.prodMk hU
  have hrawmeas : Measurable (fun q : (𝒳 × G) × G ↦
      (q.1.1, q.1.2, f q.1.1 q.1.2 + q.2)) := by fun_prop
  have hmap := map_of_indepFun_sender_noise μ (fun ω ↦ (X ω, U ω)) Z hpair hZ hindep
    (fun q : (𝒳 × G) × G ↦ (q.1.1, q.1.2, f q.1.1 q.1.2 + q.2)) hrawmeas
  have hraw := map_pair_additiveJoint ρ γ f hf
  have hXρ : ρ.map Prod.fst = μ.map X := by
    dsimp only [ρ]
    rw [Measure.map_map measurable_fst hpair]
    rfl
  have htriple : μ.map (fun ω ↦ (X ω, U ω, Y ω)) =
      μ.map (fun ω ↦ (X ω, U ω, f (X ω) (U ω) + Z ω)) := by
    apply Measure.map_congr
    filter_upwards [hchannel] with ω hω
    rw [hω]
  have hlaw : μ.map (fun ω ↦ (X ω, U ω, Y ω)) = (μ.map X) ⊗ₘ K := by
    calc
      μ.map (fun ω ↦ (X ω, U ω, Y ω)) =
          μ.map (fun ω ↦ (X ω, U ω, f (X ω) (U ω) + Z ω)) := htriple
      _ = (ρ.prod γ).map (fun q : (𝒳 × G) × G ↦
          (q.1.1, q.1.2, f q.1.1 q.1.2 + q.2)) := by
        simpa only [ρ, γ, Function.comp_def] using hmap
      _ = (ρ.map Prod.fst) ⊗ₘ K := hraw
      _ = (μ.map X) ⊗ₘ K := by rw [hXρ]
  rw [cmi_eq_condMutualInformation μ X U Y hX hU hY]
  exact condMutualInformation_congr _ _ _
    (condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable
      (hU.prodMk hY).aemeasurable hlaw)

omit [MeasurableNeg G] in
/-- The arbitrary-law zero-dimensional case also needs no entropy-density
hypotheses. -/
theorem cmi_additive_of_indepFun_subsingleton
    [StandardBorelSpace G] [Nonempty G] [Subsingleton G]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → 𝒳) (U Z Y : Ω → G)
    (f : 𝒳 → G → G) (hf : Measurable (Function.uncurry f))
    (hX : Measurable X) (hU : Measurable U) (hZ : Measurable Z) (hY : Measurable Y)
    (hindep : IndepFun (fun ω ↦ (X ω, U ω)) Z μ)
    (hchannel : Y =ᵐ[μ] fun ω ↦ f (X ω) (U ω) + Z ω) :
    cmi μ X U Y = 0 := by
  rw [cmi_eq_condMutualInformation_additiveJoint_of_indepFun μ X U Z Y f hf
    hX hU hZ hY hindep hchannel]
  exact condMutualInformation_of_subsingleton_output _ _

end ArbitraryLaw

end
end GaussianZ.ConditionalSmoothing
