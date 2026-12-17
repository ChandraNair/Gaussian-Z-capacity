import Mathlib

/-!
# Regular conditional mutual information

Conditional mutual information is the KL divergence between a joint
composition-product and the composition-product with the fiberwise product of
its two conditional marginals.  Thus the defining statement uses actual
measures and Markov kernels.  The averaged-fiber formula is proved separately,
with the countably-generated hypothesis needed by the kernel RN chain rule.
-/

namespace GaussianZ

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal BigOperators

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z]

/-- The reference kernel for conditional independence: in every fiber, take
the product of the two marginal laws of the actual joint fiber law. -/
noncomputable def conditionalProduct (κ : Kernel X (Y × Z)) : Kernel X (Y × Z) :=
  Kernel.fst κ ×ₖ Kernel.snd κ

@[simp] theorem conditionalProduct_apply (κ : Kernel X (Y × Z))
    [IsSFiniteKernel κ] (x : X) :
    conditionalProduct κ x =
      ((κ x).map Prod.fst).prod ((κ x).map Prod.snd) := by
  simp [conditionalProduct, Kernel.prod_apply, Kernel.fst_apply,
    Kernel.snd_apply]

instance (κ : Kernel X (Y × Z)) [IsMarkovKernel κ] :
    IsMarkovKernel (conditionalProduct κ) := by
  unfold conditionalProduct
  infer_instance

/-- Regular conditional mutual information `I(Y;Z|X)`.  The second measure
has the same conditioning law and the fiberwise conditional marginals of the
first, but imposes conditional independence inside every fiber. -/
noncomputable def condMutualInformation (μ : Measure X)
    (κ : Kernel X (Y × Z)) : ℝ≥0∞ :=
  klDiv (μ ⊗ₘ κ) (μ ⊗ₘ conditionalProduct κ)

/-- Mutual information of a law on a product space. -/
noncomputable def jointMutualInformation (ρ : Measure (Y × Z)) : ℝ≥0∞ :=
  klDiv ρ ((ρ.map Prod.fst).prod (ρ.map Prod.snd))

/-- The explicitly averaged version of fiberwise mutual information.  The
next proved equality identifies it with `condMutualInformation` in its domain
of validity, so this is not an alternative abstraction. -/
noncomputable def averagedCondMutualInformation (μ : Measure X)
    (κ : Kernel X (Y× Z)) : ℝ≥0∞ :=
  ∫⁻ x, jointMutualInformation (κ x) ∂μ

/-- Averaged conditional KL chain rule in the absolutely continuous case.
This copies the short proof underlying the independently checked RD component,
but is kept here as a local theorem so this module has no project dependency. -/
theorem klDiv_compProd_right_eq_lintegral_aux
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (μ : Measure X) [IsFiniteMeasure μ]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (h_ac : μ ⊗ₘ κ ≪ μ ⊗ₘ η) :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) =
      ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  have h_fiber : ∀ᵐ x ∂μ, κ x ≪ η x :=
    Measure.absolutelyContinuous_compProd_right_iff.mp h_ac
  have h_rn := ProbabilityTheory.rnDeriv_measure_compProd_right μ κ η
  calc
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) =
        ∫⁻ p, ENNReal.ofReal
          (klFun ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p).toReal) ∂(μ ⊗ₘ η) :=
      klDiv_eq_lintegral_klFun_of_ac h_ac
    _ = ∫⁻ p, ENNReal.ofReal
          (klFun (κ.rnDeriv η p.1 p.2).toReal) ∂(μ ⊗ₘ η) := by
      apply lintegral_congr_ae
      filter_upwards [h_rn] with p hp
      rw [hp]
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal
          (klFun (κ.rnDeriv η x y).toReal) ∂(η x) ∂μ := by
      rw [Measure.lintegral_compProd]
      fun_prop
    _ = ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [h_fiber] with x hx
      rw [klDiv_eq_lintegral_klFun_of_ac hx]
      apply lintegral_congr_ae
      filter_upwards [κ.rnDeriv_eq_rnDeriv_measure (η := η) (a := x)] with y hy
      rw [hy]

/-- Exact averaged-fiber representation of regular conditional MI. -/
theorem condMutualInformation_eq_averaged
    [MeasurableSpace.CountableOrCountablyGenerated X (Y × Z)]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X (Y × Z)) [IsMarkovKernel κ]
    (h_ac : μ ⊗ₘ κ ≪ μ ⊗ₘ conditionalProduct κ) :
    condMutualInformation μ κ = averagedCondMutualInformation μ κ := by
  rw [condMutualInformation,
    klDiv_compProd_right_eq_lintegral_aux μ κ (conditionalProduct κ) h_ac]
  unfold averagedCondMutualInformation jointMutualInformation
  congr 1
  funext x
  rw [conditionalProduct_apply]

@[simp] theorem condMutualInformation_nonneg (μ : Measure X)
    (κ : Kernel X (Y × Z)) : 0 ≤ condMutualInformation μ κ :=
  zero_le

@[simp] theorem toReal_condMutualInformation_nonneg (μ : Measure X)
    (κ : Kernel X (Y × Z)) : 0 ≤ (condMutualInformation μ κ).toReal :=
  ENNReal.toReal_nonneg

/-- Conditionally independent fibers have zero regular conditional MI. -/
@[simp] theorem condMutualInformation_prod
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κY : Kernel X Y) (κZ : Kernel X Z)
    [IsMarkovKernel κY] [IsMarkovKernel κZ] :
    condMutualInformation μ (κY ×ₖ κZ) = 0 := by
  rw [condMutualInformation, conditionalProduct,
    Kernel.fst_prod, Kernel.snd_prod]
  exact klDiv_self _

/-- Deterministic pairs are conditionally independent after conditioning on
their input: each fiber is a dirac law on a pair. -/
@[simp] theorem condMutualInformation_deterministic
    (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → Y) (g : X → Z) (hf : Measurable f) (hg : Measurable g) :
    condMutualInformation μ
      (Kernel.deterministic (fun x ↦ (f x, g x)) (hf.prodMk hg)) = 0 := by
  rw [← Kernel.deterministic_prod_deterministic hf hg,
    condMutualInformation_prod]

/-- The zero conditioning law gives zero conditional information, including
when the conditioning type is empty or the kernels carry no actual fiber. -/
@[simp] theorem condMutualInformation_zero_left
    (κ : Kernel X (Y × Z)) [IsMarkovKernel κ] :
    condMutualInformation 0 κ = 0 := by
  simp [condMutualInformation, klDiv_self]


section DataProcessing

variable {Y' Z' : Type*} [MeasurableSpace Y'] [MeasurableSpace Z']

/-- Measurable post-processing of the two pair coordinates cannot increase
mutual information.  This is actual KL data processing for the mapped joint
law and the product of its mapped marginals. -/
theorem jointMutualInformation_map_le (ρ : Measure (Y × Z))
    [IsProbabilityMeasure ρ] (f : Y → Y') (g : Z → Z')
    (hf : Measurable f) (hg : Measurable g) :
    jointMutualInformation (ρ.map (Prod.map f g)) ≤
      jointMutualInformation ρ := by
  have hmap : (Prod.map f g : Y × Z → Y' × Z') =
      (fun p ↦ (f p.1, g p.2)) := rfl
  have hfst : (ρ.map (Prod.map f g)).map Prod.fst =
      (ρ.map Prod.fst).map f := by
    rw [Measure.map_map measurable_fst (hf.prodMap hg),
      Measure.map_map hf measurable_fst]
    rfl
  have hsnd : (ρ.map (Prod.map f g)).map Prod.snd =
      (ρ.map Prod.snd).map g := by
    rw [Measure.map_map measurable_snd (hf.prodMap hg),
      Measure.map_map hg measurable_snd]
    rfl
  rw [jointMutualInformation, jointMutualInformation, hfst, hsnd,
    Measure.map_prod_map _ _ hf hg]
  exact klDiv_map_le _ _ (hf.prodMap hg)

/-- Fiberwise data processing for averaged regular conditional MI. -/
theorem averagedCondMutualInformation_map_le
    (μ : Measure X) (κ : Kernel X (Y × Z)) [IsMarkovKernel κ]
    (f : Y → Y') (g : Z → Z') (hf : Measurable f) (hg : Measurable g) :
    averagedCondMutualInformation μ (κ.map (Prod.map f g)) ≤
      averagedCondMutualInformation μ κ := by
  unfold averagedCondMutualInformation
  apply lintegral_mono
  intro x
  dsimp only
  rw [Kernel.map_apply _ (hf.prodMap hg)]
  exact jointMutualInformation_map_le (κ x) f g hf hg

/-- The conditional product reference commutes with applying the same two
measurable post-processing maps to the actual and reference joint kernels. -/
theorem conditionalProduct_map (κ : Kernel X (Y × Z))
    [IsMarkovKernel κ] (f : Y → Y') (g : Z → Z')
    (hf : Measurable f) (hg : Measurable g) :
    conditionalProduct (κ.map (Prod.map f g)) =
      (conditionalProduct κ).map (Prod.map f g) := by
  have hF : Measurable (Prod.map f g : Y × Z → Y' × Z') := hf.prodMap hg
  have hfst : Kernel.fst (κ.map (Prod.map f g)) =
      (Kernel.fst κ).map f := by
    simp only [Kernel.fst_eq]
    rw [← Kernel.map_comp_right κ hF measurable_fst,
      ← Kernel.map_comp_right κ measurable_fst hf]
    rfl
  have hsnd : Kernel.snd (κ.map (Prod.map f g)) =
      (Kernel.snd κ).map g := by
    simp only [Kernel.snd_eq]
    rw [← Kernel.map_comp_right κ hF measurable_snd,
      ← Kernel.map_comp_right κ measurable_snd hg]
    rfl
  rw [conditionalProduct, conditionalProduct, hfst, hsnd,
    Kernel.map_prod_map _ _ hf hg]

/-- Regular conditional MI satisfies data processing under separate
measurable maps of its two conditioned variables. -/
theorem condMutualInformation_map_le
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X (Y × Z)) [IsMarkovKernel κ]
    (f : Y → Y') (g : Z → Z') (hf : Measurable f) (hg : Measurable g) :
    condMutualInformation μ (κ.map (Prod.map f g)) ≤
      condMutualInformation μ κ := by
  have hF : Measurable (Prod.map f g : Y × Z → Y' × Z') := hf.prodMap hg
  rw [condMutualInformation, condMutualInformation, conditionalProduct_map κ f g hf hg,
    Measure.compProd_map hF, Measure.compProd_map hF]
  exact klDiv_map_le _ _ (measurable_id.prodMap hF)

end DataProcessing


section DataProcessingFiniteness

variable {Y' Z' : Type*} [MeasurableSpace Y'] [MeasurableSpace Z']

/-- Finiteness is preserved by measurable post-processing. -/
theorem condMutualInformation_map_ne_top
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X (Y × Z)) [IsMarkovKernel κ]
    (f : Y → Y') (g : Z → Z') (hf : Measurable f) (hg : Measurable g)
    (hfin : condMutualInformation μ κ ≠ ∞) :
    condMutualInformation μ (κ.map (Prod.map f g)) ≠ ∞ :=
  ne_top_of_le_ne_top hfin (condMutualInformation_map_le μ κ f g hf hg)

end DataProcessingFiniteness

/-- The averaged-fiber formula needs no separately asserted absolute
continuity when conditional MI is already known finite. -/
theorem condMutualInformation_eq_averaged_of_ne_top
    [MeasurableSpace.CountableOrCountablyGenerated X (Y × Z)]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X (Y × Z)) [IsMarkovKernel κ]
    (hfin : condMutualInformation μ κ ≠ ∞) :
    condMutualInformation μ κ = averagedCondMutualInformation μ κ :=
  condMutualInformation_eq_averaged μ κ (klDiv_ne_top_iff.mp hfin).1


section RegularConditionalDistribution

variable {Ω : Type*} [MeasurableSpace Ω]
  [StandardBorelSpace Y] [StandardBorelSpace Z] [Nonempty Y] [Nonempty Z]

/-- Specialization to Mathlib's genuine regular conditional distribution.
The first measure is exactly the joint law of `(U,V)`; the reference retains
`U` and uses the two `U`-conditional marginals of `V`. -/
theorem condMutualInformation_condDistrib
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → X) (V : Ω → Y × Z) (hU : Measurable U) (hV : Measurable V) :
    condMutualInformation (μ.map U) (condDistrib V U μ) =
      klDiv (μ.map fun ω ↦ (U ω, V ω))
        ((μ.map U) ⊗ₘ conditionalProduct (condDistrib V U μ)) := by
  rw [condMutualInformation, compProd_map_condDistrib hU.aemeasurable hV.aemeasurable]

end RegularConditionalDistribution


section DensityEntropy

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

/-- Product Radon--Nikodym derivatives factor under absolute continuity.
This finite-dimensional/reference-measure block is proved from product
`withDensity` identities rather than asserted as an entropy axiom. -/
theorem rnDeriv_prod_of_ac
    (μ₁ ν₁ : Measure E) (μ₂ ν₂ : Measure F)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [SigmaFinite ν₁] [SigmaFinite ν₂]
    (h₁ : μ₁ ≪ ν₁) (h₂ : μ₂ ≪ ν₂) :
    (μ₁.prod μ₂).rnDeriv (ν₁.prod ν₂) =ᵐ[ν₁.prod ν₂]
      fun p ↦ μ₁.rnDeriv ν₁ p.1 * μ₂.rnDeriv ν₂ p.2 := by
  have hprod : μ₁.prod μ₂ = (ν₁.prod ν₂).withDensity
      (fun p ↦ μ₁.rnDeriv ν₁ p.1 * μ₂.rnDeriv ν₂ p.2) := by
    calc
      μ₁.prod μ₂ = (ν₁.withDensity (μ₁.rnDeriv ν₁)).prod
          (ν₂.withDensity (μ₂.rnDeriv ν₂)) :=
        congrArg₂ (fun (ξ : Measure E) (η : Measure F) ↦ ξ.prod η)
          (Measure.withDensity_rnDeriv_eq μ₁ ν₁ h₁).symm
          (Measure.withDensity_rnDeriv_eq μ₂ ν₂ h₂).symm
      _ = _ := prod_withDensity (Measure.measurable_rnDeriv _ _)
        (Measure.measurable_rnDeriv _ _)
  rw [hprod]
  exact Measure.rnDeriv_withDensity _ (by fun_prop)

/-- Differential entropy relative to an arbitrary sigma-finite reference
measure.  Meaningful identities below carry the necessary AC and
log-integrability assumptions explicitly. -/
noncomputable def differentialEntropy (μ base : Measure E) : ℝ :=
  -∫ x, Real.log ((μ.rnDeriv base x).toReal) ∂μ

/-- Differential entropy is additive on independent product density blocks. -/
theorem differentialEntropy_prod
    (μ₁ ν₁ : Measure E) (μ₂ ν₂ : Measure F)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [SigmaFinite ν₁] [SigmaFinite ν₂]
    (h₁ : μ₁ ≪ ν₁) (h₂ : μ₂ ≪ ν₂)
    (hlog₁ : Integrable (fun x ↦ Real.log ((μ₁.rnDeriv ν₁ x).toReal)) μ₁)
    (hlog₂ : Integrable (fun x ↦ Real.log ((μ₂.rnDeriv ν₂ x).toReal)) μ₂) :
    differentialEntropy (μ₁.prod μ₂) (ν₁.prod ν₂) =
      differentialEntropy μ₁ ν₁ + differentialEntropy μ₂ ν₂ := by
  let ρ : Measure (E × F) := μ₁.prod μ₂
  let base : Measure (E × F) := ν₁.prod ν₂
  have hρbase : ρ ≪ base := h₁.prod h₂
  have hrn : ρ.rnDeriv base =ᵐ[ρ]
      fun p ↦ μ₁.rnDeriv ν₁ p.1 * μ₂.rnDeriv ν₂ p.2 :=
    hρbase.ae_le (rnDeriv_prod_of_ac μ₁ ν₁ μ₂ ν₂ h₁ h₂)
  have hlog : (fun p ↦ Real.log ((ρ.rnDeriv base p).toReal)) =ᵐ[ρ]
      fun p ↦ Real.log ((μ₁.rnDeriv ν₁ p.1).toReal) +
        Real.log ((μ₂.rnDeriv ν₂ p.2).toReal) := by
    filter_upwards [hrn, Measure.rnDeriv_pos hρbase,
      hρbase.ae_le (Measure.rnDeriv_ne_top ρ base)] with p hp hpos htop
    have hz : ((ρ.rnDeriv base p).toReal) ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hpos.ne', htop⟩
    have hz' : (μ₁.rnDeriv ν₁ p.1).toReal * (μ₂.rnDeriv ν₂ p.2).toReal ≠ 0 := by
      rw [← ENNReal.toReal_mul, ← hp]
      exact hz
    have hz₁ := (mul_ne_zero_iff.mp hz').1
    have hz₂ := (mul_ne_zero_iff.mp hz').2
    rw [hp, ENNReal.toReal_mul, Real.log_mul hz₁ hz₂]
  have hmeas₁ : StronglyMeasurable
      (fun x ↦ Real.log ((μ₁.rnDeriv ν₁ x).toReal)) :=
    (Real.measurable_log.comp
      (Measure.measurable_rnDeriv μ₁ ν₁).ennreal_toReal).stronglyMeasurable
  have hmeas₂ : StronglyMeasurable
      (fun y ↦ Real.log ((μ₂.rnDeriv ν₂ y).toReal)) :=
    (Real.measurable_log.comp
      (Measure.measurable_rnDeriv μ₂ ν₂).ennreal_toReal).stronglyMeasurable
  have hmap₁ : ρ.map Prod.fst = μ₁ := by simp [ρ]
  have hmap₂ : ρ.map Prod.snd = μ₂ := by simp [ρ]
  have hlog₁ρ : Integrable
      (fun p : E × F ↦ Real.log ((μ₁.rnDeriv ν₁ p.1).toReal)) ρ := by
    have hiff := integrable_map_measure
      (μ := ρ) (f := Prod.fst) (g := fun x ↦ Real.log ((μ₁.rnDeriv ν₁ x).toReal))
      hmeas₁.aestronglyMeasurable measurable_fst.aemeasurable
    rw [hmap₁] at hiff
    exact hiff.mp hlog₁
  have hlog₂ρ : Integrable
      (fun p : E × F ↦ Real.log ((μ₂.rnDeriv ν₂ p.2).toReal)) ρ := by
    have hiff := integrable_map_measure
      (μ := ρ) (f := Prod.snd) (g := fun x ↦ Real.log ((μ₂.rnDeriv ν₂ x).toReal))
      hmeas₂.aestronglyMeasurable measurable_snd.aemeasurable
    rw [hmap₂] at hiff
    exact hiff.mp hlog₂
  have hlogρ : Integrable (fun p ↦ Real.log ((ρ.rnDeriv base p).toReal)) ρ :=
    Integrable.congr (hlog₁ρ.add hlog₂ρ) hlog.symm
  have hint : (∫ p, Real.log ((ρ.rnDeriv base p).toReal) ∂ρ) =
      (∫ x, Real.log ((μ₁.rnDeriv ν₁ x).toReal) ∂μ₁) +
        ∫ y, Real.log ((μ₂.rnDeriv ν₂ y).toReal) ∂μ₂ := by
    calc
      (∫ p, Real.log ((ρ.rnDeriv base p).toReal) ∂ρ) =
          ∫ p, (Real.log ((μ₁.rnDeriv ν₁ p.1).toReal) +
            Real.log ((μ₂.rnDeriv ν₂ p.2).toReal)) ∂ρ := integral_congr_ae hlog
      _ = (∫ p, Real.log ((μ₁.rnDeriv ν₁ p.1).toReal) ∂ρ) +
          ∫ p, Real.log ((μ₂.rnDeriv ν₂ p.2).toReal) ∂ρ :=
        integral_add hlog₁ρ hlog₂ρ
      _ = _ := by
        rw [← integral_map measurable_fst.aemeasurable hmeas₁.aestronglyMeasurable,
          ← integral_map measurable_snd.aemeasurable hmeas₂.aestronglyMeasurable,
          hmap₁, hmap₂]
  change -(∫ p, Real.log ((ρ.rnDeriv base p).toReal) ∂ρ) =
    -(∫ x, Real.log ((μ₁.rnDeriv ν₁ x).toReal) ∂μ₁) +
      -(∫ y, Real.log ((μ₂.rnDeriv ν₂ y).toReal) ∂μ₂)
  rw [hint]
  ring

end DensityEntropy


section JointEntropyInformation

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

/-- For a joint density block, finite log densities give finite mutual
information and the exact entropy identity.  The three absolute-continuity
assumptions are precisely those used in the RN chain and product formulas. -/
theorem jointMutualInformation_ne_top_and_toReal_eq_entropy
    (ρ : Measure (E × F)) [IsProbabilityMeasure ρ]
    (ν₁ : Measure E) (ν₂ : Measure F) [SigmaFinite ν₁] [SigmaFinite ν₂]
    (hρ : ρ ≪ (ρ.map Prod.fst).prod (ρ.map Prod.snd))
    (h₁ : ρ.map Prod.fst ≪ ν₁) (h₂ : ρ.map Prod.snd ≪ ν₂)
    (hlogρ : Integrable
      (fun p ↦ Real.log ((ρ.rnDeriv (ν₁.prod ν₂) p).toReal)) ρ)
    (hlog₁ : Integrable
      (fun x ↦ Real.log (((ρ.map Prod.fst).rnDeriv ν₁ x).toReal)) (ρ.map Prod.fst))
    (hlog₂ : Integrable
      (fun y ↦ Real.log (((ρ.map Prod.snd).rnDeriv ν₂ y).toReal)) (ρ.map Prod.snd)) :
    jointMutualInformation ρ ≠ ∞ ∧
      (jointMutualInformation ρ).toReal =
        differentialEntropy (ρ.map Prod.fst) ν₁ +
          differentialEntropy (ρ.map Prod.snd) ν₂ -
            differentialEntropy ρ (ν₁.prod ν₂) := by
  let R : Measure (E × F) := (ρ.map Prod.fst).prod (ρ.map Prod.snd)
  let base : Measure (E × F) := ν₁.prod ν₂
  have hRbase : R ≪ base := h₁.prod h₂
  have hρbase : ρ ≪ base := hρ.trans hRbase
  have hlogρbase : Integrable (fun p ↦ Real.log ((ρ.rnDeriv base p).toReal)) ρ := hlogρ
  have hchain : ρ.rnDeriv R * R.rnDeriv base =ᵐ[ρ] ρ.rnDeriv base :=
    hρbase.ae_le (Measure.rnDeriv_mul_rnDeriv hρ)
  have hprod : R.rnDeriv base =ᵐ[ρ]
      fun p ↦ (ρ.map Prod.fst).rnDeriv ν₁ p.1 *
        (ρ.map Prod.snd).rnDeriv ν₂ p.2 :=
    hρbase.ae_le (rnDeriv_prod_of_ac
      (ρ.map Prod.fst) ν₁ (ρ.map Prod.snd) ν₂ h₁ h₂)
  have hlog : llr ρ R =ᵐ[ρ]
      fun p ↦ Real.log ((ρ.rnDeriv base p).toReal) -
        Real.log (((ρ.map Prod.fst).rnDeriv ν₁ p.1).toReal) -
          Real.log (((ρ.map Prod.snd).rnDeriv ν₂ p.2).toReal) := by
    filter_upwards [hchain, hprod, Measure.rnDeriv_pos hρ,
      hρ.ae_le (Measure.rnDeriv_ne_top ρ R), Measure.rnDeriv_pos hρbase,
      hρbase.ae_le (Measure.rnDeriv_ne_top ρ base)] with p hc hp hposR htopR hposB htopB
    have ha : (ρ.rnDeriv R p).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hposR.ne', htopR⟩
    have hc0 : (ρ.rnDeriv base p).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hposB.ne', htopB⟩
    have habc : (ρ.rnDeriv R p).toReal * (R.rnDeriv base p).toReal =
        (ρ.rnDeriv base p).toReal := by
      rw [← ENNReal.toReal_mul]
      exact congrArg ENNReal.toReal hc
    have hb : (R.rnDeriv base p).toReal ≠ 0 := by
      intro hb
      rw [hb, mul_zero] at habc
      exact hc0 habc.symm
    have hbc : ((ρ.map Prod.fst).rnDeriv ν₁ p.1).toReal *
        ((ρ.map Prod.snd).rnDeriv ν₂ p.2).toReal =
          (R.rnDeriv base p).toReal := by
      rw [← ENNReal.toReal_mul, hp]
    have hd : ((ρ.map Prod.fst).rnDeriv ν₁ p.1).toReal ≠ 0 ∧
        ((ρ.map Prod.snd).rnDeriv ν₂ p.2).toReal ≠ 0 := by
      rw [← hbc] at hb
      exact mul_ne_zero_iff.mp hb
    have hlogA : Real.log ((ρ.rnDeriv R p).toReal) +
        Real.log ((R.rnDeriv base p).toReal) =
          Real.log ((ρ.rnDeriv base p).toReal) := by
      rw [← Real.log_mul ha hb, habc]
    have hlogB : Real.log ((R.rnDeriv base p).toReal) =
        Real.log (((ρ.map Prod.fst).rnDeriv ν₁ p.1).toReal) +
          Real.log (((ρ.map Prod.snd).rnDeriv ν₂ p.2).toReal) := by
      rw [← hbc, Real.log_mul hd.1 hd.2]
    rw [llr_def]
    change Real.log ((ρ.rnDeriv R p).toReal) = _
    have hA := eq_sub_of_add_eq hlogA
    rw [hA, hlogB]
    ring
  have hmeas₁ : StronglyMeasurable
      (fun x ↦ Real.log (((ρ.map Prod.fst).rnDeriv ν₁ x).toReal)) :=
    (Real.measurable_log.comp
      (Measure.measurable_rnDeriv _ _).ennreal_toReal).stronglyMeasurable
  have hmeas₂ : StronglyMeasurable
      (fun y ↦ Real.log (((ρ.map Prod.snd).rnDeriv ν₂ y).toReal)) :=
    (Real.measurable_log.comp
      (Measure.measurable_rnDeriv _ _).ennreal_toReal).stronglyMeasurable
  have hlog₁ρ : Integrable
      (fun p : E × F ↦ Real.log (((ρ.map Prod.fst).rnDeriv ν₁ p.1).toReal)) ρ := by
    exact (integrable_map_measure hmeas₁.aestronglyMeasurable
      measurable_fst.aemeasurable).mp hlog₁
  have hlog₂ρ : Integrable
      (fun p : E × F ↦ Real.log (((ρ.map Prod.snd).rnDeriv ν₂ p.2).toReal)) ρ := by
    exact (integrable_map_measure hmeas₂.aestronglyMeasurable
      measurable_snd.aemeasurable).mp hlog₂
  have hlogR : Integrable
      (fun p ↦ Real.log ((ρ.rnDeriv base p).toReal) -
        Real.log (((ρ.map Prod.fst).rnDeriv ν₁ p.1).toReal) -
          Real.log (((ρ.map Prod.snd).rnDeriv ν₂ p.2).toReal)) ρ :=
    (hlogρbase.sub hlog₁ρ).sub hlog₂ρ
  have hllr : Integrable (llr ρ R) ρ := Integrable.congr hlogR hlog.symm
  have hfin : jointMutualInformation ρ ≠ ∞ := by
    exact klDiv_ne_top hρ hllr
  refine ⟨hfin, ?_⟩
  have hint : (∫ p, llr ρ R p ∂ρ) =
      (∫ p, Real.log ((ρ.rnDeriv base p).toReal) ∂ρ) -
        (∫ x, Real.log (((ρ.map Prod.fst).rnDeriv ν₁ x).toReal) ∂ρ.map Prod.fst) -
          ∫ y, Real.log (((ρ.map Prod.snd).rnDeriv ν₂ y).toReal) ∂ρ.map Prod.snd := by
    calc
      (∫ p, llr ρ R p ∂ρ) = ∫ p, (Real.log ((ρ.rnDeriv base p).toReal) -
          Real.log (((ρ.map Prod.fst).rnDeriv ν₁ p.1).toReal) -
            Real.log (((ρ.map Prod.snd).rnDeriv ν₂ p.2).toReal)) ∂ρ :=
        integral_congr_ae hlog
      _ = (∫ p, Real.log ((ρ.rnDeriv base p).toReal) ∂ρ) -
          (∫ p, Real.log (((ρ.map Prod.fst).rnDeriv ν₁ p.1).toReal) ∂ρ) -
            ∫ p, Real.log (((ρ.map Prod.snd).rnDeriv ν₂ p.2).toReal) ∂ρ := by
        rw [integral_sub (μ := ρ)
          (f := fun p ↦ Real.log ((ρ.rnDeriv base p).toReal) -
            Real.log (((ρ.map Prod.fst).rnDeriv ν₁ p.1).toReal))
          (g := fun p ↦ Real.log (((ρ.map Prod.snd).rnDeriv ν₂ p.2).toReal))
          (hlogρbase.sub hlog₁ρ) hlog₂ρ,
          integral_sub (μ := ρ)
          (f := fun p ↦ Real.log ((ρ.rnDeriv base p).toReal))
          (g := fun p ↦ Real.log (((ρ.map Prod.fst).rnDeriv ν₁ p.1).toReal))
          hlogρbase hlog₁ρ]
      _ = _ := by
        rw [← integral_map measurable_fst.aemeasurable hmeas₁.aestronglyMeasurable,
          ← integral_map measurable_snd.aemeasurable hmeas₂.aestronglyMeasurable]
  rw [jointMutualInformation, InformationTheory.toReal_klDiv hρ hllr]
  change (∫ p, llr ρ R p ∂ρ) + R.real Set.univ - ρ.real Set.univ = _
  have hmass : R.real Set.univ = ρ.real Set.univ := by simp [R]
  rw [hmass, add_sub_cancel_right, hint]
  dsimp only [differentialEntropy]
  change _ = -(∫ x, Real.log (((ρ.map Prod.fst).rnDeriv ν₁ x).toReal) ∂ρ.map Prod.fst) +
    -(∫ y, Real.log (((ρ.map Prod.snd).rnDeriv ν₂ y).toReal) ∂ρ.map Prod.snd) -
      -(∫ p, Real.log ((ρ.rnDeriv base p).toReal) ∂ρ)
  ring

theorem jointMutualInformation_ne_top_of_entropy_densities
    (ρ : Measure (E × F)) [IsProbabilityMeasure ρ]
    (ν₁ : Measure E) (ν₂ : Measure F) [SigmaFinite ν₁] [SigmaFinite ν₂]
    (hρ : ρ ≪ (ρ.map Prod.fst).prod (ρ.map Prod.snd))
    (h₁ : ρ.map Prod.fst ≪ ν₁) (h₂ : ρ.map Prod.snd ≪ ν₂)
    (hlogρ : Integrable
      (fun p ↦ Real.log ((ρ.rnDeriv (ν₁.prod ν₂) p).toReal)) ρ)
    (hlog₁ : Integrable
      (fun x ↦ Real.log (((ρ.map Prod.fst).rnDeriv ν₁ x).toReal)) (ρ.map Prod.fst))
    (hlog₂ : Integrable
      (fun y ↦ Real.log (((ρ.map Prod.snd).rnDeriv ν₂ y).toReal)) (ρ.map Prod.snd)) :
    jointMutualInformation ρ ≠ ∞ :=
  (jointMutualInformation_ne_top_and_toReal_eq_entropy
    ρ ν₁ ν₂ hρ h₁ h₂ hlogρ hlog₁ hlog₂).1

theorem toReal_jointMutualInformation_eq_entropy
    (ρ : Measure (E × F)) [IsProbabilityMeasure ρ]
    (ν₁ : Measure E) (ν₂ : Measure F) [SigmaFinite ν₁] [SigmaFinite ν₂]
    (hρ : ρ ≪ (ρ.map Prod.fst).prod (ρ.map Prod.snd))
    (h₁ : ρ.map Prod.fst ≪ ν₁) (h₂ : ρ.map Prod.snd ≪ ν₂)
    (hlogρ : Integrable
      (fun p ↦ Real.log ((ρ.rnDeriv (ν₁.prod ν₂) p).toReal)) ρ)
    (hlog₁ : Integrable
      (fun x ↦ Real.log (((ρ.map Prod.fst).rnDeriv ν₁ x).toReal)) (ρ.map Prod.fst))
    (hlog₂ : Integrable
      (fun y ↦ Real.log (((ρ.map Prod.snd).rnDeriv ν₂ y).toReal)) (ρ.map Prod.snd)) :
    (jointMutualInformation ρ).toReal =
      differentialEntropy (ρ.map Prod.fst) ν₁ +
        differentialEntropy (ρ.map Prod.snd) ν₂ -
          differentialEntropy ρ (ν₁.prod ν₂) :=
  (jointMutualInformation_ne_top_and_toReal_eq_entropy
    ρ ν₁ ν₂ hρ h₁ h₂ hlogρ hlog₁ hlog₂).2

end JointEntropyInformation


section ChannelDensityInformation

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

/-- In a product with the same first factor, changing only the second
reference measure gives the second-factor RN derivative.  Unlike the earlier
probability-only special case, the reference here may be Lebesgue measure. -/
theorem rnDeriv_prod_right_of_ac
    (μ : Measure E) [IsProbabilityMeasure μ]
    (ξ base : Measure F) [IsProbabilityMeasure ξ] [SigmaFinite base]
    (hξ : ξ ≪ base) :
    (μ.prod ξ).rnDeriv (μ.prod base) =ᵐ[μ.prod base]
      fun p ↦ ξ.rnDeriv base p.2 := by
  have hprod : μ.prod ξ = (μ.prod base).withDensity
      (fun p ↦ ξ.rnDeriv base p.2) := by
    calc
      μ.prod ξ = μ.prod (base.withDensity (ξ.rnDeriv base)) :=
        congrArg (fun η : Measure F ↦ μ.prod η)
          (Measure.withDensity_rnDeriv_eq ξ base hξ).symm
      _ = _ := prod_withDensity_right (Measure.measurable_rnDeriv _ _)
  rw [hprod]
  exact Measure.rnDeriv_withDensity _ ((Measure.measurable_rnDeriv _ _).comp measurable_snd)

/-- **Channel-density form of mutual information.**  If `q` is the actual RN
density of the joint channel law against `μ ⊗ base`, then mutual information
is the output differential entropy plus the expected log channel density.
Finiteness is proved from integrability of the two logs. -/
theorem compProd_jointMutualInformation_ne_top_and_toReal_eq
    (μ : Measure E) [IsProbabilityMeasure μ]
    (κ : Kernel E F) [IsMarkovKernel κ]
    (base : Measure F) [SigmaFinite base]
    (q : E × F → ℝ≥0∞)
    (hPbase : μ ⊗ₘ κ ≪ μ.prod base)
    (hPR : μ ⊗ₘ κ ≪ μ.prod (μ ⊗ₘ κ).snd)
    (hout : (μ ⊗ₘ κ).snd ≪ base)
    (hq : (μ ⊗ₘ κ).rnDeriv (μ.prod base) =ᵐ[μ.prod base] q)
    (hlogq : Integrable (fun p ↦ Real.log ((q p).toReal)) (μ ⊗ₘ κ))
    (hlogout : Integrable
      (fun y ↦ Real.log (((μ ⊗ₘ κ).snd.rnDeriv base y).toReal)) (μ ⊗ₘ κ).snd) :
    jointMutualInformation (μ ⊗ₘ κ) ≠ ∞ ∧
      (jointMutualInformation (μ ⊗ₘ κ)).toReal =
        differentialEntropy (μ ⊗ₘ κ).snd base +
          ∫ p, Real.log ((q p).toReal) ∂(μ ⊗ₘ κ) := by
  let P : Measure (E × F) := μ ⊗ₘ κ
  let B : Measure (E × F) := μ.prod base
  let R : Measure (E × F) := μ.prod P.snd
  have hRbase : R ≪ B := Measure.AbsolutelyContinuous.prod
    Measure.AbsolutelyContinuous.rfl hout
  have hPbase' : P ≪ B := hPbase
  have hPR' : P ≪ R := hPR
  have hchain : P.rnDeriv R * R.rnDeriv B =ᵐ[P] P.rnDeriv B :=
    hPbase'.ae_le (Measure.rnDeriv_mul_rnDeriv hPR')
  have hRderiv : R.rnDeriv B =ᵐ[P]
      fun p ↦ P.snd.rnDeriv base p.2 :=
    hPbase'.ae_le (rnDeriv_prod_right_of_ac μ P.snd base hout)
  have hqP : P.rnDeriv B =ᵐ[P] q := hPbase'.ae_le hq
  have hlog : llr P R =ᵐ[P]
      fun p ↦ Real.log ((q p).toReal) -
        Real.log ((P.snd.rnDeriv base p.2).toReal) := by
    filter_upwards [hchain, hRderiv, hqP, Measure.rnDeriv_pos hPR',
      hPR'.ae_le (Measure.rnDeriv_ne_top P R), Measure.rnDeriv_pos hPbase',
      hPbase'.ae_le (Measure.rnDeriv_ne_top P B)] with p hc hr hq0 hposR htopR hposB htopB
    have ha : (P.rnDeriv R p).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hposR.ne', htopR⟩
    have hc0 : (P.rnDeriv B p).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hposB.ne', htopB⟩
    have habc : (P.rnDeriv R p).toReal * (R.rnDeriv B p).toReal =
        (P.rnDeriv B p).toReal := by
      rw [← ENNReal.toReal_mul]
      exact congrArg ENNReal.toReal hc
    have hb : (R.rnDeriv B p).toReal ≠ 0 := by
      intro hb
      rw [hb, mul_zero] at habc
      exact hc0 habc.symm
    have hlogA : Real.log ((P.rnDeriv R p).toReal) +
        Real.log ((R.rnDeriv B p).toReal) =
          Real.log ((P.rnDeriv B p).toReal) := by
      rw [← Real.log_mul ha hb, habc]
    rw [llr_def]
    change Real.log ((P.rnDeriv R p).toReal) = _
    rw [eq_sub_of_add_eq hlogA, hr, hq0]
  have hmeasOut : StronglyMeasurable
      (fun y ↦ Real.log ((P.snd.rnDeriv base y).toReal)) :=
    (Real.measurable_log.comp
      (Measure.measurable_rnDeriv _ _).ennreal_toReal).stronglyMeasurable
  have hlogoutP : Integrable
      (fun p : E × F ↦ Real.log ((P.snd.rnDeriv base p.2).toReal)) P := by
    exact (integrable_map_measure hmeasOut.aestronglyMeasurable
      measurable_snd.aemeasurable).mp hlogout
  have hlogqP : Integrable (fun p ↦ Real.log ((q p).toReal)) P := hlogq
  have hllr : Integrable (llr P R) P :=
    Integrable.congr (hlogqP.sub hlogoutP) hlog.symm
  have hfst : P.map Prod.fst = μ := by exact Measure.fst_compProd μ κ
  have hinfo : jointMutualInformation P = klDiv P R := by
    rw [jointMutualInformation, hfst]
    rfl
  have hfin : jointMutualInformation P ≠ ∞ := by rw [hinfo]; exact klDiv_ne_top hPR' hllr
  refine ⟨hfin, ?_⟩
  have hmapsnd : P.map Prod.snd = P.snd := rfl
  have hint : (∫ p, llr P R p ∂P) =
      (∫ p, Real.log ((q p).toReal) ∂P) -
        ∫ y, Real.log ((P.snd.rnDeriv base y).toReal) ∂P.snd := by
    calc
      (∫ p, llr P R p ∂P) = ∫ p, (Real.log ((q p).toReal) -
          Real.log ((P.snd.rnDeriv base p.2).toReal)) ∂P := integral_congr_ae hlog
      _ = (∫ p, Real.log ((q p).toReal) ∂P) -
          ∫ p, Real.log ((P.snd.rnDeriv base p.2).toReal) ∂P := by
        rw [integral_sub (μ := P) (f := fun p ↦ Real.log ((q p).toReal))
          (g := fun p ↦ Real.log ((P.snd.rnDeriv base p.2).toReal)) hlogqP hlogoutP]
      _ = _ := by
        rw [← hmapsnd]
        exact congrArg (fun z : ℝ ↦ (∫ p, Real.log ((q p).toReal) ∂P) - z)
          (integral_map measurable_snd.aemeasurable hmeasOut.aestronglyMeasurable).symm
  rw [hinfo, InformationTheory.toReal_klDiv hPR' hllr]
  change (∫ p, llr P R p ∂P) + R.real Set.univ - P.real Set.univ = _
  have hmass : R.real Set.univ = P.real Set.univ := by simp [R, P]
  rw [hmass, add_sub_cancel_right, hint]
  dsimp only [differentialEntropy]
  ring

end ChannelDensityInformation


section AWGNChannel

/-- The real AWGN Markov kernel `N(x,v)`. -/
noncomputable def awgnKernel (v : ℝ≥0) : Kernel ℝ ℝ where
  toFun x := gaussianReal x v
  measurable' := measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)

instance (v : ℝ≥0) : IsMarkovKernel (awgnKernel v) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure (gaussianReal x v)
    infer_instance

/-- The joint law obtained by shearing independent input and noise. -/
noncomputable def awgnJoint (μ : Measure ℝ) (v : ℝ≥0) : Measure (ℝ × ℝ) :=
  (μ.prod (gaussianReal 0 v)).map (MeasurableEquiv.shearAddRight ℝ)

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) :
    IsProbabilityMeasure (awgnJoint μ v) := by
  unfold awgnJoint
  infer_instance

@[simp] theorem awgnKernel_apply (v : ℝ≥0) (x : ℝ) :
    awgnKernel v x = gaussianReal x v := rfl

/-- The composition-product of the AWGN kernel is exactly the independent
input/noise shear law. -/
theorem compProd_awgnKernel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (v : ℝ≥0) : μ ⊗ₘ awgnKernel v = awgnJoint μ v := by
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := MeasurableEquiv.shearAddRight ℝ
  have he : Measurable e := e.measurable
  ext s hs
  rw [Measure.compProd_apply hs, awgnJoint, Measure.map_apply he hs,
    Measure.prod_apply (he hs)]
  apply lintegral_congr
  intro x
  have hK : awgnKernel v x = (gaussianReal 0 v).map (fun z ↦ x + z) := by
    have h := (gaussianReal_map_const_add (μ := (0 : ℝ)) (v := v) x).symm
    simpa using h
  rw [hK, Measure.map_apply (measurable_const_add x) (measurable_prodMk_left hs)]
  congr 1

/-- Independent Gaussian smoothing makes the output marginal AC with respect
to Lebesgue measure. -/
theorem awgnJoint_snd_absolutelyContinuous
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) :
    (awgnJoint μ v).snd ≪ (volume : Measure ℝ) := by
  have hmapsnd : (awgnJoint μ v).snd = μ ∗ gaussianReal 0 v := by
    rw [awgnJoint, Measure.snd, Measure.map_map measurable_snd
      (MeasurableEquiv.shearAddRight ℝ).measurable]
    rfl
  rw [hmapsnd]
  exact Measure.conv_absolutelyContinuous (gaussianReal_absolutelyContinuous 0 hv)

/-- Full Gaussian support gives the reverse absolute continuity: a set null
for the smoothed output must be Lebesgue-null. -/
theorem volume_absolutelyContinuous_awgnJoint_snd
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) :
    (volume : Measure ℝ) ≪ (awgnJoint μ v).snd := by
  let γ : Measure ℝ := gaussianReal 0 v
  have hmapsnd : (awgnJoint μ v).snd = μ ∗ γ := by
    rw [awgnJoint, Measure.snd, Measure.map_map measurable_snd
      (MeasurableEquiv.shearAddRight ℝ).measurable]
    rfl
  rw [hmapsnd]
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
  rw [← lintegral_indicator_one hs, Measure.lintegral_conv (by measurability)] at hzero
  have hzero' : (∫⁻ x, γ ((fun y ↦ x + y) ⁻¹' s) ∂μ) = 0 := by
    simpa only [← Set.indicator_comp_right, Pi.one_comp,
      lintegral_indicator_one (hs.preimage (measurable_const_add _))] using hzero
  have hae : (fun x ↦ γ ((fun y ↦ x + y) ⁻¹' s)) =ᵐ[μ] 0 := by
    apply (lintegral_eq_zero_iff _).mp hzero'
    simpa only [add_comm] using measurable_measure_add_right γ hs
  obtain ⟨x, hx⟩ := hae.exists
  have hγnull : γ ((fun y ↦ x + y) ⁻¹' s) = 0 := hx
  have hvolnull : (volume : Measure ℝ) ((fun y ↦ x + y) ⁻¹' s) = 0 :=
    (gaussianReal_absolutelyContinuous' 0 hv) hγnull
  calc
    (volume : Measure ℝ) s = ((volume : Measure ℝ).map (fun y ↦ x + y)) s := by
      rw [(measurePreserving_add_left volume x).map_eq]
    _ = (volume : Measure ℝ) ((fun y ↦ x + y) ⁻¹' s) :=
      Measure.map_apply (measurable_const_add x) hs
    _ = 0 := hvolnull

end AWGNChannel


section AWGNDensity

/-- The shear joint law is AC with respect to the product of the input law
and Lebesgue measure. -/
theorem awgnJoint_absolutelyContinuous_prod_volume
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) :
    awgnJoint μ v ≪ μ.prod (volume : Measure ℝ) := by
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := MeasurableEquiv.shearAddRight ℝ
  have hB : (μ.prod (volume : Measure ℝ)).map e = μ.prod volume := by
    exact (measurePreserving_prod_add μ (volume : Measure ℝ)).map_eq
  have hprod : μ.prod (gaussianReal 0 v) ≪ μ.prod (volume : Measure ℝ) :=
    Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
      (gaussianReal_absolutelyContinuous 0 hv)
  have hmap := hprod.map e.measurable
  rw [hB] at hmap
  exact hmap

/-- The shear joint law is AC with respect to the product of its two
marginals.  The input factor may be atomic. -/
theorem awgnJoint_absolutelyContinuous_prod_marginals
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) :
    awgnJoint μ v ≪ μ.prod (awgnJoint μ v).snd := by
  exact (awgnJoint_absolutelyContinuous_prod_volume μ hv).trans
    (Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
      (volume_absolutelyContinuous_awgnJoint_snd μ hv))

/-- Actual channel density of the independent-noise shear law against
`μ ⊗ volume`. -/
theorem rnDeriv_awgnJoint
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) :
    (awgnJoint μ v).rnDeriv (μ.prod (volume : Measure ℝ)) =ᵐ[μ.prod volume]
      fun p ↦ gaussianPDF 0 v (p.2 - p.1) := by
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := MeasurableEquiv.shearAddRight ℝ
  let S : Measure (ℝ × ℝ) := μ.prod (gaussianReal 0 v)
  let B : Measure (ℝ × ℝ) := μ.prod (volume : Measure ℝ)
  let P : Measure (ℝ × ℝ) := S.map e
  have hB : B.map e = B := by
    exact (measurePreserving_prod_add μ (volume : Measure ℝ)).map_eq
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
  have hsource : S.rnDeriv B =ᵐ[B]
      fun z ↦ gaussianPDF 0 v z.2 := by
    have hSdensity : S = B.withDensity (fun z ↦ gaussianPDF 0 v z.2) := by
      calc
        S = μ.prod ((volume : Measure ℝ).withDensity (gaussianPDF 0 v)) := by
          exact congrArg (fun η : Measure ℝ ↦ μ.prod η)
            (gaussianReal_of_var_ne_zero 0 hv)
        _ = _ := prod_withDensity_right (measurable_gaussianPDF 0 v)
    rw [hSdensity]
    exact Measure.rnDeriv_withDensity _
      ((measurable_gaussianPDF 0 v).comp measurable_snd)
  have hsourceMap : S.rnDeriv B =ᵐ[B.map e.symm]
      fun z ↦ gaussianPDF 0 v z.2 := by
    rwa [hBsymm]
  rw [Filter.EventuallyEq, e.symm.measurableEmbedding.ae_map_iff,
    ← Filter.EventuallyEq] at hsourceMap
  have hq : P.rnDeriv B =ᵐ[B]
      fun p ↦ gaussianPDF 0 v (e.symm p).2 := hm.symm.trans hsourceMap
  change (awgnJoint μ v).rnDeriv B =ᵐ[B] _
  filter_upwards [hq] with p hp
  change P.rnDeriv B p = _
  rw [hp]
  congr 2
  simp [e, MeasurableEquiv.shearAddRight, Equiv.prodShear,
    sub_eq_add_neg, add_comm]

end AWGNDensity


section GaussianLogDensity

/-- Logarithm of the nondegenerate real Gaussian density. -/
theorem log_gaussianPDFReal_channel (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    Real.log (gaussianPDFReal m v x) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) -
        (x - m) ^ 2 / (2 * (v : ℝ)) := by
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hA : (0 : ℝ) < 2 * Real.pi * (v : ℝ) := by positivity
  have hsqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hA)
  rw [gaussianPDFReal, Real.log_mul (inv_ne_zero hsqrt) (Real.exp_ne_zero _),
    Real.log_inv, Real.log_sqrt hA.le, Real.log_exp]
  ring

theorem log_rnDeriv_gaussianReal_channel (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (fun x ↦ Real.log (((gaussianReal m v).rnDeriv volume x).toReal)) =ᵐ[gaussianReal m v]
      fun x ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) -
        (x - m) ^ 2 / (2 * (v : ℝ)) := by
  have hγvol : gaussianReal m v ≪ (volume : Measure ℝ) :=
    gaussianReal_absolutelyContinuous m hv
  filter_upwards [hγvol.ae_le (rnDeriv_gaussianReal m v)] with x hx
  rw [hx, toReal_gaussianPDF, log_gaussianPDFReal_channel m hv x]

theorem integrable_sub_self_sq_gaussianReal_channel (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x ↦ (x - m) ^ 2) (gaussianReal m v) := by
  have hid : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal m v) := IsGaussian.memLp_two_id
  have hm : MemLp (fun _ : ℝ ↦ -m) 2 (gaussianReal m v) := memLp_const (-m)
  have hsub : MemLp (fun x : ℝ ↦ x - m) 2 (gaussianReal m v) := by
    apply MemLp.ae_eq (μ := gaussianReal m v) (p := 2)
      (f := (fun x : ℝ ↦ x) + (fun _ : ℝ ↦ -m))
    · exact Filter.Eventually.of_forall (fun x ↦ by simp only [Pi.add_apply, sub_eq_add_neg])
    · exact hid.add hm
  exact hsub.integrable_sq

theorem integral_sub_self_sq_gaussianReal_channel (m : ℝ) (v : ℝ≥0) :
    (∫ x, (x - m) ^ 2 ∂(gaussianReal m v)) = (v : ℝ) := by
  have hvar := variance_eq_integral (μ := gaussianReal m v) (X := fun x : ℝ ↦ x)
    (by fun_prop)
  rw [integral_id_gaussianReal, variance_fun_id_gaussianReal] at hvar
  exact hvar.symm

theorem integrable_log_rnDeriv_gaussianReal_channel
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x ↦ Real.log (((gaussianReal m v).rnDeriv volume x).toReal))
      (gaussianReal m v) := by
  apply Integrable.congr
    ((integrable_const (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)))).sub
      ((integrable_sub_self_sq_gaussianReal_channel m v).div_const (2 * (v : ℝ))))
  exact (log_rnDeriv_gaussianReal_channel m hv).symm

/-- The Gaussian differential entropy in the present general-reference
interface, specialized to Lebesgue measure. -/
theorem differentialEntropy_gaussianReal_channel (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    differentialEntropy (gaussianReal m v) volume =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) + 1 / 2 := by
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hsq := integrable_sub_self_sq_gaussianReal_channel m v
  have hlogeq := log_rnDeriv_gaussianReal_channel m hv
  have hmoment := integral_sub_self_sq_gaussianReal_channel m v
  unfold differentialEntropy
  rw [integral_congr_ae hlogeq]
  rw [integral_sub (integrable_const _) (hsq.div_const _), integral_const,
    integral_div, hmoment]
  have huniv : (gaussianReal m v).real Set.univ = 1 := by simp
  rw [huniv]
  simp only [smul_eq_mul, one_mul]
  have hq : (v : ℝ) / (2 * (v : ℝ)) = 1 / 2 := by field_simp
  rw [hq]
  ring

theorem integrable_log_gaussianPDF_channel (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x ↦ Real.log ((gaussianPDF m v x).toReal)) (gaussianReal m v) := by
  apply Integrable.congr (integrable_log_rnDeriv_gaussianReal_channel m hv)
  filter_upwards [(gaussianReal_absolutelyContinuous m hv).ae_le
    (rnDeriv_gaussianReal m v)] with x hx
  rw [hx]

theorem integral_log_gaussianPDF_channel (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ x, Real.log ((gaussianPDF m v x).toReal) ∂(gaussianReal m v)) =
      -differentialEntropy (gaussianReal m v) volume := by
  rw [differentialEntropy]
  simp only [neg_neg]
  apply integral_congr_ae
  filter_upwards [(gaussianReal_absolutelyContinuous m hv).ae_le
    (rnDeriv_gaussianReal m v)] with x hx
  rw [hx]

end GaussianLogDensity

section AWGNLogDensity

/-- The channel log-density is integrable for every input law and positive
noise variance; after the inverse shear it is only the noise log-density. -/
theorem integrable_log_awgnDensity
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun p ↦ Real.log ((gaussianPDF 0 v (p.2 - p.1)).toReal))
      (awgnJoint μ v) := by
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := MeasurableEquiv.shearAddRight ℝ
  let S : Measure (ℝ × ℝ) := μ.prod (gaussianReal 0 v)
  let g : ℝ × ℝ → ℝ := fun p ↦ Real.log ((gaussianPDF 0 v (p.2 - p.1)).toReal)
  have hg : StronglyMeasurable g :=
    (Real.measurable_log.comp (((measurable_gaussianPDF 0 v).comp
      (measurable_snd.sub measurable_fst)).ennreal_toReal)).stronglyMeasurable
  have hnoise : Integrable (fun z : ℝ × ℝ ↦
      Real.log ((gaussianPDF 0 v z.2).toReal)) S := by
    have hiff := integrable_map_measure (μ := S) (f := Prod.snd)
      (g := fun z ↦ Real.log ((gaussianPDF 0 v z).toReal))
      (((Real.measurable_log.comp
        (measurable_gaussianPDF 0 v).ennreal_toReal).stronglyMeasurable).aestronglyMeasurable)
      measurable_snd.aemeasurable
    have hmapsnd : S.map Prod.snd = gaussianReal 0 v := by simp [S]
    rw [hmapsnd] at hiff
    exact hiff.mp (integrable_log_gaussianPDF_channel 0 hv)
  change Integrable g (S.map e)
  apply (integrable_map_measure hg.aestronglyMeasurable e.measurable.aemeasurable).mpr
  apply Integrable.congr hnoise
  exact ae_of_all _ fun p ↦ by
    simp [g, e, MeasurableEquiv.shearAddRight, Equiv.prodShear]

/-- The expected AWGN log channel density is exactly minus the Gaussian
noise differential entropy. -/
theorem integral_log_awgnDensity
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ p, Real.log ((gaussianPDF 0 v (p.2 - p.1)).toReal) ∂(awgnJoint μ v)) =
      -differentialEntropy (gaussianReal 0 v) volume := by
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := MeasurableEquiv.shearAddRight ℝ
  let S : Measure (ℝ × ℝ) := μ.prod (gaussianReal 0 v)
  let g : ℝ × ℝ → ℝ := fun p ↦ Real.log ((gaussianPDF 0 v (p.2 - p.1)).toReal)
  let n : ℝ × ℝ → ℝ := fun p ↦ Real.log ((gaussianPDF 0 v p.2).toReal)
  have hn : Integrable n S := by
    have hiff := integrable_map_measure (μ := S) (f := Prod.snd)
      (g := fun z ↦ Real.log ((gaussianPDF 0 v z).toReal))
      (((Real.measurable_log.comp
        (measurable_gaussianPDF 0 v).ennreal_toReal).stronglyMeasurable).aestronglyMeasurable)
      measurable_snd.aemeasurable
    have hmapsnd : S.map Prod.snd = gaussianReal 0 v := by simp [S]
    rw [hmapsnd] at hiff
    exact hiff.mp (integrable_log_gaussianPDF_channel 0 hv)
  change (∫ p, g p ∂(S.map e)) = _
  rw [integral_map_equiv]
  calc
    (∫ p, g (e p) ∂S) = ∫ p, n p ∂S := by
      apply integral_congr_ae
      exact ae_of_all _ fun p ↦ by simp [g, n, e, MeasurableEquiv.shearAddRight, Equiv.prodShear]
    _ = ∫ z, Real.log ((gaussianPDF 0 v z).toReal) ∂(gaussianReal 0 v) := by
      rw [integral_prod n hn]
      simp [n]
    _ = _ := integral_log_gaussianPDF_channel 0 hv

end AWGNLogDensity


section AWGNInformation

/-- **Scalar AWGN information identity from the actual shear joint law.**
There is no input-density or input-second-moment hypothesis.  The one output
hypothesis is exactly the log-density integrability needed for `h(Y)`. -/
theorem awgnJoint_jointMutualInformation_ne_top_and_toReal_eq
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0)
    (hlogout : Integrable
      (fun y ↦ Real.log (((awgnJoint μ v).snd.rnDeriv volume y).toReal))
      (awgnJoint μ v).snd) :
    jointMutualInformation (awgnJoint μ v) ≠ ∞ ∧
      (jointMutualInformation (awgnJoint μ v)).toReal =
        differentialEntropy (awgnJoint μ v).snd volume -
          differentialEntropy (gaussianReal 0 v) volume := by
  have hlaw : μ ⊗ₘ awgnKernel v = awgnJoint μ v := compProd_awgnKernel μ v
  have hPbase : μ ⊗ₘ awgnKernel v ≪ μ.prod (volume : Measure ℝ) := by
    rw [hlaw]
    exact awgnJoint_absolutelyContinuous_prod_volume μ hv
  have hPR : μ ⊗ₘ awgnKernel v ≪ μ.prod (μ ⊗ₘ awgnKernel v).snd := by
    rw [hlaw]
    exact awgnJoint_absolutelyContinuous_prod_marginals μ hv
  have hout : (μ ⊗ₘ awgnKernel v).snd ≪ (volume : Measure ℝ) := by
    rw [hlaw]
    exact awgnJoint_snd_absolutelyContinuous μ hv
  have hq : (μ ⊗ₘ awgnKernel v).rnDeriv (μ.prod (volume : Measure ℝ)) =ᵐ[μ.prod volume]
      fun p ↦ gaussianPDF 0 v (p.2 - p.1) := by
    rw [hlaw]
    exact rnDeriv_awgnJoint μ hv
  have hlogq : Integrable (fun p ↦ Real.log ((gaussianPDF 0 v (p.2 - p.1)).toReal))
      (μ ⊗ₘ awgnKernel v) := by
    rw [hlaw]
    exact integrable_log_awgnDensity μ hv
  have hlogout' : Integrable
      (fun y ↦ Real.log (((μ ⊗ₘ awgnKernel v).snd.rnDeriv volume y).toReal))
      (μ ⊗ₘ awgnKernel v).snd := by
    rwa [hlaw]
  have H := compProd_jointMutualInformation_ne_top_and_toReal_eq
    μ (awgnKernel v) (volume : Measure ℝ)
    (fun p ↦ gaussianPDF 0 v (p.2 - p.1))
    hPbase hPR hout hq hlogq hlogout'
  rw [hlaw, integral_log_awgnDensity μ hv] at H
  refine ⟨H.1, ?_⟩
  rw [H.2]
  ring

theorem awgnJoint_jointMutualInformation_ne_top
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0)
    (hlogout : Integrable
      (fun y ↦ Real.log (((awgnJoint μ v).snd.rnDeriv volume y).toReal))
      (awgnJoint μ v).snd) :
    jointMutualInformation (awgnJoint μ v) ≠ ∞ :=
  (awgnJoint_jointMutualInformation_ne_top_and_toReal_eq μ hv hlogout).1

theorem toReal_jointMutualInformation_awgnJoint
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0)
    (hlogout : Integrable
      (fun y ↦ Real.log (((awgnJoint μ v).snd.rnDeriv volume y).toReal))
      (awgnJoint μ v).snd) :
    (jointMutualInformation (awgnJoint μ v)).toReal =
      differentialEntropy (awgnJoint μ v).snd volume -
        differentialEntropy (gaussianReal 0 v) volume :=
  (awgnJoint_jointMutualInformation_ne_top_and_toReal_eq μ hv hlogout).2

/-- Independent product joint laws have zero mutual information. -/
@[simp] theorem jointMutualInformation_prod_measure
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    jointMutualInformation (μ.prod ν) = 0 := by
  rw [jointMutualInformation]
  simp only [Measure.map_fst_prod, measure_univ, one_smul, Measure.map_snd_prod]
  exact klDiv_self _

/-- Atomic zero-input edge case: the AWGN joint law is independent product,
so actual MI is zero.  This case is outside every input-density argument. -/
theorem awgnJoint_dirac_zero (v : ℝ≥0) :
    awgnJoint (Measure.dirac 0) v = (Measure.dirac 0).prod (gaussianReal 0 v) := by
  rw [awgnJoint, Measure.dirac_prod,
    Measure.map_map (MeasurableEquiv.shearAddRight ℝ).measurable measurable_prodMk_left]
  congr 1
  funext z
  simp [MeasurableEquiv.shearAddRight, Equiv.prodShear]

@[simp] theorem jointMutualInformation_awgnJoint_dirac_zero (v : ℝ≥0) :
    jointMutualInformation (awgnJoint (Measure.dirac 0) v) = 0 := by
  rw [awgnJoint_dirac_zero]
  exact jointMutualInformation_prod_measure _ _

end AWGNInformation



section AdditiveDensityChannel

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
  (base : Measure G) [SigmaFinite base] [base.IsAddLeftInvariant]

/-- Translation of a fixed probability noise law, as an actual Markov kernel. -/
noncomputable def translationKernel (γ : Measure G) [SFinite γ] : Kernel G G where
  toFun x := γ.map (fun z ↦ x + z)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [Measure.map_apply (measurable_const_add _) hs]
    simpa only [add_comm] using measurable_measure_add_right γ hs

instance (γ : Measure G) [IsProbabilityMeasure γ] :
    IsMarkovKernel (translationKernel γ) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure (γ.map (fun z ↦ x + z))
    infer_instance

/-- Independent input and additive-noise law on `G`, viewed on the same
factor as the input for the channel kernels above. -/
noncomputable def translationJoint (μ γ : Measure G) : Measure (G × G) :=
  (μ.prod γ).map (MeasurableEquiv.shearAddRight G)

instance (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ] :
    IsProbabilityMeasure (translationJoint μ γ) := by
  unfold translationJoint
  infer_instance

omit [MeasurableNeg G] in
@[simp] theorem translationKernel_apply (γ : Measure G) [SFinite γ] (x : G) :
    translationKernel γ x = γ.map (fun z ↦ x + z) := rfl

theorem compProd_translationKernel
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ] :
    μ ⊗ₘ translationKernel γ = translationJoint μ γ := by
  let e : G × G ≃ᵐ G × G := MeasurableEquiv.shearAddRight G
  have he : Measurable e := e.measurable
  ext s hs
  rw [Measure.compProd_apply hs, translationJoint, Measure.map_apply he hs,
    Measure.prod_apply (he hs)]
  apply lintegral_congr
  intro x
  rw [translationKernel_apply,
    Measure.map_apply (measurable_const_add x) (measurable_prodMk_left hs)]
  congr 1

theorem translationJoint_snd (μ γ : Measure G) :
    (translationJoint μ γ).snd = μ ∗ γ := by
  rw [translationJoint, Measure.snd, Measure.map_map measurable_snd
    (MeasurableEquiv.shearAddRight G).measurable]
  rfl

omit [SigmaFinite base] in
theorem translationJoint_snd_absolutelyContinuous
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (hγvol : γ ≪ (base : Measure G)) :
    (translationJoint μ γ).snd ≪ (base : Measure G) := by
  rw [translationJoint_snd]
  exact Measure.conv_absolutelyContinuous hγvol

omit [SigmaFinite base] in
/-- Reverse output AC follows from `base ≪ γ`; no input density is used. -/
theorem base_absolutelyContinuous_translationJoint_snd
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (hvolγ : (base : Measure G) ≪ γ) :
    (base : Measure G) ≪ (translationJoint μ γ).snd := by
  rw [translationJoint_snd]
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
  rw [← lintegral_indicator_one hs, Measure.lintegral_conv (by measurability)] at hzero
  have hzero' : (∫⁻ x, γ ((fun y ↦ x + y) ⁻¹' s) ∂μ) = 0 := by
    simpa only [← Set.indicator_comp_right, Pi.one_comp,
      lintegral_indicator_one (hs.preimage (measurable_const_add _))] using hzero
  have hae : (fun x ↦ γ ((fun y ↦ x + y) ⁻¹' s)) =ᵐ[μ] 0 := by
    apply (lintegral_eq_zero_iff _).mp hzero'
    simpa only [add_comm] using measurable_measure_add_right γ hs
  obtain ⟨x, hx⟩ := hae.exists
  have hγnull : γ ((fun y ↦ x + y) ⁻¹' s) = 0 := hx
  have hvolnull : (base : Measure G) ((fun y ↦ x + y) ⁻¹' s) = 0 := hvolγ hγnull
  calc
    (base : Measure G) s = ((base : Measure G).map (fun y ↦ x + y)) s := by
      rw [(measurePreserving_add_left base x).map_eq]
    _ = (base : Measure G) ((fun y ↦ x + y) ⁻¹' s) :=
      Measure.map_apply (measurable_const_add x) hs
    _ = 0 := hvolnull

theorem translationJoint_absolutelyContinuous_prod_base
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (hγvol : γ ≪ (base : Measure G)) :
    translationJoint μ γ ≪ μ.prod (base : Measure G) := by
  let e : G × G ≃ᵐ G × G := MeasurableEquiv.shearAddRight G
  have hB : (μ.prod (base : Measure G)).map e = μ.prod base := by
    exact (measurePreserving_prod_add μ (base : Measure G)).map_eq
  have hprod : μ.prod γ ≪ μ.prod (base : Measure G) :=
    Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl hγvol
  have hmap := hprod.map e.measurable
  rw [hB] at hmap
  exact hmap

theorem translationJoint_absolutelyContinuous_prod_marginals
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (hγvol : γ ≪ (base : Measure G)) (hvolγ : (base : Measure G) ≪ γ) :
    translationJoint μ γ ≪ μ.prod (translationJoint μ γ).snd := by
  exact (translationJoint_absolutelyContinuous_prod_base base μ γ hγvol).trans
    (Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
      (base_absolutelyContinuous_translationJoint_snd base μ γ hvolγ))

/-- Vector/finite-dimensional translation-density block.  Here
`noiseDensity = ∂γ/∂base` is supplied by an exact with-density equality. -/
theorem rnDeriv_translationJoint
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (noiseDensity : G → ℝ≥0∞) (hmeas : Measurable noiseDensity)
    (hγdensity : γ = (base : Measure G).withDensity noiseDensity) :
    (translationJoint μ γ).rnDeriv (μ.prod (base : Measure G)) =ᵐ[μ.prod base]
      fun p ↦ noiseDensity (p.2 - p.1) := by
  let e : G × G ≃ᵐ G × G := MeasurableEquiv.shearAddRight G
  let S : Measure (G × G) := μ.prod γ
  let B : Measure (G × G) := μ.prod (base : Measure G)
  let P : Measure (G × G) := S.map e
  have hB : B.map e = B := by
    exact (measurePreserving_prod_add μ (base : Measure G)).map_eq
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
        S = μ.prod ((base : Measure G).withDensity noiseDensity) := by
          exact congrArg (fun η : Measure G ↦ μ.prod η) hγdensity
        _ = _ := prod_withDensity_right hmeas
    rw [hSdensity]
    exact Measure.rnDeriv_withDensity _ (hmeas.comp measurable_snd)
  have hsourceMap : S.rnDeriv B =ᵐ[B.map e.symm] fun z ↦ noiseDensity z.2 := by
    rwa [hBsymm]
  rw [Filter.EventuallyEq, e.symm.measurableEmbedding.ae_map_iff,
    ← Filter.EventuallyEq] at hsourceMap
  have hq : P.rnDeriv B =ᵐ[B] fun p ↦ noiseDensity (e.symm p).2 :=
    hm.symm.trans hsourceMap
  change (translationJoint μ γ).rnDeriv B =ᵐ[B] _
  filter_upwards [hq] with p hp
  change P.rnDeriv B p = _
  rw [hp]
  congr 1
  simp [e, MeasurableEquiv.shearAddRight, Equiv.prodShear, sub_eq_add_neg, add_comm]

omit [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] [base.IsAddLeftInvariant] in
theorem base_absolutelyContinuous_of_withDensity
    (γ : Measure G) (noiseDensity : G → ℝ≥0∞) (hmeas : Measurable noiseDensity)
    (hγdensity : γ = (base : Measure G).withDensity noiseDensity) :
    γ.rnDeriv (base : Measure G) =ᵐ[γ] noiseDensity := by
  have hγvol : γ ≪ (base : Measure G) := by
    rw [hγdensity]
    exact withDensity_absolutelyContinuous _ _
  apply hγvol.ae_le
  rw [hγdensity]
  exact Measure.rnDeriv_withDensity _ hmeas

theorem integrable_log_translationJoint_density
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (noiseDensity : G → ℝ≥0∞) (hmeas : Measurable noiseDensity)
    (hlognoise : Integrable (fun z ↦ Real.log ((noiseDensity z).toReal)) γ) :
    Integrable (fun p ↦ Real.log ((noiseDensity (p.2 - p.1)).toReal))
      (translationJoint μ γ) := by
  let e : G × G ≃ᵐ G × G := MeasurableEquiv.shearAddRight G
  let S : Measure (G × G) := μ.prod γ
  let g : G × G → ℝ := fun p ↦ Real.log ((noiseDensity (p.2 - p.1)).toReal)
  have hg : StronglyMeasurable g :=
    (Real.measurable_log.comp
      ((hmeas.comp (measurable_snd.sub measurable_fst)).ennreal_toReal)).stronglyMeasurable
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
  exact ae_of_all _ fun p ↦ by
    simp [g, e, MeasurableEquiv.shearAddRight, Equiv.prodShear]


omit [base.IsAddLeftInvariant] in
theorem integral_log_translationJoint_density
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (noiseDensity : G → ℝ≥0∞) (hmeas : Measurable noiseDensity)
    (hγdensity : γ = base.withDensity noiseDensity)
    (hlognoise : Integrable (fun z ↦ Real.log ((noiseDensity z).toReal)) γ) :
    (∫ p, Real.log ((noiseDensity (p.2 - p.1)).toReal) ∂(translationJoint μ γ)) =
      -differentialEntropy γ base := by
  let e : G × G ≃ᵐ G × G := MeasurableEquiv.shearAddRight G
  let S : Measure (G × G) := μ.prod γ
  let g : G × G → ℝ := fun p ↦ Real.log ((noiseDensity (p.2 - p.1)).toReal)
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
      exact ae_of_all _ fun p ↦ by
        simp [g, n, e, MeasurableEquiv.shearAddRight, Equiv.prodShear]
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

/-- **General additive-noise channel identity.**  The reference `base` is a
sigma-finite translation-invariant measure.  The statement therefore applies
to finite-dimensional Haar density blocks as well as to scalar Gaussians. -/
theorem translationJoint_jointMutualInformation_ne_top_and_toReal_eq
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (noiseDensity : G → ℝ≥0∞) (hmeas : Measurable noiseDensity)
    (hγdensity : γ = base.withDensity noiseDensity)
    (hvolγ : base ≪ γ)
    (hlognoise : Integrable (fun z ↦ Real.log ((noiseDensity z).toReal)) γ)
    (hlogout : Integrable
      (fun y ↦ Real.log (((translationJoint μ γ).snd.rnDeriv base y).toReal))
      (translationJoint μ γ).snd) :
    jointMutualInformation (translationJoint μ γ) ≠ ∞ ∧
      (jointMutualInformation (translationJoint μ γ)).toReal =
        differentialEntropy (translationJoint μ γ).snd base -
          differentialEntropy γ base := by
  have hγvol : γ ≪ base := by
    rw [hγdensity]
    exact withDensity_absolutelyContinuous _ _
  have hlaw : μ ⊗ₘ translationKernel γ = translationJoint μ γ :=
    compProd_translationKernel μ γ
  have hPbase : μ ⊗ₘ translationKernel γ ≪ μ.prod base := by
    rw [hlaw]
    exact translationJoint_absolutelyContinuous_prod_base base μ γ hγvol
  have hPR : μ ⊗ₘ translationKernel γ ≪
      μ.prod (μ ⊗ₘ translationKernel γ).snd := by
    rw [hlaw]
    exact translationJoint_absolutelyContinuous_prod_marginals base μ γ hγvol hvolγ
  have hout : (μ ⊗ₘ translationKernel γ).snd ≪ base := by
    rw [hlaw]
    exact translationJoint_snd_absolutelyContinuous base μ γ hγvol
  have hq : (μ ⊗ₘ translationKernel γ).rnDeriv (μ.prod base) =ᵐ[μ.prod base]
      fun p ↦ noiseDensity (p.2 - p.1) := by
    rw [hlaw]
    exact rnDeriv_translationJoint base μ γ noiseDensity hmeas hγdensity
  have hlogq : Integrable (fun p ↦ Real.log ((noiseDensity (p.2 - p.1)).toReal))
      (μ ⊗ₘ translationKernel γ) := by
    rw [hlaw]
    exact integrable_log_translationJoint_density μ γ noiseDensity hmeas hlognoise
  have hlogout' : Integrable
      (fun y ↦ Real.log (((μ ⊗ₘ translationKernel γ).snd.rnDeriv base y).toReal))
      (μ ⊗ₘ translationKernel γ).snd := by
    rwa [hlaw]
  have H := compProd_jointMutualInformation_ne_top_and_toReal_eq
    μ (translationKernel γ) base (fun p ↦ noiseDensity (p.2 - p.1))
    hPbase hPR hout hq hlogq hlogout'
  rw [hlaw, integral_log_translationJoint_density base μ γ noiseDensity
    hmeas hγdensity hlognoise] at H
  refine ⟨H.1, ?_⟩
  rw [H.2]
  ring

theorem translationJoint_jointMutualInformation_ne_top
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (noiseDensity : G → ℝ≥0∞) (hmeas : Measurable noiseDensity)
    (hγdensity : γ = base.withDensity noiseDensity)
    (hvolγ : base ≪ γ)
    (hlognoise : Integrable (fun z ↦ Real.log ((noiseDensity z).toReal)) γ)
    (hlogout : Integrable
      (fun y ↦ Real.log (((translationJoint μ γ).snd.rnDeriv base y).toReal))
      (translationJoint μ γ).snd) :
    jointMutualInformation (translationJoint μ γ) ≠ ∞ :=
  (translationJoint_jointMutualInformation_ne_top_and_toReal_eq
    base μ γ noiseDensity hmeas hγdensity hvolγ hlognoise hlogout).1

theorem toReal_jointMutualInformation_translationJoint
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (noiseDensity : G → ℝ≥0∞) (hmeas : Measurable noiseDensity)
    (hγdensity : γ = base.withDensity noiseDensity)
    (hvolγ : base ≪ γ)
    (hlognoise : Integrable (fun z ↦ Real.log ((noiseDensity z).toReal)) γ)
    (hlogout : Integrable
      (fun y ↦ Real.log (((translationJoint μ γ).snd.rnDeriv base y).toReal))
      (translationJoint μ γ).snd) :
    (jointMutualInformation (translationJoint μ γ)).toReal =
      differentialEntropy (translationJoint μ γ).snd base - differentialEntropy γ base :=
  (translationJoint_jointMutualInformation_ne_top_and_toReal_eq
    base μ γ noiseDensity hmeas hγdensity hvolγ hlognoise hlogout).2

end AdditiveDensityChannel



section AWGNUnitNoise

/-- Natural-log entropy of the standard real Gaussian. -/
noncomputable def standardGaussianNoiseEntropy : ℝ :=
  (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1)

theorem differentialEntropy_standardGaussianNoise :
    differentialEntropy (gaussianReal 0 1) volume = standardGaussianNoiseEntropy := by
  rw [differentialEntropy_gaussianReal_channel 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  rw [standardGaussianNoiseEntropy,
    Real.log_mul (by positivity : 2 * Real.pi ≠ 0) (Real.exp_ne_zero 1), Real.log_exp]
  norm_num only [NNReal.coe_one, mul_one]
  ring

/-- Unit-noise form matching the information hypothesis in the independently
checked scalar AWGN components, specialized to the actual physical shear law. -/
theorem toReal_jointMutualInformation_awgnJoint_unit
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hlogout : Integrable
      (fun y ↦ Real.log (((awgnJoint μ 1).snd.rnDeriv volume y).toReal))
      (awgnJoint μ 1).snd) :
    (jointMutualInformation (awgnJoint μ 1)).toReal =
      differentialEntropy (awgnJoint μ 1).snd volume - standardGaussianNoiseEntropy := by
  rw [toReal_jointMutualInformation_awgnJoint μ (by norm_num : (1 : ℝ≥0) ≠ 0) hlogout,
    differentialEntropy_standardGaussianNoise]

end AWGNUnitNoise

section DegenerateCases

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

/-- Every probability law on a nonempty subsingleton is the corresponding
Dirac law, even without a `MeasurableSingletonClass` assumption. -/
theorem measure_eq_dirac_of_subsingleton
    {G : Type*} [MeasurableSpace G] [Nonempty G] [Subsingleton G]
    (μ : Measure G) [IsProbabilityMeasure μ] (x : G) : μ = Measure.dirac x := by
  ext s hs
  by_cases hx : x ∈ s
  · have hsu : s = Set.univ := by
      apply Set.eq_univ_iff_forall.mpr
      intro y
      rwa [Subsingleton.elim y x]
    simp [hsu]
  · have hse : s = ∅ := by
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hy
      apply hx
      rwa [Subsingleton.elim y x] at hy
    simp [hse]

/-- Zero-dimensional/singleton joint laws are independent of any proposed
coding semantics: their actual KL mutual information is zero. -/
theorem jointMutualInformation_of_subsingleton
    (ρ : Measure (E × F)) [IsProbabilityMeasure ρ]
    [Nonempty E] [Subsingleton E] [Nonempty F] [Subsingleton F]
    (x : E) (y : F) : jointMutualInformation ρ = 0 := by
  have hρ : ρ = Measure.dirac (x, y) := measure_eq_dirac_of_subsingleton ρ (x, y)
  have hfst : ρ.map Prod.fst = Measure.dirac x :=
    measure_eq_dirac_of_subsingleton (ρ.map Prod.fst) x
  have hsnd : ρ.map Prod.snd = Measure.dirac y :=
    measure_eq_dirac_of_subsingleton (ρ.map Prod.snd) y
  rw [jointMutualInformation, hfst, hsnd, Measure.dirac_prod_dirac, hρ]
  exact klDiv_self _

/-- Explicit `n = 0` block check. -/
theorem jointMutualInformation_fin_zero
    (ρ : Measure ((Fin 0 → ℝ) × (Fin 0 → ℝ))) [IsProbabilityMeasure ρ] :
    jointMutualInformation ρ = 0 := by
  exact jointMutualInformation_of_subsingleton ρ 0 0

end DegenerateCases

-- Foundational-axiom audit for every proved theorem in this module.
#print axioms GaussianZ.conditionalProduct_apply
#print axioms GaussianZ.klDiv_compProd_right_eq_lintegral_aux
#print axioms GaussianZ.condMutualInformation_eq_averaged
#print axioms GaussianZ.condMutualInformation_nonneg
#print axioms GaussianZ.toReal_condMutualInformation_nonneg
#print axioms GaussianZ.condMutualInformation_prod
#print axioms GaussianZ.condMutualInformation_deterministic
#print axioms GaussianZ.condMutualInformation_zero_left
#print axioms GaussianZ.jointMutualInformation_map_le
#print axioms GaussianZ.averagedCondMutualInformation_map_le
#print axioms GaussianZ.conditionalProduct_map
#print axioms GaussianZ.condMutualInformation_map_le
#print axioms GaussianZ.condMutualInformation_map_ne_top
#print axioms GaussianZ.condMutualInformation_eq_averaged_of_ne_top
#print axioms GaussianZ.condMutualInformation_condDistrib
#print axioms GaussianZ.rnDeriv_prod_of_ac
#print axioms GaussianZ.differentialEntropy_prod
#print axioms GaussianZ.jointMutualInformation_ne_top_and_toReal_eq_entropy
#print axioms GaussianZ.jointMutualInformation_ne_top_of_entropy_densities
#print axioms GaussianZ.toReal_jointMutualInformation_eq_entropy
#print axioms GaussianZ.rnDeriv_prod_right_of_ac
#print axioms GaussianZ.compProd_jointMutualInformation_ne_top_and_toReal_eq
#print axioms GaussianZ.awgnKernel_apply
#print axioms GaussianZ.compProd_awgnKernel
#print axioms GaussianZ.awgnJoint_snd_absolutelyContinuous
#print axioms GaussianZ.volume_absolutelyContinuous_awgnJoint_snd
#print axioms GaussianZ.awgnJoint_absolutelyContinuous_prod_volume
#print axioms GaussianZ.awgnJoint_absolutelyContinuous_prod_marginals
#print axioms GaussianZ.rnDeriv_awgnJoint
#print axioms GaussianZ.log_gaussianPDFReal_channel
#print axioms GaussianZ.log_rnDeriv_gaussianReal_channel
#print axioms GaussianZ.integrable_sub_self_sq_gaussianReal_channel
#print axioms GaussianZ.integral_sub_self_sq_gaussianReal_channel
#print axioms GaussianZ.integrable_log_rnDeriv_gaussianReal_channel
#print axioms GaussianZ.differentialEntropy_gaussianReal_channel
#print axioms GaussianZ.integrable_log_gaussianPDF_channel
#print axioms GaussianZ.integral_log_gaussianPDF_channel
#print axioms GaussianZ.integrable_log_awgnDensity
#print axioms GaussianZ.integral_log_awgnDensity
#print axioms GaussianZ.awgnJoint_jointMutualInformation_ne_top_and_toReal_eq
#print axioms GaussianZ.awgnJoint_jointMutualInformation_ne_top
#print axioms GaussianZ.toReal_jointMutualInformation_awgnJoint
#print axioms GaussianZ.jointMutualInformation_prod_measure
#print axioms GaussianZ.awgnJoint_dirac_zero
#print axioms GaussianZ.jointMutualInformation_awgnJoint_dirac_zero
#print axioms GaussianZ.translationKernel_apply
#print axioms GaussianZ.compProd_translationKernel
#print axioms GaussianZ.translationJoint_snd
#print axioms GaussianZ.translationJoint_snd_absolutelyContinuous
#print axioms GaussianZ.base_absolutelyContinuous_translationJoint_snd
#print axioms GaussianZ.translationJoint_absolutelyContinuous_prod_base
#print axioms GaussianZ.translationJoint_absolutelyContinuous_prod_marginals
#print axioms GaussianZ.rnDeriv_translationJoint
#print axioms GaussianZ.base_absolutelyContinuous_of_withDensity
#print axioms GaussianZ.integrable_log_translationJoint_density
#print axioms GaussianZ.integral_log_translationJoint_density
#print axioms GaussianZ.translationJoint_jointMutualInformation_ne_top_and_toReal_eq
#print axioms GaussianZ.translationJoint_jointMutualInformation_ne_top
#print axioms GaussianZ.toReal_jointMutualInformation_translationJoint
#print axioms GaussianZ.differentialEntropy_standardGaussianNoise
#print axioms GaussianZ.toReal_jointMutualInformation_awgnJoint_unit
#print axioms GaussianZ.measure_eq_dirac_of_subsingleton
#print axioms GaussianZ.jointMutualInformation_of_subsingleton
#print axioms GaussianZ.jointMutualInformation_fin_zero

end
end GaussianZ
