import Mathlib

/-!
# Regular memoryless channel laws and conditional Markov structure

This module is independent of the unsound root Gaussian-Z interfaces.  All
channels below are actual `ProbabilityTheory.Kernel` objects and all laws are
actual measures.  No mutual-information bound is assumed.
-/

namespace GaussianZ.RegularChannel

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

variable {S X W Z Y : Type*}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace Z] [MeasurableSpace Y]

/-- The regular channel kernel `x ↦ (F (x, ·))_* ν`, implemented with
Mathlib's kernel composition so that measurability is proved, not assumed. -/
noncomputable def memorylessKernel (ν : Measure Z) (F : X × Z → Y)
    (hF : Measurable F) : Kernel X Y :=
  (Kernel.deterministic F hF) ∘ₖ
    ((Kernel.id : Kernel X X) ⊗ₖ (Kernel.const X ν).prodMkLeft X)

instance memorylessKernel.instIsSFiniteKernel (ν : Measure Z) [SFinite ν]
    (F : X × Z → Y) (hF : Measurable F) :
    IsSFiniteKernel (memorylessKernel ν F hF) := by
  unfold memorylessKernel
  infer_instance

instance memorylessKernel.instIsFiniteKernel (ν : Measure Z) [IsFiniteMeasure ν]
    (F : X × Z → Y) (hF : Measurable F) :
    IsFiniteKernel (memorylessKernel ν F hF) := by
  unfold memorylessKernel
  infer_instance

instance memorylessKernel.instIsMarkovKernel (ν : Measure Z) [IsProbabilityMeasure ν]
    (F : X × Z → Y) (hF : Measurable F) :
    IsMarkovKernel (memorylessKernel ν F hF) := by
  unfold memorylessKernel
  infer_instance

@[simp] theorem memorylessKernel_apply (ν : Measure Z) [SFinite ν]
    (F : X × Z → Y) (hF : Measurable F) (x : X) {s : Set Y}
    (hs : MeasurableSet s) :
    memorylessKernel ν F hF x s = ν ((fun z ↦ F (x, z)) ⁻¹' s) := by
  rw [memorylessKernel, Kernel.comp_apply, Measure.bind_apply hs]
  · rw [Kernel.lintegral_compProd _ _ _ (Kernel.measurable_coe _ hs)]
    simp only [Kernel.prodMkLeft_apply, Kernel.const_apply, Kernel.id_apply]
    have hm : Measurable (fun b : X ↦ ∫⁻ c : Z,
        (Kernel.deterministic F hF) (b, c) s ∂ν) :=
      by simpa only [Kernel.const_apply] using
        (Kernel.measurable_coe (Kernel.deterministic F hF) hs).lintegral_kernel_prod_right'
          (κ := Kernel.const X ν)
    rw [lintegral_dirac' _ hm]
    have hFx : Measurable (fun z ↦ F (x, z)) := hF.comp measurable_prodMk_left
    rw [← one_mul (ν ((fun z ↦ F (x, z)) ⁻¹' s)),
      ← lintegral_indicator_const_comp hFx hs 1]
    apply lintegral_congr
    intro z
    rw [Kernel.deterministic_apply' hF (x, z) hs]
  · fun_prop

theorem memorylessKernel_apply_measure (ν : Measure Z) [SFinite ν]
    (F : X × Z → Y) (hF : Measurable F) (x : X) :
    memorylessKernel ν F hF x = ν.map (fun z ↦ F (x, z)) := by
  have hFx : Measurable (fun z ↦ F (x, z)) := hF.comp measurable_prodMk_left
  ext s hs
  rw [memorylessKernel_apply ν F hF x hs]
  exact (Measure.map_apply hFx hs).symm

end
end GaussianZ.RegularChannel

namespace GaussianZ.RegularChannel

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

variable {S X W Z Y : Type*}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace Z] [MeasurableSpace Y]

/-- On an independent sender/noise product space, the input/output law is the
input law composed with the explicit memoryless channel kernel. -/
theorem map_input_output_prod (ρ : Measure S) (ν : Measure Z)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] (x : S → X) (F : X × Z → Y)
    (hx : Measurable x) (hF : Measurable F) :
    (ρ.prod ν).map (fun p ↦ (x p.1, F (x p.1, p.2))) =
      (ρ.map x) ⊗ₘ memorylessKernel ν F hF := by
  let G : S × Z → X × Y := fun p ↦ (x p.1, F (x p.1, p.2))
  have hG : Measurable G :=
    (hx.comp measurable_fst).prodMk
      (hF.comp ((hx.comp measurable_fst).prodMk measurable_snd))
  rw [Measure.ext_prod_iff]
  intro s t hs ht
  rw [Measure.compProd_apply_prod hs ht,
    setLIntegral_map hs (Kernel.measurable_coe _ ht) hx,
    ← lintegral_indicator (hx hs)]
  change (ρ.prod ν).map G (s ×ˢ t) = _
  rw [Measure.map_apply hG (hs.prod ht), Measure.prod_apply (hG (hs.prod ht))]
  apply lintegral_congr
  intro a
  by_cases ha : x a ∈ s
  · simp only [Set.indicator, Set.mem_preimage, ha, ↓reduceIte]
    rw [memorylessKernel_apply ν F hF _ ht]
    apply congrArg (fun A : Set Z ↦ ν A)
    ext z
    simp [G, ha]
  · simp only [Set.indicator, Set.mem_preimage, ha, ↓reduceIte]
    have hempty : Prod.mk a ⁻¹' (G ⁻¹' (s ×ˢ t)) = ∅ := by
      ext z
      simp [G, ha]
    rw [hempty, measure_empty]

end
end GaussianZ.RegularChannel

namespace GaussianZ.RegularChannel

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

variable {S X W Z Y : Type*}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace Z] [MeasurableSpace Y]

/-- Product-space realization of a channel while retaining the complete
sender/input coordinate.  This is the regular-conditional law, not merely a
statement about marginal output distributions. -/
theorem map_sender_output_prod (ρ : Measure S) (ν : Measure Z)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] (F : S × Z → Y)
    (hF : Measurable F) :
    (ρ.prod ν).map (fun p ↦ (p.1, F (p.1, p.2))) =
      ρ ⊗ₘ memorylessKernel ν F hF := by
  let G : S × Z → S × Y := fun p ↦ (p.1, F (p.1, p.2))
  have hG : Measurable G := measurable_fst.prodMk hF
  rw [Measure.ext_prod_iff]
  intro s t hs ht
  rw [Measure.compProd_apply_prod hs ht, ← lintegral_indicator hs]
  change (ρ.prod ν).map G (s ×ˢ t) = _
  rw [Measure.map_apply hG (hs.prod ht), Measure.prod_apply (hG (hs.prod ht))]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ s
  · simp only [Set.indicator, ha, ↓reduceIte]
    rw [memorylessKernel_apply ν F hF _ ht]
    apply congrArg (fun A : Set Z ↦ ν A)
    ext z
    simp [G, ha]
  · simp only [Set.indicator, ha, ↓reduceIte]
    have hempty : Prod.mk a ⁻¹' (G ⁻¹' (s ×ˢ t)) = ∅ := by
      ext z
      simp [G, ha]
    rw [hempty, measure_empty]

/-- If the second-stage kernel ignores the first-stage output, its
composition-product is simply the product kernel. -/
theorem compProd_prodMkRight_eq_prod (κ : Kernel X W) [IsSFiniteKernel κ]
    (η : Kernel X Y) [IsSFiniteKernel η] :
    κ ⊗ₖ η.prodMkRight W = κ ×ₖ η := by
  ext x s hs
  rw [Kernel.compProd_apply hs, Kernel.prod_apply' _ _ _ hs]
  rfl

end
end GaussianZ.RegularChannel

namespace GaussianZ.RegularChannel

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

variable {S X W Z Y : Type*}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace Z] [MeasurableSpace Y]

/-- Joint sender/target/noise factorization.  The target `w` and channel
output `F (x, z)` are independent conditionally on `x`: the right-hand side is
literally the law `P_x ⊗ (P_{w|x} × K)`. -/
theorem map_sender_aux_output_prod (ρ : Measure S) (ν : Measure Z)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    [StandardBorelSpace W] [Nonempty W]
    (x : S → X) (w : S → W) (F : X × Z → Y)
    (hx : Measurable x) (hw : Measurable w) (hF : Measurable F) :
    (ρ.prod ν).map (fun p ↦ (x p.1, w p.1, F (x p.1, p.2))) =
      (ρ.map x) ⊗ₘ (condDistrib w x ρ ×ₖ memorylessKernel ν F hF) := by
  let u : S → X × W := fun s ↦ (x s, w s)
  let D : Measure (X × W) := ρ.map u
  let F' : (X × W) × Z → Y := fun q ↦ F (q.1.1, q.2)
  let K : Kernel X Y := memorylessKernel ν F hF
  let H : (X × W) × Z → (X × W) × Y := fun q ↦ (q.1, F' q)
  have hu : Measurable u := hx.prodMk hw
  have hF' : Measurable F' :=
    hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hH : Measurable H := measurable_fst.prodMk hF'
  have hD : D = (ρ.map x) ⊗ₘ condDistrib w x ρ := by
    exact (compProd_map_condDistrib hx.aemeasurable hw.aemeasurable).symm
  have hmem : memorylessKernel ν F' hF' = K.prodMkRight W := by
    ext q s hs
    rw [memorylessKernel_apply ν F' hF' q hs, Kernel.prodMkRight_apply',
      memorylessKernel_apply ν F hF q.1 hs]
  have hsender := map_sender_output_prod D ν F' hF'
  rw [hmem] at hsender
  have hDprod : D.prod ν = (ρ.prod ν).map (Prod.map u id) := by
    simpa only [D, Measure.map_id] using Measure.map_prod_map ρ ν hu measurable_id
  have htransport :
      (((D.prod ν).map H).map MeasurableEquiv.prodAssoc) =
        (ρ.prod ν).map (fun p ↦ (x p.1, w p.1, F (x p.1, p.2))) := by
    rw [hDprod, Measure.map_map MeasurableEquiv.prodAssoc.measurable hH,
      Measure.map_map (MeasurableEquiv.prodAssoc.measurable.comp hH)
        (hu.prodMap measurable_id)]
    rfl
  calc
    (ρ.prod ν).map (fun p ↦ (x p.1, w p.1, F (x p.1, p.2))) =
        ((D.prod ν).map H).map MeasurableEquiv.prodAssoc := htransport.symm
    _ = ((D ⊗ₘ (K.prodMkRight W))).map MeasurableEquiv.prodAssoc := by
      rw [hsender]
    _ = (((ρ.map x) ⊗ₘ condDistrib w x ρ) ⊗ₘ (K.prodMkRight W)).map
        MeasurableEquiv.prodAssoc := by rw [← hD]
    _ = (ρ.map x) ⊗ₘ (condDistrib w x ρ ⊗ₖ K.prodMkRight W) :=
      Measure.compProd_assoc'
    _ = (ρ.map x) ⊗ₘ (condDistrib w x ρ ×ₖ K) := by
      rw [compProd_prodMkRight_eq_prod]
    _ = (ρ.map x) ⊗ₘ (condDistrib w x ρ ×ₖ memorylessKernel ν F hF) := rfl

end
end GaussianZ.RegularChannel

namespace GaussianZ.RegularChannel

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

variable {Ω S 𝒳 𝒲 Z 𝒴 : Type*}
variable [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒲] [MeasurableSpace Z] [MeasurableSpace 𝒴]

/-- Regular-kernel criterion for conditional independence.  The three law
identities are proved separately for a physical product channel below. -/
theorem condIndepFun_of_compProd_laws [StandardBorelSpace Ω]
    [StandardBorelSpace 𝒲] [Nonempty 𝒲] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → 𝒳) (W : Ω → 𝒲) (Y : Ω → 𝒴)
    (hX : Measurable X) (hW : Measurable W) (hY : Measurable Y)
    (κW : Kernel 𝒳 𝒲) [IsFiniteKernel κW] (κY : Kernel 𝒳 𝒴) [IsFiniteKernel κY]
    (hXW : μ.map (fun ω ↦ (X ω, W ω)) = (μ.map X) ⊗ₘ κW)
    (hXY : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X) ⊗ₘ κY)
    (hXWY : μ.map (fun ω ↦ (X ω, W ω, Y ω)) =
      (μ.map X) ⊗ₘ (κW ×ₖ κY)) :
    W ⟂ᵢ[X, hX; μ] Y := by
  have hcW : condDistrib W X μ =ᵐ[μ.map X] κW :=
    condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hW.aemeasurable hXW
  have hcY : condDistrib Y X μ =ᵐ[μ.map X] κY :=
    condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hY.aemeasurable hXY
  have hprod : (condDistrib W X μ ×ₖ condDistrib Y X μ : Kernel 𝒳 (𝒲 × 𝒴)) =ᵐ[μ.map X]
      (κW ×ₖ κY) := by
    filter_upwards [hcW, hcY] with x hxW hxY
    simp only [Kernel.prod_apply, hxW, hxY]
  rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hW hY hX]
  calc
    μ.map (fun ω ↦ (X ω, W ω, Y ω)) = (μ.map X) ⊗ₘ (κW ×ₖ κY) := hXWY
    _ = (μ.map X) ⊗ₘ (condDistrib W X μ ×ₖ condDistrib Y X μ) :=
      (Measure.compProd_congr hprod).symm
    _ = (Kernel.id ×ₖ (condDistrib W X μ ×ₖ condDistrib Y X μ)) ∘ₘ (μ.map X) :=
      Measure.compProd_eq_comp_prod _ _

end
end GaussianZ.RegularChannel

namespace GaussianZ.RegularChannel

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

variable {Ω S 𝒵 A : Type*}
variable [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace 𝒵] [MeasurableSpace A]

/-- Push forward any measurable function of an independent sender/noise pair
onto the explicit product realization. -/
theorem map_of_indepFun_sender_noise (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → S) (z : Ω → 𝒵) (hu : Measurable u) (hz : Measurable z)
    (hindep : IndepFun u z μ) (g : S × 𝒵 → A) (hg : Measurable g) :
    μ.map (fun ω ↦ g (u ω, z ω)) = ((μ.map u).prod (μ.map z)).map g := by
  have hjoint : μ.map (fun ω ↦ (u ω, z ω)) = (μ.map u).prod (μ.map z) :=
    hindep.map_prod_eq_prod_map_map hu.aemeasurable hz.aemeasurable
  rw [← hjoint]
  simpa only [Function.comp_def] using
    (Measure.map_map (μ := μ) hg (hu.prodMk hz)).symm

end
end GaussianZ.RegularChannel

namespace GaussianZ.RegularChannel

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

variable {Ω S 𝒳 𝒲 𝒵 𝒴 : Type*}
variable [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒲] [MeasurableSpace 𝒵] [MeasurableSpace 𝒴]

/-- **Conditional Markov structure from raw sender/noise independence.**
Given `U ⟂ Z`, measurable `W = w ∘ U`, `X = x ∘ U`, and
`Y = F (x ∘ U, Z)`, this proves `W ⟂ Y | X`.  In particular, a deterministic
encoder and additive channel are the special case `F (x, z) = x + z`. -/
theorem condIndepFun_of_indepFun_sender_noise
    [StandardBorelSpace Ω] [StandardBorelSpace S] [StandardBorelSpace 𝒵]
    [StandardBorelSpace 𝒲] [Nonempty 𝒲] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → S) (x : S → 𝒳) (w : S → 𝒲) (z : Ω → 𝒵) (F : 𝒳 × 𝒵 → 𝒴)
    (hu : Measurable u) (hx : Measurable x) (hw : Measurable w)
    (hz : Measurable z) (hF : Measurable F)
    (hindep : IndepFun u z μ) :
    (fun ω ↦ w (u ω)) ⟂ᵢ[(fun ω ↦ x (u ω)), hx.comp hu; μ]
      (fun ω ↦ F (x (u ω), z ω)) := by
  let ρ : Measure S := μ.map u
  let ν : Measure 𝒵 := μ.map z
  let K : Kernel 𝒳 𝒴 := memorylessKernel ν F hF
  have hXlaw : μ.map (fun ω ↦ x (u ω)) = ρ.map x := by
    simpa only [ρ, Function.comp_def] using (Measure.map_map (μ := μ) hx hu).symm
  have hXW : μ.map (fun ω ↦ (x (u ω), w (u ω))) =
      (μ.map (fun ω ↦ x (u ω))) ⊗ₘ condDistrib w x ρ := by
    calc
      μ.map (fun ω ↦ (x (u ω), w (u ω))) = ρ.map (fun s ↦ (x s, w s)) := by
        simpa only [ρ, Function.comp_def] using
          (Measure.map_map (μ := μ) (hx.prodMk hw) hu).symm
      _ = (ρ.map x) ⊗ₘ condDistrib w x ρ :=
        (compProd_map_condDistrib hx.aemeasurable hw.aemeasurable).symm
      _ = (μ.map (fun ω ↦ x (u ω))) ⊗ₘ condDistrib w x ρ := by rw [hXlaw]
  have hXY : μ.map (fun ω ↦ (x (u ω), F (x (u ω), z ω))) =
      (μ.map (fun ω ↦ x (u ω))) ⊗ₘ K := by
    calc
      μ.map (fun ω ↦ (x (u ω), F (x (u ω), z ω))) =
          (ρ.prod ν).map (fun p ↦ (x p.1, F (x p.1, p.2))) := by
        simpa only [ρ, ν, Function.comp_def] using map_of_indepFun_sender_noise μ u z hu hz hindep _
          ((hx.comp measurable_fst).prodMk
            (hF.comp ((hx.comp measurable_fst).prodMk measurable_snd)))
      _ = (ρ.map x) ⊗ₘ K := map_input_output_prod ρ ν x F hx hF
      _ = (μ.map (fun ω ↦ x (u ω))) ⊗ₘ K := by rw [hXlaw]
  have hXWY : μ.map (fun ω ↦ (x (u ω), w (u ω), F (x (u ω), z ω))) =
      (μ.map (fun ω ↦ x (u ω))) ⊗ₘ (condDistrib w x ρ ×ₖ K) := by
    calc
      μ.map (fun ω ↦ (x (u ω), w (u ω), F (x (u ω), z ω))) =
          (ρ.prod ν).map (fun p ↦ (x p.1, w p.1, F (x p.1, p.2))) := by
        simpa only [ρ, ν, Function.comp_def] using map_of_indepFun_sender_noise μ u z hu hz hindep _
          ((hx.comp measurable_fst).prodMk ((hw.comp measurable_fst).prodMk
            (hF.comp ((hx.comp measurable_fst).prodMk measurable_snd))))
      _ = (ρ.map x) ⊗ₘ (condDistrib w x ρ ×ₖ K) :=
        map_sender_aux_output_prod ρ ν x w F hx hw hF
      _ = (μ.map (fun ω ↦ x (u ω))) ⊗ₘ (condDistrib w x ρ ×ₖ K) := by rw [hXlaw]
  exact condIndepFun_of_compProd_laws μ (fun ω ↦ x (u ω)) (fun ω ↦ w (u ω))
    (fun ω ↦ F (x (u ω), z ω)) (hx.comp hu) (hw.comp hu)
    (hF.comp ((hx.comp hu).prodMk hz)) (condDistrib w x ρ) K hXW hXY hXWY

end
end GaussianZ.RegularChannel


namespace GaussianZ.RegularChannel

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

variable {Ω 𝒜 ℬ 𝒞 : Type*}
variable [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace ℬ] [MeasurableSpace 𝒞]

/-- Reassociation of three-way independence.  If `A ⟂ B` and `(A,B) ⟂ C`,
then `B ⟂ (A,C)`.  This is a law/permutation proof, not an extra pairwise
independence assumption. -/
theorem indepFun_snd_prodMk_of_indepFun
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → 𝒜) (B : Ω → ℬ) (C : Ω → 𝒞)
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hAB : IndepFun A B μ)
    (hABC : IndepFun (fun ω ↦ (A ω, B ω)) C μ) :
    IndepFun B (fun ω ↦ (A ω, C ω)) μ := by
  let T : Ω → (𝒜 × ℬ) × 𝒞 := fun ω ↦ ((A ω, B ω), C ω)
  let G : (𝒜 × ℬ) × 𝒞 → ℬ × (𝒜 × 𝒞) := fun p ↦ (p.1.2, (p.1.1, p.2))
  let e₁ : (𝒜 × ℬ) × 𝒞 → 𝒜 × (ℬ × 𝒞) := MeasurableEquiv.prodAssoc
  let e₂ : 𝒜 × (ℬ × 𝒞) → (ℬ × 𝒞) × 𝒜 := Prod.swap
  let e₃ : (ℬ × 𝒞) × 𝒜 → ℬ × (𝒞 × 𝒜) := MeasurableEquiv.prodAssoc
  let e₄ : ℬ × (𝒞 × 𝒜) → ℬ × (𝒜 × 𝒞) := Prod.map id Prod.swap
  have hT : Measurable T := (hA.prodMk hB).prodMk hC
  have hG : Measurable G := by
    exact (measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have he₁ : Measurable e₁ := MeasurableEquiv.prodAssoc.measurable
  have he₂ : Measurable e₂ := measurable_swap
  have he₃ : Measurable e₃ := MeasurableEquiv.prodAssoc.measurable
  have he₄ : Measurable e₄ := measurable_id.prodMap measurable_swap
  have hGe : G = e₄ ∘ e₃ ∘ e₂ ∘ e₁ := by
    funext p
    rcases p with ⟨⟨a, b⟩, c⟩
    rfl
  have hTlaw : μ.map T = ((μ.map A).prod (μ.map B)).prod (μ.map C) := by
    calc
      μ.map T = (μ.map (fun ω ↦ (A ω, B ω))).prod (μ.map C) :=
        hABC.map_prod_eq_prod_map_map (hA.prodMk hB).aemeasurable hC.aemeasurable
      _ = ((μ.map A).prod (μ.map B)).prod (μ.map C) := by
        rw [hAB.map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable]
  have hGlaw : μ.map (fun ω ↦ (B ω, (A ω, C ω))) =
      (μ.map B).prod ((μ.map A).prod (μ.map C)) := by
    calc
      μ.map (fun ω ↦ (B ω, (A ω, C ω))) = (μ.map T).map G := by
        simpa only [T, G, Function.comp_def] using (Measure.map_map hG hT).symm
      _ = (((μ.map A).prod (μ.map B)).prod (μ.map C)).map G := by rw [hTlaw]
      _ = (((((((μ.map A).prod (μ.map B)).prod (μ.map C)).map e₁).map e₂).map
          e₃).map e₄) := by
        rw [hGe, Measure.map_map he₄ he₃, Measure.map_map (he₄.comp he₃) he₂,
          Measure.map_map ((he₄.comp he₃).comp he₂) he₁]
        rfl
      _ = ((μ.map B).prod ((μ.map C).prod (μ.map A))).map e₄ := by
        simp only [e₁, e₂, e₃, Measure.prodAssoc_prod, Measure.prod_swap]
      _ = (μ.map B).prod ((μ.map A).prod (μ.map C)) := by
        dsimp only [e₄]
        rw [← Measure.map_prod_map (μ.map B) ((μ.map C).prod (μ.map A))
          measurable_id measurable_swap, Measure.map_id, Measure.prod_swap]
  have hAC : μ.map (fun ω ↦ (A ω, C ω)) = (μ.map A).prod (μ.map C) := by
    calc
      μ.map (fun ω ↦ (A ω, C ω)) =
          (μ.map (fun ω ↦ (B ω, (A ω, C ω)))).map Prod.snd := by
        simpa only [Function.comp_def] using
          (Measure.map_map measurable_snd (hB.prodMk (hA.prodMk hC))).symm
      _ = ((μ.map B).prod ((μ.map A).prod (μ.map C))).map Prod.snd := by rw [hGlaw]
      _ = (μ.map A).prod (μ.map C) := by
        simpa using Measure.map_snd_prod (μ := μ.map B) (ν := (μ.map A).prod (μ.map C))
  apply (indepFun_iff_map_prod_eq_prod_map_map hB.aemeasurable
    (hA.prodMk hC).aemeasurable).2
  exact hGlaw.trans (congrArg (fun m : Measure (𝒜 × 𝒞) ↦ (μ.map B).prod m) hAC.symm)

end
end GaussianZ.RegularChannel

namespace GaussianZ.RegularChannel

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

variable {Ω 𝒳 𝒲 𝒴 : Type*}
variable [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒲] [MeasurableSpace 𝒴]

/-- Almost-sure equality of the output preserves the actual conditional
Markov proposition. -/
theorem CondIndepFun.congr_right_of_ae [StandardBorelSpace Ω]
    [StandardBorelSpace 𝒲] [Nonempty 𝒲] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} {W : Ω → 𝒲} {Y Y' : Ω → 𝒴} {hX : Measurable X}
    {hW : Measurable W} {hY : Measurable Y} {hY' : Measurable Y'}
    (hmarkov : W ⟂ᵢ[X, hX; μ] Y) (hYY' : Y =ᵐ[μ] Y') :
    W ⟂ᵢ[X, hX; μ] Y' := by
  rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hW hY hX] at hmarkov
  rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hW hY' hX]
  rw [← condDistrib_congr_left hYY']
  calc
    μ.map (fun ω ↦ (X ω, W ω, Y' ω)) = μ.map (fun ω ↦ (X ω, W ω, Y ω)) := by
      apply Measure.map_congr
      filter_upwards [hYY'] with ω hω
      rw [hω]
    _ = _ := hmarkov

end
end GaussianZ.RegularChannel

namespace GaussianZ.RegularChannel

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

variable {Ω 𝒳 𝒵 : Type*}
variable [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- Unconditional independence gives the constant regular conditional law. -/
theorem condDistrib_eq_const_of_indepFun [StandardBorelSpace 𝒵] [Nonempty 𝒵]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → 𝒳) (Z : Ω → 𝒵)
    (hX : Measurable X) (hZ : Measurable Z) (hindep : IndepFun X Z μ) :
    condDistrib Z X μ =ᵐ[μ.map X] Kernel.const 𝒳 (μ.map Z) := by
  apply condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hZ.aemeasurable
  rw [hindep.map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable,
    Measure.compProd_const]

end
end GaussianZ.RegularChannel

namespace GaussianZ.RegularChannel

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

variable {𝒳 𝒱 𝒱' : Type*}
variable [MeasurableSpace 𝒳] [MeasurableSpace 𝒱] [MeasurableSpace 𝒱']

/-- Push a conditional kernel through a map allowed to depend on its
conditioning coordinate. -/
noncomputable def conditionalMapKernel (g : 𝒳 × 𝒱 → 𝒱') (hg : Measurable g)
    (κ : Kernel 𝒳 𝒱) : Kernel 𝒳 𝒱' :=
  (Kernel.deterministic g hg) ∘ₖ (Kernel.id ⊗ₖ κ.prodMkLeft 𝒳)

instance conditionalMapKernel.instIsSFiniteKernel (g : 𝒳 × 𝒱 → 𝒱') (hg : Measurable g)
    (κ : Kernel 𝒳 𝒱) [IsSFiniteKernel κ] :
    IsSFiniteKernel (conditionalMapKernel g hg κ) := by
  unfold conditionalMapKernel
  infer_instance

instance conditionalMapKernel.instIsFiniteKernel (g : 𝒳 × 𝒱 → 𝒱') (hg : Measurable g)
    (κ : Kernel 𝒳 𝒱) [IsFiniteKernel κ] : IsFiniteKernel (conditionalMapKernel g hg κ) := by
  unfold conditionalMapKernel
  infer_instance

instance conditionalMapKernel.instIsMarkovKernel (g : 𝒳 × 𝒱 → 𝒱') (hg : Measurable g)
    (κ : Kernel 𝒳 𝒱) [IsMarkovKernel κ] : IsMarkovKernel (conditionalMapKernel g hg κ) := by
  unfold conditionalMapKernel
  infer_instance

@[simp] theorem conditionalMapKernel_apply (g : 𝒳 × 𝒱 → 𝒱') (hg : Measurable g)
    (κ : Kernel 𝒳 𝒱) [IsSFiniteKernel κ] (x : 𝒳) {s : Set 𝒱'} (hs : MeasurableSet s) :
    conditionalMapKernel g hg κ x s = κ x ((fun v ↦ g (x, v)) ⁻¹' s) := by
  rw [conditionalMapKernel, Kernel.comp_apply, Measure.bind_apply hs]
  · rw [Kernel.lintegral_compProd _ _ _ (Kernel.measurable_coe _ hs)]
    simp only [Kernel.prodMkLeft_apply, Kernel.id_apply]
    have hm : Measurable (fun b : 𝒳 ↦ ∫⁻ c : 𝒱,
        (Kernel.deterministic g hg) (b, c) s ∂κ b) :=
      (Kernel.measurable_coe (Kernel.deterministic g hg) hs).lintegral_kernel_prod_right'
    rw [lintegral_dirac' _ hm]
    have hgx : Measurable (fun v ↦ g (x, v)) := hg.comp measurable_prodMk_left
    rw [← one_mul (κ x ((fun v ↦ g (x, v)) ⁻¹' s)),
      ← lintegral_indicator_const_comp hgx hs 1]
    apply lintegral_congr
    intro v
    rw [Kernel.deterministic_apply' hg (x, v) hs]
  · fun_prop

theorem conditionalMapKernel_apply_measure (g : 𝒳 × 𝒱 → 𝒱') (hg : Measurable g)
    (κ : Kernel 𝒳 𝒱) [IsSFiniteKernel κ] (x : 𝒳) :
    conditionalMapKernel g hg κ x = (κ x).map (fun v ↦ g (x, v)) := by
  have hgx : Measurable (fun v ↦ g (x, v)) := hg.comp measurable_prodMk_left
  ext s hs
  rw [conditionalMapKernel_apply g hg κ x hs]
  exact (Measure.map_apply hgx hs).symm

/-- Transport of a composition-product by a map depending on its first
coordinate. -/
theorem map_compProd_conditional (ρ : Measure 𝒳) [IsProbabilityMeasure ρ]
    (κ : Kernel 𝒳 𝒱) [IsMarkovKernel κ] (g : 𝒳 × 𝒱 → 𝒱') (hg : Measurable g) :
    (ρ ⊗ₘ κ).map (fun p ↦ (p.1, g (p.1, p.2))) = ρ ⊗ₘ conditionalMapKernel g hg κ := by
  let G : 𝒳 × 𝒱 → 𝒳 × 𝒱' := fun p ↦ (p.1, g (p.1, p.2))
  have hG : Measurable G := measurable_fst.prodMk hg
  rw [Measure.ext_prod_iff]
  intro s t hs ht
  rw [Measure.compProd_apply_prod hs ht, ← lintegral_indicator hs]
  change (ρ ⊗ₘ κ).map G (s ×ˢ t) = _
  rw [Measure.map_apply hG (hs.prod ht), Measure.compProd_apply (hG (hs.prod ht))]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · simp only [Set.indicator, hx, ↓reduceIte]
    rw [conditionalMapKernel_apply g hg κ x ht]
    apply congrArg (fun A : Set 𝒱 ↦ κ x A)
    ext v
    simp [G, hx]
  · simp only [Set.indicator, hx, ↓reduceIte]
    have hempty : Prod.mk x ⁻¹' (G ⁻¹' (s ×ˢ t)) = ∅ := by
      ext v
      simp [G, hx]
    rw [hempty, measure_empty]

end
end GaussianZ.RegularChannel

namespace GaussianZ.RegularChannel

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

variable {𝒳 𝒳' 𝒴 : Type*}
variable [MeasurableSpace 𝒳] [MeasurableSpace 𝒳'] [MeasurableSpace 𝒴]

/-- Reindex the conditioning coordinate of a composition-product. -/
theorem map_prod_compProd_comap (ρ : Measure 𝒳) [SFinite ρ]
    (κ : Kernel 𝒳' 𝒴) [IsSFiniteKernel κ] (f : 𝒳 → 𝒳') (hf : Measurable f) :
    (ρ ⊗ₘ κ.comap f hf).map (Prod.map f id) = (ρ.map f) ⊗ₘ κ := by
  symm
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply (by measurability),
    Measure.compProd_apply (by measurability),
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

end
end GaussianZ.RegularChannel
