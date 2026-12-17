import GaussianZ.ProductGaussian
import GaussianZ.ProductRearrangement

/-!
# Joint laws in a product of two experiments

The preceding four-factor product-measure reorder gives exact joint-law
factorization and exact additivity of KL mutual information.  The latter needs
no finiteness hypothesis and therefore also implies finiteness from both
components.
-/

namespace GaussianZ.FiniteCode.TimeSharing

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-- Pairing observables from two independent experiments preserves
independence, given independence within each experiment. -/
theorem indepFun_prod_experiment
    {Ω₁ Ω₂ A B C D : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Ω₁ → A) (g : Ω₁ → C) (f' : Ω₂ → B) (g' : Ω₂ → D)
    (hf : Measurable f) (hg : Measurable g) (hf' : Measurable f') (hg' : Measurable g')
    (hfg : IndepFun f g μ) (hfg' : IndepFun f' g' ν) :
    IndepFun (fun ω ↦ (f ω.1, f' ω.2)) (fun ω ↦ (g ω.1, g' ω.2)) (μ.prod ν) := by
  let F : Ω₁ × Ω₂ → A × B := fun ω ↦ (f ω.1, f' ω.2)
  let G : Ω₁ × Ω₂ → C × D := fun ω ↦ (g ω.1, g' ω.2)
  let J₁ : Ω₁ → A × C := fun ω ↦ (f ω, g ω)
  let J₂ : Ω₂ → B × D := fun ω ↦ (f' ω, g' ω)
  let e := jointProdSwap (A := A) (B := B) (C := C) (D := D)
  have hF : Measurable F := hf.comp measurable_fst |>.prodMk (hf'.comp measurable_snd)
  have hG : Measurable G := hg.comp measurable_fst |>.prodMk (hg'.comp measurable_snd)
  have hJ₁ : Measurable J₁ := hf.prodMk hg
  have hJ₂ : Measurable J₂ := hf'.prodMk hg'
  apply (indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable).2
  apply e.map_measurableEquiv_injective
  have hleft : ((μ.prod ν).map fun ω ↦ (F ω, G ω)).map e =
      (μ.map J₁).prod (ν.map J₂) := by
    rw [Measure.map_map e.measurable (hF.prodMk hG)]
    change (μ.prod ν).map (Prod.map J₁ J₂) = (μ.map J₁).prod (ν.map J₂)
    exact (Measure.map_prod_map μ ν hJ₁ hJ₂).symm
  have hmapF : (μ.prod ν).map F = (μ.map f).prod (ν.map f') := by
    change (μ.prod ν).map (Prod.map f f') = _
    exact (Measure.map_prod_map μ ν hf hf').symm
  have hmapG : (μ.prod ν).map G = (μ.map g).prod (ν.map g') := by
    change (μ.prod ν).map (Prod.map g g') = _
    exact (Measure.map_prod_map μ ν hg hg').symm
  have hright : (((μ.prod ν).map F).prod ((μ.prod ν).map G)).map e =
      ((μ.map f).prod (μ.map g)).prod ((ν.map f').prod (ν.map g')) := by
    rw [hmapF, hmapG]
    exact map_jointProdSwap (μ.map f) (ν.map f') (μ.map g) (ν.map g')
  rw [hleft, hright, hfg.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    hfg'.map_prod_eq_prod_map_map hf'.aemeasurable hg'.aemeasurable]

/-- Mutual information is additive over independent experiments. -/
theorem mutualInformation_prod_experiment
    {Ω₁ Ω₂ X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [StandardBorelSpace X₁] [StandardBorelSpace X₂]
    [StandardBorelSpace Y₁] [StandardBorelSpace Y₂]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (U₁ : Ω₁ → X₁) (V₁ : Ω₁ → Y₁) (U₂ : Ω₂ → X₂) (V₂ : Ω₂ → Y₂)
    (hU₁ : Measurable U₁) (hV₁ : Measurable V₁)
    (hU₂ : Measurable U₂) (hV₂ : Measurable V₂) :
    mutualInformation (μ.prod ν) (fun ω ↦ (U₁ ω.1, U₂ ω.2))
        (fun ω ↦ (V₁ ω.1, V₂ ω.2)) =
      mutualInformation μ U₁ V₁ + mutualInformation ν U₂ V₂ := by
  let U : Ω₁ × Ω₂ → X₁ × X₂ := fun ω ↦ (U₁ ω.1, U₂ ω.2)
  let V : Ω₁ × Ω₂ → Y₁ × Y₂ := fun ω ↦ (V₁ ω.1, V₂ ω.2)
  let J₁ : Ω₁ → X₁ × Y₁ := fun ω ↦ (U₁ ω, V₁ ω)
  let J₂ : Ω₂ → X₂ × Y₂ := fun ω ↦ (U₂ ω, V₂ ω)
  let e := jointProdSwap (A := X₁) (B := X₂) (C := Y₁) (D := Y₂)
  let P : Measure ((X₁ × X₂) × (Y₁ × Y₂)) := (μ.prod ν).map fun ω ↦ (U ω, V ω)
  let R : Measure ((X₁ × X₂) × (Y₁ × Y₂)) :=
    ((μ.prod ν).map U).prod ((μ.prod ν).map V)
  have hU : Measurable U := hU₁.comp measurable_fst |>.prodMk (hU₂.comp measurable_snd)
  have hV : Measurable V := hV₁.comp measurable_fst |>.prodMk (hV₂.comp measurable_snd)
  have hJ₁ : Measurable J₁ := hU₁.prodMk hV₁
  have hJ₂ : Measurable J₂ := hU₂.prodMk hV₂
  have hmapU : (μ.prod ν).map U = (μ.map U₁).prod (ν.map U₂) := by
    change (μ.prod ν).map (Prod.map U₁ U₂) = _
    exact (Measure.map_prod_map μ ν hU₁ hU₂).symm
  have hmapV : (μ.prod ν).map V = (μ.map V₁).prod (ν.map V₂) := by
    change (μ.prod ν).map (Prod.map V₁ V₂) = _
    exact (Measure.map_prod_map μ ν hV₁ hV₂).symm
  have hmapP : P.map e = (μ.map J₁).prod (ν.map J₂) := by
    change ((μ.prod ν).map fun ω ↦ (U ω, V ω)).map e = (μ.map J₁).prod (ν.map J₂)
    rw [Measure.map_map e.measurable (hU.prodMk hV)]
    change (μ.prod ν).map (Prod.map J₁ J₂) = (μ.map J₁).prod (ν.map J₂)
    exact (Measure.map_prod_map μ ν hJ₁ hJ₂).symm
  have hmapR : R.map e =
      ((μ.map U₁).prod (μ.map V₁)).prod ((ν.map U₂).prod (ν.map V₂)) := by
    change (((μ.prod ν).map U).prod ((μ.prod ν).map V)).map e = _
    rw [hmapU, hmapV]
    exact map_jointProdSwap (μ.map U₁) (ν.map U₂) (μ.map V₁) (ν.map V₂)
  change InformationTheory.klDiv P R =
    InformationTheory.klDiv (μ.map J₁) ((μ.map U₁).prod (μ.map V₁)) +
      InformationTheory.klDiv (ν.map J₂) ((ν.map U₂).prod (ν.map V₂))
  rw [← GaussianZ.WeightedInformation.klDiv_map_measurableEquiv P R e, hmapP, hmapR]
  exact GaussianZ.ProductGaussian.klDiv_prod_two _ _ _ _

/-- In particular, two finite component informations have finite product
information. -/
theorem mutualInformation_prod_experiment_ne_top
    {Ω₁ Ω₂ X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [StandardBorelSpace X₁] [StandardBorelSpace X₂]
    [StandardBorelSpace Y₁] [StandardBorelSpace Y₂]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (U₁ : Ω₁ → X₁) (V₁ : Ω₁ → Y₁) (U₂ : Ω₂ → X₂) (V₂ : Ω₂ → Y₂)
    (hU₁ : Measurable U₁) (hV₁ : Measurable V₁)
    (hU₂ : Measurable U₂) (hV₂ : Measurable V₂)
    (h₁ : mutualInformation μ U₁ V₁ ≠ ∞) (h₂ : mutualInformation ν U₂ V₂ ≠ ∞) :
    mutualInformation (μ.prod ν) (fun ω ↦ (U₁ ω.1, U₂ ω.2))
        (fun ω ↦ (V₁ ω.1, V₂ ω.2)) ≠ ∞ := by
  rw [mutualInformation_prod_experiment μ ν U₁ V₁ U₂ V₂ hU₁ hV₁ hU₂ hV₂]
  exact ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩

/-- The finite product-message equivalence transports the product of uniform
message laws to the uniform message law. -/
theorem map_finProdFinEquiv_uniformMessageLaw {m n : ℕ} [NeZero m] [NeZero n] :
    Measure.map finProdFinEquiv
      ((uniformMessageLaw m).prod (uniformMessageLaw n)) = uniformMessageLaw (m * n) := by
  classical
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton w)]
  have hpre : finProdFinEquiv ⁻¹' ({w} : Set (Fin (m * n))) =
      {finProdFinEquiv.symm w} := by
    ext q
    change finProdFinEquiv q = w ↔ q = finProdFinEquiv.symm w
    exact Equiv.apply_eq_iff_eq_symm_apply finProdFinEquiv
  rw [hpre]
  rcases he : finProdFinEquiv.symm w with ⟨u, v⟩
  have hset : ({(u, v)} : Set (Fin m × Fin n)) = {u} ×ˢ {v} := by
    ext q
    simp
  rw [hset, Measure.prod_prod]
  simp only [uniformMessageLaw, Measure.uniformOfFinset_apply_singleton,
    Finset.mem_univ, if_true, Finset.card_univ, Fintype.card_fin]
  change (m : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹ = ((m * n : ℕ) : ℝ≥0∞)⁻¹
  rw [Nat.cast_mul, ENNReal.mul_inv] <;> simp

end
end GaussianZ.FiniteCode.TimeSharing

#print axioms GaussianZ.FiniteCode.TimeSharing.indepFun_prod_experiment
#print axioms GaussianZ.FiniteCode.TimeSharing.mutualInformation_prod_experiment
#print axioms GaussianZ.FiniteCode.TimeSharing.mutualInformation_prod_experiment_ne_top
#print axioms GaussianZ.FiniteCode.TimeSharing.map_finProdFinEquiv_uniformMessageLaw
