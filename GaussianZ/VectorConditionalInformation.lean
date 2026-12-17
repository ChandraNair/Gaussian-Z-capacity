import Mathlib
import GaussianZ.RegularChannel

/-!
# Vector regular conditional mutual information

Conditional mutual information is a genuine KL divergence between the actual
joint law and the law with the two regular conditional factors made
independent.  Values remain in `ENNReal`; a real `toReal` is used only with an
explicit finiteness hypothesis.
-/

namespace GaussianZ.ConditionalInformation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

variable {Ω 𝒳 𝒰 𝒱 𝒱' : Type*}
variable [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
  [MeasurableSpace 𝒱] [MeasurableSpace 𝒱']
  [StandardBorelSpace 𝒰] [Nonempty 𝒰] [StandardBorelSpace 𝒱] [Nonempty 𝒱]
  [StandardBorelSpace 𝒱'] [Nonempty 𝒱']

/-- `I(U;V|X)` as a KL divergence of genuine vector-valued laws. -/
noncomputable def cmi (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → 𝒳) (U : Ω → 𝒰) (V : Ω → 𝒱) : ℝ≥0∞ :=
  InformationTheory.klDiv (μ.map fun ω ↦ (X ω, U ω, V ω))
    ((μ.map X) ⊗ₘ (condDistrib U X μ ×ₖ condDistrib V X μ))

/-- Real-valued CMI.  Use `cmi_ne_top` before treating this as an ordinary
finite information quantity; the definition itself never turns infinity into
a new numerical axiom. -/
noncomputable def cmiReal (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → 𝒳) (U : Ω → 𝒰) (V : Ω → 𝒱) : ℝ :=
  (cmi μ X U V).toReal

/-- CMI vanishes precisely under the actual conditional-independence
proposition. -/
theorem cmi_eq_zero_iff [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → 𝒳) (U : Ω → 𝒰) (V : Ω → 𝒱)
    (hX : Measurable X) (hU : Measurable U) (hV : Measurable V) :
    cmi μ X U V = 0 ↔ U ⟂ᵢ[X, hX; μ] V := by
  rw [cmi, InformationTheory.klDiv_eq_zero_iff,
    condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hU hV hX,
    Measure.compProd_eq_comp_prod]

theorem cmi_eq_zero_of_condIndepFun [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → 𝒳) (U : Ω → 𝒰) (V : Ω → 𝒱)
    (hX : Measurable X) (hU : Measurable U) (hV : Measurable V)
    (h : U ⟂ᵢ[X, hX; μ] V) : cmi μ X U V = 0 :=
  (cmi_eq_zero_iff μ X U V hX hU hV).2 h

/-- Deterministic conditional data processing in the output variable. -/
theorem cmi_map_right_le [StandardBorelSpace Ω]
    
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → 𝒳) (U : Ω → 𝒰) (V : Ω → 𝒱)
    (hX : Measurable X) (hU : Measurable U) (hV : Measurable V)
    (g : 𝒱 → 𝒱') (hg : Measurable g) :
    cmi μ X U (g ∘ V) ≤ cmi μ X U V := by
  let κU : Kernel 𝒳 𝒰 := condDistrib U X μ
  let κV : Kernel 𝒳 𝒱 := condDistrib V X μ
  let κV' : Kernel 𝒳 𝒱' := condDistrib (g ∘ V) X μ
  let g₂ : 𝒰 × 𝒱 → 𝒰 × 𝒱' := Prod.map id g
  let T : 𝒳 × 𝒰 × 𝒱 → 𝒳 × 𝒰 × 𝒱' := Prod.map id g₂
  have hT : Measurable T := measurable_id.prodMap (measurable_id.prodMap hg)
  have hcV : κV' =ᵐ[μ.map X] κV.map g := condDistrib_comp hX.aemeasurable hV.aemeasurable hg
  have hk : (κU ×ₖ κV' : Kernel 𝒳 (𝒰 × 𝒱')) =ᵐ[μ.map X]
      (κU ×ₖ κV).map g₂ := by
    filter_upwards [hcV] with x hx
    calc
      (κU ×ₖ κV') x = (κU ×ₖ κV.map g) x := by
        simp only [Kernel.prod_apply, hx]
      _ = ((κU ×ₖ κV).map g₂) x := by
        simpa only [g₂, Kernel.map_id] using congrArg (fun κ : Kernel 𝒳 (𝒰 × 𝒱') ↦ κ x)
          (Kernel.map_prod_map κU κV measurable_id hg)
  have hR : ((μ.map X) ⊗ₘ (κU ×ₖ κV)).map T =
      (μ.map X) ⊗ₘ (κU ×ₖ κV') := by
    calc
      ((μ.map X) ⊗ₘ (κU ×ₖ κV)).map T = (μ.map X) ⊗ₘ (κU ×ₖ κV).map g₂ :=
        (Measure.compProd_map (measurable_id.prodMap hg)).symm
      _ = (μ.map X) ⊗ₘ (κU ×ₖ κV') := Measure.compProd_congr hk.symm
  have hJ : (μ.map fun ω ↦ (X ω, U ω, V ω)).map T =
      μ.map fun ω ↦ (X ω, U ω, g (V ω)) := by
    rw [Measure.map_map hT (hX.prodMk (hU.prodMk hV))]
    rfl
  rw [cmi, cmi]
  change InformationTheory.klDiv (μ.map fun ω ↦ (X ω, U ω, g (V ω))) _ ≤ _
  rw [← hJ, ← hR]
  exact InformationTheory.klDiv_map_le _ _ hT

/-- Conditional MI is unchanged by a measurable equivalence of the output,
including when its value is infinite. -/
theorem cmi_map_right_measurableEquiv [StandardBorelSpace Ω]
    
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → 𝒳) (U : Ω → 𝒰) (V : Ω → 𝒱)
    (hX : Measurable X) (hU : Measurable U) (hV : Measurable V)
    (e : 𝒱 ≃ᵐ 𝒱') :
    cmi μ X U (e ∘ V) = cmi μ X U V := by
  apply le_antisymm
  · exact cmi_map_right_le μ X U V hX hU hV e e.measurable
  · have h := cmi_map_right_le μ X U (e ∘ V) hX hU
      (e.measurable.comp hV) e.symm e.symm.measurable
    simpa [Function.comp_def] using h

end
end GaussianZ.ConditionalInformation

namespace GaussianZ.ConditionalInformation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.RegularChannel

variable {Ω 𝒳 𝒰 𝒱 𝒱' : Type*}
variable [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
  [MeasurableSpace 𝒱] [MeasurableSpace 𝒱']
  [StandardBorelSpace 𝒰] [Nonempty 𝒰] [StandardBorelSpace 𝒱] [Nonempty 𝒱]
  [StandardBorelSpace 𝒱'] [Nonempty 𝒱']

/-- Regular conditional law of an output depending on the conditioning
coordinate. -/
theorem condDistrib_conditional_map [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → 𝒳) (V : Ω → 𝒱)
    (hX : Measurable X) (hV : Measurable V) (g : 𝒳 × 𝒱 → 𝒱') (hg : Measurable g) :
    condDistrib (fun ω ↦ g (X ω, V ω)) X μ =ᵐ[μ.map X]
      conditionalMapKernel g hg (condDistrib V X μ) := by
  let T : 𝒳 × 𝒱 → 𝒳 × 𝒱' := fun p ↦ (p.1, g (p.1, p.2))
  have hT : Measurable T := measurable_fst.prodMk hg
  apply condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable
    (hg.comp (hX.prodMk hV)).aemeasurable
  calc
    μ.map (fun ω ↦ (X ω, g (X ω, V ω))) = (μ.map fun ω ↦ (X ω, V ω)).map T := by
      rw [Measure.map_map hT (hX.prodMk hV)]
      rfl
    _ = ((μ.map X) ⊗ₘ condDistrib V X μ).map T := by
      rw [compProd_map_condDistrib hX.aemeasurable hV.aemeasurable]
    _ = (μ.map X) ⊗ₘ conditionalMapKernel g hg (condDistrib V X μ) :=
      map_compProd_conditional (μ.map X) (condDistrib V X μ) g hg

/-- Conditional data processing for $g(X,V)$. -/
theorem cmi_conditional_map_right_le [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → 𝒳) (U : Ω → 𝒰) (V : Ω → 𝒱)
    (hX : Measurable X) (hU : Measurable U) (hV : Measurable V)
    (g : 𝒳 × 𝒱 → 𝒱') (hg : Measurable g) :
    cmi μ X U (fun ω ↦ g (X ω, V ω)) ≤ cmi μ X U V := by
  let κU : Kernel 𝒳 𝒰 := condDistrib U X μ
  let κV : Kernel 𝒳 𝒱 := condDistrib V X μ
  let κV' : Kernel 𝒳 𝒱' := condDistrib (fun ω ↦ g (X ω, V ω)) X μ
  let K : Kernel 𝒳 𝒱' := conditionalMapKernel g hg κV
  let Q : 𝒳 × (𝒰 × 𝒱) → 𝒰 × 𝒱' := fun p ↦ (p.2.1, g (p.1, p.2.2))
  let T : 𝒳 × (𝒰 × 𝒱) → 𝒳 × (𝒰 × 𝒱') := fun p ↦ (p.1, Q (p.1, p.2))
  let L : Kernel 𝒳 (𝒰 × 𝒱') := conditionalMapKernel Q (by fun_prop) (κU ×ₖ κV)
  have hT : Measurable T := measurable_fst.prodMk (by fun_prop)
  have hcV : κV' =ᵐ[μ.map X] K := condDistrib_conditional_map μ X V hX hV g hg
  have hprod : (κU ×ₖ κV' : Kernel 𝒳 (𝒰 × 𝒱')) =ᵐ[μ.map X] (κU ×ₖ K) := by
    filter_upwards [hcV] with x hx
    simp only [Kernel.prod_apply, hx]
  have hLK : L = κU ×ₖ K := by
    apply Kernel.ext
    intro x
    dsimp only [L, K]
    rw [conditionalMapKernel_apply_measure, Kernel.prod_apply, Kernel.prod_apply,
      conditionalMapKernel_apply_measure]
    simpa only [Q, Function.comp_def, Measure.map_id, Prod.map_def, id_eq] using
      (Measure.map_prod_map (κU x) (κV x) measurable_id
        (hg.comp measurable_prodMk_left)).symm
  have hR : ((μ.map X) ⊗ₘ (κU ×ₖ κV)).map T =
      (μ.map X) ⊗ₘ (κU ×ₖ κV') := by
    calc
      ((μ.map X) ⊗ₘ (κU ×ₖ κV)).map T = (μ.map X) ⊗ₘ L := by
        exact map_compProd_conditional (μ.map X) (κU ×ₖ κV) Q (by fun_prop)
      _ = (μ.map X) ⊗ₘ (κU ×ₖ K) := by rw [hLK]
      _ = (μ.map X) ⊗ₘ (κU ×ₖ κV') := (Measure.compProd_congr hprod).symm
  have hJ : (μ.map fun ω ↦ (X ω, U ω, V ω)).map T =
      μ.map fun ω ↦ (X ω, U ω, g (X ω, V ω)) := by
    rw [Measure.map_map hT (hX.prodMk (hU.prodMk hV))]
    rfl
  rw [cmi, cmi]
  change InformationTheory.klDiv (μ.map fun ω ↦ (X ω, U ω, g (X ω, V ω))) _ ≤ _
  rw [← hJ, ← hR]
  exact InformationTheory.klDiv_map_le _ _ hT

/-- A left-invertible conditional output recoding preserves CMI, including in
the infinite case. -/
theorem cmi_conditional_map_right_eq_of_leftInverse [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → 𝒳) (U : Ω → 𝒰) (V : Ω → 𝒱)
    (hX : Measurable X) (hU : Measurable U) (hV : Measurable V)
    (g : 𝒳 × 𝒱 → 𝒱') (hg : Measurable g)
    (g' : 𝒳 × 𝒱' → 𝒱) (hg' : Measurable g')
    (hleft : ∀ x v, g' (x, g (x, v)) = v) :
    cmi μ X U (fun ω ↦ g (X ω, V ω)) = cmi μ X U V := by
  apply le_antisymm
  · exact cmi_conditional_map_right_le μ X U V hX hU hV g hg
  · have h := cmi_conditional_map_right_le μ X U (fun ω ↦ g (X ω, V ω))
      hX hU (hg.comp (hX.prodMk hV)) g' hg'
    have hfun : (fun ω ↦ g' (X ω, g (X ω, V ω))) = V := by
      funext ω
      exact hleft (X ω) (V ω)
    rw [hfun] at h
    exact h

end
end GaussianZ.ConditionalInformation

namespace GaussianZ.ConditionalInformation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

variable {Ω 𝒳 𝒰 𝒱 : Type*}
variable [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
  [MeasurableSpace 𝒱] [StandardBorelSpace 𝒰] [Nonempty 𝒰]
  [StandardBorelSpace 𝒱] [Nonempty 𝒱]

/-- A deterministic auxiliary has zero conditional MI, including singleton
message and constant-auxiliary edge cases. -/
theorem cmi_const_left [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → 𝒳) (u : 𝒰) (V : Ω → 𝒱)
    (hX : Measurable X) (hV : Measurable V) : cmi μ X (fun _ ↦ u) V = 0 := by
  exact cmi_eq_zero_of_condIndepFun μ X (fun _ ↦ u) V hX measurable_const hV
    (condIndepFun_const_left u V)

@[simp] theorem cmiReal_const_left [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → 𝒳) (u : 𝒰) (V : Ω → 𝒱)
    (hX : Measurable X) (hV : Measurable V) : cmiReal μ X (fun _ ↦ u) V = 0 := by
  rw [cmiReal, cmi_const_left μ X u V hX hV, ENNReal.toReal_zero]

end
end GaussianZ.ConditionalInformation
