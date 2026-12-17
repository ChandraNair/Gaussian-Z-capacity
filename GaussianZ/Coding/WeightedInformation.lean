import Mathlib

/-!
# Source-faithful rescaling of weighted block information

This file is independent of `gaussian_z_extensions.lean`. Mutual information
is the actual KL divergence between a joint law and the product of its
marginals. No coding, Fano, entropy, or block-dual assertion is assumed.
-/

namespace GaussianZ.WeightedInformation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-- Mutual information `KL(P_(X,Y) || P_X ⊗ P_Y)`, allowing `∞`. -/
noncomputable def mi {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) (X₀ : Ω → X) (Y₀ : Ω → Y) : ℝ≥0∞ :=
  InformationTheory.klDiv (μ.map fun ω ↦ (X₀ ω, Y₀ ω))
    ((μ.map X₀).prod (μ.map Y₀))

/-- KL divergence is unchanged by a measurable equivalence. The reverse
inequality is data processing for the inverse equivalence. -/
theorem klDiv_map_measurableEquiv {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (e : X ≃ᵐ Y) :
    InformationTheory.klDiv (μ.map e) (ν.map e) =
      InformationTheory.klDiv μ ν := by
  apply le_antisymm
  · exact InformationTheory.klDiv_map_le μ ν e.measurable
  · have h := InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
    simpa using h

/-- Simultaneous measurable reparametrizations of the input and output do not
change mutual information. -/
theorem mi_map_measurableEquiv {Ω X Y X' Y' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y']
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X₀ : Ω → X) (Y₀ : Ω → Y) (hX : Measurable X₀) (hY : Measurable Y₀)
    (eX : X ≃ᵐ X') (eY : Y ≃ᵐ Y') :
    mi μ (fun ω ↦ eX (X₀ ω)) (fun ω ↦ eY (Y₀ ω)) = mi μ X₀ Y₀ := by
  let e : X × Y ≃ᵐ X' × Y' := MeasurableEquiv.prodCongr eX eY
  have hjoint : μ.map (fun ω ↦ (eX (X₀ ω), eY (Y₀ ω))) =
      (μ.map fun ω ↦ (X₀ ω, Y₀ ω)).map e := by
    rw [Measure.map_map e.measurable (hX.prodMk hY)]
    rfl
  have hmargX : μ.map (fun ω ↦ eX (X₀ ω)) = (μ.map X₀).map eX := by
    rw [Measure.map_map eX.measurable hX]
    rfl
  have hmargY : μ.map (fun ω ↦ eY (Y₀ ω)) = (μ.map Y₀).map eY := by
    rw [Measure.map_map eY.measurable hY]
    rfl
  rw [mi, mi, hjoint, hmargX, hmargY,
    Measure.map_prod_map _ _ eX.measurable eY.measurable]
  exact klDiv_map_measurableEquiv _ _ e

end
end GaussianZ.WeightedInformation

namespace GaussianZ.WeightedInformation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-- Costa's scaling of both second-user input and output preserves their
mutual information. Here `a⁻¹ • X` is `X' = X / a`. -/
theorem mi_inv_smul {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [MeasurableConstSMul ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [MeasurableConstSMul ℝ F]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → E) (Y : Ω → F) (hX : Measurable X) (hY : Measurable Y)
    {a : ℝ} (ha : a ≠ 0) :
    mi μ (fun ω ↦ a⁻¹ • X ω) (fun ω ↦ a⁻¹ • Y ω) = mi μ X Y := by
  let eX : E ≃ᵐ E := MeasurableEquiv.smul₀ a⁻¹ (inv_ne_zero ha)
  let eY : F ≃ᵐ F := MeasurableEquiv.smul₀ a⁻¹ (inv_ne_zero ha)
  simpa only [eX, eY, MeasurableEquiv.coe_smul₀] using
    mi_map_measurableEquiv μ X Y hX hY eX eY

/-- The actual weighted block information from `cor:code`, before any
finiteness hypothesis is used. -/
noncomputable def weightedInformationENN {Ω X₁ Y₁ X₂ Y₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X₁] [MeasurableSpace Y₁]
    [MeasurableSpace X₂] [MeasurableSpace Y₂]
    (μ : Measure Ω) (X₁₀ : Ω → X₁) (Y₁₀ : Ω → Y₁)
    (X₂₀ : Ω → X₂) (Y₂₀ : Ω → Y₂) (β : ℝ) : ℝ≥0∞ :=
  mi μ X₁₀ Y₁₀ + ENNReal.ofReal β * mi μ X₂₀ Y₂₀

/-- `I(X₂;Y₂) = I(X₂/a;Y₂/a)` at the level of the whole weighted sum. -/
theorem weightedInformationENN_inv_smul {Ω X₁ Y₁ E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X₁] [MeasurableSpace Y₁]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [MeasurableConstSMul ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [MeasurableConstSMul ℝ F]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X₁₀ : Ω → X₁) (Y₁₀ : Ω → Y₁) (X₂ : Ω → E) (Y₂ : Ω → F)
    (hX₂ : Measurable X₂) (hY₂ : Measurable Y₂) (β : ℝ)
    {a : ℝ} (ha : a ≠ 0) :
    weightedInformationENN μ X₁₀ Y₁₀
      (fun ω ↦ a⁻¹ • X₂ ω) (fun ω ↦ a⁻¹ • Y₂ ω) β =
    weightedInformationENN μ X₁₀ Y₁₀ X₂ Y₂ β := by
  rw [weightedInformationENN, weightedInformationENN,
    mi_inv_smul μ X₂ Y₂ hX₂ hY₂ ha]

/-- Real-valued weighted information, with no convention that infinite mutual
information is zero. The defining operation is `ENNReal.toReal`; the next
 theorem supplies the source's ordinary real sum when finiteness is known. -/
noncomputable def weightedInformation {Ω X₁ Y₁ X₂ Y₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X₁] [MeasurableSpace Y₁]
    [MeasurableSpace X₂] [MeasurableSpace Y₂]
    (μ : Measure Ω) (X₁₀ : Ω → X₁) (Y₁₀ : Ω → Y₁)
    (X₂₀ : Ω → X₂) (Y₂₀ : Ω → Y₂) (β : ℝ) : ℝ :=
  (weightedInformationENN μ X₁₀ Y₁₀ X₂₀ Y₂₀ β).toReal

theorem weightedInformation_eq {Ω X₁ Y₁ X₂ Y₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X₁] [MeasurableSpace Y₁]
    [MeasurableSpace X₂] [MeasurableSpace Y₂]
    (μ : Measure Ω) (X₁₀ : Ω → X₁) (Y₁₀ : Ω → Y₁)
    (X₂₀ : Ω → X₂) (Y₂₀ : Ω → Y₂) {β : ℝ} (hβ : 0 ≤ β)
    (hI₁ : mi μ X₁₀ Y₁₀ ≠ ∞) (hI₂ : mi μ X₂₀ Y₂₀ ≠ ∞) :
    weightedInformation μ X₁₀ Y₁₀ X₂₀ Y₂₀ β =
      (mi μ X₁₀ Y₁₀).toReal + β * (mi μ X₂₀ Y₂₀).toReal := by
  have hprod : ENNReal.ofReal β * mi μ X₂₀ Y₂₀ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI₂
  rw [weightedInformation, weightedInformationENN,
    ENNReal.toReal_add hI₁ hprod, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hβ]

/-- The source's right-hand side of `eq:Hdef`, specialized to deterministic
`U = u`. Conditioning on that `U` leaves each law unchanged, so the two
conditional mutual informations are ordinary `mi`; the middle term is kept
explicitly as `I(U;Y₂)`, rather than silently discarded. -/
noncomputable def constantAuxWeightedInformationENN
    {Ω U X₁ Y₁ X₂ Y₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace X₁] [MeasurableSpace Y₁]
    [MeasurableSpace X₂] [MeasurableSpace Y₂]
    (μ : Measure Ω) (u : U) (X₁₀ : Ω → X₁) (Y₁₀ : Ω → Y₁)
    (X₂₀ : Ω → X₂) (Y₂₀ : Ω → Y₂) (β : ℝ) : ℝ≥0∞ :=
  mi μ X₁₀ Y₁₀ + mi μ (fun _ ↦ u) Y₂₀ +
    ENNReal.ofReal β * mi μ X₂₀ Y₂₀

/-- A deterministic auxiliary has zero mutual information with every
measurable output. -/
theorem mi_const_left {Ω U Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : U)
    (Y₀ : Ω → Y) (hY : Measurable Y₀) :
    mi μ (fun _ ↦ u) Y₀ = 0 := by
  have hU : Measurable (fun _ : Ω ↦ u) := measurable_const
  have hindep : IndepFun (fun _ : Ω ↦ u) Y₀ μ := indepFun_const_left u Y₀
  rw [mi, hindep.map_prod_eq_prod_map_map hU.aemeasurable hY.aemeasurable]
  exact InformationTheory.klDiv_self _

/-- Taking `U` constant in the actual three-term expression gives exactly the
weighted code information in `cor:code`. -/
theorem constantAuxWeightedInformationENN_eq
    {Ω U X₁ Y₁ X₂ Y₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace X₁] [MeasurableSpace Y₁]
    [MeasurableSpace X₂] [MeasurableSpace Y₂]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : U)
    (X₁₀ : Ω → X₁) (Y₁₀ : Ω → Y₁) (X₂₀ : Ω → X₂) (Y₂₀ : Ω → Y₂)
    (hY₂ : Measurable Y₂₀) (β : ℝ) :
    constantAuxWeightedInformationENN μ u X₁₀ Y₁₀ X₂₀ Y₂₀ β =
      weightedInformationENN μ X₁₀ Y₁₀ X₂₀ Y₂₀ β := by
  rw [constantAuxWeightedInformationENN, mi_const_left μ u Y₂₀ hY₂,
    add_zero, weightedInformationENN]

end
end GaussianZ.WeightedInformation

namespace GaussianZ.WeightedInformation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-- Scalar multiplication preserves whole-block independence. Nonzero `a` is
not needed for this implication (although Costa's equivalence does need it). -/
theorem indepFun_inv_smul_right {Ω X₁ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X₁] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableConstSMul ℝ E]
    (μ : Measure Ω) (X₁₀ : Ω → X₁) (X₂ : Ω → E) (a : ℝ)
    (hindep : IndepFun X₁₀ X₂ μ) :
    IndepFun X₁₀ (fun ω ↦ a⁻¹ • X₂ ω) μ := by
  have hm : Measurable (fun x : E ↦ a⁻¹ • x) := measurable_const_smul _
  simpa only [Function.comp_def, id_eq] using hindep.comp measurable_id hm

/-- The independence required by `eq:admissible` for a code with constant
auxiliary `U`. Adding a deterministic coordinate to `X₁` and applying a
measurable rescaling to `X₂` preserve whole-block independence. -/
theorem indepFun_const_pair_inv_smul {Ω U X₁ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] [MeasurableSpace X₁]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableConstSMul ℝ E]
    (μ : Measure Ω) (u : U) (X₁₀ : Ω → X₁) (X₂ : Ω → E) (a : ℝ)
    (hindep : IndepFun X₁₀ X₂ μ) :
    IndepFun (fun ω ↦ (u, X₁₀ ω)) (fun ω ↦ a⁻¹ • X₂ ω) μ := by
  have hleft : Measurable (fun x : X₁ ↦ (u, x)) :=
    measurable_const.prodMk measurable_id
  have hright : Measurable (fun x : E ↦ a⁻¹ • x) := measurable_const_smul _
  simpa only [Function.comp_def] using hindep.comp hleft hright

/-- Pointwise squared-norm scaling, written in the normalized-power form. -/
theorem norm_inv_smul_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (x : E) : ‖a⁻¹ • x‖ ^ 2 = (a ^ 2)⁻¹ * ‖x‖ ^ 2 := by
  simp [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]

/-- Expected total block power, not a fiberwise or per-coordinate constraint. -/
noncomputable def blockPower {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) (X : Ω → E) : ℝ :=
  ∫ ω, ‖X ω‖ ^ 2 ∂μ

/-- The normalized equivalent power is `q = P₂ / a²`. -/
noncomputable def normalizedPower (a P₂ : ℝ) : ℝ := P₂ / a ^ 2

/-- Exact transformation of expected total block power. No integrability
assumption is needed for this Bochner-integral scalar identity; finiteness is
handled separately below. -/
theorem blockPower_inv_smul {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (X : Ω → E) (a : ℝ) :
    blockPower μ (fun ω ↦ a⁻¹ • X ω) = normalizedPower a (blockPower μ X) := by
  simp_rw [blockPower, norm_inv_smul_sq]
  rw [integral_const_mul]
  unfold normalizedPower
  ring

/-- Finite second moment of the original block implies finite second moment
of the rescaled block. -/
theorem integrable_norm_sq_inv_smul {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (X : Ω → E) (a : ℝ)
    (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖a⁻¹ • X ω‖ ^ 2) μ := by
  simp_rw [norm_inv_smul_sq]
  exact hX.const_mul _

/-- A traditional expected block-power budget gives the equivalent-channel
budget `E‖X₂'‖² ≤ n q`, with `q = P₂/a²`. This is an average over the whole
code block, not a universal fiberwise bound. -/
theorem blockPower_inv_smul_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (X : Ω → E) (a P₂ : ℝ) (n : ℕ)
    (hpower : blockPower μ X ≤ (n : ℝ) * P₂) :
    blockPower μ (fun ω ↦ a⁻¹ • X ω) ≤ (n : ℝ) * normalizedPower a P₂ := by
  rw [blockPower_inv_smul]
  unfold normalizedPower
  calc
    blockPower μ X / a ^ 2 ≤ ((n : ℝ) * P₂) / a ^ 2 := by
      exact div_le_div_of_nonneg_right hpower (sq_nonneg a)
    _ = (n : ℝ) * (P₂ / a ^ 2) := by ring

/-- Source admissibility at deterministic `U`: joint input independence and
finite second moments of both equivalent-channel input blocks. -/
def ConstantAuxAdmissible {Ω U X₁ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] [MeasurableSpace X₁] [MeasurableSpace E]
    [NormedAddCommGroup X₁] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (u : U) (X₁₀ : Ω → X₁) (X₂ : Ω → E) (a : ℝ) : Prop :=
  IndepFun (fun ω ↦ (u, X₁₀ ω)) (fun ω ↦ a⁻¹ • X₂ ω) μ ∧
    Integrable (fun ω ↦ ‖X₁₀ ω‖ ^ 2) μ ∧
    Integrable (fun ω ↦ ‖a⁻¹ • X₂ ω‖ ^ 2) μ

/-- Independent code inputs with finite second moments satisfy source
admissibility after Costa rescaling and with constant `U`. -/
theorem constantAuxAdmissible_of_indepFun {Ω U X₁ E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace X₁]
    [NormedAddCommGroup X₁] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableConstSMul ℝ E]
    (μ : Measure Ω) (u : U) (X₁₀ : Ω → X₁) (X₂ : Ω → E) (a : ℝ)
    (hindep : IndepFun X₁₀ X₂ μ)
    (hX₁ : Integrable (fun ω ↦ ‖X₁₀ ω‖ ^ 2) μ)
    (hX₂ : Integrable (fun ω ↦ ‖X₂ ω‖ ^ 2) μ) :
    ConstantAuxAdmissible μ u X₁₀ X₂ a := by
  exact ⟨indepFun_const_pair_inv_smul μ u X₁₀ X₂ a hindep,
    hX₁, integrable_norm_sq_inv_smul μ X₂ a hX₂⟩

end
end GaussianZ.WeightedInformation

#print axioms GaussianZ.WeightedInformation.klDiv_map_measurableEquiv
#print axioms GaussianZ.WeightedInformation.mi_map_measurableEquiv
#print axioms GaussianZ.WeightedInformation.mi_inv_smul
#print axioms GaussianZ.WeightedInformation.weightedInformationENN_inv_smul
#print axioms GaussianZ.WeightedInformation.weightedInformation_eq
#print axioms GaussianZ.WeightedInformation.mi_const_left
#print axioms GaussianZ.WeightedInformation.constantAuxWeightedInformationENN_eq
#print axioms GaussianZ.WeightedInformation.indepFun_inv_smul_right
#print axioms GaussianZ.WeightedInformation.indepFun_const_pair_inv_smul
#print axioms GaussianZ.WeightedInformation.norm_inv_smul_sq
#print axioms GaussianZ.WeightedInformation.blockPower_inv_smul
#print axioms GaussianZ.WeightedInformation.integrable_norm_sq_inv_smul
#print axioms GaussianZ.WeightedInformation.blockPower_inv_smul_le
#print axioms GaussianZ.WeightedInformation.constantAuxAdmissible_of_indepFun

namespace GaussianZ.WeightedInformation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-- Real-valued form of the source equality in `cor:code`. It is just the
faithful `ENNReal` equality followed by `toReal`; no infinite value is
silently identified with a finite one inside the definition. -/
theorem weightedInformation_inv_smul {Ω X₁ Y₁ E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X₁] [MeasurableSpace Y₁]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [MeasurableConstSMul ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [MeasurableConstSMul ℝ F]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X₁₀ : Ω → X₁) (Y₁₀ : Ω → Y₁) (X₂ : Ω → E) (Y₂ : Ω → F)
    (hX₂ : Measurable X₂) (hY₂ : Measurable Y₂) (β : ℝ)
    {a : ℝ} (ha : a ≠ 0) :
    weightedInformation μ X₁₀ Y₁₀
      (fun ω ↦ a⁻¹ • X₂ ω) (fun ω ↦ a⁻¹ • Y₂ ω) β =
    weightedInformation μ X₁₀ Y₁₀ X₂ Y₂ β := by
  exact congrArg ENNReal.toReal
    (weightedInformationENN_inv_smul μ X₁₀ Y₁₀ X₂ Y₂ hX₂ hY₂ β ha)

end
end GaussianZ.WeightedInformation

#print axioms GaussianZ.WeightedInformation.weightedInformation_inv_smul
