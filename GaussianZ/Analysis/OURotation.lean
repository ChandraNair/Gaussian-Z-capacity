import GaussianZ.Analysis.OUModel
import GaussianZ.RD.ReferenceChain

/-!
# Exact orthogonal rotation on the `L²` product

The default product norm in Mathlib is the supremum norm.  The Gaussian
rotation therefore lives on `WithLp 2 (E × E)`, whose norm is the Euclidean
one.  This file constructs the actual self-inverse Hadamard isometry.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The self-inverse `(H,G) ↦ ((H+G)/√2, (H-G)/√2)` rotation on the
Hilbert-space product. -/
def hadamardRotation : WithLp 2 (E × E) ≃ₗᵢ[ℝ] WithLp 2 (E × E) := by
  let c : ℝ := Real.sqrt (1 / 2)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 1 / 2 := by
    dsimp [c]
    rw [Real.sq_sqrt]
    norm_num
  let r : WithLp 2 (E × E) → WithLp 2 (E × E) := fun p ↦
    WithLp.toLp 2 (c • (p.fst + p.snd), c • (p.fst - p.snd))
  have hr_inv : ∀ p, r (r p) = p := by
    intro p
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · dsimp [r]
      simp only [smul_add, smul_sub, smul_smul]
      have hc : c * c = 1 / 2 := by nlinarith
      rw [hc]
      module
    · dsimp [r]
      simp only [smul_sub, smul_add, smul_smul]
      have hc : c * c = 1 / 2 := by nlinarith
      rw [hc]
      module
  refine {
    toFun := r
    invFun := r
    left_inv := hr_inv
    right_inv := hr_inv
    map_add' := ?_
    map_smul' := ?_
    norm_map' := ?_ }
  · intro p q
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> dsimp [r] <;> simp [smul_add, add_add_add_comm,
      add_sub_add_comm] <;> module
  · intro a p
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> dsimp [r] <;> simp [smul_smul, mul_comm] <;> module
  · intro p
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖c • (p.fst + p.snd)‖ ^ 2 + ‖c • (p.fst - p.snd)‖ ^ 2 =
      ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    have hp := parallelogram_law_with_norm ℝ p.fst p.snd
    nlinarith

@[simp] theorem hadamardRotation_apply (p : WithLp 2 (E × E)) :
    hadamardRotation p = WithLp.toLp 2
      (Real.sqrt (1 / 2) • (p.fst + p.snd),
        Real.sqrt (1 / 2) • (p.fst - p.snd)) := by
  rfl

@[simp] theorem hadamardRotation_symm : hadamardRotation (E := E).symm =
    hadamardRotation := by
  rfl

/-- KL is invariant under a measurable equivalence, including infinite values. -/
theorem klDiv_map_measurableEquiv
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  apply le_antisymm
  · exact klDiv_map_le μ ν e.measurable
  · have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
    have hμ : (μ.map e).map e.symm = μ := by
      rw [Measure.map_map e.symm.measurable e.measurable]
      simp
    have hν : (ν.map e).map e.symm = ν := by
      rw [Measure.map_map e.symm.measurable e.measurable]
      simp
    rw [hμ, hν] at h
    exact h

section Gaussian

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The independent Gaussian pair, viewed in its Hilbert (`L²`) product. -/
theorem stdGaussian_L2Prod :
    ((stdGaussian E).prod (stdGaussian E)).map (WithLp.toLp 2) =
      stdGaussian (WithLp 2 (E × E)) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian,
    charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  norm_cast
  rw [show ‖t‖ ^ 2 = ‖t.ofLp.1‖ ^ 2 + ‖t.ofLp.2‖ ^ 2 from
    WithLp.prod_norm_sq_eq_of_L2 t]
  ring

/-- The same Hadamard rotation before bundling the product with `WithLp`. -/
def hadamardPair : E × E → E × E := fun p ↦
  (Real.sqrt (1 / 2) • (p.1 + p.2), Real.sqrt (1 / 2) • (p.1 - p.2))

theorem measurable_hadamardPair : Measurable (hadamardPair : E × E → E × E) := by
  unfold hadamardPair
  fun_prop

@[simp] theorem toLp_hadamardPair (p : E × E) :
    WithLp.toLp 2 (hadamardPair p) =
      hadamardRotation (WithLp.toLp 2 p) := by
  rfl

/-- Actual joint law of the rotated pair `(H₊,H₋)`. -/
def rotatedPairLaw (ν : Measure E) : Measure (E × E) :=
  (ν.prod (stdGaussian E)).map hadamardPair

/-- The joint law bundled into the Hilbert product. -/
def rotatedOULaw (ν : Measure E) : Measure (WithLp 2 (E × E)) :=
  ((ν.prod (stdGaussian E)).map (WithLp.toLp 2)).map hadamardRotation

/-- The measurable-equivalence form of the same isometry. -/
def hadamardMeasurableEquiv : WithLp 2 (E × E) ≃ᵐ WithLp 2 (E × E) where
  toEquiv := hadamardRotation.toLinearEquiv.toEquiv
  measurable_toFun := (hadamardRotation (E := E)).continuous.measurable
  measurable_invFun := (hadamardRotation (E := E)).symm.continuous.measurable

@[simp] theorem coe_hadamardMeasurableEquiv :
    (hadamardMeasurableEquiv (E := E) : WithLp 2 (E × E) → WithLp 2 (E × E)) =
      hadamardRotation := rfl

theorem map_toLp_rotatedPairLaw (ν : Measure E) :
    (rotatedPairLaw ν).map (WithLp.toLp 2) = rotatedOULaw ν := by
  unfold rotatedPairLaw rotatedOULaw
  calc
    ((ν.prod (stdGaussian E)).map hadamardPair).map (WithLp.toLp 2) =
        (ν.prod (stdGaussian E)).map (WithLp.toLp 2 ∘ hadamardPair) :=
      Measure.map_map (WithLp.measurable_toLp 2 (E × E)) measurable_hadamardPair
    _ = (ν.prod (stdGaussian E)).map (hadamardRotation ∘ WithLp.toLp 2) := rfl
    _ = ((ν.prod (stdGaussian E)).map (WithLp.toLp 2)).map hadamardRotation :=
      (Measure.map_map (hadamardRotation (E := E)).continuous.measurable
        (WithLp.measurable_toLp 2 (E × E))).symm

instance (ν : Measure E) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (rotatedPairLaw ν) := by
  unfold rotatedPairLaw
  infer_instance

instance (ν : Measure E) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (rotatedOULaw ν) := by
  unfold rotatedOULaw
  infer_instance

/-- Mapping a product Gaussian pair through the actual Hadamard rotation
preserves the standard Gaussian law on the Hilbert product. -/
theorem map_hadamardRotation_stdGaussian_L2Prod :
    (((stdGaussian E).prod (stdGaussian E)).map (WithLp.toLp 2)).map
      hadamardRotation = stdGaussian (WithLp 2 (E × E)) := by
  rw [stdGaussian_L2Prod, stdGaussian_map]

/-- Exact transport of divergence to the rotated joint law.  No finiteness is
assumed: the equality is in `ENNReal`. -/
theorem klDiv_rotatedOULaw (ν : Measure E) [IsProbabilityMeasure ν] :
    klDiv (rotatedOULaw ν) (stdGaussian (WithLp 2 (E × E))) =
      klDiv ν (stdGaussian E) := by
  have href : (((stdGaussian E).prod (stdGaussian E)).map (WithLp.toLp 2)).map
      hadamardMeasurableEquiv = stdGaussian (WithLp 2 (E × E)) := by
    change (((stdGaussian E).prod (stdGaussian E)).map (WithLp.toLp 2)).map
      hadamardRotation = _
    exact map_hadamardRotation_stdGaussian_L2Prod
  have hprod : klDiv (ν.prod (stdGaussian E))
      ((stdGaussian E).prod (stdGaussian E)) = klDiv ν (stdGaussian E) := by
    rw [← Measure.compProd_const, ← Measure.compProd_const]
    rw [klDiv_compProd_eq_add, klDiv_self, add_zero]
  calc
    klDiv (rotatedOULaw ν) (stdGaussian (WithLp 2 (E × E))) =
        klDiv (((ν.prod (stdGaussian E)).map (WithLp.toLp 2)).map
          hadamardMeasurableEquiv)
          ((((stdGaussian E).prod (stdGaussian E)).map (WithLp.toLp 2)).map
            hadamardMeasurableEquiv) := by rw [href]; rfl
    _ = klDiv ((ν.prod (stdGaussian E)).map (WithLp.toLp 2))
        (((stdGaussian E).prod (stdGaussian E)).map (WithLp.toLp 2)) :=
      klDiv_map_measurableEquiv _ _ hadamardMeasurableEquiv
    _ = klDiv (ν.prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E)) :=
      klDiv_map_measurableEquiv _ _ (MeasurableEquiv.toLp 2 (E × E))
    _ = klDiv ν (stdGaussian E) := hprod

/-- Plain-product form of the exact transported KL identity. -/
theorem klDiv_rotatedPairLaw (ν : Measure E) [IsProbabilityMeasure ν] :
    klDiv (rotatedPairLaw ν) ((stdGaussian E).prod (stdGaussian E)) =
      klDiv ν (stdGaussian E) := by
  have h := klDiv_map_measurableEquiv (rotatedPairLaw ν)
    ((stdGaussian E).prod (stdGaussian E)) (MeasurableEquiv.toLp 2 (E × E))
  change klDiv ((rotatedPairLaw ν).map (WithLp.toLp 2))
    (((stdGaussian E).prod (stdGaussian E)).map (WithLp.toLp 2)) = _ at h
  rw [map_toLp_rotatedPairLaw, stdGaussian_L2Prod, klDiv_rotatedOULaw] at h
  exact h.symm

/-- The plus marginal is exactly the existing OU law at `z = 1/2`. -/
theorem rotatedPairLaw_fst (ν : Measure E) :
    (rotatedPairLaw ν).fst = ouLaw ν (1 / 2) := by
  unfold Measure.fst rotatedPairLaw ouLaw
  rw [Measure.map_map measurable_fst measurable_hadamardPair]
  congr 1
  funext p
  simp [Function.comp_def, hadamardPair, ouMap, smul_add]
  rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, Real.sqrt_inv]

/-- The minus marginal is the same half-OU law, by Gaussian sign invariance.
No symmetry of `ν` is used. -/
theorem rotatedPairLaw_snd (ν : Measure E) :
    (rotatedPairLaw ν).snd = ouLaw ν (1 / 2) := by
  have hneg : (stdGaussian E).map (fun x : E ↦ -x) = stdGaussian E := by
    exact stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  have hprod : (ν.prod (stdGaussian E)).map
      (Prod.map id (fun x : E ↦ -x)) = ν.prod (stdGaussian E) := by
    rw [← Measure.map_prod_map ν (stdGaussian E) measurable_id measurable_neg]
    simp only [Measure.map_id, hneg]
  have hfun : Prod.snd ∘ (hadamardPair : E × E → E × E) =
      ouMap (1 / 2) ∘ Prod.map id (fun x : E ↦ -x) := by
    funext p
    simp [Function.comp_def, hadamardPair, ouMap, smul_sub]
    rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, Real.sqrt_inv]
    module
  unfold Measure.snd rotatedPairLaw ouLaw
  rw [Measure.map_map measurable_snd measurable_hadamardPair, hfun,
    ← Measure.map_map (measurable_ouMap (1 / 2))
      (measurable_id.prodMap measurable_neg), hprod]

end Gaussian

#print axioms GaussianZ.OUModel.hadamardRotation
#print axioms GaussianZ.OUModel.klDiv_map_measurableEquiv
#print axioms GaussianZ.OUModel.stdGaussian_L2Prod
#print axioms GaussianZ.OUModel.klDiv_rotatedOULaw
#print axioms GaussianZ.OUModel.klDiv_rotatedPairLaw
#print axioms GaussianZ.OUModel.rotatedPairLaw_fst
#print axioms GaussianZ.OUModel.rotatedPairLaw_snd

end
end GaussianZ.OUModel
