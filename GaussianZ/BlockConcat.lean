import GaussianZ.FiniteCodeFano

/-!
# Exact Euclidean geometry of finite-block concatenation

These are the finite-block operations needed for genuine block time-sharing.
They use the canonical continuous linear equivalence, so measurability is not a
new assumption.  The norm identity includes either empty block explicitly.
-/

namespace GaussianZ.FiniteCode

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-- Concatenate two real Euclidean blocks along `Fin.castAdd`/`Fin.natAdd`. -/
def blockConcat {n m : ℕ} (x : Block n) (y : Block m) : Block (n + m) :=
  EuclideanSpace.finAddEquivProd.symm (x, y)

/-- The first component of a split block. -/
def blockLeft {n m : ℕ} (z : Block (n + m)) : Block n :=
  (EuclideanSpace.finAddEquivProd z).1

/-- The second component of a split block. -/
def blockRight {n m : ℕ} (z : Block (n + m)) : Block m :=
  (EuclideanSpace.finAddEquivProd z).2

@[simp] theorem blockLeft_concat {n m : ℕ} (x : Block n) (y : Block m) :
    blockLeft (blockConcat x y) = x := by
  exact congrArg Prod.fst (EuclideanSpace.finAddEquivProd.apply_symm_apply (x, y))

@[simp] theorem blockRight_concat {n m : ℕ} (x : Block n) (y : Block m) :
    blockRight (blockConcat x y) = y := by
  exact congrArg Prod.snd (EuclideanSpace.finAddEquivProd.apply_symm_apply (x, y))

@[simp] theorem blockConcat_split {n m : ℕ} (z : Block (n + m)) :
    blockConcat (blockLeft z) (blockRight z) = z := by
  exact EuclideanSpace.finAddEquivProd.symm_apply_apply z

@[simp] theorem blockConcat_apply_castAdd {n m : ℕ} (x : Block n) (y : Block m)
    (i : Fin n) : blockConcat x y (Fin.castAdd m i) = x i := by
  change blockLeft (blockConcat x y) i = x i
  rw [blockLeft_concat]

@[simp] theorem blockConcat_apply_natAdd {n m : ℕ} (x : Block n) (y : Block m)
    (i : Fin m) : blockConcat x y (Fin.natAdd n i) = y i := by
  change blockRight (blockConcat x y) i = y i
  rw [blockRight_concat]

@[simp] theorem blockLeft_apply {n m : ℕ} (z : Block (n + m)) (i : Fin n) :
    blockLeft z i = z (Fin.castAdd m i) := by
  rfl

@[simp] theorem blockRight_apply {n m : ℕ} (z : Block (n + m)) (i : Fin m) :
    blockRight z i = z (Fin.natAdd n i) := by
  rfl

theorem measurable_blockConcat {n m : ℕ} :
    Measurable (fun p : Block n × Block m ↦ blockConcat p.1 p.2) := by
  exact EuclideanSpace.finAddEquivProd.symm.continuous.measurable.comp
    (measurable_fst.prodMk measurable_snd)

theorem measurable_blockLeft {n m : ℕ} : Measurable (blockLeft (n := n) (m := m)) := by
  exact measurable_fst.comp EuclideanSpace.finAddEquivProd.continuous.measurable

theorem measurable_blockRight {n m : ℕ} : Measurable (blockRight (n := n) (m := m)) := by
  exact measurable_snd.comp EuclideanSpace.finAddEquivProd.continuous.measurable

/-- Measurability of concatenated random blocks, stated directly for the
random-variable lambda to avoid dependent product-eta conversion. -/
theorem measurable_blockConcat_comp {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (U : Ω → Block n) (V : Ω → Block m) (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun ω ↦ blockConcat (U ω) (V ω)) := by
  change Measurable (fun ω ↦ EuclideanSpace.finAddEquivProd.symm (U ω, V ω))
  exact EuclideanSpace.finAddEquivProd.symm.continuous.measurable.comp (hU.prodMk hV)

@[simp] theorem blockConcat_add {n m : ℕ} (x₁ x₂ : Block n) (y₁ y₂ : Block m) :
    blockConcat (x₁ + x₂) (y₁ + y₂) = blockConcat x₁ y₁ + blockConcat x₂ y₂ := by
  exact EuclideanSpace.finAddEquivProd.symm.map_add (x₁, y₁) (x₂, y₂)

@[simp] theorem blockConcat_smul {n m : ℕ} (a : ℝ) (x : Block n) (y : Block m) :
    blockConcat (a • x) (a • y) = a • blockConcat x y := by
  exact EuclideanSpace.finAddEquivProd.symm.map_smul a (x, y)

@[simp] theorem blockConcat_zero_pair {n m : ℕ} :
    blockConcat (0 : Block n) (0 : Block m) = 0 := by
  exact EuclideanSpace.finAddEquivProd.symm.map_zero

/-- Squared norm is additive under block concatenation, with no nonzero or
positive-dimensional hypothesis. -/
theorem blockConcat_norm_sq {n m : ℕ} (x : Block n) (y : Block m) :
    ‖blockConcat x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  simp only [blockConcat_apply_castAdd, blockConcat_apply_natAdd]
  rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq]

/-- Expected total-block power adds exactly, provided the two component second
moments are integrable. -/
theorem integral_blockConcat_norm_sq {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (μ : Measure Ω) (U : Ω → Block n) (V : Ω → Block m)
    (hU : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ)
    (hV : Integrable (fun ω ↦ ‖V ω‖ ^ 2) μ) :
    (∫ ω, ‖blockConcat (U ω) (V ω)‖ ^ 2 ∂μ) =
      (∫ ω, ‖U ω‖ ^ 2 ∂μ) + (∫ ω, ‖V ω‖ ^ 2 ∂μ) := by
  simp_rw [blockConcat_norm_sq]
  exact integral_add hU hV

/-- Concatenation preserves integrability of the squared norm. -/
theorem integrable_blockConcat_norm_sq {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (μ : Measure Ω) (U : Ω → Block n) (V : Ω → Block m)
    (hU : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ)
    (hV : Integrable (fun ω ↦ ‖V ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖blockConcat (U ω) (V ω)‖ ^ 2) μ := by
  rw [show (fun ω ↦ ‖blockConcat (U ω) (V ω)‖ ^ 2) =
      (fun ω ↦ ‖U ω‖ ^ 2) + (fun ω ↦ ‖V ω‖ ^ 2) by
    funext ω
    exact blockConcat_norm_sq (U ω) (V ω)]
  exact hU.add hV

/-- An empty left block contributes exactly zero power. -/
theorem blockConcat_zero_left_norm_sq {m : ℕ} (y : Block m) :
    ‖blockConcat (0 : Block 0) y‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [blockConcat_norm_sq, norm_zero]
  ring

/-- An empty right block contributes exactly zero power. -/
theorem blockConcat_zero_right_norm_sq {n : ℕ} (x : Block n) :
    ‖blockConcat x (0 : Block 0)‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [blockConcat_norm_sq, norm_zero]
  ring

/-- A block at total length zero is uniquely the concatenation of its two
(empty) components. -/
theorem blockConcat_zero_zero (z : Block (0 + 0)) :
    z = blockConcat (0 : Block 0) (0 : Block 0) := by
  ext i
  exact Fin.elim0 i

/-- Concatenating independent standard-Gaussian blocks gives precisely the
standard-Gaussian law on the concatenated block.  The proof is the finite
product reindexing `Fin n ⊕ Fin m ≃ Fin (n+m)` and covers empty blocks. -/
theorem map_blockConcat_prod_stdGaussian {n m : ℕ} :
    ((stdGaussian (Block n)).prod (stdGaussian (Block m))).map
        (fun p ↦ blockConcat p.1 p.2) = stdGaussian (Block (n + m)) := by
  rw [← map_pi_eq_stdGaussian (ι := Fin n), ← map_pi_eq_stdGaussian (ι := Fin m),
    ← map_pi_eq_stdGaussian (ι := Fin (n + m))]
  rw [Measure.map_prod_map (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
    (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) (by fun_prop) (by fun_prop)]
  rw [Measure.map_map measurable_blockConcat (by fun_prop)]
  rw [← (measurePreserving_piCongrLeft
    (fun _ : Fin (n + m) ↦ gaussianReal 0 1) finSumFinEquiv).map_eq]
  rw [← (measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin n ⊕ Fin m ↦ gaussianReal 0 1)).map_eq]
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

end
end GaussianZ.FiniteCode

#print axioms GaussianZ.FiniteCode.blockConcat_norm_sq
#print axioms GaussianZ.FiniteCode.integral_blockConcat_norm_sq
#print axioms GaussianZ.FiniteCode.integrable_blockConcat_norm_sq
#print axioms GaussianZ.FiniteCode.blockConcat_zero_zero
#print axioms GaussianZ.FiniteCode.map_blockConcat_prod_stdGaussian
