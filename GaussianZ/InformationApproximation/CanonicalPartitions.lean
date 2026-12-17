import GaussianZ.InformationApproximation.MutualInformationQuantization
import Mathlib.Probability.Process.PartitionFiltration

/-!
# Canonical finite partitions and their coding alphabets

No representative of a cell is selected.  The alphabet symbol is the cell
itself, with the discrete measurable space.
-/

namespace GaussianZ.InformationApproximation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-- The finite type of cells in the `n`-th canonical partition. -/
def FinitePartitionAlphabet (Ω : Type*) [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (n : ℕ) :=
  ↥(MeasurableSpace.countablePartition Ω n)

instance (Ω : Type*) [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (n : ℕ) :
    Finite (FinitePartitionAlphabet Ω n) := by
  unfold FinitePartitionAlphabet
  infer_instance

/-- Coding alphabets carry the discrete measurable space. -/
instance (Ω : Type*) [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (n : ℕ) :
    MeasurableSpace (FinitePartitionAlphabet Ω n) := ⊤

/-- The unique cell symbol containing a point. -/
def partitionSymbol {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (n : ℕ) (x : Ω) :
    FinitePartitionAlphabet Ω n :=
  ⟨MeasurableSpace.countablePartitionSet n x,
    MeasurableSpace.countablePartitionSet_mem n x⟩

lemma comap_partitionSymbol {Ω : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (n : ℕ) :
    MeasurableSpace.comap (partitionSymbol (Ω := Ω) n) inferInstance =
      countableFiltration Ω n := by
  apply le_antisymm
  · exact measurable_iff_comap_le.mp
      (ProbabilityTheory.measurable_countablePartitionSet_subtype n
        (inferInstance : MeasurableSpace (FinitePartitionAlphabet Ω n)))
  · change MeasurableSpace.generateFrom (MeasurableSpace.countablePartition Ω n) ≤ _
    apply MeasurableSpace.generateFrom_le
    intro s hs
    let a : FinitePartitionAlphabet Ω n := ⟨s, hs⟩
    refine ⟨{a}, trivial, ?_⟩
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      have hx : x ∈ MeasurableSpace.countablePartitionSet n x :=
        MeasurableSpace.mem_countablePartitionSet n x
      have heq : MeasurableSpace.countablePartitionSet n x = s :=
        congrArg Subtype.val h
      rwa [heq] at hx
    · intro hx
      apply Subtype.ext
      exact (MeasurableSpace.countablePartitionSet_eq_iff (n := n) x hs).2 hx

lemma measurable_partitionSymbol {Ω : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (n : ℕ) :
    Measurable (partitionSymbol (Ω := Ω) n) := by
  apply measurable_iff_comap_le.mpr
  rw [comap_partitionSymbol]
  exact (countableFiltration Ω).le n

lemma monotone_comap_partitionSymbol {Ω : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] :
    Monotone (fun n ↦ MeasurableSpace.comap
      (partitionSymbol (Ω := Ω) n) inferInstance) := by
  simp_rw [comap_partitionSymbol]
  exact fun _ _ hij ↦ (countableFiltration Ω).mono hij

lemma iSup_comap_partitionSymbol {Ω : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] :
    (⨆ n, MeasurableSpace.comap (partitionSymbol (Ω := Ω) n) inferInstance) = m := by
  simp_rw [comap_partitionSymbol]
  exact ProbabilityTheory.iSup_countableFiltration Ω

/-- Canonical finite-partition quantizations recover mutual information for
any finite joint law satisfying the usual joint-to-product absolute
continuity condition. -/
theorem tendsto_jointMutualInformation_partitionSymbol
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated X] [MeasurableSpace.CountablyGenerated Y]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ]
    (hρ : ρ ≪ (ρ.map Prod.fst).prod (ρ.map Prod.snd)) :
    Tendsto (fun n ↦ GaussianZ.jointMutualInformation
      (ρ.map (Prod.map (partitionSymbol (Ω := X) n)
        (partitionSymbol (Ω := Y) n)))) atTop
      (nhds (GaussianZ.jointMutualInformation ρ)) := by
  exact tendsto_jointMutualInformation_map_prodMap ρ
    (fun n ↦ partitionSymbol (Ω := X) n) (fun n ↦ partitionSymbol (Ω := Y) n)
    (fun n ↦ by rw [comap_partitionSymbol]; exact (countableFiltration X).le n)
    (fun n ↦ by rw [comap_partitionSymbol]; exact (countableFiltration Y).le n)
    monotone_comap_partitionSymbol monotone_comap_partitionSymbol
    iSup_comap_partitionSymbol iSup_comap_partitionSymbol hρ

end

end GaussianZ.InformationApproximation

#print axioms GaussianZ.InformationApproximation.comap_partitionSymbol
#print axioms GaussianZ.InformationApproximation.tendsto_jointMutualInformation_partitionSymbol
