import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Lean 4.35 compatibility: the old named theorem is now the library instance. -/
namespace MeasureTheory

open MeasureTheory

/-- Restores the Lean 4.33 spelling, using the proved library instance. -/
theorem Measure.isProbabilityMeasure_map
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (_hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) := inferInstance

#print axioms MeasureTheory.Measure.isProbabilityMeasure_map

end MeasureTheory
