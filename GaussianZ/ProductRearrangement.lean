import GaussianZ.FiniteCodeFano

/-!
# Reordering four probability product measures

The canonical reordering below is generally needed when two independent
experiments each carry a joint input/output law.  It is proved by composing
Mathlib's measure-preserving product associators and swaps.
-/

namespace GaussianZ.FiniteCode.TimeSharing

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-- Reorder `((a,b),(c,d))` as `((a,c),(b,d))`, measurably in both
directions. -/
def jointProdSwap {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] :
    (A × B) × (C × D) ≃ᵐ (A × C) × (B × D) :=
  MeasurableEquiv.mk (Equiv.prodProdProdComm A B C D)
    (by
      change Measurable (fun p : (A × B) × (C × D) ↦
        ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      fun_prop)
    (by
      change Measurable (fun p : (A × C) × (B × D) ↦
        ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      fun_prop)

/-- Product measures commute with the four-factor reordering. -/
theorem map_jointProdSwap {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (α : Measure A) (β : Measure B) (γ : Measure C) (δ : Measure D)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    [IsProbabilityMeasure γ] [IsProbabilityMeasure δ] :
    Measure.map (jointProdSwap (A := A) (B := B) (C := C) (D := D))
        ((α.prod β).prod (γ.prod δ)) = (α.prod γ).prod (β.prod δ) := by
  have h₁ : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (A × B) × (C × D) ≃ᵐ A × (B × (C × D)))
      ((α.prod β).prod (γ.prod δ)) (α.prod (β.prod (γ.prod δ))) := by
    exact ⟨by fun_prop, Measure.prodAssoc_prod⟩
  have h₂base : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (B × C) × D ≃ᵐ B × (C × D))
      ((β.prod γ).prod δ) (β.prod (γ.prod δ)) := by
    exact ⟨by fun_prop, Measure.prodAssoc_prod⟩
  have h₂ : MeasurePreserving
      (Prod.map (id : A → A)
        (MeasurableEquiv.prodAssoc.symm : B × (C × D) ≃ᵐ (B × C) × D))
      (α.prod (β.prod (γ.prod δ))) (α.prod ((β.prod γ).prod δ)) := by
    exact (MeasurePreserving.id α).prod (h₂base.symm MeasurableEquiv.prodAssoc)
  have h₃ : MeasurePreserving
      (Prod.map (id : A → A)
        (Prod.map (Prod.swap : B × C → C × B) (id : D → D)))
      (α.prod ((β.prod γ).prod δ)) (α.prod ((γ.prod β).prod δ)) := by
    exact (MeasurePreserving.id α).prod
      (Measure.measurePreserving_swap.prod (MeasurePreserving.id δ))
  have h₄base : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (C × B) × D ≃ᵐ C × (B × D))
      ((γ.prod β).prod δ) (γ.prod (β.prod δ)) := by
    exact ⟨by fun_prop, Measure.prodAssoc_prod⟩
  have h₄ : MeasurePreserving
      (Prod.map (id : A → A)
        (MeasurableEquiv.prodAssoc : (C × B) × D ≃ᵐ C × (B × D)))
      (α.prod ((γ.prod β).prod δ)) (α.prod (γ.prod (β.prod δ))) := by
    exact (MeasurePreserving.id α).prod h₄base
  have h₅base : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (A × C) × (B × D) ≃ᵐ A × (C × (B × D)))
      ((α.prod γ).prod (β.prod δ)) (α.prod (γ.prod (β.prod δ))) := by
    exact ⟨by fun_prop, Measure.prodAssoc_prod⟩
  have h₅ : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm : A × (C × (B × D)) ≃ᵐ (A × C) × (B × D))
      (α.prod (γ.prod (β.prod δ))) ((α.prod γ).prod (β.prod δ)) := by
    exact h₅base.symm MeasurableEquiv.prodAssoc
  have hcomp := h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))
  have hfun : (MeasurableEquiv.prodAssoc.symm ∘
      Prod.map (id : A → A)
        (MeasurableEquiv.prodAssoc : (C × B) × D ≃ᵐ C × (B × D)) ∘
      Prod.map (id : A → A)
        (Prod.map (Prod.swap : B × C → C × B) (id : D → D)) ∘
      Prod.map (id : A → A)
        (MeasurableEquiv.prodAssoc.symm : B × (C × D) ≃ᵐ (B × C) × D) ∘
      (MeasurableEquiv.prodAssoc : (A × B) × (C × D) ≃ᵐ A × (B × (C × D)))) =
      jointProdSwap (A := A) (B := B) (C := C) (D := D) := by
    funext p
    rcases p with ⟨⟨a, b⟩, c, d⟩
    rfl
  rw [hfun] at hcomp
  exact hcomp.map_eq

end
end GaussianZ.FiniteCode.TimeSharing

#print axioms GaussianZ.FiniteCode.TimeSharing.map_jointProdSwap
