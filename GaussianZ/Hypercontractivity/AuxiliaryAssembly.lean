import GaussianZ.Hypercontractivity.LocalToAuxiliary

/-! Assembly of Nair's auxiliary-information supremum from a priced inequality. -/

namespace GaussianZ.Hypercontractivity

open scoped BigOperators Topology

noncomputable section

/-- Nair's priced auxiliary inequality at a proposed hypercontractive ratio `r`. -/
def NairAuxiliaryPricedBound {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (p r : ℝ) : Prop :=
  ∀ (U : Type) (_ : Fintype U) (P : U × (X × Y) → ℝ),
    IsFiniteProbability P → marginalY P = μ → 0 < finiteMutualInformation P →
      finiteMutualInformation (projectY P) ≤
        r * (p * finiteMutualInformation P -
          (p - 1) * finiteMutualInformation (projectX P))

/-- If every admissible auxiliary law satisfies Nair's priced inequality, its
ratio set is bounded by `r`; hence `u_p ≤ r`. -/
theorem nairU_le_of_auxiliaryPricedBound {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (p r : ℝ) (hp : 1 ≤ p) (hr : 0 ≤ r)
    (h : NairAuxiliaryPricedBound μ p r) : nairU μ p ≤ r := by
  unfold nairU
  by_cases hne : (nairUSet μ p).Nonempty
  · apply csSup_le hne
    intro ratio hratio
    rcases hratio with ⟨U, hFintype, P, hP, hbase, hI, rfl⟩
    let _ : Fintype U := hFintype
    have hden := nairAuxiliaryDenominator_pos P p hp hP hI
    apply (div_le_iff₀ hden).mpr
    simpa only [nairAuxiliaryDenominator] using h U hFintype P hP hbase hI
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hr

end
end GaussianZ.Hypercontractivity

#print axioms GaussianZ.Hypercontractivity.nairU_le_of_auxiliaryPricedBound
