import GaussianZ.Analysis.Contact

/-!
# Power-constrained envelopes and exact affine pricing

This module formalizes the scalar real-analysis step in frozen
`prop:envelope`.  `H`, `p₁`, and `p₂` are arbitrary real-valued functions on
an arbitrary type of trials.  They are not definitions of mutual
information, a code law, or a block dual.  A priced bound for those functions
must be supplied explicitly; neither the residual nor the block-dual theorem
is assumed here.

The `sSup` statements retain the two hypotheses often hidden by scalar
algebra: the feasible value set must be nonempty for `csSup_le`, and it must
be bounded above for `le_csSup`.
-/

namespace GaussianZ.Support

noncomputable section

open Set
open scoped BigOperators

/-- The value envelope on trials satisfying two simultaneous total-power
constraints.  No nonnegativity or nonempty constraint is built into the
definition. -/
def powerEnvelope {ι : Type*} (H p₁ p₂ : ι → ℝ) (q₁ q₂ : ℝ) : ℝ :=
  sSup (H '' {t | p₁ t ≤ q₁ ∧ p₂ t ≤ q₂})

/-- The elementary priced-to-affine inequality.  Only the power upper bounds
and nonnegativity of prices are used. -/
theorem le_affine_of_priced_le
    {ι : Type*} {H p₁ p₂ : ι → ℝ} (t : ι)
    {l₁ l₂ C q₁ q₂ : ℝ}
    (hpriced : H t - l₁ * p₁ t - l₂ * p₂ t ≤ C)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (hp₁ : p₁ t ≤ q₁) (hp₂ : p₂ t ≤ q₂) :
    H t ≤ C + l₁ * q₁ + l₂ * q₂ := by
  have h₁ : 0 ≤ l₁ * (q₁ - p₁ t) := mul_nonneg hl₁ (sub_nonneg.mpr hp₁)
  have h₂ : 0 ≤ l₂ * (q₂ - p₂ t) := mul_nonneg hl₂ (sub_nonneg.mpr hp₂)
  nlinarith

/-- The feasible values are bounded by the affine line associated with any
global priced upper bound. -/
theorem bddAbove_feasible_values
    {ι : Type*} {H p₁ p₂ : ι → ℝ} {l₁ l₂ C q₁ q₂ : ℝ}
    (hpriced : ∀ t, H t - l₁ * p₁ t - l₂ * p₂ t ≤ C)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) :
    BddAbove (H '' {t | p₁ t ≤ q₁ ∧ p₂ t ≤ q₂}) := by
  refine ⟨C + l₁ * q₁ + l₂ * q₂, ?_⟩
  rintro y ⟨t, ⟨hp₁, hp₂⟩, rfl⟩
  exact le_affine_of_priced_le t (hpriced t) hl₁ hl₂ hp₁ hp₂

/-- Taking the envelope preserves the affine priced bound.  The feasible
witness is essential because `Real.sSup` is a conditional supremum. -/
theorem powerEnvelope_le_affine
    {ι : Type*} {H p₁ p₂ : ι → ℝ} {l₁ l₂ C q₁ q₂ : ℝ}
    (hfeasible : ∃ t, p₁ t ≤ q₁ ∧ p₂ t ≤ q₂)
    (hpriced : ∀ t, H t - l₁ * p₁ t - l₂ * p₂ t ≤ C)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) :
    powerEnvelope H p₁ p₂ q₁ q₂ ≤ C + l₁ * q₁ + l₂ * q₂ := by
  apply csSup_le
  · rcases hfeasible with ⟨t, hp₁, hp₂⟩
    exact ⟨H t, t, ⟨hp₁, hp₂⟩, rfl⟩
  · rintro y ⟨t, ⟨hp₁, hp₂⟩, rfl⟩
    exact le_affine_of_priced_le t (hpriced t) hl₁ hl₂ hp₁ hp₂

/-- A feasible value below the envelope, using boundedness proved from the
same global priced bound. -/
theorem le_powerEnvelope_of_priced_le
    {ι : Type*} {H p₁ p₂ : ι → ℝ} {l₁ l₂ C q₁ q₂ : ℝ}
    (hpriced : ∀ t, H t - l₁ * p₁ t - l₂ * p₂ t ≤ C)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (t : ι) (hp₁ : p₁ t ≤ q₁) (hp₂ : p₂ t ≤ q₂) :
    H t ≤ powerEnvelope H p₁ p₂ q₁ q₂ := by
  apply le_csSup (bddAbove_feasible_values hpriced hl₁ hl₂)
  exact ⟨t, ⟨hp₁, hp₂⟩, rfl⟩

/-- Exact scalar form of frozen `eq:affinesupport`: an 
`n`-block priced bound by `n Φ_G` yields the displayed affine expression in
`n W_G`.  No attainment or concavity is asserted. -/
theorem powerEnvelope_le_contact_affine
    {ι : Type*} {H p₁ p₂ : ι → ℝ}
    {a P₁ P₂ v n q₁ q₂ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hv : 0 ≤ v)
    (hfeasible : ∃ t, p₁ t ≤ q₁ ∧ p₂ t ≤ q₂)
    (hpriced : ∀ t, H t - Contact.price1 a P₁ P₂ * p₁ t -
        Contact.price2 a P₁ P₂ v * p₂ t ≤
      n * Contact.gaussianPricedValue a P₁ P₂ v) :
    powerEnvelope H p₁ p₂ q₁ q₂ ≤
      n * Contact.gaussianSupport a P₁ P₂ v +
        Contact.price1 a P₁ P₂ * (q₁ - n * P₁) +
        Contact.price2 a P₁ P₂ v * (q₂ - n * Contact.normalizedPower a P₂) := by
  have hl₁ : 0 ≤ Contact.price1 a P₁ P₂ :=
    (Contact.price1_pos ha hP₁ hP₂).le
  have hl₂ : 0 ≤ Contact.price2 a P₁ P₂ v :=
    (Contact.price2_pos ha ha1 hP₁ hP₂ hv).le
  have h := powerEnvelope_le_affine hfeasible hpriced hl₁ hl₂
  unfold Contact.gaussianPricedValue at h
  convert h using 1 <;> ring

/-- At the normalized contact powers, a genuine feasible Gaussian witness
turns the affine upper bound into equality of the value envelope.  The
witness is an argument, not an attainment axiom. -/
theorem powerEnvelope_eq_contact_of_witness
    {ι : Type*} {H p₁ p₂ : ι → ℝ}
    {a P₁ P₂ v n : ℝ} (t : ι)
    (ha : 0 < a) (ha1 : a < 1) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hv : 0 ≤ v)
    (hpriced : ∀ s, H s - Contact.price1 a P₁ P₂ * p₁ s -
        Contact.price2 a P₁ P₂ v * p₂ s ≤
      n * Contact.gaussianPricedValue a P₁ P₂ v)
    (hp₁ : p₁ t = n * P₁)
    (hp₂ : p₂ t = n * Contact.normalizedPower a P₂)
    (hH : H t = n * Contact.gaussianSupport a P₁ P₂ v) :
    powerEnvelope H p₁ p₂ (n * P₁) (n * Contact.normalizedPower a P₂) =
      n * Contact.gaussianSupport a P₁ P₂ v := by
  have hl₁ : 0 ≤ Contact.price1 a P₁ P₂ :=
    (Contact.price1_pos ha hP₁ hP₂).le
  have hl₂ : 0 ≤ Contact.price2 a P₁ P₂ v :=
    (Contact.price2_pos ha ha1 hP₁ hP₂ hv).le
  apply le_antisymm
  · have h := powerEnvelope_le_contact_affine
      (H := H) (p₁ := p₁) (p₂ := p₂) (q₁ := n * P₁)
      (q₂ := n * Contact.normalizedPower a P₂)
      ha ha1 hP₁ hP₂ hv ⟨t, hp₁.le, hp₂.le⟩ hpriced
    simpa using h
  · have hle := le_powerEnvelope_of_priced_le hpriced hl₁ hl₂ t hp₁.le hp₂.le
    rwa [hH] at hle

/-- A finite convex-power decomposition can be priced term by term.  The main
identity needs no concavity, compactness, or biconjugation; the normalization
`∑ ω = 1` is included only to recover the same constant `C`. -/
theorem weighted_values_le_of_priced_le
    {ι κ : Type*} {H p₁ p₂ : ι → ℝ}
    (s : Finset κ) (ω : κ → ℝ) (t : κ → ι)
    {l₁ l₂ C : ℝ}
    (hω : ∀ i ∈ s, 0 ≤ ω i)
    (hpriced : ∀ i, H (t i) - l₁ * p₁ (t i) - l₂ * p₂ (t i) ≤ C) :
    (∑ i ∈ s, ω i * H (t i)) ≤
      (∑ i ∈ s, ω i) * C +
        l₁ * (∑ i ∈ s, ω i * p₁ (t i)) +
        l₂ * (∑ i ∈ s, ω i * p₂ (t i)) := by
  calc
    (∑ i ∈ s, ω i * H (t i)) ≤
        ∑ i ∈ s, ω i * (C + l₁ * p₁ (t i) + l₂ * p₂ (t i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := hpriced i
      have hωi := hω i hi
      nlinarith
    _ = (∑ i ∈ s, ω i) * C +
        l₁ * (∑ i ∈ s, ω i * p₁ (t i)) +
        l₂ * (∑ i ∈ s, ω i * p₂ (t i)) := by
      calc
        (∑ i ∈ s, ω i * (C + l₁ * p₁ (t i) + l₂ * p₂ (t i))) =
            ∑ i ∈ s, (ω i * C + l₁ * (ω i * p₁ (t i)) +
              l₂ * (ω i * p₂ (t i))) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = (∑ i ∈ s, ω i) * C +
            l₁ * (∑ i ∈ s, ω i * p₁ (t i)) +
            l₂ * (∑ i ∈ s, ω i * p₂ (t i)) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]

/-- Empty trial types expose the conditional-supremum convention.  In
particular, an arbitrary scalar bound on this empty image would be spurious;
that is why the upper-bound theorem takes an explicit feasible witness. -/
theorem powerEnvelope_empty_type
    (H p₁ p₂ : Empty → ℝ) (q₁ q₂ : ℝ) :
    powerEnvelope H p₁ p₂ q₁ q₂ = 0 := by
  unfold powerEnvelope
  have hset : {t : Empty | p₁ t ≤ q₁ ∧ p₂ t ≤ q₂} = ∅ := by
    ext t
    exact Empty.elim t
  rw [hset]
  simp

#print axioms GaussianZ.Support.powerEnvelope_empty_type
#print axioms GaussianZ.Support.bddAbove_feasible_values
#print axioms GaussianZ.Support.le_powerEnvelope_of_priced_le
#print axioms GaussianZ.Support.le_affine_of_priced_le
#print axioms GaussianZ.Support.powerEnvelope_le_affine
#print axioms GaussianZ.Support.powerEnvelope_le_contact_affine
#print axioms GaussianZ.Support.powerEnvelope_eq_contact_of_witness
#print axioms GaussianZ.Support.weighted_values_le_of_priced_le

end
end GaussianZ.Support
