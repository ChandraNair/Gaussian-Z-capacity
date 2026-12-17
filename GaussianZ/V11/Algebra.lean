import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic core of the Gaussian Z-interference-channel proof

This module formalizes the real-algebraic consequences of the divergence,
posterior-interpolation, and rotation arguments in
`Gaussian-Z-divergence-and-rotation.tex`.

The analytic entropy and relative-entropy identities, including their finiteness,
are **hypotheses**, not axioms or consequences of this module. The real quantities
with a suffix `Q` denote averages over the reproduction variable, so the same
algebra works for scalar random variables and Euclidean vectors.
-/

namespace GaussianZ.V11.Algebra

/-- The last identity of (1), from the physical reference parameters. -/
theorem supporting_weight_identity
    (a N₂ P₂ b C β : ℝ)
    (ha : 0 < a) (hN₂ : 0 < N₂) (hP₂ : 0 < P₂)
    (hb : b = a + N₂) (hC : C = b + P₂)
    (hβ : β = b / a * (1 + N₂ / P₂)) :
    β / b = 1 / a + (β - 1) / C := by
  have hb_pos : 0 < b := by linarith
  have hC_pos : 0 < C := by linarith
  rw [hβ]
  field_simp [ne_of_gt ha, ne_of_gt hP₂, ne_of_gt hb_pos, ne_of_gt hC_pos]
  simp only [hC, hb]
  ring

/-- The conditional variance coefficient vanishes at the supporting weight. -/
theorem conditional_variance_cancellation
    (a b C β : ℝ) (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (hβ : β / b = 1 / a + (β - 1) / C) :
    (β - 1) / (2 * C) + 1 / (2 * a) - β / (2 * b) = 0 := by
  calc
    (β - 1) / (2 * C) + 1 / (2 * a) - β / (2 * b) =
        ((β - 1) / C + 1 / a - β / b) / 2 := by
          field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hC]
    _ = 0 := by rw [hβ]; ring

/-- The priced objective, evaluated on its four (finite real) entropy values and
two input powers. This is purely the expression, independent of how the
entropies are defined from probability distributions. -/
def F (β lambda₁ lambda₂ hY₂ hY₂U hY₁U hTU p₁ p₂ : ℝ) : ℝ :=
  hY₂ + (β - 1) * hY₂U + hY₁U - β * hTU - lambda₁ * p₁ - lambda₂ * p₂

/-- Equation (2), conditional on the four Gaussian cross-entropy expansions.

`D₂₀` denotes the unconditional divergence of Y₂ to its centered Gaussian
reference. `DT`, `D₁`, `D₂` are the averaged conditional divergences of T, Y₁,
Y₂, respectively. `v` is the averaged conditional variance (or trace);
`k` is its reference value. Here `hY₂G`, etc. are the corresponding Gaussian
reference entropies. The assumptions are precisely the analytic expansions
used in Part 1 and the three supporting-price identities in (1). -/
theorem divergence_identity
    (β lambda₁ lambda₂ a b C V p₁ P₁ p₂ P₂ v k : ℝ)
    (hY₂ hY₂U hY₁U hTU hY₂G hY₂UG hY₁UG hTUG : ℝ)
    (D₂₀ D₁ DT D₂ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) (hV : 0 < V)
    (hlambda₁ : 2 * lambda₁ = 1 / V)
    (hlambda₂ : 2 * lambda₂ = 1 / V + (β - 1) / C)
    (hβ : β / b = 1 / a + (β - 1) / C)
    (h_exp_Y₂ : hY₂ - hY₂G = ((p₁ - P₁) + (p₂ - P₂)) / (2 * V) - D₂₀)
    (h_exp_Y₂U : hY₂U - hY₂UG = ((v - k) + (p₂ - P₂)) / (2 * C) - D₂)
    (h_exp_Y₁U : hY₁U - hY₁UG = (v - k) / (2 * a) - D₁)
    (h_exp_TU : hTU - hTUG = (v - k) / (2 * b) - DT) :
    F β lambda₁ lambda₂ hY₂ hY₂U hY₁U hTU p₁ p₂ -
      F β lambda₁ lambda₂ hY₂G hY₂UG hY₁UG hTUG P₁ P₂ =
        -D₂₀ + β * DT - D₁ - (β - 1) * D₂ := by
  have hc₁ : 1 / (2 * V) - lambda₁ = 0 := by
    calc
      1 / (2 * V) - lambda₁ = (1 / V - 2 * lambda₁) / 2 := by
        field_simp [ne_of_gt hV]
      _ = 0 := by rw [← hlambda₁]; ring
  have hc₂ : 1 / (2 * V) + (β - 1) / (2 * C) - lambda₂ = 0 := by
    calc
      1 / (2 * V) + (β - 1) / (2 * C) - lambda₂ =
          (1 / V + (β - 1) / C - 2 * lambda₂) / 2 := by
            field_simp [ne_of_gt hV, ne_of_gt hC]
      _ = 0 := by rw [← hlambda₂]; ring
  have hc_cond := conditional_variance_cancellation a b C β ha hb hC hβ
  calc
    F β lambda₁ lambda₂ hY₂ hY₂U hY₁U hTU p₁ p₂ -
      F β lambda₁ lambda₂ hY₂G hY₂UG hY₁UG hTUG P₁ P₂ =
      (hY₂ - hY₂G) + (β - 1) * (hY₂U - hY₂UG) +
        (hY₁U - hY₁UG) - β * (hTU - hTUG) -
        lambda₁ * (p₁ - P₁) - lambda₂ * (p₂ - P₂) := by
          unfold F
          ring
    _ = -D₂₀ + β * DT - D₁ - (β - 1) * D₂ +
        (p₁ - P₁) * (1 / (2 * V) - lambda₁) +
        (p₂ - P₂) * (1 / (2 * V) + (β - 1) / (2 * C) - lambda₂) +
        (v - k) * ((β - 1) / (2 * C) + 1 / (2 * a) - β / (2 * b)) := by
          rw [h_exp_Y₂, h_exp_Y₂U, h_exp_Y₁U, h_exp_TU]
          ring
    _ = -D₂₀ + β * DT - D₁ - (β - 1) * D₂ := by
      rw [hc₁, hc₂, hc_cond]
      ring

/-- Equation (20), given the divergence chain rule with reference mean zero
and the identity changing the Gaussian reference mean to the conditional mean Q.

`DYQZero` is the average component divergence to the reference centered at
zero. `DYQ` is the average component divergence to the reference centered at
Q. `vQ` is Var(Q) in dimension one, or its trace in higher dimensions. -/
theorem component_divergence_identity
    (DY DYQZero DYQ IQY vQ v : ℝ)
    (hchain : DYQZero = IQY + DY)
    (hmean : DYQ = DYQZero - vQ / (2 * v)) :
    DY = DYQ + vQ / (2 * v) - IQY := by
  linarith

/-- Equation (21), the exact algebraic reassembly of the three component
divergence identities (20). The assumptions hD₁, hDT, hD₂ are (20) for Y₁, T,
and Y₂. All conditional divergences here are averaged over Q. -/
theorem reassembly_identity
    (β a b C vQ D₁ DT D₂ D₁Q DTQ D₂Q IQY₁ IQT IQY₂ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (hβ : β / b = 1 / a + (β - 1) / C)
    (hD₁ : D₁ = D₁Q + vQ / (2 * a) - IQY₁)
    (hDT : DT = DTQ + vQ / (2 * b) - IQT)
    (hD₂ : D₂ = D₂Q + vQ / (2 * C) - IQY₂) :
    β * DT - D₁ - (β - 1) * D₂ =
      (β * DTQ - D₁Q) + (IQY₁ - β * IQT) +
        (β - 1) * (IQY₂ - D₂Q) := by
  have hc_cond := conditional_variance_cancellation a b C β ha hb hC hβ
  calc
    β * DT - D₁ - (β - 1) * D₂ =
        (β * DTQ - D₁Q) + (IQY₁ - β * IQT) +
        (β - 1) * (IQY₂ - D₂Q) -
        vQ * ((β - 1) / (2 * C) + 1 / (2 * a) - β / (2 * b)) := by
          rw [hD₁, hDT, hD₂]
          ring
    _ = (β * DTQ - D₁Q) + (IQY₁ - β * IQT) +
        (β - 1) * (IQY₂ - D₂Q) := by rw [hc_cond]; ring

/-- The weighted divergence bound, from (21), the averaged version of (19),
and the two information inequalities (7), (8). `BC` is the same
posterior-mixture quantity B_C(ν) in both inequalities. -/
theorem weighted_divergence_le
    (β D₁ DT D₂ D₁Q DTQ D₂Q IQY₁ IQT IQY₂ BC : ℝ)
    (hβ : 1 ≤ β)
    (hReassembly : β * DT - D₁ - (β - 1) * D₂ =
      (β * DTQ - D₁Q) + (IQY₁ - β * IQT) + (β - 1) * (IQY₂ - D₂Q))
    (hRotation : β * DTQ ≤ D₁Q)
    (hPosterior : IQY₁ + (β - 1) * BC ≤ β * IQT)
    (hMixture : IQY₂ - D₂Q ≤ BC) :
    β * DT ≤ D₁ + (β - 1) * D₂ := by
  have hMixture' := mul_le_mul_of_nonneg_left hMixture (sub_nonneg.mpr hβ)
  linarith

open MeasureTheory in
/-- Integration of the pointwise weighted divergence comparison over the
original auxiliary U, without any measurable selection of a reproduction
variable Q across U-states. Only the three original conditional divergence
functions need be integrable. -/
theorem averaged_weighted_divergence_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (β : ℝ) (D₁ DT D₂ : Ω → ℝ)
    (hInt₁ : Integrable D₁ μ) (hIntT : Integrable DT μ)
    (hInt₂ : Integrable D₂ μ)
    (hPointwise : ∀ᵐ u ∂μ, β * DT u ≤ D₁ u + (β - 1) * D₂ u) :
    β * (∫ u, DT u ∂μ) ≤ (∫ u, D₁ u ∂μ) + (β - 1) * (∫ u, D₂ u ∂μ) := by
  have hL := hIntT.const_mul β
  have hR := hInt₁.add (hInt₂.const_mul (β - 1))
  calc
    β * (∫ u, DT u ∂μ) = ∫ u, β * DT u ∂μ :=
      (integral_const_mul β DT).symm
    _ ≤ ∫ u, D₁ u + (β - 1) * D₂ u ∂μ :=
      integral_mono_ae hL hR hPointwise
    _ = (∫ u, D₁ u ∂μ) + (β - 1) * (∫ u, D₂ u ∂μ) := by
      rw [integral_add hInt₁ (hInt₂.const_mul (β - 1)), integral_const_mul]

/-- The final priced-objective upper bound from (2) and the (averaged)
weighted divergence bound. This result does not assume that a supremum is
attained. -/
theorem priced_objective_le
    (Fval FG β D₂₀ D₁ DT D₂ : ℝ)
    (hDivergence : Fval - FG = -D₂₀ + β * DT - D₁ - (β - 1) * D₂)
    (hNonneg : 0 ≤ D₂₀)
    (hWeighted : β * DT ≤ D₁ + (β - 1) * D₂) :
    Fval ≤ FG := by
  linarith

/-- The final step D = Dᴳ = Fᴳ: the Gaussian trials are a subset of the
unrestricted trials, the physical Gaussian reference is admissible in that
subset, and it is an upper bound for all unrestricted trial values. No prior
existence or finiteness of a maximizing unrestricted trial is assumed. -/
theorem dual_eq_of_maximum
    (values gaussianValues : Set ℝ) (FG : ℝ)
    (hGaussian : FG ∈ gaussianValues)
    (hSubset : gaussianValues ⊆ values)
    (hUpper : ∀ x ∈ values, x ≤ FG) :
    sSup values = FG ∧ sSup gaussianValues = FG := by
  have hMem : FG ∈ values := hSubset hGaussian
  have hUpperG : ∀ x ∈ gaussianValues, x ≤ FG :=
    fun x hx => hUpper x (hSubset hx)
  have hBdd : BddAbove values := ⟨FG, hUpper⟩
  have hBddG : BddAbove gaussianValues := ⟨FG, hUpperG⟩
  constructor
  · exact le_antisymm (csSup_le ⟨FG, hMem⟩ hUpper) (le_csSup hBdd hMem)
  · exact le_antisymm (csSup_le ⟨FG, hGaussian⟩ hUpperG) (le_csSup hBddG hGaussian)

end GaussianZ.V11.Algebra
