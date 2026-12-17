import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Independence.Basic

namespace GaussianZ.ProductInformationDensity

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

universe u v

/-- Radon--Nikodym derivatives multiply on a genuine product experiment. -/
lemma rnDeriv_prod_of_ac {A : Type u} {B : Type v}
    [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ ξ : Measure B) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    (hμν : μ ≪ ν) (hρξ : ρ ≪ ξ) :
    (μ.prod ρ).rnDeriv (ν.prod ξ) =ᵐ[ν.prod ξ]
      fun p ↦ μ.rnDeriv ν p.1 * ρ.rnDeriv ξ p.2 := by
  let f : A × B → ℝ≥0∞ := fun p ↦ μ.rnDeriv ν p.1 * ρ.rnDeriv ξ p.2
  have hf : Measurable f :=
    ((Measure.measurable_rnDeriv _ _).comp measurable_fst).mul
      ((Measure.measurable_rnDeriv _ _).comp measurable_snd)
  have hμ : μ = ν.withDensity (μ.rnDeriv ν) :=
    (Measure.withDensity_rnDeriv_eq μ ν hμν).symm
  have hρ : ρ = ξ.withDensity (ρ.rnDeriv ξ) :=
    (Measure.withDensity_rnDeriv_eq ρ ξ hρξ).symm
  have hprod : μ.prod ρ = (ν.prod ξ).withDensity f := by
    rw [hμ, hρ, prod_withDensity (Measure.measurable_rnDeriv _ _)
      (Measure.measurable_rnDeriv _ _)]
  rw [hprod]
  exact Measure.rnDeriv_withDensity _ hf


lemma absolutelyContinuous_pi_of_ac {α : Type u} [MeasurableSpace α]
    {n : ℕ} (μ ν : Fin n → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hAC : ∀ i, μ i ≪ ν i) : Measure.pi μ ≪ Measure.pi ν := by
  induction n with
  | zero =>
      let x : Fin 0 → α := isEmptyElim
      rw [Measure.pi_of_empty μ x, Measure.pi_of_empty ν x]
  | succ n ih =>
      let e : (Fin (n + 1) → α) ≃ᵐ α × (Fin n → α) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
      have hμ := measurePreserving_piFinSuccAbove μ 0
      have hν := measurePreserving_piFinSuccAbove ν 0
      have hscalar : μ 0 ≪ ν 0 := hAC 0
      have htail : Measure.pi (fun i ↦ μ (Fin.succAbove 0 i)) ≪
          Measure.pi (fun i ↦ ν (Fin.succAbove 0 i)) :=
        ih (fun i ↦ μ (Fin.succAbove 0 i)) (fun i ↦ ν (Fin.succAbove 0 i))
          (fun i ↦ hAC (Fin.succAbove 0 i))
      have hm : (Measure.pi μ).map e ≪ (Measure.pi ν).map e := by
        rw [hμ.map_eq, hν.map_eq]
        exact Measure.AbsolutelyContinuous.prod hscalar htail
      have hs := e.symm.measurableEmbedding.absolutelyContinuous_map hm
      simp_rw [Measure.map_map e.symm.measurable e.measurable] at hs
      simp_rw [MeasurableEquiv.symm_comp_self, Measure.map_id] at hs
      exact hs

/-- Finite products of absolutely continuous probability laws are absolutely
continuous, with the coordinate product as RN derivative a.e. -/
lemma rnDeriv_pi_of_ac {α : Type u} [MeasurableSpace α]
    {n : ℕ} (μ ν : Fin n → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hAC : ∀ i, μ i ≪ ν i) :
    (Measure.pi μ).rnDeriv (Measure.pi ν) =ᵐ[Measure.pi ν]
      fun x ↦ ∏ i, (μ i).rnDeriv (ν i) (x i) := by
  induction n with
  | zero =>
      let x : Fin 0 → α := isEmptyElim
      rw [Measure.pi_of_empty μ x, Measure.pi_of_empty ν x]
      simpa using (Measure.rnDeriv_self (Measure.dirac x))
  | succ n ih =>
      let μ₀ : Measure α := μ 0
      let ν₀ : Measure α := ν 0
      let μt : Fin n → Measure α := fun i ↦ μ (Fin.succAbove 0 i)
      let νt : Fin n → Measure α := fun i ↦ ν (Fin.succAbove 0 i)
      let e : (Fin (n + 1) → α) ≃ᵐ α × (Fin n → α) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
      have hμ := measurePreserving_piFinSuccAbove μ 0
      have hν := measurePreserving_piFinSuccAbove ν 0
      have htail : Measure.pi μt ≪ Measure.pi νt :=
        absolutelyContinuous_pi_of_ac μt νt (fun i ↦ hAC (Fin.succAbove 0 i))
      have hi := ih μt νt (fun i ↦ hAC (Fin.succAbove 0 i))
      have hp := rnDeriv_prod_of_ac μ₀ ν₀ (Measure.pi μt) (Measure.pi νt) (hAC 0) htail
      have hiProd := (measurePreserving_snd (μ := ν₀) (ν := Measure.pi νt)).quasiMeasurePreserving.ae_eq_comp hi
      have hp2 : (fun q : α × (Fin n → α) ↦ (μ₀.prod (Measure.pi μt)).rnDeriv (ν₀.prod (Measure.pi νt)) q) =ᵐ[ν₀.prod (Measure.pi νt)]
          (fun q ↦ μ₀.rnDeriv ν₀ q.1 *
            ∏ i, (μt i).rnDeriv (νt i) (q.2 i)) := by
        filter_upwards [hp, hiProd] with q hq hiq
        simp only [Function.comp_apply] at hiq
        rw [hq, hiq]
      have htransport := e.measurableEmbedding.rnDeriv_map (Measure.pi μ) (Measure.pi ν)
      rw [hμ.map_eq, hν.map_eq] at htransport
      have hmap : Measure.map e (Measure.pi ν) = ν₀.prod (Measure.pi νt) := hν.map_eq
      rw [← hmap, Filter.EventuallyEq, e.measurableEmbedding.ae_map_iff,
        ← Filter.EventuallyEq] at hp2
      rw [hmap] at hp2
      filter_upwards [htransport, hp2] with x hx hxp
      rw [← hx, hxp, Fin.prod_univ_succAbove _ 0]
      have he0 : (e x).1 = x 0 := rfl
      have het (i : Fin n) : (e x).2 i = x (Fin.succAbove 0 i) := rfl
      simp only [μ₀, ν₀, μt, νt, he0, het]

end GaussianZ.ProductInformationDensity

#print axioms GaussianZ.ProductInformationDensity.rnDeriv_prod_of_ac
#print axioms GaussianZ.ProductInformationDensity.absolutelyContinuous_pi_of_ac
#print axioms GaussianZ.ProductInformationDensity.rnDeriv_pi_of_ac
