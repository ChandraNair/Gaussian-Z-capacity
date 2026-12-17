import Mathlib
import GaussianZ.GaussianReference
import GaussianZ.Coding.WeightedInformation

/-! # Finite products of Gaussian mean shifts -/

namespace GaussianZ.ProductGaussian

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.WeightedInformation GaussianZ.GaussianReference

/-- KL divergence of two product laws splits over the two factors. -/
theorem klDiv_prod_two {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace A] [StandardBorelSpace B]
    (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ ξ : Measure B) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ] :
    InformationTheory.klDiv (μ.prod ρ) (ν.prod ξ) =
      InformationTheory.klDiv μ ν + InformationTheory.klDiv ρ ξ := by
  rw [← Measure.compProd_const, ← Measure.compProd_const,
    InformationTheory.klDiv_compProd_eq_add]
  congr 1
  by_cases h_ac : μ ⊗ₘ Kernel.const A ρ ≪ μ ⊗ₘ Kernel.const A ξ
  · have hprod : μ.prod ρ ≪ μ.prod ξ := by
      simpa only [Measure.compProd_const] using h_ac
    simpa only [Measure.compProd_const] using GaussianZ.RDAudit.klDiv_prod_right μ ρ ξ hprod
  · have hρ : ¬ρ ≪ ξ := by
      intro h
      apply h_ac
      have hprod : μ.prod ρ ≪ μ.prod ξ :=
        Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl h
      simpa only [Measure.compProd_const] using hprod
    rw [InformationTheory.klDiv_of_not_ac h_ac, InformationTheory.klDiv_of_not_ac hρ]

/-- Exact product Gaussian mean-shift divergence, with the empty product
handled explicitly. -/
theorem klDiv_pi_gaussianReal_mean_shift {n : ℕ} (x : Fin n → ℝ) :
    InformationTheory.klDiv (Measure.pi fun i ↦ gaussianReal (x i) 1)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
        ∑ i, ENNReal.ofReal (x i ^ 2 / 2) := by
  induction n with
  | zero =>
      have h : (Measure.pi fun i : Fin 0 ↦ gaussianReal (x i) 1) =
          Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 1 := by
        congr 1
        funext i
        exact Fin.elim0 i
      rw [h]
      exact InformationTheory.klDiv_self _
  | succ n ih =>
      let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hμ := measurePreserving_piFinSuccAbove (fun i ↦ gaussianReal (x i) 1) 0
      have hν := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) 0
      change InformationTheory.klDiv (Measure.pi fun i ↦ gaussianReal (x i) 1)
        (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1) = _
      rw [← klDiv_map_measurableEquiv _ _ e, hμ.map_eq, hν.map_eq, klDiv_prod_two,
        klDiv_gaussianReal_mean_shift, ih (fun i ↦ x (Fin.succAbove 0 i)),
        Fin.sum_univ_succAbove]

end
end GaussianZ.ProductGaussian

namespace GaussianZ.ProductGaussian

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.WeightedInformation GaussianZ.GaussianReference
open GaussianZ.RegularChannel GaussianZ.RDAudit GaussianZ.InformationFiniteness

/-- Every finite product of nondegenerate scalar Gaussians is absolutely
continuous with respect to the standard product Gaussian. -/
theorem absolutelyContinuous_pi_gaussianReal_mean_shift {n : ℕ} (x : Fin n → ℝ) :
    Measure.pi (fun i ↦ gaussianReal (x i) 1) ≪
      Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
  induction n with
  | zero =>
      have h : (Measure.pi fun i : Fin 0 ↦ gaussianReal (x i) 1) =
          Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 1 := by
        congr 1
        funext i
        exact Fin.elim0 i
      rw [h]
  | succ n ih =>
      let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hμ := measurePreserving_piFinSuccAbove (fun i ↦ gaussianReal (x i) 1) 0
      have hν := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) 0
      have hscalar : gaussianReal (x 0) 1 ≪ gaussianReal 0 1 :=
        (gaussianReal_absolutelyContinuous (x 0) one_ne_zero).trans
          (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
      have htail : (Measure.pi fun i : Fin n ↦ gaussianReal (x (Fin.succAbove 0 i)) 1) ≪
          Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := ih (fun i ↦ x (Fin.succAbove 0 i))
      have hm : (Measure.pi fun i : Fin (n + 1) ↦ gaussianReal (x i) 1).map e ≪
          (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1).map e := by
        rw [hμ.map_eq, hν.map_eq]
        exact Measure.AbsolutelyContinuous.prod hscalar htail
      have hs := e.symm.measurableEmbedding.absolutelyContinuous_map hm
      simp_rw [Measure.map_map e.symm.measurable e.measurable] at hs
      simp_rw [MeasurableEquiv.symm_comp_self, Measure.map_id] at hs
      exact hs

/-- Finite-coordinate unit-noise AWGN kernel. -/
noncomputable def piAWGNKernel {n : ℕ} : Kernel (Fin n → ℝ) (Fin n → ℝ) :=
  memorylessKernel (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
    (fun p ↦ p.1 + p.2) measurable_add

instance piAWGNKernel.instIsMarkovKernel {n : ℕ} : IsMarkovKernel (piAWGNKernel (n := n)) := by
  rw [piAWGNKernel]
  infer_instance

instance piAWGNKernel.instIsFiniteKernel {n : ℕ} : IsFiniteKernel (piAWGNKernel (n := n)) := by
  rw [piAWGNKernel]
  infer_instance

@[simp] theorem piAWGNKernel_apply {n : ℕ} (x : Fin n → ℝ) :
    piAWGNKernel x = Measure.pi fun i ↦ gaussianReal (x i) 1 := by
  rw [piAWGNKernel, memorylessKernel_apply_measure]
  have hmap := Measure.pi_map_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1)
    (f := fun i z ↦ x i + z) (fun i ↦ (measurable_const_add (x i)).aemeasurable)
  have hfun : (fun z : Fin n → ℝ ↦ x + z) = fun z i ↦ x i + z i := by
    funext z i
    rfl
  rw [hfun]
  simpa only [zero_add, gaussianReal_map_const_add] using hmap

/-- Exact averaged finite-coordinate Gaussian reference divergence. -/
theorem klDiv_compProd_piAWGN {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] :
    InformationTheory.klDiv (μ ⊗ₘ piAWGNKernel)
      (μ.prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) =
        ∫⁻ x, ∑ i, ENNReal.ofReal (x i ^ 2 / 2) ∂μ := by
  have hκξ : ∀ x : Fin n → ℝ, piAWGNKernel x ≪
      Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
    intro x
    rw [piAWGNKernel_apply]
    exact absolutelyContinuous_pi_gaussianReal_mean_shift x
  have h_ac : μ ⊗ₘ piAWGNKernel ≪
      μ ⊗ₘ Kernel.const (Fin n → ℝ) (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
    Measure.absolutelyContinuous_compProd_right_iff.2 (ae_of_all μ hκξ)
  rw [← Measure.compProd_const,
    klDiv_compProd_right_eq_lintegral μ piAWGNKernel
      (Kernel.const (Fin n → ℝ) (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) h_ac]
  apply lintegral_congr
  intro x
  rw [piAWGNKernel_apply, Kernel.const_apply, klDiv_pi_gaussianReal_mean_shift]

/-- Finite coordinate second moments imply finite block AWGN MI. -/
theorem piAWGN_mi_ne_top {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hmoment : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2 / 2) μ) :
    InformationTheory.klDiv (μ ⊗ₘ piAWGNKernel) (μ.prod (μ ⊗ₘ piAWGNKernel).snd) ≠ ∞ := by
  apply (klDiv_mi_ne_top_of_reference_ne_top μ piAWGNKernel
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ?_).1
  rw [klDiv_compProd_piAWGN]
  have hnonneg : 0 ≤ᵐ[μ] fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2 / 2 :=
    ae_of_all μ fun x ↦ by positivity
  have hsum : ∀ x : Fin n → ℝ, (∑ i, ENNReal.ofReal (x i ^ 2 / 2)) =
      ENNReal.ofReal (∑ i, x i ^ 2 / 2) := by
    intro x
    exact (ENNReal.ofReal_sum_of_nonneg (f := fun i ↦ x i ^ 2 / 2)
      (fun i (_ : i ∈ Finset.univ) ↦ div_nonneg (sq_nonneg (x i)) (by norm_num))).symm
  simp_rw [hsum]
  rw [← ofReal_integral_eq_lintegral_ofReal hmoment hnonneg]
  exact ENNReal.ofReal_ne_top

end
end GaussianZ.ProductGaussian
