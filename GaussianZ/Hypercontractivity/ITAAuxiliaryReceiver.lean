/-
# Auxiliary-receiver chaining

The auxiliary receiver of Gohari--Nair is an extra degraded receiver inserted in a
channel chain.  This file formalises the accompanying data-processing statement:
composing two Markov channels cannot increase the mutual information between the
input and the output, and therefore neither can passing through an auxiliary receiver
and a further degradation.  The main declarations are `mutualInformation_comp_le`,
`klDiv_channel_chain_le` and `auxiliaryReceiver_chaining_le`.
-/
import GaussianZ.Hypercontractivity.ITAKLChain

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace GaussianZ.ITAAuxiliaryReceiver

variable {U X Y Z : Type*} [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- The channel `(u,x) ↦ (u, y)` with `y ~ η x`, i.e. `η` acting on the second coordinate. -/
def liftKernel (η : Kernel X Y) : Kernel (U × X) (U × Y) :=
  Kernel.prod (α := U × X) (β := U) (γ := Y)
    (Kernel.deterministic (fun p : U × X => p.1) measurable_fst)
    (η.comap (Prod.snd : U × X → X) measurable_snd)

instance liftKernel_isMarkovKernel (η : Kernel X Y) [IsMarkovKernel η] :
    IsMarkovKernel (liftKernel (U := U) η) := by
  unfold liftKernel; infer_instance

lemma liftKernel_apply (η : Kernel X Y) [IsMarkovKernel η] (p : U × X) :
    liftKernel η p = (Measure.dirac p.1).prod (η p.2) := by
  unfold liftKernel
  rw [Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply]

lemma liftKernel_compProd (η : Kernel X Y) [IsMarkovKernel η]
    (μ : Measure U) [IsProbabilityMeasure μ]
    (κ : Kernel U X) [IsMarkovKernel κ] :
    liftKernel η ∘ₘ (μ.compProd κ) = μ.compProd (η ∘ₖ κ) := by
  have : IsProbabilityMeasure (liftKernel η ∘ₘ (μ.compProd κ)) := inferInstance
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _)]
  rw [Measure.compProd_apply_prod hs ht]
  rw [Measure.lintegral_compProd]
  swap
  · exact Kernel.measurable_coe (liftKernel η) (hs.prod ht)
  simp_rw [liftKernel_apply, Measure.prod_prod s t, Measure.dirac_apply' _ hs]
  have hinner : ∀ a : U,
      (∫⁻ b, s.indicator 1 a * (η b) t ∂κ a) =
        s.indicator (fun a => ((η ∘ₖ κ) a) t) a := by
    intro a
    rw [lintegral_const_mul _ (Kernel.measurable_coe η ht)]
    rw [← Measure.bind_apply ht (Kernel.aemeasurable η)]
    rw [← Kernel.comp_apply]
    by_cases ha : a ∈ s <;> simp [Set.indicator, ha]
  simp_rw [hinner]
  rw [lintegral_indicator hs]


lemma liftKernel_comp_prod (η : Kernel X Y) [IsMarkovKernel η]
    (μ : Measure U) [IsProbabilityMeasure μ]
    (νX : Measure X) [IsProbabilityMeasure νX] :
    liftKernel η ∘ₘ (μ.prod νX) = μ.prod (η ∘ₘ νX) := by
  have : IsProbabilityMeasure (liftKernel η ∘ₘ (μ.prod νX)) := inferInstance
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _)]
  conv_lhs =>
    rw [show μ.prod νX = μ.compProd (Kernel.const U νX) from (Measure.compProd_const).symm]
  rw [Measure.lintegral_compProd]
  swap
  · exact Kernel.measurable_coe (liftKernel η) (hs.prod ht)
  simp_rw [liftKernel_apply, Kernel.const_apply]
  simp_rw [Measure.prod_prod s t, Measure.dirac_apply' _ hs]
  have hinner : ∀ a : U,
      (∫⁻ b, s.indicator 1 a * (η b) t ∂νX) =
        s.indicator (fun a => (η ∘ₘ νX) t) a := by
    intro a
    rw [lintegral_const_mul _ (Kernel.measurable_coe η ht)]
    rw [← Measure.bind_apply ht (Kernel.aemeasurable η)]
    by_cases ha : a ∈ s <;> simp [Set.indicator, ha]
  simp_rw [hinner]
  rw [lintegral_indicator hs]
  rw [setLIntegral_const, mul_comm]

/-- Data processing for mutual information under an arbitrary Markov kernel:
processing the output of a channel cannot increase the information it carries
about the input. -/
theorem mutualInformation_comp_le
    (μ : Measure U) [IsProbabilityMeasure μ]
    (κ : Kernel U X) [IsMarkovKernel κ]
    (η : Kernel X Y) [IsMarkovKernel η] :
    GaussianZ.ITAKLChain.mutualInformation (μ.compProd (η ∘ₖ κ))
      ≤ GaussianZ.ITAKLChain.mutualInformation (μ.compProd κ) := by
  let K : Kernel (U × X) (U × Y) := liftKernel (U := U) η
  have h := InformationTheory.klDiv_comp_right_le (μ := μ.compProd κ)
    (ν := μ.prod (μ.bind κ)) K
  calc
    GaussianZ.ITAKLChain.mutualInformation (μ.compProd (η ∘ₖ κ))
        = klDiv (μ.compProd (η ∘ₖ κ)) (μ.prod ((η ∘ₖ κ) ∘ₘ μ)) := by
          unfold GaussianZ.ITAKLChain.mutualInformation
          rw [Measure.fst_compProd, Measure.snd_compProd]
    _ = klDiv (K ∘ₘ (μ.compProd κ)) (K ∘ₘ (μ.prod (μ.bind κ))) := by
          rw [liftKernel_compProd, liftKernel_comp_prod]
          rw [show μ.bind κ = κ ∘ₘ μ from rfl]
          rw [← Measure.comp_assoc]
    _ ≤ klDiv (μ.compProd κ) (μ.prod (μ.bind κ)) := h
    _ = GaussianZ.ITAKLChain.mutualInformation (μ.compProd κ) := by
          unfold GaussianZ.ITAKLChain.mutualInformation
          rw [Measure.fst_compProd, Measure.snd_compProd]


/-- The data-processing inequality along a chain of two channels: passing first
through `κ` and then through `η` cannot reduce the available information. -/
theorem klDiv_channel_chain_le
    (μ ν : Measure U) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ : Kernel U X) [IsMarkovKernel κ]
    (η : Kernel X Y) [IsMarkovKernel η] :
    klDiv (η ∘ₘ (κ ∘ₘ μ)) (η ∘ₘ (κ ∘ₘ ν)) ≤ klDiv μ ν := by
  calc
    klDiv (η ∘ₘ (κ ∘ₘ μ)) (η ∘ₘ (κ ∘ₘ ν)) ≤ klDiv (κ ∘ₘ μ) (κ ∘ₘ ν) :=
      InformationTheory.klDiv_comp_right_le (μ := κ ∘ₘ μ) (ν := κ ∘ₘ ν) η
    _ ≤ klDiv μ ν := InformationTheory.klDiv_comp_right_le (μ := μ) (ν := ν) κ

/-- **Auxiliary-receiver chaining.**  If the input `U` is sent through `κ`, the
output `X` is passed to an auxiliary receiver through `η`, and the resulting
state `Y` is further degraded through `θ`, then the information about `U` that
survives at the final receiver is at most that at the original output `X`. -/
theorem auxiliaryReceiver_chaining_le
    (μ : Measure U) [IsProbabilityMeasure μ]
    (κ : Kernel U X) [IsMarkovKernel κ]
    (η : Kernel X Y) [IsMarkovKernel η]
    (θ : Kernel Y Z) [IsMarkovKernel θ] :
    GaussianZ.ITAKLChain.mutualInformation (μ.compProd ((θ ∘ₖ η) ∘ₖ κ))
      ≤ GaussianZ.ITAKLChain.mutualInformation (μ.compProd κ) := by
  calc
    GaussianZ.ITAKLChain.mutualInformation (μ.compProd ((θ ∘ₖ η) ∘ₖ κ))
        = GaussianZ.ITAKLChain.mutualInformation (μ.compProd (θ ∘ₖ (η ∘ₖ κ))) := by
          rw [Kernel.comp_assoc]
    _ ≤ GaussianZ.ITAKLChain.mutualInformation (μ.compProd (η ∘ₖ κ)) :=
      mutualInformation_comp_le μ (η ∘ₖ κ) θ
    _ ≤ GaussianZ.ITAKLChain.mutualInformation (μ.compProd κ) :=
      mutualInformation_comp_le μ κ η

end GaussianZ.ITAAuxiliaryReceiver


