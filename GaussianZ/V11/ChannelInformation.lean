import GaussianZ.V11.Part1
import GaussianZ.V11.RelativeEntropy

/-! # Data processing under independent addition -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal
namespace GaussianZ.V11
variable {n : ℕ} {U : Type*} [MeasurableSpace U]

/-- Adding independent noise to an output is a measurable pushforward of
the product of the original joint distribution with the noise. -/
theorem compProd_addIndependent (μ : Measure U) [IsProbabilityMeasure μ]
    (κ : Kernel U (Block n)) [IsMarkovKernel κ]
    (P : Measure (Block n)) [IsProbabilityMeasure P] :
    μ.compProd (addIndependent κ P) =
      ((μ.compProd κ).prod P).map (fun p : (U × Block n) × Block n => (p.1.1, p.1.2 + p.2)) := by
  let f : (U × Block n) × Block n → U × Block n := fun p => (p.1.1,p.1.2+p.2)
  have hf : Measurable f := by fun_prop
  ext s hs
  change _ = Measure.map f _ s
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs),
    Measure.lintegral_compProd ((measurable_measure_prodMk_left (ν := P)) (hf hs)),
    Measure.compProd_apply hs]
  apply lintegral_congr
  intro u
  rw [addIndependent_apply, independentSum, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs),
    Measure.prod_apply ((by fun_prop : Measurable (fun p : Block n × Block n => p.1+p.2)) (measurable_prodMk_left hs))]
  rfl

/-- Data processing inequality for Q→Y→Y+independent noise.  No finite-real
conversion is needed in this statement. -/
theorem mutualInformation_addIndependent_le (μ : Measure U) [IsProbabilityMeasure μ]
    (κ : Kernel U (Block n)) [IsMarkovKernel κ] (P : Measure (Block n)) [IsProbabilityMeasure P] :
    mutualInformation (μ.compProd (addIndependent κ P)) ≤ mutualInformation (μ.compProd κ) := by
  let ν := μ.bind ⇑κ
  let f : (U × Block n) × Block n → U × Block n := fun p => (p.1.1,p.1.2+p.2)
  have hf : Measurable f := by fun_prop
  have hν : (μ.compProd κ).map Prod.snd = ν := Measure.snd_compProd μ κ
  have hν' : (μ.compProd (addIndependent κ P)).map Prod.snd = independentSum ν P := by
    change (μ.compProd (addIndependent κ P)).snd = _
    rw [Measure.snd_compProd]
    exact bind_addIndependent μ κ P
  have hfst : (μ.compProd κ).map Prod.fst = μ := Measure.fst_compProd μ κ
  have hfst' : (μ.compProd (addIndependent κ P)).map Prod.fst = μ := Measure.fst_compProd μ _
  have hconst : addIndependent (Kernel.const U ν) P = Kernel.const U (independentSum ν P) := by
    ext1 u
    rw [addIndependent_apply, Kernel.const_apply, Kernel.const_apply]
  have href : ((μ.prod ν).prod P).map f = μ.prod (independentSum ν P) := by
    have h := compProd_addIndependent μ (Kernel.const U ν) P
    rw [Measure.compProd_const, hconst, Measure.compProd_const] at h
    exact h.symm
  unfold mutualInformation
  rw [hfst,hν,hfst',hν', compProd_addIndependent μ κ P, ← href]
  change klDiv (((μ.compProd κ).prod P).map f) (((μ.prod ν).prod P).map f) ≤ _
  refine (klDiv_map_le _ _ hf).trans ?_
  rw [RelativeEntropy.klDiv_prod_eq_add, klDiv_self, add_zero]

end GaussianZ.V11
