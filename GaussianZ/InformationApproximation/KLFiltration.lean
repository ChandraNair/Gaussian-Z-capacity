import Mathlib

/-!
# KL divergence along a generating filtration

This file proves the finite-partition approximation used by finite-alphabet
channel coding directly from Fatou's lemma and data processing.  No
`ENNReal.toReal` limit is used.
-/

namespace GaussianZ.InformationApproximation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open InformationTheory

/-- Relative entropy is the limit of its restrictions to a generating
filtration.  The upper bound is data processing and the lower bound is Fatou's
lemma applied to the conditional-expectation form of the Radon--Nikodym
derivative. -/
theorem tendsto_klDiv_trim_filtration
    {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ℱ : Filtration ℕ m₀)
    (hμν : μ ≪ ν) (hgen : (⨆ n, (ℱ n : MeasurableSpace Ω)) = m₀) :
    Tendsto (fun n ↦ klDiv (μ.trim (ℱ.le n)) (ν.trim (ℱ.le n))) atTop
      (nhds (klDiv μ ν)) := by
  let f : Ω → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
  let K : ℕ → Ω → ℝ≥0∞ := fun n x ↦
    ENNReal.ofReal (klFun ((ν[f | ℱ n]) x))
  let Kinfty : Ω → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (klFun (f x))
  have hfint : Integrable f ν := Measure.integrable_toReal_rnDeriv
  have hfmeas : StronglyMeasurable[⨆ n, (ℱ n : MeasurableSpace Ω)] f := by
    rw [hgen]
    exact (Measure.measurable_rnDeriv μ ν).ennreal_toReal.stronglyMeasurable
  have hKmeas (n : ℕ) : Measurable (K n) := by
    apply Measurable.ennreal_ofReal
    exact measurable_klFun.comp
      (stronglyMeasurable_condExp.mono (ℱ.le n)).measurable
  have hdiv (n : ℕ) :
      klDiv (μ.trim (ℱ.le n)) (ν.trim (ℱ.le n)) = ∫⁻ x, K n x ∂ν := by
    rw [klDiv_eq_lintegral_klFun_of_ac ((hμν.trim (ℱ.le n)))]
    rw [lintegral_trim_ae (μ := ν) (ℱ.le n) (by fun_prop)]
    apply lintegral_congr_ae
    filter_upwards [ae_of_ae_trim (ℱ.le n)
      (toReal_rnDeriv_trim (ℱ.le n) hμν)] with x hx
    exact congrArg (fun t : ℝ ↦ ENNReal.ofReal (klFun t)) hx
  have hconv : ∀ᵐ x ∂ν, Tendsto (fun n ↦ K n x) atTop (nhds (Kinfty x)) := by
    filter_upwards [hfint.tendsto_ae_condExp hfmeas] with x hx
    exact ENNReal.tendsto_ofReal ((continuous_klFun.tendsto (f x)).comp hx)
  have hfull : klDiv μ ν ≤ liminf
      (fun n ↦ klDiv (μ.trim (ℱ.le n)) (ν.trim (ℱ.le n))) atTop := by
    rw [klDiv_eq_lintegral_klFun_of_ac hμν]
    calc
      (∫⁻ x, Kinfty x ∂ν) = ∫⁻ x, liminf (fun n ↦ K n x) atTop ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [hconv] with x hx
        exact hx.liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ x, K n x ∂ν) atTop :=
        lintegral_liminf_le' (fun n ↦ (hKmeas n).aemeasurable)
      _ = liminf (fun n ↦ klDiv (μ.trim (ℱ.le n)) (ν.trim (ℱ.le n))) atTop := by
        simp only [← hdiv]
  have hupper : limsup
      (fun n ↦ klDiv (μ.trim (ℱ.le n)) (ν.trim (ℱ.le n))) atTop ≤ klDiv μ ν := by
    exact limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall (fun n ↦ klDiv_trim_le μ ν (ℱ.le n)))
  exact tendsto_of_le_liminf_of_limsup_le hfull hupper

end

end GaussianZ.InformationApproximation

#print axioms GaussianZ.InformationApproximation.tendsto_klDiv_trim_filtration
