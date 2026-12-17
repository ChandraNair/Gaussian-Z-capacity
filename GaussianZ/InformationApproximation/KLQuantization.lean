import GaussianZ.InformationApproximation.KLFiltration

/-!
# Relative entropy of mapped finite-alphabet laws

The restriction theorem in `KLFiltration` is transported to actual pushforward
measures.  Thus later applications concern the laws seen by finite DMC codes,
not only measures on a smaller measurable space.
-/

namespace GaussianZ.InformationApproximation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open InformationTheory

/-- Mapping a measure out of a comap restriction is just its ordinary
pushforward. -/
lemma map_trim_comap {Ω β : Type*} {m₀ : MeasurableSpace Ω}
    [MeasurableSpace β] (μ : Measure Ω) {q : Ω → β} (hq : Measurable q) :
    @Measure.map Ω β (MeasurableSpace.comap q inferInstance) inferInstance q
        (@Measure.trim Ω (MeasurableSpace.comap q inferInstance) m₀ μ
          (measurable_iff_comap_le.mp hq)) =
      @Measure.map Ω β m₀ inferInstance q μ := by
  have hq' : @Measurable Ω β (MeasurableSpace.comap q inferInstance) inferInstance q :=
    measurable_iff_comap_le.mpr le_rfl
  rw [trim_eq_map (measurable_iff_comap_le.mp hq)]
  rw [Measure.map_map hq' (measurable_id'' (measurable_iff_comap_le.mp hq))]
  rfl

/-- Actual finite-alphabet pushforward relative entropies converge to the
continuous-alphabet value whenever the partition comaps form a generating
filtration.  Finite codomain types are not needed for the measure-theoretic
statement; they can be supplied by a DMC application. -/
theorem tendsto_klDiv_map_of_comap_filtration
    {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] (q : ∀ n, Ω → β n)
    (hle : ∀ n, MeasurableSpace.comap (q n) inferInstance ≤ m₀)
    (hmono : Monotone (fun n ↦ MeasurableSpace.comap (q n) inferInstance))
    (hgen : (⨆ n, MeasurableSpace.comap (q n) inferInstance) = m₀)
    (hμν : μ ≪ ν) :
    Tendsto (fun n ↦ klDiv (μ.map (q n)) (ν.map (q n))) atTop
      (nhds (klDiv μ ν)) := by
  let ℱ : Filtration ℕ m₀ :=
    { seq := fun n ↦ MeasurableSpace.comap (q n) inferInstance
      mono' := hmono
      le' := hle }
  have hq (n : ℕ) : Measurable (q n) := measurable_iff_comap_le.mpr (hle n)
  let f : Ω → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
  let K : ℕ → Ω → ℝ≥0∞ := fun n x ↦
    ENNReal.ofReal (klFun ((ν[f | MeasurableSpace.comap (q n) inferInstance]) x))
  let Kinfty : Ω → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (klFun (f x))
  have hfint : Integrable f ν := Measure.integrable_toReal_rnDeriv
  have hfmeas : StronglyMeasurable[⨆ n, (ℱ n : MeasurableSpace Ω)] f := by
    rw [hgen]
    exact (Measure.measurable_rnDeriv μ ν).ennreal_toReal.stronglyMeasurable
  have hKmeas (n : ℕ) : Measurable (K n) := by
    apply Measurable.ennreal_ofReal
    exact measurable_klFun.comp
      (stronglyMeasurable_condExp.mono (hle n)).measurable
  have hdiv (n : ℕ) : klDiv (μ.map (q n)) (ν.map (q n)) = ∫⁻ x, K n x ∂ν := by
    rw [klDiv_eq_lintegral_klFun_of_ac (hμν.map (hq n))]
    rw [lintegral_map (by fun_prop) (hq n)]
    apply lintegral_congr_ae
    filter_upwards [toReal_rnDeriv_map hμν (hq n)] with x hx
    exact congrArg (fun t : ℝ ↦ ENNReal.ofReal (klFun t)) hx
  have hconv : ∀ᵐ x ∂ν, Tendsto (fun n ↦ K n x) atTop (nhds (Kinfty x)) := by
    filter_upwards [hfint.tendsto_ae_condExp hfmeas] with x hx
    exact ENNReal.tendsto_ofReal ((continuous_klFun.tendsto (f x)).comp hx)
  have hfull : klDiv μ ν ≤ liminf
      (fun n ↦ klDiv (μ.map (q n)) (ν.map (q n))) atTop := by
    rw [klDiv_eq_lintegral_klFun_of_ac hμν]
    calc
      (∫⁻ x, Kinfty x ∂ν) = ∫⁻ x, liminf (fun n ↦ K n x) atTop ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [hconv] with x hx
        exact hx.liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ x, K n x ∂ν) atTop :=
        lintegral_liminf_le' (fun n ↦ (hKmeas n).aemeasurable)
      _ = liminf (fun n ↦ klDiv (μ.map (q n)) (ν.map (q n))) atTop := by
        simp only [← hdiv]
  have hupper : limsup (fun n ↦ klDiv (μ.map (q n)) (ν.map (q n))) atTop ≤
      klDiv μ ν := by
    exact limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall (fun n ↦ klDiv_map_le μ ν (hq n)))
  exact tendsto_of_le_liminf_of_limsup_le hfull hupper

end

end GaussianZ.InformationApproximation

#print axioms GaussianZ.InformationApproximation.map_trim_comap
#print axioms GaussianZ.InformationApproximation.tendsto_klDiv_map_of_comap_filtration
