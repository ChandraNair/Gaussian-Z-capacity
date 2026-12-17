import Mathlib
import GaussianZ.Legacy.RDChainRules

/-!
# Mutual-information finiteness from a finite reference divergence

For `P = μ ⊗ₘ κ`, `ν = P.snd`, `R = μ.prod ν`, and `S = μ.prod ξ`, finiteness
of `D(P‖S)` implies finiteness of `D(ν‖ξ)` by second-marginal DPI and then
finiteness of the actual mutual information `D(P‖R)`.  All log-likelihood
integrability and absolute-continuity conditions are proved from that finite
KL hypothesis.
-/

namespace GaussianZ.InformationFiniteness

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-- Divide out a reference measure with almost-everywhere positive RN
 derivative. -/
theorem absolutelyContinuous_of_rnDeriv_pos {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω]
    (P R S : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    [IsProbabilityMeasure S] (hPS : P ≪ S) (hRS : R ≪ S)
    (hpos : ∀ᵐ x ∂P, 0 < R.rnDeriv S x) : P ≪ R := by
  refine Measure.AbsolutelyContinuous.mk (fun s hs hRs ↦ ?_)
  have hzero : R.rnDeriv S =ᵐ[S.restrict s] 0 := by
    rw [← lintegral_eq_zero_iff (Measure.measurable_rnDeriv R S),
      ← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq R S hRS, hRs]
  have hzP : ∀ᵐ x ∂P.restrict s, R.rnDeriv S x = 0 := (hPS.restrict s).ae_le hzero
  have hpP : ∀ᵐ x ∂P.restrict s, 0 < R.rnDeriv S x :=
    (ae_restrict_iff' hs).2 (hpos.mono fun x hx _ ↦ hx)
  have hfalse : ∀ᵐ x ∂P.restrict s, False := by
    filter_upwards [hzP, hpP] with x hz hp
    rw [hz] at hp
    exact (lt_irrefl 0 hp)
  have hz : P.restrict s = 0 := by
    rw [← ae_eq_bot]
    simpa only [eventually_false_iff_eq_bot] using hfalse
  exact Measure.restrict_eq_zero.mp hz

/-- **Finite reference divergence implies finite mutual information.**  The
second conclusion records the output-marginal finiteness used in the proof. -/
theorem klDiv_mi_ne_top_of_reference_ne_top
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (ξ : Measure Y) [IsProbabilityMeasure ξ]
    (href : InformationTheory.klDiv (μ ⊗ₘ κ) (μ.prod ξ) ≠ ∞) :
    InformationTheory.klDiv (μ ⊗ₘ κ) (μ.prod (μ ⊗ₘ κ).snd) ≠ ∞ ∧
      InformationTheory.klDiv (μ ⊗ₘ κ).snd ξ ≠ ∞ := by
  let P : Measure (X × Y) := μ ⊗ₘ κ
  let ν : Measure Y := P.snd
  let R : Measure (X × Y) := μ.prod ν
  let S : Measure (X × Y) := μ.prod ξ
  have hPS : P ≪ S := (InformationTheory.klDiv_ne_top_iff.mp href).1
  have hiPS : Integrable (llr P S) P := (InformationTheory.klDiv_ne_top_iff.mp href).2
  have hDPS : InformationTheory.klDiv ν ξ ≤ InformationTheory.klDiv P S := by
    have h := InformationTheory.klDiv_map_le P S measurable_snd
    have hmapS : S.map Prod.snd = ξ := by
      simpa only [S, measure_univ, one_smul] using Measure.map_snd_prod (μ := μ) (ν := ξ)
    rw [hmapS] at h
    exact h
  have h_marginal : InformationTheory.klDiv ν ξ ≠ ∞ := by
    apply ne_of_lt
    exact hDPS.trans_lt (lt_top_iff_ne_top.mpr href)
  have hνξ : ν ≪ ξ := (InformationTheory.klDiv_ne_top_iff.mp h_marginal).1
  have hiνξ : Integrable (llr ν ξ) ν := (InformationTheory.klDiv_ne_top_iff.mp h_marginal).2
  have hRS : R ≪ S := Measure.AbsolutelyContinuous.prod
    Measure.AbsolutelyContinuous.rfl hνξ
  have h_out_int : Integrable (fun p : X × Y ↦ llr ν ξ p.2) P := by
    have hiff := integrable_map_measure (μ := P) (f := Prod.snd) (g := llr ν ξ)
      (by fun_prop) measurable_snd.aemeasurable
    change Integrable (llr ν ξ) (P.map Prod.snd) at hiνξ
    exact hiff.mp hiνξ
  have h_out_pos : ∀ᵐ p ∂P, 0 < ν.rnDeriv ξ p.2 := by
    apply (ae_map_iff (μ := P) (f := Prod.snd)
      (p := fun y ↦ 0 < ν.rnDeriv ξ y) measurable_snd.aemeasurable (by measurability)).mp
    exact Measure.rnDeriv_pos hνξ
  have h_ref_deriv : R.rnDeriv S =ᵐ[S] fun p ↦ ν.rnDeriv ξ p.2 := by
    exact GaussianZ.RDAudit.rnDeriv_prod_right μ ν ξ
  have hpos : ∀ᵐ p ∂P, 0 < R.rnDeriv S p := by
    filter_upwards [hPS.ae_le h_ref_deriv, h_out_pos] with p href' hout
    rw [href']
    exact hout
  have hPR : P ≪ R := absolutelyContinuous_of_rnDeriv_pos P R S hPS hRS hpos
  have h_mul : P.rnDeriv R * R.rnDeriv S =ᵐ[R] P.rnDeriv S :=
    Measure.rnDeriv_mul_rnDeriv' hRS
  have h_out_top : ∀ᵐ p ∂P, ν.rnDeriv ξ p.2 ≠ ∞ := by
    apply (ae_map_iff (μ := P) (f := Prod.snd)
      (p := fun y ↦ ν.rnDeriv ξ y ≠ ∞) measurable_snd.aemeasurable (by measurability)).mp
    exact hνξ (Measure.rnDeriv_ne_top ν ξ)
  have h_log : (fun p ↦ llr P R p) =ᵐ[P]
      fun p ↦ llr P S p - llr ν ξ p.2 := by
    filter_upwards [hPR h_mul, hPS h_ref_deriv, Measure.rnDeriv_pos hPR,
      hPR (Measure.rnDeriv_ne_top P R), h_out_pos, h_out_top] with p hmul href'
      hpos' htop houtpos houttop
    have hz₁ : (P.rnDeriv R p).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hpos'.ne', htop⟩
    have hz₂ : (ν.rnDeriv ξ p.2).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨houtpos.ne', houttop⟩
    change Real.log ((P.rnDeriv R p).toReal) =
      Real.log ((P.rnDeriv S p).toReal) - Real.log ((ν.rnDeriv ξ p.2).toReal)
    rw [← hmul, Pi.mul_apply, href', ENNReal.toReal_mul, Real.log_mul hz₁ hz₂]
    ring
  have hiPR : Integrable (llr P R) P := by
    apply Integrable.congr (hiPS.sub h_out_int)
    exact h_log.symm
  have h_info : InformationTheory.klDiv P R ≠ ∞ :=
    InformationTheory.klDiv_ne_top hPR hiPR
  exact ⟨h_info, h_marginal⟩

end
end GaussianZ.InformationFiniteness
