import Mathlib

/-!
# Averaged conditional KL chain rule for the Gaussian-Z RD audit

This file is independent of `gaussian_z_extensions.lean`. It fills the
integral-form chain rule left as a TODO in Mathlib's
`InformationTheory/KullbackLeibler/ChainRule.lean`, in the absolutely
continuous case needed by the Gaussian-cloud reference kernels.

The statement uses actual measures and Markov kernels and retains `ℝ≥0∞`.
No RD minimizer, entropy, coding, or Gaussian conclusion is assumed.
-/

namespace GaussianZ.RDAudit

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable [MeasurableSpace.CountableOrCountablyGenerated X Y]

/-- **Averaged conditional KL chain rule**, in the absolutely continuous case.

For probability measures `μ`, `κ x`, and `η x`, this reads
`D(μK ‖ μH) = ∫ D(K_x ‖ H_x) dμ`.
The divergence and its average stay in `ENNReal`; there is no hidden
`toReal ∞ = 0` step. The countably-generated hypothesis gives the kernel
Radon--Nikodym product formula. -/
theorem klDiv_compProd_right_eq_lintegral
    (μ : Measure X) [IsFiniteMeasure μ]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (h_ac : μ ⊗ₘ κ ≪ μ ⊗ₘ η) :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) =
      ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  have h_fiber : ∀ᵐ x ∂μ, κ x ≪ η x :=
    Measure.absolutelyContinuous_compProd_right_iff.mp h_ac
  have h_rn := ProbabilityTheory.rnDeriv_measure_compProd_right μ κ η
  calc
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) =
        ∫⁻ p, ENNReal.ofReal
          (klFun ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p).toReal) ∂(μ ⊗ₘ η) :=
      klDiv_eq_lintegral_klFun_of_ac h_ac
    _ = ∫⁻ p, ENNReal.ofReal
          (klFun (κ.rnDeriv η p.1 p.2).toReal) ∂(μ ⊗ₘ η) := by
      apply lintegral_congr_ae
      filter_upwards [h_rn] with p hp
      rw [hp]
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal
          (klFun (κ.rnDeriv η x y).toReal) ∂(η x) ∂μ := by
      rw [Measure.lintegral_compProd]
      fun_prop
    _ = ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [h_fiber] with x hx
      rw [klDiv_eq_lintegral_klFun_of_ac hx]
      apply lintegral_congr_ae
      filter_upwards [κ.rnDeriv_eq_rnDeriv_measure (η := η) (a := x)] with y hy
      rw [hy]

/-- Chain rule with both first marginals and Markov kernels, using the
averaged fiber KL. In particular the right-hand side is not silently reduced
to a finite real when one of the two summands is infinite. -/
theorem klDiv_compProd_eq_add_lintegral
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (h_ac : μ ⊗ₘ κ ≪ ν ⊗ₘ η) :
    klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) =
      klDiv μ ν + ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  rw [klDiv_compProd_eq_add]
  have h_right : μ ⊗ₘ κ ≪ μ ⊗ₘ η :=
    (Measure.absolutelyContinuous_compProd_iff.mp h_ac).2
  rw [klDiv_compProd_right_eq_lintegral μ κ η h_right]

/-- Changing only the second measure in a product reference gives the
corresponding output-marginal Radon--Nikodym derivative. -/
theorem rnDeriv_prod_right
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν ξ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] :
    (μ.prod ν).rnDeriv (μ.prod ξ) =ᵐ[μ.prod ξ]
      fun p ↦ ν.rnDeriv ξ p.2 := by
  rw [← Measure.compProd_const, ← Measure.compProd_const]
  have h_rn := ProbabilityTheory.rnDeriv_measure_compProd_right
    μ (Kernel.const X ν) (Kernel.const X ξ)
  have h_fiber : (fun p : X × Y ↦
      (Kernel.const X ν).rnDeriv (Kernel.const X ξ) p.1 p.2) =ᵐ[μ ⊗ₘ Kernel.const X ξ]
      fun p ↦ ν.rnDeriv ξ p.2 := by
    refine Measure.ae_compProd_of_ae_ae (by measurability) ?_
    exact ae_of_all _ fun x ↦ by
      change (Kernel.const X ν).rnDeriv (Kernel.const X ξ) x =ᵐ[ξ] ν.rnDeriv ξ
      exact (Kernel.const X ν).rnDeriv_eq_rnDeriv_measure
        (η := Kernel.const X ξ) (a := x)
  filter_upwards [h_rn, h_fiber] with p hp hfp
  rw [hp, hfp]

/-- KL between product references with the same probability first factor is
just KL between their second factors. -/
theorem klDiv_prod_right
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν ξ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (h_ac : μ.prod ν ≪ μ.prod ξ) :
    klDiv (μ.prod ν) (μ.prod ξ) = klDiv ν ξ := by
  rw [← Measure.compProd_const, ← Measure.compProd_const] at h_ac ⊢
  rw [klDiv_compProd_right_eq_lintegral _ _ _ h_ac]
  simp

/-- **Marginal-output KL chain rule and finiteness.** Let `P = μ ⊗ₘ κ`, let
`ν = P.snd`, and let `R = μ.prod ν`, `S = μ.prod ξ`. The two right-hand
finite-KL hypotheses imply that `D(P ‖ S)` is finite and that
`D(P ‖ S) = D(P ‖ R) + D(ν ‖ ξ)` after taking real values.

The middle reference has exactly the two marginals of `P`; hence the second
log-likelihood integral collapses to the output marginal. This is the measure
identity behind `E D(P_{Y|Q} ‖ ξ) = I(Q;Y) + D(P_Y ‖ ξ)`. -/
theorem klDiv_compProd_const_ne_top_and_toReal_eq
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (ξ : Measure Y) [IsProbabilityMeasure ξ]
    (h_info : klDiv (μ ⊗ₘ κ) (μ.prod (μ ⊗ₘ κ).snd) ≠ ∞)
    (h_marginal : klDiv (μ ⊗ₘ κ).snd ξ ≠ ∞) :
    klDiv (μ ⊗ₘ κ) (μ.prod ξ) ≠ ∞ ∧
    (klDiv (μ ⊗ₘ κ) (μ.prod ξ)).toReal =
      (klDiv (μ ⊗ₘ κ) (μ.prod (μ ⊗ₘ κ).snd)).toReal +
        (klDiv (μ ⊗ₘ κ).snd ξ).toReal := by
  let P : Measure (X × Y) := μ ⊗ₘ κ
  let ν : Measure Y := P.snd
  let R : Measure (X × Y) := μ.prod ν
  let S : Measure (X × Y) := μ.prod ξ
  have hPR : P ≪ R := (klDiv_ne_top_iff.mp h_info).1
  have hνξ : ν ≪ ξ := (klDiv_ne_top_iff.mp h_marginal).1
  have hiPR : Integrable (llr P R) P := (klDiv_ne_top_iff.mp h_info).2
  have hiνξ : Integrable (llr ν ξ) ν := (klDiv_ne_top_iff.mp h_marginal).2
  have hRS : R ≪ S := Measure.AbsolutelyContinuous.prod
    Measure.AbsolutelyContinuous.rfl hνξ
  have hPS : P ≪ S := hPR.trans hRS
  have hmap : Measure.map Prod.snd P = ν := rfl
  have h_out_int : Integrable (fun p : X × Y ↦ llr ν ξ p.2) P := by
    have hiff := integrable_map_measure
      (μ := P) (f := Prod.snd) (g := llr ν ξ)
      (by fun_prop) measurable_snd.aemeasurable
    rw [hmap] at hiff
    exact hiff.mp hiνξ
  have h_out_pos : ∀ᵐ p ∂P, 0 < ν.rnDeriv ξ p.2 := by
    apply (ae_map_iff (μ := P) (f := Prod.snd)
      (p := fun y ↦ 0 < ν.rnDeriv ξ y)
      measurable_snd.aemeasurable (by measurability)).mp
    rw [hmap]
    exact Measure.rnDeriv_pos hνξ
  have h_out_top : ∀ᵐ p ∂P, ν.rnDeriv ξ p.2 ≠ ∞ := by
    apply (ae_map_iff (μ := P) (f := Prod.snd)
      (p := fun y ↦ ν.rnDeriv ξ y ≠ ∞)
      measurable_snd.aemeasurable (by measurability)).mp
    rw [hmap]
    exact hνξ (Measure.rnDeriv_ne_top ν ξ)
  have h_mul : P.rnDeriv R * R.rnDeriv S =ᵐ[R] P.rnDeriv S :=
    Measure.rnDeriv_mul_rnDeriv' hRS
  have h_ref_deriv : R.rnDeriv S =ᵐ[R] fun p ↦ ν.rnDeriv ξ p.2 :=
    hRS (rnDeriv_prod_right μ ν ξ)
  have h_log : (fun p ↦ llr P S p) =ᵐ[P]
      fun p ↦ llr P R p + llr ν ξ p.2 := by
    filter_upwards [hPR h_mul, hPR h_ref_deriv,
      Measure.rnDeriv_pos hPR, hPR (Measure.rnDeriv_ne_top P R),
      h_out_pos, h_out_top] with p hmul href hpos htop houtpos houttop
    have hz₁ : (P.rnDeriv R p).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hpos.ne', htop⟩
    have hz₂ : (ν.rnDeriv ξ p.2).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨houtpos.ne', houttop⟩
    change log ((P.rnDeriv S p).toReal) =
      log ((P.rnDeriv R p).toReal) + log ((ν.rnDeriv ξ p.2).toReal)
    rw [← hmul, Pi.mul_apply, href, ENNReal.toReal_mul, Real.log_mul hz₁ hz₂]
  have hiPS : Integrable (llr P S) P := by
    rw [integrable_congr h_log]
    exact hiPR.add h_out_int
  refine ⟨klDiv_ne_top hPS hiPS, ?_⟩
  calc
    (klDiv P S).toReal = ∫ p, llr P S p ∂P := by
      rw [toReal_klDiv hPS hiPS]
      simp [P, S, measureReal_def]
    _ = ∫ p, (llr P R p + llr ν ξ p.2) ∂P := integral_congr_ae h_log
    _ = (∫ p, llr P R p ∂P) + ∫ p, llr ν ξ p.2 ∂P :=
      integral_add hiPR h_out_int
    _ = (∫ p, llr P R p ∂P) + ∫ y, llr ν ξ y ∂ν := by
      rw [← hmap]
      exact congrArg (fun z : ℝ ↦ (∫ p, llr P R p ∂P) + z)
        (integral_map measurable_snd.aemeasurable (by fun_prop)).symm
    _ = (klDiv P R).toReal + (klDiv ν ξ).toReal := by
      rw [toReal_klDiv hPR hiPR, toReal_klDiv hνξ hiνξ]
      simp [P, R, ν, measureReal_def]

/-- The output-marginal chain rule also certifies the joint divergence's
finiteness. -/
theorem klDiv_compProd_const_ne_top
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (ξ : Measure Y) [IsProbabilityMeasure ξ]
    (h_info : klDiv (μ ⊗ₘ κ) (μ.prod (μ ⊗ₘ κ).snd) ≠ ∞)
    (h_marginal : klDiv (μ ⊗ₘ κ).snd ξ ≠ ∞) :
    klDiv (μ ⊗ₘ κ) (μ.prod ξ) ≠ ∞ :=
  (klDiv_compProd_const_ne_top_and_toReal_eq μ κ ξ h_info h_marginal).1

/-- Equality-only form of the output-marginal chain rule. -/
theorem toReal_klDiv_compProd_eq_add_output
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (ξ : Measure Y) [IsProbabilityMeasure ξ]
    (h_info : klDiv (μ ⊗ₘ κ) (μ.prod (μ ⊗ₘ κ).snd) ≠ ∞)
    (h_marginal : klDiv (μ ⊗ₘ κ).snd ξ ≠ ∞) :
    (klDiv (μ ⊗ₘ κ) (μ.prod ξ)).toReal =
      (klDiv (μ ⊗ₘ κ) (μ.prod (μ ⊗ₘ κ).snd)).toReal +
        (klDiv (μ ⊗ₘ κ).snd ξ).toReal :=
  (klDiv_compProd_const_ne_top_and_toReal_eq μ κ ξ h_info h_marginal).2

#print axioms GaussianZ.RDAudit.klDiv_compProd_right_eq_lintegral
#print axioms GaussianZ.RDAudit.klDiv_compProd_eq_add_lintegral
#print axioms GaussianZ.RDAudit.rnDeriv_prod_right
#print axioms GaussianZ.RDAudit.klDiv_prod_right
#print axioms GaussianZ.RDAudit.klDiv_compProd_const_ne_top_and_toReal_eq
#print axioms GaussianZ.RDAudit.klDiv_compProd_const_ne_top
#print axioms GaussianZ.RDAudit.toReal_klDiv_compProd_eq_add_output

end
end GaussianZ.RDAudit
