import Mathlib

/-!
# Changing the right reference in a finite KL decomposition

This is the joint-law step between the synthetic law and the product reference
in `lem:rho7`.  It does not assume that either right reference is a product.
Absolute continuity and real log-likelihood integrability are explicit, and
finiteness of the new KL is proved, so no `∞ - ∞` subtraction is used.
-/

namespace GaussianZ.Analysis.Intermediate

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Multiplicative RN change of the right KL reference, integrated against the
same actual law `P`.  The pointwise log relation holds `P`-almost everywhere,
not merely under one of the reference measures. -/
theorem llr_change_of_right_reference
    (P S T : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure S]
    [IsProbabilityMeasure T] (hPSfin : klDiv P S ≠ ∞) (hST : S ≪ T)
    (hlog : Integrable (llr S T) P) :
    klDiv P T ≠ ∞ ∧
      (klDiv P T).toReal = (klDiv P S).toReal + ∫ x, llr S T x ∂P := by
  have hPS : P ≪ S := (klDiv_ne_top_iff.mp hPSfin).1
  have hiPS : Integrable (llr P S) P := (klDiv_ne_top_iff.mp hPSfin).2
  have hPT : P ≪ T := hPS.trans hST
  have h_mul : P.rnDeriv S * S.rnDeriv T =ᵐ[S] P.rnDeriv T :=
    Measure.rnDeriv_mul_rnDeriv' hST
  have h_log : (fun x ↦ llr P T x) =ᵐ[P]
      fun x ↦ llr P S x + llr S T x := by
    filter_upwards [hPS h_mul, Measure.rnDeriv_pos hPS,
      hPS (Measure.rnDeriv_ne_top P S), hPS (Measure.rnDeriv_pos hST),
      hPT (Measure.rnDeriv_ne_top S T)] with x hmul hPpos hPtop hSpos hStop
    have hz₁ : (P.rnDeriv S x).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hPpos.ne', hPtop⟩
    have hz₂ : (S.rnDeriv T x).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hSpos.ne', hStop⟩
    change log ((P.rnDeriv T x).toReal) =
      log ((P.rnDeriv S x).toReal) + log ((S.rnDeriv T x).toReal)
    rw [← hmul, Pi.mul_apply, ENNReal.toReal_mul, Real.log_mul hz₁ hz₂]
  have hiPT : Integrable (llr P T) P := by
    rw [integrable_congr h_log]
    exact hiPS.add hlog
  refine ⟨klDiv_ne_top hPT hiPT, ?_⟩
  calc
    (klDiv P T).toReal = ∫ x, llr P T x ∂P := by
      rw [toReal_klDiv hPT hiPT]
      simp [measureReal_def]
    _ = ∫ x, (llr P S x + llr S T x) ∂P := integral_congr_ae h_log
    _ = (∫ x, llr P S x ∂P) + ∫ x, llr S T x ∂P := integral_add hiPS hlog
    _ = (klDiv P S).toReal + ∫ x, llr S T x ∂P := by
      rw [toReal_klDiv hPS hiPS]
      simp [measureReal_def]

/-- Subtractive orientation used in the intermediate comparison. -/
theorem toReal_klDiv_eq_change_sub_integral_llr
    (P S T : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure S]
    [IsProbabilityMeasure T] (hPSfin : klDiv P S ≠ ∞) (hST : S ≪ T)
    (hlog : Integrable (llr S T) P) :
    (klDiv P S).toReal = (klDiv P T).toReal - ∫ x, llr S T x ∂P := by
  have h := (llr_change_of_right_reference P S T hPSfin hST hlog).2
  linarith

/-- Combine the right-reference change with an independently established
output/product chain identity.  The retained output KL is explicit on the
left; it is neither discarded nor replaced by a new product joint law.

For the frozen application, `P` is the actual joint law, `S` is the synthetic
joint law, `T` is the output-referenced product, `R` is the product of the
actual marginals, and the last hypothesis is the output KL chain identity. -/
theorem toReal_klDiv_sub_output_eq_sub_integral_llr
    {Y : Type*} [MeasurableSpace Y]
    (P S T R : Measure Ω) (O ξ : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure S] [IsProbabilityMeasure T]
    (hPSfin : klDiv P S ≠ ∞) (hST : S ≪ T)
    (hlog : Integrable (llr S T) P)
    (houtput : (klDiv P T).toReal = (klDiv P R).toReal + (klDiv O ξ).toReal) :
    (klDiv P S).toReal - (klDiv O ξ).toReal =
      (klDiv P R).toReal - ∫ x, llr S T x ∂P := by
  have hchange := toReal_klDiv_eq_change_sub_integral_llr P S T hPSfin hST hlog
  linarith

/-- Actual joint-information consequence of the intermediate comparison.
The output `P.snd` and the reference likelihood ratio are kept explicit. -/
theorem integral_llr_le_toReal_jointInformation_of_output_nonneg
    {Q Y : Type*} [MeasurableSpace Q] [MeasurableSpace Y]
    (P S T : Measure (Q × Y)) [IsProbabilityMeasure P] [IsProbabilityMeasure S]
    [IsProbabilityMeasure T] (ξ : Measure Y)
    (hPSfin : klDiv P S ≠ ∞) (hST : S ≪ T)
    (hlog : Integrable (llr S T) P)
    (houtput : (klDiv P T).toReal =
      (klDiv P (P.fst.prod P.snd)).toReal + (klDiv P.snd ξ).toReal)
    (hcond : 0 ≤ (klDiv P S).toReal - (klDiv P.snd ξ).toReal) :
    (∫ x, llr S T x ∂P) ≤ (klDiv P (P.fst.prod P.snd)).toReal := by
  have heq := toReal_klDiv_sub_output_eq_sub_integral_llr
    P S T (P.fst.prod P.snd) P.snd ξ hPSfin hST hlog houtput
  linarith

#print axioms GaussianZ.Analysis.Intermediate.llr_change_of_right_reference
#print axioms GaussianZ.Analysis.Intermediate.toReal_klDiv_eq_change_sub_integral_llr
#print axioms GaussianZ.Analysis.Intermediate.toReal_klDiv_sub_output_eq_sub_integral_llr
#print axioms GaussianZ.Analysis.Intermediate.integral_llr_le_toReal_jointInformation_of_output_nonneg

end
end GaussianZ.Analysis.Intermediate
