import Mathlib
import GaussianZ.InformationFiniteness
import GaussianZ.Legacy.GaussianMaxEntropy
import GaussianZ.RegularChannel

/-! # Gaussian reference divergences -/

namespace GaussianZ.GaussianReference

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.PointwisePower

/-- Exact unit-variance Gaussian mean-shift KL divergence, obtained from the
actual log Radon--Nikodym ratio. -/
theorem klDiv_gaussianReal_mean_shift (x : ℝ) :
    InformationTheory.klDiv (gaussianReal x 1) (gaussianReal 0 1) =
      ENNReal.ofReal (x ^ 2 / 2) := by
  let μ : Measure ℝ := gaussianReal x 1
  let ξ : Measure ℝ := gaussianReal 0 1
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hμvol : μ ≪ (volume : Measure ℝ) :=
    (gaussianReal_absolutelyContinuous x hv)
  have hvolξ : (volume : Measure ℝ) ≪ ξ :=
    gaussianReal_absolutelyContinuous' 0 hv
  have hμξ : μ ≪ ξ := hμvol.trans hvolξ
  have hξvol : ξ ≪ (volume : Measure ℝ) :=
    gaussianReal_absolutelyContinuous 0 hv
  have hsq : Integrable (fun t : ℝ ↦ (t - x) ^ 2) μ := by
    have hid : MemLp (fun t : ℝ ↦ t) 2 μ := IsGaussian.memLp_two_id
    have hc : MemLp (fun _ : ℝ ↦ x) 2 μ := memLp_const x
    exact (hid.sub hc).integrable_sq
  have hlogeq : (fun t ↦ Real.log ((μ.rnDeriv volume t).toReal)) =ᵐ[μ]
      fun t ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (1 : ℝ)) -
        (t - x) ^ 2 / (2 * (1 : ℝ)) := by
    have hpdf := hμvol.ae_le (rnDeriv_gaussianReal x 1)
    filter_upwards [hpdf] with t ht
    rw [ht, toReal_gaussianPDF, log_gaussianPDFReal x hv t]
    norm_num
  have hllr_ae : llr μ ξ =ᵐ[μ] fun t ↦ x * t - x ^ 2 / 2 := by
    have hbase := llr_gaussianReal_ae μ hμvol 0 hv
    filter_upwards [hbase, hlogeq] with t ht hlog
    change Real.log ((μ.rnDeriv (gaussianReal 0 1) t).toReal) = x * t - x ^ 2 / 2
    rw [llr_def] at ht
    change Real.log ((μ.rnDeriv (gaussianReal 0 1) t).toReal) = _ at ht
    rw [ht, hlog]
    simp only [NNReal.coe_one, sub_zero]
    ring
  have hid : MemLp (fun t : ℝ ↦ t) 2 μ := IsGaussian.memLp_two_id
  have hint_id : Integrable (fun t : ℝ ↦ t) μ := hid.integrable (by norm_num)
  have hllr_int : Integrable (llr μ ξ) μ := by
    apply Integrable.congr ((hint_id.const_mul x).sub (integrable_const (x ^ 2 / 2)))
    exact hllr_ae.symm
  have hfin : InformationTheory.klDiv μ ξ ≠ ∞ :=
    InformationTheory.klDiv_ne_top hμξ hllr_int
  have hreal : (InformationTheory.klDiv μ ξ).toReal = x ^ 2 / 2 := by
    rw [InformationTheory.toReal_klDiv hμξ hllr_int]
    have hmass : ξ.real Set.univ = μ.real Set.univ := by simp
    rw [hmass]
    simp only [add_sub_cancel_right]
    rw [integral_congr_ae hllr_ae]
    rw [integral_sub (hint_id.const_mul x) (integrable_const (x ^ 2 / 2)),
      integral_const_mul, integral_id_gaussianReal]
    simp only [integral_const, smul_eq_mul]
    rw [show μ.real Set.univ = 1 by simp [μ], one_mul]
    ring
  change InformationTheory.klDiv μ ξ = _
  rw [← hreal]
  exact (ENNReal.ofReal_toReal hfin).symm

/-- The reference divergence is finite. -/
theorem klDiv_gaussianReal_mean_shift_ne_top (x : ℝ) :
    InformationTheory.klDiv (gaussianReal x 1) (gaussianReal 0 1) ≠ ∞ := by
  rw [klDiv_gaussianReal_mean_shift]
  exact ENNReal.ofReal_ne_top

end
end GaussianZ.GaussianReference

namespace GaussianZ.GaussianReference

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.RegularChannel GaussianZ.RDAudit GaussianZ.InformationFiniteness

/-- Scalar unit-noise AWGN kernel. -/
noncomputable def scalarAWGNKernel : Kernel ℝ ℝ :=
  memorylessKernel (gaussianReal 0 1) (fun p ↦ p.1 + p.2) measurable_add

instance scalarAWGNKernel.instIsMarkovKernel : IsMarkovKernel scalarAWGNKernel := by
  rw [scalarAWGNKernel]
  infer_instance

instance scalarAWGNKernel.instIsFiniteKernel : IsFiniteKernel scalarAWGNKernel := by
  rw [scalarAWGNKernel]
  infer_instance

@[simp] theorem scalarAWGNKernel_apply (x : ℝ) : scalarAWGNKernel x = gaussianReal x 1 := by
  rw [scalarAWGNKernel, memorylessKernel_apply_measure]
  simpa using (gaussianReal_map_const_add (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) x)

/-- Averaged exact divergence of a scalar AWGN joint law against the product
of its input law and the unit Gaussian output reference. -/
theorem klDiv_compProd_scalarAWGN (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    InformationTheory.klDiv (μ ⊗ₘ scalarAWGNKernel) (μ.prod (gaussianReal 0 1)) =
      ∫⁻ x, ENNReal.ofReal (x ^ 2 / 2) ∂μ := by
  have hκξ : ∀ x, scalarAWGNKernel x ≪ gaussianReal 0 1 := by
    intro x
    rw [scalarAWGNKernel_apply]
    exact (gaussianReal_absolutelyContinuous x one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have h_ac : μ ⊗ₘ scalarAWGNKernel ≪ μ ⊗ₘ Kernel.const ℝ (gaussianReal 0 1) :=
    Measure.absolutelyContinuous_compProd_right_iff.2 (ae_of_all μ hκξ)
  rw [← Measure.compProd_const,
    klDiv_compProd_right_eq_lintegral μ scalarAWGNKernel
      (Kernel.const ℝ (gaussianReal 0 1)) h_ac]
  apply lintegral_congr
  intro x
  rw [scalarAWGNKernel_apply, Kernel.const_apply, klDiv_gaussianReal_mean_shift]

/-- Finite second moment makes the Gaussian reference divergence finite. -/
theorem klDiv_compProd_scalarAWGN_ne_top (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    InformationTheory.klDiv (μ ⊗ₘ scalarAWGNKernel) (μ.prod (gaussianReal 0 1)) ≠ ∞ := by
  rw [klDiv_compProd_scalarAWGN]
  have hhalf : Integrable (fun x : ℝ ↦ x ^ 2 / 2) μ := hsq.div_const 2
  have hnonneg : 0 ≤ᵐ[μ] fun x : ℝ ↦ x ^ 2 / 2 :=
    ae_of_all μ fun x ↦ by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hhalf hnonneg]
  exact ENNReal.ofReal_ne_top

/-- **Finite scalar AWGN mutual information from a finite input second
moment.** This is the actual `KL(joint‖independent-marginals)`, not a capacity
bound or a real scalar placeholder. -/
theorem scalarAWGN_mi_ne_top (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    InformationTheory.klDiv (μ ⊗ₘ scalarAWGNKernel)
      (μ.prod (μ ⊗ₘ scalarAWGNKernel).snd) ≠ ∞ :=
  (klDiv_mi_ne_top_of_reference_ne_top μ scalarAWGNKernel (gaussianReal 0 1)
    (klDiv_compProd_scalarAWGN_ne_top μ hsq)).1

/-- The output-marginal KL against the unit Gaussian is finite as well. -/
theorem scalarAWGN_output_klDiv_ne_top (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    InformationTheory.klDiv (μ ⊗ₘ scalarAWGNKernel).snd (gaussianReal 0 1) ≠ ∞ :=
  (klDiv_mi_ne_top_of_reference_ne_top μ scalarAWGNKernel (gaussianReal 0 1)
    (klDiv_compProd_scalarAWGN_ne_top μ hsq)).2

end
end GaussianZ.GaussianReference
