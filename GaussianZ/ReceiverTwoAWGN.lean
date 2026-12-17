import GaussianZ.PhysicalCoding
import GaussianZ.RD.ReferenceChain

/-!
# Exact AWGN reference bounds and the receiver-two genie

This module develops the pointwise block AWGN bound from genuine Gaussian
reference measures. It does not use differential entropy or assume a
capacity bound. All information quantities are the finite-code/model KL
mutual informations already present in the project.
-/

namespace GaussianZ.ReceiverTwoAWGN

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.ProductGaussian GaussianZ.GaussianReference
open GaussianZ.PointwisePower GaussianZ.InformationFiniteness

/-- The Gaussian channel/reference deficit in one coordinate. -/
noncomputable def coordinateDeficit (x : ℝ) (v : ℝ≥0) : ℝ :=
  (1 / 2 : ℝ) * Real.log (v : ℝ) + (1 + x ^ 2) / (2 * (v : ℝ)) - 1 / 2

lemma coordinateDeficit_nonneg (x : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    0 ≤ coordinateDeficit x v := by
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hlog := Real.log_le_sub_one_of_pos (x := (v : ℝ)⁻¹) (by positivity)
  rw [Real.log_inv] at hlog
  have hmain : 0 ≤ Real.log (v : ℝ) + (v : ℝ)⁻¹ - 1 := by linarith
  have hsquare : 0 ≤ x ^ 2 / (2 * (v : ℝ)) := by positivity
  have hform : coordinateDeficit x v =
      (1 / 2 : ℝ) * (Real.log (v : ℝ) + (v : ℝ)⁻¹ - 1) +
        x ^ 2 / (2 * (v : ℝ)) := by
    rw [coordinateDeficit]
    field_simp [ne_of_gt hvR]
    ring
  rw [hform]
  positivity

/-- Exact KL divergence between a unit-noise mean-shift Gaussian and a
zero-mean Gaussian output reference of arbitrary nondegenerate variance. -/
theorem klDiv_gaussianReal_mean_shift_variance (x : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    InformationTheory.klDiv (gaussianReal x 1) (gaussianReal 0 v) =
      ENNReal.ofReal (coordinateDeficit x v) := by
  let μ : Measure ℝ := gaussianReal x 1
  let ξ : Measure ℝ := gaussianReal 0 v
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hμvol : μ ≪ (volume : Measure ℝ) :=
    gaussianReal_absolutelyContinuous x one_ne_zero
  have hvolξ : (volume : Measure ℝ) ≪ ξ := gaussianReal_absolutelyContinuous' 0 hv
  have hμξ : μ ≪ ξ := hμvol.trans hvolξ
  have hG : MemLp (fun t : ℝ ↦ t) 2 μ := IsGaussian.memLp_two_id
  have ht : Integrable (fun t : ℝ ↦ t) μ := hG.integrable (by norm_num)
  have ht2 : Integrable (fun t : ℝ ↦ t ^ 2) μ := hG.integrable_sq
  have hc : MemLp (fun _ : ℝ ↦ x) 2 μ := memLp_const x
  have htx2 : Integrable (fun t : ℝ ↦ (t - x) ^ 2) μ := (hG.sub hc).integrable_sq
  have hlogeq : (fun t ↦ Real.log ((μ.rnDeriv volume t).toReal)) =ᵐ[μ]
      fun t ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (1 : ℝ)) -
        (t - x) ^ 2 / (2 * (1 : ℝ)) := by
    have hpdf := hμvol.ae_le (rnDeriv_gaussianReal x 1)
    filter_upwards [hpdf] with t ht'
    rw [ht', toReal_gaussianPDF, log_gaussianPDFReal x one_ne_zero t]
    norm_num
  have hbase := llr_gaussianReal_ae μ hμvol 0 hv
  let F : ℝ → ℝ := fun t ↦
    ((1 / 2 : ℝ) * Real.log (v : ℝ) - x ^ 2 / 2) + x * t +
      (1 / (2 * (v : ℝ)) - 1 / 2) * t ^ 2
  have hllr_ae : llr μ ξ =ᵐ[μ] F := by
    filter_upwards [hbase, hlogeq] with t ht' hlog
    change Real.log ((μ.rnDeriv ξ t).toReal) = F t
    rw [llr_def] at ht'
    change Real.log ((μ.rnDeriv (gaussianReal 0 v) t).toReal) = _ at ht'
    rw [ht', hlog]
    have hlogsplit : Real.log (2 * Real.pi * (v : ℝ)) =
        Real.log (2 * Real.pi * (1 : ℝ)) + Real.log (v : ℝ) := by
      rw [Real.log_mul (by positivity) (ne_of_gt hvR)]
      norm_num
    rw [hlogsplit]
    dsimp only [F]
    ring
  have hFint : Integrable F μ := by
    exact ((integrable_const _).add (ht.const_mul x)).add
      (ht2.const_mul (1 / (2 * (v : ℝ)) - 1 / 2))
  have hllr_int : Integrable (llr μ ξ) μ := hFint.congr hllr_ae.symm
  have hfin : InformationTheory.klDiv μ ξ ≠ ∞ :=
    InformationTheory.klDiv_ne_top hμξ hllr_int
  have hsq : (∫ t : ℝ, t ^ 2 ∂μ) = 1 + x ^ 2 := by
    have hvar := variance_eq_sub hG
    dsimp only [μ] at hvar
    simp only [variance_fun_id_gaussianReal, integral_id_gaussianReal,
      NNReal.coe_one, Pi.pow_apply] at hvar
    change (1 : ℝ) = (∫ t : ℝ, t ^ 2 ∂μ) - x ^ 2 at hvar
    linarith
  have hreal : (InformationTheory.klDiv μ ξ).toReal = coordinateDeficit x v := by
    rw [InformationTheory.toReal_klDiv hμξ hllr_int]
    have hmass : ξ.real Set.univ = μ.real Set.univ := by simp [ξ, μ]
    rw [hmass]
    simp only [add_sub_cancel_right]
    rw [integral_congr_ae hllr_ae]
    dsimp only [F]
    have hsplit₁ := integral_add (μ := μ)
      (f := fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (v : ℝ) - x ^ 2 / 2 + x * t)
      (g := fun t : ℝ ↦ (1 / (2 * (v : ℝ)) - 1 / 2) * t ^ 2)
      ((integrable_const _).add (ht.const_mul x))
      (ht2.const_mul (1 / (2 * (v : ℝ)) - 1 / 2))
    have hsplit₂ := integral_add (μ := μ)
      (f := fun _ : ℝ ↦ (1 / 2 : ℝ) * Real.log (v : ℝ) - x ^ 2 / 2)
      (g := fun t : ℝ ↦ x * t) (integrable_const _) (ht.const_mul x)
    rw [hsplit₁, hsplit₂, integral_const, integral_const_mul, integral_const_mul,
      integral_id_gaussianReal, hsq]
    have huniv : (gaussianReal x (1 : ℝ≥0)).real Set.univ = 1 := by simp
    simp only [μ, huniv, smul_eq_mul, one_mul]
    rw [coordinateDeficit]
    field_simp [ne_of_gt hvR]
    ring
  change InformationTheory.klDiv μ ξ = _
  rw [← hreal]
  exact (ENNReal.ofReal_toReal hfin).symm

end
end GaussianZ.ReceiverTwoAWGN

namespace GaussianZ.ReceiverTwoAWGN

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.ProductGaussian GaussianZ.RegularChannel
open GaussianZ.InformationFiniteness

/-- The average of the coordinate deficits, expressed using total input power. -/
noncomputable def blockDeficit (n : ℕ) (q : ℝ) (v : ℝ≥0) : ℝ :=
  (n : ℝ) * ((1 / 2 : ℝ) * Real.log (v : ℝ) - 1 / 2) +
    ((n : ℝ) + q) / (2 * (v : ℝ))

lemma sum_coordinateDeficit {n : ℕ} (x : Fin n → ℝ) (v : ℝ≥0) :
    (∑ i, coordinateDeficit (x i) v) =
      (n : ℝ) * ((1 / 2 : ℝ) * Real.log (v : ℝ) - 1 / 2) +
        ((n : ℝ) + ∑ i, x i ^ 2) / (2 * (v : ℝ)) := by
  simp only [coordinateDeficit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ring

lemma blockDeficit_eq_sum {n : ℕ} (x : Fin n → ℝ) (v : ℝ≥0) :
    (∑ i, coordinateDeficit (x i) v) = blockDeficit n (∑ i, x i ^ 2) v := by
  rw [blockDeficit, sum_coordinateDeficit]

lemma blockDeficit_nonneg {n : ℕ} {q : ℝ} (hq : 0 ≤ q) {v : ℝ≥0} (hv : v ≠ 0) :
    0 ≤ blockDeficit n q v := by
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hlog := Real.log_le_sub_one_of_pos (x := (v : ℝ)⁻¹) (by positivity)
  rw [Real.log_inv] at hlog
  have hmain : 0 ≤ Real.log (v : ℝ) + (v : ℝ)⁻¹ - 1 := by linarith
  have hform : blockDeficit n q v =
      (n : ℝ) / 2 * (Real.log (v : ℝ) + (v : ℝ)⁻¹ - 1) +
        q / (2 * (v : ℝ)) := by
    rw [blockDeficit]
    field_simp [ne_of_gt hvR]
    ring
  rw [hform]
  positivity

lemma integrable_sum_coordinateDeficit {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (hmoment : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) μ)
    (v : ℝ≥0) :
    Integrable (fun x : Fin n → ℝ ↦ ∑ i, coordinateDeficit (x i) v) μ := by
  apply Integrable.congr
    ((integrable_const ((n : ℝ) * ((1 / 2 : ℝ) * Real.log (v : ℝ) - 1 / 2))).add
      (((integrable_const (n : ℝ)).add hmoment).div_const (2 * (v : ℝ))))
  exact ae_of_all _ fun x ↦ (sum_coordinateDeficit x v).symm

lemma integral_sum_coordinateDeficit {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (hmoment : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) μ)
    (v : ℝ≥0) :
    (∫ x : Fin n → ℝ, ∑ i, coordinateDeficit (x i) v ∂μ) =
      blockDeficit n (∫ x : Fin n → ℝ, ∑ i, x i ^ 2 ∂μ) v := by
  simp_rw [sum_coordinateDeficit]
  have hpowint : Integrable (fun x : Fin n → ℝ ↦
      ((n : ℝ) + ∑ i, x i ^ 2) / (2 * (v : ℝ))) μ :=
    (((integrable_const (n : ℝ)).add hmoment).div_const _)
  rw [integral_add (integrable_const _) hpowint, integral_const,
    integral_div, integral_add (integrable_const _) hmoment, integral_const]
  have huniv : μ.real Set.univ = 1 := by simp
  simp only [huniv, smul_eq_mul, one_mul, blockDeficit]

lemma absolutelyContinuous_pi_gaussianReal_mean_shift_variance {n : ℕ}
    (x : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun i ↦ gaussianReal (x i) 1) ≪
      Measure.pi fun _ : Fin n ↦ gaussianReal 0 v := by
  induction n with
  | zero =>
      have h : (Measure.pi fun i : Fin 0 ↦ gaussianReal (x i) 1) =
          Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 v := by
        congr 1
        funext i
        exact Fin.elim0 i
      rw [h]
  | succ n ih =>
      let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hμ := measurePreserving_piFinSuccAbove (fun i ↦ gaussianReal (x i) 1) 0
      have hν := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 v) 0
      have hscalar : gaussianReal (x 0) 1 ≪ gaussianReal 0 v :=
        (gaussianReal_absolutelyContinuous (x 0) one_ne_zero).trans
          (gaussianReal_absolutelyContinuous' 0 hv)
      have htail : Measure.pi (fun i : Fin n ↦ gaussianReal (x (Fin.succAbove 0 i)) 1) ≪
          Measure.pi (fun _ : Fin n ↦ gaussianReal 0 v) :=
        ih (fun i ↦ x (Fin.succAbove 0 i))
      have hm : (Measure.pi fun i : Fin (n + 1) ↦ gaussianReal (x i) 1).map e ≪
          (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 v).map e := by
        rw [hμ.map_eq, hν.map_eq]
        exact Measure.AbsolutelyContinuous.prod hscalar htail
      have hs := e.symm.measurableEmbedding.absolutelyContinuous_map hm
      simp_rw [Measure.map_map e.symm.measurable e.measurable] at hs
      simp_rw [MeasurableEquiv.symm_comp_self, Measure.map_id] at hs
      exact hs

/-- Exact product Gaussian mean-shift/reference divergence for arbitrary
nondegenerate output variance. -/
theorem klDiv_pi_gaussianReal_mean_shift_variance {n : ℕ} (x : Fin n → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    InformationTheory.klDiv (Measure.pi fun i ↦ gaussianReal (x i) 1)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 v) =
        ∑ i, ENNReal.ofReal (coordinateDeficit (x i) v) := by
  induction n with
  | zero =>
      have h : (Measure.pi fun i : Fin 0 ↦ gaussianReal (x i) 1) =
          Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 v := by
        congr 1
        funext i
        exact Fin.elim0 i
      rw [h]
      exact InformationTheory.klDiv_self _
  | succ n ih =>
      let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hμ := measurePreserving_piFinSuccAbove (fun i ↦ gaussianReal (x i) 1) 0
      have hν := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 v) 0
      change InformationTheory.klDiv (Measure.pi fun i : Fin (n + 1) ↦ gaussianReal (x i) 1)
        (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 v) = _
      rw [← GaussianZ.WeightedInformation.klDiv_map_measurableEquiv _ _ e,
        hμ.map_eq, hν.map_eq, klDiv_prod_two,
        klDiv_gaussianReal_mean_shift_variance (x 0) hv,
        ih (fun i ↦ x (Fin.succAbove 0 i)), Fin.sum_univ_succAbove]

/-- Exact joint divergence against the independent product-Gaussian output
reference.  Its real value is `blockDeficit`, including the empty product. -/
theorem klDiv_compProd_piAWGN_variance {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] {v : ℝ≥0} (hv : v ≠ 0)
    (hmoment : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) μ) :
    InformationTheory.klDiv (μ ⊗ₘ piAWGNKernel)
      (μ.prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 v)) =
        ENNReal.ofReal (blockDeficit n
          (∫ x : Fin n → ℝ, ∑ i, x i ^ 2 ∂μ) v) := by
  let γ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 v
  have hκξ : ∀ x : Fin n → ℝ, piAWGNKernel x ≪ γ := by
    intro x
    rw [piAWGNKernel_apply]
    exact absolutelyContinuous_pi_gaussianReal_mean_shift_variance x hv
  have h_ac : μ ⊗ₘ piAWGNKernel ≪ μ ⊗ₘ Kernel.const (Fin n → ℝ) γ :=
    Measure.absolutelyContinuous_compProd_right_iff.2 (ae_of_all μ hκξ)
  change InformationTheory.klDiv (μ ⊗ₘ piAWGNKernel) (μ.prod γ) = _
  rw [← Measure.compProd_const,
    GaussianZ.RD.klDiv_compProd_right_eq_lintegral μ piAWGNKernel
      (Kernel.const (Fin n → ℝ) γ) h_ac]
  have hpoint : ∀ x : Fin n → ℝ,
      InformationTheory.klDiv (piAWGNKernel x) ((Kernel.const (Fin n → ℝ) γ) x) =
        ENNReal.ofReal (∑ i, coordinateDeficit (x i) v) := by
    intro x
    rw [piAWGNKernel_apply, Kernel.const_apply,
      klDiv_pi_gaussianReal_mean_shift_variance x hv]
    exact (ENNReal.ofReal_sum_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ coordinateDeficit_nonneg (x i) hv)).symm
  simp_rw [hpoint]
  have hint : Integrable (fun x : Fin n → ℝ ↦ ∑ i, coordinateDeficit (x i) v) μ :=
    integrable_sum_coordinateDeficit μ hmoment v
  have hnonneg : 0 ≤ᵐ[μ] fun x : Fin n → ℝ ↦ ∑ i, coordinateDeficit (x i) v :=
    ae_of_all _ fun x ↦ Finset.sum_nonneg fun i _ ↦ coordinateDeficit_nonneg (x i) hv
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    integral_sum_coordinateDeficit μ hmoment v]

/-- The exact finite-product reference bound on real-valued AWGN mutual
information.  This is valid for every positive reference variance and every
blocklength, including `n = 0`. -/
theorem piAWGN_mi_toReal_le_blockDeficit {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] {v : ℝ≥0} (hv : v ≠ 0)
    (hmoment : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) μ) :
    (InformationTheory.klDiv (μ ⊗ₘ piAWGNKernel)
      (μ.prod (μ ⊗ₘ piAWGNKernel).snd)).toReal ≤
        blockDeficit n (∫ x : Fin n → ℝ, ∑ i, x i ^ 2 ∂μ) v := by
  let γ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 v
  let q : ℝ := ∫ x : Fin n → ℝ, ∑ i, x i ^ 2 ∂μ
  have href := klDiv_compProd_piAWGN_variance μ hv hmoment
  have href_fin : InformationTheory.klDiv (μ ⊗ₘ piAWGNKernel) (μ.prod γ) ≠ ∞ := by
    change InformationTheory.klDiv (μ ⊗ₘ piAWGNKernel)
      (μ.prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 v)) ≠ ∞
    rw [href]
    exact ENNReal.ofReal_ne_top
  obtain ⟨hinfo, hmarginal⟩ := klDiv_mi_ne_top_of_reference_ne_top
    μ piAWGNKernel γ href_fin
  have hchain := GaussianZ.RD.toReal_klDiv_compProd_eq_add_output
    μ piAWGNKernel γ hinfo hmarginal
  have hq : 0 ≤ q := by
    dsimp only [q]
    exact integral_nonneg_of_ae (ae_of_all _ fun x ↦
      Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))
  have hdef : 0 ≤ blockDeficit n q v := blockDeficit_nonneg hq hv
  have hrealref : (InformationTheory.klDiv (μ ⊗ₘ piAWGNKernel) (μ.prod γ)).toReal =
      blockDeficit n q v := by
    change (InformationTheory.klDiv (μ ⊗ₘ piAWGNKernel)
      (μ.prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 v))).toReal = _
    rw [href, ENNReal.toReal_ofReal hdef]
  change _ ≤ blockDeficit n q v
  rw [hrealref] at hchain
  have hnonneg : 0 ≤ (InformationTheory.klDiv (μ ⊗ₘ piAWGNKernel).snd γ).toReal :=
    ENNReal.toReal_nonneg
  linarith

end
end GaussianZ.ReceiverTwoAWGN

namespace GaussianZ.ReceiverTwoAWGN

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.ProductGaussian GaussianZ.RegularChannel
open GaussianZ.BlockGaussian GaussianZ.FiniteCode

/-- The sharp average-total-power bound for finite-coordinate unit-noise AWGN.
At `n = 0` both sides are zero; no division by a positive blocklength is
silently inserted. -/
theorem piAWGN_mi_toReal_le_capacity {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ]
    (hmoment : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) μ) :
    (InformationTheory.klDiv (μ ⊗ₘ piAWGNKernel)
      (μ.prod (μ ⊗ₘ piAWGNKernel).snd)).toReal ≤
        (n : ℝ) / 2 * Real.log (1 +
          (∫ x : Fin n → ℝ, ∑ i, x i ^ 2 ∂μ) / (n : ℝ)) := by
  let q : ℝ := ∫ x : Fin n → ℝ, ∑ i, x i ^ 2 ∂μ
  have hq : 0 ≤ q := by
    dsimp only [q]
    exact integral_nonneg_of_ae (ae_of_all _ fun x ↦
      Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))
  change _ ≤ (n : ℝ) / 2 * Real.log (1 + q / (n : ℝ))
  by_cases hn : n = 0
  · subst n
    have hbound := piAWGN_mi_toReal_le_blockDeficit μ
      (v := (1 : ℝ≥0)) one_ne_zero hmoment
    simpa [q, blockDeficit] using hbound
  · have hnpos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hn
    have hqdiv : 0 ≤ q / (n : ℝ) := div_nonneg hq hnpos.le
    have hvpos : (0 : ℝ) < 1 + q / (n : ℝ) := by linarith
    let v : ℝ≥0 := ⟨1 + q / (n : ℝ), hvpos.le⟩
    have hvR : (0 : ℝ) < (v : ℝ) := hvpos
    have hv : v ≠ 0 := by exact_mod_cast (ne_of_gt hvR)
    have hbound := piAWGN_mi_toReal_le_blockDeficit μ hv hmoment
    have hval : blockDeficit n q v =
        (n : ℝ) / 2 * Real.log (1 + q / (n : ℝ)) := by
      have hratio : ((n : ℝ) + q) / (2 * (v : ℝ)) = (n : ℝ) / 2 := by
        change ((n : ℝ) + q) / (2 * (1 + q / (n : ℝ))) = (n : ℝ) / 2
        apply (div_eq_div_iff (ne_of_gt (by positivity : (0 : ℝ) < 2 * (1 + q / (n : ℝ))))
          (by norm_num : (2 : ℝ) ≠ 0)).2
        field_simp [ne_of_gt hnpos]
      rw [blockDeficit, hratio]
      change (n : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + q / (n : ℝ)) - 1 / 2) +
        (n : ℝ) / 2 = (n : ℝ) / 2 * Real.log (1 + q / (n : ℝ))
      ring
    rw [← hval]
    exact hbound

/-- Inner-product block form of the average-total-power AWGN bound. -/
theorem blockAWGN_mi_toReal_le_capacity {n : ℕ} (μ : Measure (GaussianZ.BlockGaussian.Block n))
    [IsProbabilityMeasure μ]
    (hmoment : Integrable (fun x : GaussianZ.BlockGaussian.Block n ↦ ‖x‖ ^ 2) μ) :
    (InformationTheory.klDiv (μ ⊗ₘ blockAWGNKernel)
      (μ.prod (μ ⊗ₘ blockAWGNKernel).snd)).toReal ≤
        (n : ℝ) / 2 * Real.log (1 +
          (∫ x : GaussianZ.BlockGaussian.Block n, ‖x‖ ^ 2 ∂μ) / (n : ℝ)) := by
  let e : (Fin n → ℝ) ≃ᵐ GaussianZ.BlockGaussian.Block n := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let μ' : Measure (Fin n → ℝ) := μ.map e.symm
  have hmap : μ'.map e = μ := by
    dsimp only [μ']
    rw [Measure.map_map e.measurable e.symm.measurable]
    simp only [MeasurableEquiv.self_comp_symm, Measure.map_id]
  have hmoment' : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) μ' := by
    have hiff := integrable_map_measure (μ := μ') (f := e)
      (g := fun x : GaussianZ.BlockGaussian.Block n ↦ ‖x‖ ^ 2) (by fun_prop) e.measurable.aemeasurable
    rw [hmap] at hiff
    apply Integrable.congr (hiff.mp hmoment)
    exact ae_of_all _ fun x ↦ by
      simp only [Function.comp_def, e, EuclideanSpace.real_norm_sq_eq, MeasurableEquiv.coe_toLp]
  have hmapint := integral_map (μ := μ') (φ := e)
    (f := fun x : GaussianZ.BlockGaussian.Block n ↦ ‖x‖ ^ 2) e.measurable.aemeasurable (by fun_prop)
  rw [hmap] at hmapint
  have hQ : (∫ x : Fin n → ℝ, ∑ i, x i ^ 2 ∂μ') =
      ∫ x : GaussianZ.BlockGaussian.Block n, ‖x‖ ^ 2 ∂μ := by
    simpa only [Function.comp_def, e, EuclideanSpace.real_norm_sq_eq, MeasurableEquiv.coe_toLp] using hmapint.symm
  rw [blockAWGN_mi_eq_pi μ, ← hQ]
  exact piAWGN_mi_toReal_le_capacity μ' hmoment'

/-- Raw independent-input/standard-noise realization of the block AWGN
capacity bound, with an almost-sure channel equation. -/
theorem rawAWGN_mi_toReal_le_capacity_of_add_ae {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (X Z Y : Ω → GaussianZ.BlockGaussian.Block n)
    (hX : Measurable X) (hZ : Measurable Z) (_hY : Measurable Y)
    (hindep : IndepFun X Z μ) (hnoise : μ.map Z = stdGaussian (GaussianZ.BlockGaussian.Block n))
    (hchannel : Y =ᵐ[μ] fun ω ↦ X ω + Z ω)
    (hmoment : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) :
    (GaussianZ.FiniteCode.mutualInformation μ X Y).toReal ≤
      (n : ℝ) / 2 * Real.log (1 +
        (∫ ω, ‖X ω‖ ^ 2 ∂μ) / (n : ℝ)) := by
  have hadd : μ.map (fun ω ↦ (X ω, X ω + Z ω)) =
      (μ.map X) ⊗ₘ blockAWGNKernel :=
    map_add_of_indepFun_stdGaussian μ X Z hX hZ hindep hnoise
  have hout : μ.map Y = ((μ.map X) ⊗ₘ blockAWGNKernel).snd := by
    calc
      μ.map Y = μ.map (fun ω ↦ X ω + Z ω) := Measure.map_congr hchannel
      _ = (μ.map fun ω ↦ (X ω, X ω + Z ω)).map Prod.snd := by
        symm
        simpa only [Function.comp_def, Pi.add_apply] using
          Measure.map_map measurable_snd (hX.prodMk (hX.add hZ))
      _ = ((μ.map X) ⊗ₘ blockAWGNKernel).snd := by rw [hadd]; rfl
  have hjoint : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X) ⊗ₘ blockAWGNKernel := by
    calc
      μ.map (fun ω ↦ (X ω, Y ω)) = μ.map (fun ω ↦ (X ω, X ω + Z ω)) := by
        apply Measure.map_congr
        filter_upwards [hchannel] with ω hω
        rw [hω]
      _ = _ := hadd
  have hmoment' : Integrable (fun x : GaussianZ.BlockGaussian.Block n ↦ ‖x‖ ^ 2) (μ.map X) := by
    have hiff := integrable_map_measure (μ := μ) (f := X)
      (g := fun x : GaussianZ.BlockGaussian.Block n ↦ ‖x‖ ^ 2) (by fun_prop) hX.aemeasurable
    exact hiff.mpr hmoment
  have hpow : (∫ x : GaussianZ.BlockGaussian.Block n, ‖x‖ ^ 2 ∂(μ.map X)) = ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
    exact integral_map hX.aemeasurable (by fun_prop)
  rw [GaussianZ.FiniteCode.mutualInformation, hout, hjoint, ← hpow]
  exact blockAWGN_mi_toReal_le_capacity (μ.map X) hmoment'

/-- Genie-subtracted receiver-two information has the actual average-power
AWGN bound, directly from the raw sender/noise independence fields. -/
theorem physical_information₂_subtracted_toReal_le_capacity {n : ℕ}
    (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) :
    (GaussianZ.FiniteCode.mutualInformation C.law C.X₂
      (GaussianZ.PhysicalCoding.receiver₂Subtracted C a P)).toReal ≤
        (n : ℝ) / 2 * Real.log (1 + C.power₂ / (n : ℝ)) := by
  have hpair : IndepFun (fun ω ↦ (C.source₁ ω, C.source₂ ω)) P.Z₂ C.law := by
    simpa only [Function.comp_def, id_eq] using
      P.independent_senders_noises.comp measurable_id measurable_snd
  have hindep : IndepFun C.X₂ P.Z₂ C.law := by
    have hφ : Measurable (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦
        C.encoder₂ q.2) := C.encoder₂_measurable.comp measurable_snd
    change IndepFun (fun ω ↦ C.encoder₂ (C.source₂ ω)) P.Z₂ C.law
    simpa only [Function.comp_def, id_eq] using hpair.comp hφ measurable_id
  exact rawAWGN_mi_toReal_le_capacity_of_add_ae C.law C.X₂ P.Z₂
    (GaussianZ.PhysicalCoding.receiver₂Subtracted C a P)
    C.X₂_measurable P.Z₂_measurable
    (C.Y₂_measurable.sub ((measurable_const_smul a).comp C.X₁_measurable))
    hindep P.noise₂_law (GaussianZ.PhysicalCoding.receiver₂Subtracted_channel C P)
    C.integrable_X₂

/-- The same bound under the code's normalized average-power budget, written
in the existing `awgnCapacity` units.  Zero blocklength is handled separately. -/
theorem physical_information₂_subtracted_le_of_power {n : ℕ}
    (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) {P₂ : ℝ}
    (hpower : C.power₂ ≤ (n : ℝ) * P₂) :
    (GaussianZ.FiniteCode.mutualInformation C.law C.X₂
      (GaussianZ.PhysicalCoding.receiver₂Subtracted C a P)).toReal ≤
        (n : ℝ) * GaussianZ.FiniteCode.AchievableCodeSequence.awgnCapacity P₂ := by
  have hbase := physical_information₂_subtracted_toReal_le_capacity C P
  by_cases hn : n = 0
  · subst n
    simpa using hbase
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hP : 0 ≤ P₂ := by
      have hp := C.power₂_nonneg
      have hnP : 0 ≤ (n : ℝ) * P₂ := le_trans hp hpower
      exact nonneg_of_mul_nonneg_right hnP hnpos
    have hratio : C.power₂ / (n : ℝ) ≤ P₂ :=
      (div_le_iff₀ hnpos).2 (by simpa [mul_comm] using hpower)
    have hqdiv : 0 ≤ C.power₂ / (n : ℝ) := div_nonneg C.power₂_nonneg hnpos.le
    have hpos : (0 : ℝ) < 1 + C.power₂ / (n : ℝ) := by linarith
    have hlog : Real.log (1 + C.power₂ / (n : ℝ)) ≤ Real.log (1 + P₂) := by
      apply Real.log_le_log hpos
      linarith
    change _ ≤ (n : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + P₂))
    calc
      _ ≤ (n : ℝ) / 2 * Real.log (1 + C.power₂ / (n : ℝ)) := hbase
      _ ≤ (n : ℝ) / 2 * Real.log (1 + P₂) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (n : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + P₂)) := by ring

end
end GaussianZ.ReceiverTwoAWGN

namespace GaussianZ.ReceiverTwoAWGN

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.ProductGaussian GaussianZ.WeightedInformation GaussianZ.FiniteCode

/-- The three-block permutation used when an independent auxiliary block is
revealed alongside the channel output. -/
noncomputable def auxiliaryOutputEquiv {X U S : Type*} [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace S] :
    X × (U × S) ≃ᵐ (X × S) × U :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl X) (MeasurableEquiv.prodComm (α := U) (β := S))).trans
    MeasurableEquiv.prodAssoc.symm

lemma map_auxiliaryOutputEquiv_prod {X U S : Type*} [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace S]
    (μX : Measure X) (μU : Measure U) (μS : Measure S)
    [SFinite μX] [SFinite μU] [SFinite μS] :
    (μX.prod (μU.prod μS)).map auxiliaryOutputEquiv =
      (μX.prod μS).prod μU := by
  let e₁ : X × (U × S) ≃ᵐ X × (S × U) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl X) (MeasurableEquiv.prodComm (α := U) (β := S))
  let e₂ : X × (S × U) ≃ᵐ (X × S) × U := MeasurableEquiv.prodAssoc.symm
  have he₁ : (μX.prod (μU.prod μS)).map e₁ = μX.prod (μS.prod μU) := by
    have hprod := Measure.map_prod_map μX (μU.prod μS)
      (f := id) (g := Prod.swap) measurable_id measurable_swap
    change (μX.prod (μU.prod μS)).map (Prod.map id Prod.swap) = _
    rw [← hprod, Measure.map_id, Measure.prod_swap]
  have he₂ : (μX.prod (μS.prod μU)).map e₂ = (μX.prod μS).prod μU := by
    have hassoc := Measure.prodAssoc_prod (μ := μX) (ν := μS) (τ := μU)
    change (μX.prod (μS.prod μU)).map MeasurableEquiv.prodAssoc.symm = _
    rw [← hassoc, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      MeasurableEquiv.prodAssoc.measurable]
    simp only [MeasurableEquiv.symm_comp_self, Measure.map_id]
  change (μX.prod (μU.prod μS)).map (e₁.trans e₂) = _
  rw [MeasurableEquiv.coe_trans, ← Measure.map_map e₂.measurable e₁.measurable, he₁, he₂]

/-- Revealing an auxiliary random variable independent of the complete
input/output pair leaves mutual information unchanged after the auxiliary is
subsequently discarded.  Both joint and independent-reference laws are
transported explicitly. -/
theorem mutualInformation_pair_left_of_indepFun
    {Ω X U S : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace S]
    [StandardBorelSpace X] [StandardBorelSpace U] [StandardBorelSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X₀ : Ω → X) (U₀ : Ω → U) (S₀ : Ω → S)
    (hX : Measurable X₀) (hU : Measurable U₀) (hS : Measurable S₀)
    (hindep : IndepFun U₀ (fun ω ↦ (X₀ ω, S₀ ω)) μ) :
    mutualInformation μ X₀ (fun ω ↦ (U₀ ω, S₀ ω)) = mutualInformation μ X₀ S₀ := by
  let Jbig : Measure (X × (U × S)) := μ.map fun ω ↦ (X₀ ω, (U₀ ω, S₀ ω))
  let Rbig : Measure (X × (U × S)) :=
    (μ.map X₀).prod (μ.map fun ω ↦ (U₀ ω, S₀ ω))
  let Jsmall : Measure (X × S) := μ.map fun ω ↦ (X₀ ω, S₀ ω)
  let Rsmall : Measure (X × S) := (μ.map X₀).prod (μ.map S₀)
  let μU : Measure U := μ.map U₀
  let e := auxiliaryOutputEquiv (X := X) (U := U) (S := S)
  have hXS : Measurable (fun ω ↦ (X₀ ω, S₀ ω)) := hX.prodMk hS
  have hUS : Measurable (fun ω ↦ (U₀ ω, S₀ ω)) := hU.prodMk hS
  have hbig : Measurable (fun ω ↦ (X₀ ω, (U₀ ω, S₀ ω))) := hX.prodMk hUS
  have hjointLaw : μ.map (fun ω ↦ ((X₀ ω, S₀ ω), U₀ ω)) = Jsmall.prod μU :=
    hindep.symm.map_prod_eq_prod_map_map hXS.aemeasurable hU.aemeasurable
  have hJG : Jbig.map e = Jsmall.prod μU := by
    calc
      Jbig.map e = μ.map (fun ω ↦ ((X₀ ω, S₀ ω), U₀ ω)) := by
        rw [show Jbig.map e = (μ.map (fun ω ↦ (X₀ ω, (U₀ ω, S₀ ω)))).map e from rfl,
          Measure.map_map e.measurable hbig]
        dsimp only [e, auxiliaryOutputEquiv, Function.comp_def]
        rfl
      _ = Jsmall.prod μU := hjointLaw
  have hUSindep : IndepFun U₀ S₀ μ := hindep.comp measurable_id measurable_snd
  have hUSlaw : μ.map (fun ω ↦ (U₀ ω, S₀ ω)) = (μ.map U₀).prod (μ.map S₀) :=
    hUSindep.map_prod_eq_prod_map_map hU.aemeasurable hS.aemeasurable
  have hRG : Rbig.map e = Rsmall.prod μU := by
    dsimp only [Rbig, Rsmall, μU, e]
    rw [hUSlaw]
    exact map_auxiliaryOutputEquiv_prod (μ.map X₀) (μ.map U₀) (μ.map S₀)
  change InformationTheory.klDiv Jbig Rbig = InformationTheory.klDiv Jsmall Rsmall
  calc
    InformationTheory.klDiv Jbig Rbig =
        InformationTheory.klDiv (Jbig.map e) (Rbig.map e) :=
      (klDiv_map_measurableEquiv Jbig Rbig e).symm
    _ = InformationTheory.klDiv (Jsmall.prod μU) (Rsmall.prod μU) := by rw [hJG, hRG]
    _ = InformationTheory.klDiv Jsmall Rsmall + InformationTheory.klDiv μU μU :=
      klDiv_prod_two Jsmall Rsmall μU μU
    _ = InformationTheory.klDiv Jsmall Rsmall := by rw [InformationTheory.klDiv_self, add_zero]

/-- A noisy linear observation cannot give more information than the clean
output together with an independent interference/noise auxiliary block. -/
theorem mutualInformation_add_interference_le
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableAdd₂ E] [StandardBorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ)
    (X U Z : Ω → E) (hX : Measurable X) (hU : Measurable U) (hZ : Measurable Z)
    (hindep : IndepFun U (fun ω ↦ (X ω, Z ω)) μ) :
    mutualInformation μ X (fun ω ↦ a • U ω + X ω + Z ω) ≤
      mutualInformation μ X (fun ω ↦ X ω + Z ω) := by
  let S : Ω → E := fun ω ↦ X ω + Z ω
  let V : Ω → E × E := fun ω ↦ (U ω, S ω)
  let d : E × E → E := fun p ↦ a • p.1 + p.2
  have hS : Measurable S := hX.add hZ
  have hV : Measurable V := hU.prodMk hS
  have hd : Measurable d := (measurable_const_smul a).comp measurable_fst |>.add measurable_snd
  have hUXS : IndepFun U (fun ω ↦ (X ω, S ω)) μ := by
    have hg : Measurable (fun p : E × E ↦ (p.1, p.1 + p.2)) :=
      measurable_fst.prodMk measurable_add
    simpa only [S, Function.comp_def, id_eq] using hindep.comp measurable_id hg
  have hmi := mutualInformation_map_right_le μ X V d hX hV hd
  have hrec : d ∘ V = (fun ω ↦ a • U ω + X ω + Z ω) := by
    funext ω
    dsimp only [d, V, S, Function.comp_def]
    abel
  rw [hrec, mutualInformation_pair_left_of_indepFun μ X U S hX hU hS hUXS] at hmi
  exact hmi

end
end GaussianZ.ReceiverTwoAWGN

namespace GaussianZ.ReceiverTwoAWGN

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.RegularChannel GaussianZ.PhysicalCoding GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode

lemma mutualInformation_congr_right_of_ae
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) (X₀ : Ω → X) {Y₀ Y₁ : Ω → Y} (h : Y₀ =ᵐ[μ] Y₁) :
    mutualInformation μ X₀ Y₀ = mutualInformation μ X₀ Y₁ := by
  have hj : (fun ω ↦ (X₀ ω, Y₀ ω)) =ᵐ[μ] (fun ω ↦ (X₀ ω, Y₁ ω)) := by
    filter_upwards [h] with ω hω
    rw [hω]
  unfold mutualInformation
  rw [Measure.map_congr hj, Measure.map_congr h]

/-- Raw joint independence of the first input from the second input/noise pair.
This is a consequence of the physical sender/noise fields, not an added field. -/
theorem physical_input₁_indep_input₂_noise₂ {n : ℕ} (C : FiniteTwoUserBlockCode n)
    {a : ℝ} (P : GaussianZPhysicalCode C a) :
    IndepFun C.X₁ (fun ω ↦ (C.X₂ ω, P.Z₂ ω)) C.law := by
  have hpair : IndepFun (fun ω ↦ (C.source₁ ω, C.source₂ ω)) P.Z₂ C.law := by
    simpa only [Function.comp_def, id_eq] using
      P.independent_senders_noises.comp measurable_id measurable_snd
  have hpair_swap : IndepFun (fun ω ↦ (C.source₂ ω, C.source₁ ω)) P.Z₂ C.law := by
    simpa only [Function.comp_def, id_eq, Prod.swap_prod_mk] using
      hpair.comp measurable_swap measurable_id
  have hsrc : IndepFun C.source₁ (fun ω ↦ (C.source₂ ω, P.Z₂ ω)) C.law :=
    indepFun_snd_prodMk_of_indepFun C.law C.source₂ C.source₁ P.Z₂
      C.source₂_measurable C.source₁_measurable P.Z₂_measurable
      C.independent_senders.symm hpair_swap
  have hψ : Measurable (fun q : (Fin C.M₂ × C.R₂) × GaussianZ.FiniteCode.Block n ↦
      (C.encoder₂ q.1, q.2)) :=
    (C.encoder₂_measurable.comp measurable_fst).prodMk measurable_snd
  change IndepFun (fun ω ↦ C.encoder₁ (C.source₁ ω))
    (fun ω ↦ (C.encoder₂ (C.source₂ ω), P.Z₂ ω)) C.law
  simpa only [Function.comp_def] using hsrc.comp C.encoder₁_measurable hψ

/-- Original receiver-two MI is bounded by the genie-subtracted MI.  The proof
uses the whole pair/noise independence theorem above, not just `X₁ ⟂ X₂`. -/
theorem physical_information₂_le_subtracted {n : ℕ} (C : FiniteTwoUserBlockCode n)
    {a : ℝ} (P : GaussianZPhysicalCode C a) :
    mutualInformation C.law C.X₂ C.Y₂ ≤
      mutualInformation C.law C.X₂ (receiver₂Subtracted C a P) := by
  let Yraw : C.Ω → GaussianZ.FiniteCode.Block n := fun ω ↦ a • C.X₁ ω + C.X₂ ω + P.Z₂ ω
  have hraw := mutualInformation_add_interference_le C.law a C.X₂ C.X₁ P.Z₂
    C.X₂_measurable C.X₁_measurable P.Z₂_measurable
    (physical_input₁_indep_input₂_noise₂ C P)
  change mutualInformation C.law C.X₂ C.Y₂ ≤
    mutualInformation C.law C.X₂ (receiver₂Subtracted C a P)
  calc
    mutualInformation C.law C.X₂ C.Y₂ = mutualInformation C.law C.X₂ Yraw :=
      mutualInformation_congr_right_of_ae C.law C.X₂ P.channel₂
    _ ≤ mutualInformation C.law C.X₂ (fun ω ↦ C.X₂ ω + P.Z₂ ω) := hraw
    _ = mutualInformation C.law C.X₂ (receiver₂Subtracted C a P) :=
      (mutualInformation_congr_right_of_ae C.law C.X₂
        (receiver₂Subtracted_channel C P)).symm

/-- Original-output finiteness follows from the proved comparison and the raw
AWGN finiteness theorem; the code's stored finiteness field is not invoked. -/
theorem physical_information₂_ne_top {n : ℕ} (C : FiniteTwoUserBlockCode n)
    {a : ℝ} (P : GaussianZPhysicalCode C a) :
    mutualInformation C.law C.X₂ C.Y₂ ≠ ∞ :=
  ne_top_of_le_ne_top (physical_information₂_subtracted_ne_top C P)
    (physical_information₂_le_subtracted C P)

/-- Original receiver-two pointwise AWGN/genie bound in total-block power units. -/
theorem physical_information₂_toReal_le_capacity {n : ℕ}
    (C : FiniteTwoUserBlockCode n) {a : ℝ} (P : GaussianZPhysicalCode C a) :
    (mutualInformation C.law C.X₂ C.Y₂).toReal ≤
      (n : ℝ) / 2 * Real.log (1 + C.power₂ / (n : ℝ)) := by
  have hreal := ENNReal.toReal_mono (physical_information₂_subtracted_ne_top C P)
    (physical_information₂_le_subtracted C P)
  exact hreal.trans (physical_information₂_subtracted_toReal_le_capacity C P)

/-- Original receiver-two information bound under its actual expected
average-power constraint. -/
theorem physical_information₂_le_of_power {n : ℕ}
    (C : FiniteTwoUserBlockCode n) {a : ℝ} (P : GaussianZPhysicalCode C a)
    {P₂ : ℝ} (hpower : C.power₂ ≤ (n : ℝ) * P₂) :
    C.information₂ ≤ (n : ℝ) * AchievableCodeSequence.awgnCapacity P₂ := by
  have hreal := ENNReal.toReal_mono (physical_information₂_subtracted_ne_top C P)
    (physical_information₂_le_subtracted C P)
  exact hreal.trans (physical_information₂_subtracted_le_of_power C P hpower)

/-- Receiver-one pointwise bound, directly from the raw AWGN channel. -/
theorem physical_information₁_toReal_le_capacity {n : ℕ}
    (C : FiniteTwoUserBlockCode n) {a : ℝ} (P : GaussianZPhysicalCode C a) :
    (mutualInformation C.law C.X₁ C.Y₁).toReal ≤
      (n : ℝ) / 2 * Real.log (1 + C.power₁ / (n : ℝ)) := by
  have hpair : IndepFun (fun ω ↦ (C.source₁ ω, C.source₂ ω)) P.Z₁ C.law := by
    simpa only [Function.comp_def, id_eq] using
      P.independent_senders_noises.comp measurable_id measurable_fst
  have hindep : IndepFun C.X₁ P.Z₁ C.law := by
    have hφ : Measurable (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦
        C.encoder₁ q.1) := C.encoder₁_measurable.comp measurable_fst
    change IndepFun (fun ω ↦ C.encoder₁ (C.source₁ ω)) P.Z₁ C.law
    simpa only [Function.comp_def, id_eq] using hpair.comp hφ measurable_id
  exact rawAWGN_mi_toReal_le_capacity_of_add_ae C.law C.X₁ P.Z₁ C.Y₁
    C.X₁_measurable P.Z₁_measurable C.Y₁_measurable hindep P.noise₁_law
    P.channel₁ C.integrable_X₁

/-- Receiver-one normalized expected-power form. -/
theorem physical_information₁_le_of_power {n : ℕ}
    (C : FiniteTwoUserBlockCode n) {a : ℝ} (P : GaussianZPhysicalCode C a)
    {P₁ : ℝ} (hpower : C.power₁ ≤ (n : ℝ) * P₁) :
    C.information₁ ≤ (n : ℝ) * AchievableCodeSequence.awgnCapacity P₁ := by
  have hbase := physical_information₁_toReal_le_capacity C P
  by_cases hn : n = 0
  · subst n
    simpa [FiniteTwoUserBlockCode.information₁] using hbase
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hP : 0 ≤ P₁ := by
      have hnP : 0 ≤ (n : ℝ) * P₁ := le_trans C.power₁_nonneg hpower
      exact nonneg_of_mul_nonneg_right hnP hnpos
    have hratio : C.power₁ / (n : ℝ) ≤ P₁ :=
      (div_le_iff₀ hnpos).2 (by simpa [mul_comm] using hpower)
    have hqdiv : 0 ≤ C.power₁ / (n : ℝ) := div_nonneg C.power₁_nonneg hnpos.le
    have hpos : (0 : ℝ) < 1 + C.power₁ / (n : ℝ) := by linarith
    have hlog : Real.log (1 + C.power₁ / (n : ℝ)) ≤ Real.log (1 + P₁) := by
      apply Real.log_le_log hpos
      linarith
    change _ ≤ (n : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + P₁))
    calc
      _ ≤ (n : ℝ) / 2 * Real.log (1 + C.power₁ / (n : ℝ)) := hbase
      _ ≤ (n : ℝ) / 2 * Real.log (1 + P₁) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (n : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + P₁)) := by ring

end
end GaussianZ.ReceiverTwoAWGN

namespace GaussianZ.ReceiverTwoAWGN

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.RegularChannel GaussianZ.PhysicalCoding GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode

/-- A raw original-output Fano proof: the final finiteness bound is supplied by
`physical_information₂_ne_top`, and the channel processing field by
`physical_markov₂`, not by the corresponding code-structure fields. -/
theorem physical_fano₂ {n : ℕ} (C : FiniteTwoUserBlockCode n)
    {a : ℝ} (P : GaussianZPhysicalCode C a) :
    Real.log C.M₂ ≤ C.information₂ + Real.binEntropy C.error₂ +
      C.error₂ * Real.log C.M₂ := by
  have hF := fano_uniform_reconstruction C.law C.W₂ C.Y₂ C.decoder₂
    C.W₂_measurable C.Y₂_measurable C.decoder₂_measurable C.uniform₂
  have hdec : mutualInformation C.law C.W₂ (C.decoder₂ ∘ C.Y₂) ≤
      mutualInformation C.law C.W₂ C.Y₂ :=
    mutualInformation_map_right_le C.law C.W₂ C.Y₂ C.decoder₂
      C.W₂_measurable C.Y₂_measurable C.decoder₂_measurable
  have hchan : mutualInformation C.law C.W₂ C.Y₂ ≤
      mutualInformation C.law C.X₂ C.Y₂ :=
    markov_data_processing C.law C.W₂ C.X₂ C.Y₂
      C.W₂_measurable C.X₂_measurable C.Y₂_measurable (physical_markov₂ C P)
  have hreal : (mutualInformation C.law C.W₂
      (C.decoder₂ ∘ C.Y₂)).toReal ≤ C.information₂ :=
    ENNReal.toReal_mono (physical_information₂_ne_top C P) (hdec.trans hchan)
  change Real.log C.M₂ ≤ (mutualInformation C.law C.W₂
    (C.decoder₂ ∘ C.Y₂)).toReal + Real.binEntropy C.error₂ +
      C.error₂ * Real.log C.M₂ at hF
  exact hF.trans (by gcongr)

/-- Original receiver-two rate converse for a sequence with its actual
physical Gaussian-Z realization.  The AWGN input is now a theorem. -/
theorem physical_rate₂_le_awgnCapacity {p : GaussianZParameters} {r : ℝ × ℝ}
    (S : AchievableGaussianZSequence p r) :
    r.2 ≤ AchievableCodeSequence.awgnCapacity p.P₂ := by
  exact AchievableCodeSequence.rate_le_of_fano_information
    (fun n hn ↦ (S.codes.code n).log_card_eq_mul_rate₂ hn)
    S.codes.rate₂_tendsto S.codes.error₂_tendsto
    (fun n _ ↦ physical_fano₂ (S.codes.code n) (S.physical n))
    (fun n _ ↦ physical_information₂_le_of_power (S.codes.code n) (S.physical n)
      (S.codes.power n).2)

/-- The first-receiver analogue, with both Markov and finiteness steps again
proved from the raw physical fields. -/
theorem physical_fano₁ {n : ℕ} (C : FiniteTwoUserBlockCode n)
    {a : ℝ} (P : GaussianZPhysicalCode C a) :
    Real.log C.M₁ ≤ C.information₁ + Real.binEntropy C.error₁ +
      C.error₁ * Real.log C.M₁ := by
  have hF := fano_uniform_reconstruction C.law C.W₁ C.Y₁ C.decoder₁
    C.W₁_measurable C.Y₁_measurable C.decoder₁_measurable C.uniform₁
  have hdec : mutualInformation C.law C.W₁ (C.decoder₁ ∘ C.Y₁) ≤
      mutualInformation C.law C.W₁ C.Y₁ :=
    mutualInformation_map_right_le C.law C.W₁ C.Y₁ C.decoder₁
      C.W₁_measurable C.Y₁_measurable C.decoder₁_measurable
  have hchan : mutualInformation C.law C.W₁ C.Y₁ ≤
      mutualInformation C.law C.X₁ C.Y₁ :=
    markov_data_processing C.law C.W₁ C.X₁ C.Y₁
      C.W₁_measurable C.X₁_measurable C.Y₁_measurable (physical_markov₁ C P)
  have hreal : (mutualInformation C.law C.W₁
      (C.decoder₁ ∘ C.Y₁)).toReal ≤ C.information₁ :=
    ENNReal.toReal_mono (physical_information₁_ne_top C P) (hdec.trans hchan)
  change Real.log C.M₁ ≤ (mutualInformation C.law C.W₁
    (C.decoder₁ ∘ C.Y₁)).toReal + Real.binEntropy C.error₁ +
      C.error₁ * Real.log C.M₁ at hF
  exact hF.trans (by gcongr)

/-- First-receiver rate converse without a separately postulated AWGN bound. -/
theorem physical_rate₁_le_awgnCapacity {p : GaussianZParameters} {r : ℝ × ℝ}
    (S : AchievableGaussianZSequence p r) :
    r.1 ≤ AchievableCodeSequence.awgnCapacity p.P₁ := by
  exact AchievableCodeSequence.rate_le_of_fano_information
    (fun n hn ↦ (S.codes.code n).log_card_eq_mul_rate₁ hn)
    S.codes.rate₁_tendsto S.codes.error₁_tendsto
    (fun n _ ↦ physical_fano₁ (S.codes.code n) (S.physical n))
    (fun n _ ↦ physical_information₁_le_of_power (S.codes.code n) (S.physical n)
      (S.codes.power n).1)

/-- Both actual pointwise probability/Fano consequences for the same physical
Gaussian-Z code sequence. -/
theorem physical_pointwise_awgn_bounds {p : GaussianZParameters} {r : ℝ × ℝ}
    (S : AchievableGaussianZSequence p r) :
    r.1 ≤ AchievableCodeSequence.awgnCapacity p.P₁ ∧
      r.2 ≤ AchievableCodeSequence.awgnCapacity p.P₂ :=
  ⟨physical_rate₁_le_awgnCapacity S, physical_rate₂_le_awgnCapacity S⟩

/-- Explicit zero-block simplification for the original receiver-two
information.  Both random variables take values in the singleton block type. -/
theorem physical_information₂_zeroBlock (C : FiniteTwoUserBlockCode 0) :
    C.information₂ = 0 := by
  have hX : C.X₂ = fun _ ↦ (0 : GaussianZ.FiniteCode.Block 0) := by
    funext ω
    exact Subsingleton.elim _ _
  have hY : C.Y₂ = fun _ ↦ (0 : GaussianZ.FiniteCode.Block 0) := by
    funext ω
    exact Subsingleton.elim _ _
  rw [FiniteTwoUserBlockCode.information₂, hX, hY,
    mutualInformation_const, ENNReal.toReal_zero]

end
end GaussianZ.ReceiverTwoAWGN

namespace GaussianZ.ReceiverTwoAWGN

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.BlockGaussian GaussianZ.FiniteCode

/-- Code-free original-output comparison.  The two independence assumptions are
exactly the input/noise independence and the stronger interference/input-pair
independence needed respectively for AWGN and genie disclosure. -/
theorem originalInformation₂_le_rawAWGN_of_raw {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ)
    (X₁ X₂ Z₂ Y₂ : Ω → GaussianZ.FiniteCode.Block n)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hZ₂ : Measurable Z₂)
    (hinterference : IndepFun X₁ (fun ω ↦ (X₂ ω, Z₂ ω)) μ)
    (hchannel : Y₂ =ᵐ[μ] fun ω ↦ a • X₁ ω + X₂ ω + Z₂ ω) :
    mutualInformation μ X₂ Y₂ ≤ mutualInformation μ X₂ (fun ω ↦ X₂ ω + Z₂ ω) := by
  calc
    mutualInformation μ X₂ Y₂ =
        mutualInformation μ X₂ (fun ω ↦ a • X₁ ω + X₂ ω + Z₂ ω) :=
      mutualInformation_congr_right_of_ae μ X₂ hchannel
    _ ≤ mutualInformation μ X₂ (fun ω ↦ X₂ ω + Z₂ ω) :=
      mutualInformation_add_interference_le μ a X₂ X₁ Z₂ hX₂ hX₁ hZ₂ hinterference

/-- Original unconditioned receiver-two information is finite from raw laws,
with no code structure and no finiteness hypothesis. -/
theorem originalInformation₂_ne_top_of_raw {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ)
    (X₁ X₂ Z₂ Y₂ : Ω → GaussianZ.FiniteCode.Block n)
    (hX₁ : Measurable X₁) (hZ₂ : Measurable Z₂) (_hY₂ : Measurable Y₂)
    (hX₂ : Measurable X₂)
    (hinput : IndepFun X₂ Z₂ μ)
    (hinterference : IndepFun X₁ (fun ω ↦ (X₂ ω, Z₂ ω)) μ)
    (hnoise : μ.map Z₂ = stdGaussian (GaussianZ.FiniteCode.Block n))
    (hchannel : Y₂ =ᵐ[μ] fun ω ↦ a • X₁ ω + X₂ ω + Z₂ ω)
    (hmoment : Integrable (fun ω ↦ ‖X₂ ω‖ ^ 2) μ) :
    mutualInformation μ X₂ Y₂ ≠ ∞ := by
  have hclean : mutualInformation μ X₂ (fun ω ↦ X₂ ω + Z₂ ω) ≠ ∞ :=
    rawAWGN_mi_ne_top_of_add_ae μ X₂ Z₂ (fun ω ↦ X₂ ω + Z₂ ω)
      hX₂ hZ₂ (hX₂.add hZ₂) hinput hnoise
      (Filter.Eventually.of_forall fun ω ↦ rfl) (hmoment.div_const 2)
  exact ne_top_of_le_ne_top hclean
    (originalInformation₂_le_rawAWGN_of_raw μ a X₁ X₂ Z₂ Y₂
      hX₁ hX₂ hZ₂ hinterference hchannel)

/-- Code-free exact original-output average-power bound. -/
theorem originalInformation₂_toReal_le_capacity_of_raw {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ)
    (X₁ X₂ Z₂ : Ω → GaussianZ.FiniteCode.Block n) (Y₂ : Ω → GaussianZ.FiniteCode.Block n)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hZ₂ : Measurable Z₂)
    (_hY₂ : Measurable Y₂)
    (hinput : IndepFun X₂ Z₂ μ)
    (hinterference : IndepFun X₁ (fun ω ↦ (X₂ ω, Z₂ ω)) μ)
    (hnoise : μ.map Z₂ = stdGaussian (GaussianZ.FiniteCode.Block n))
    (hchannel : Y₂ =ᵐ[μ] fun ω ↦ a • X₁ ω + X₂ ω + Z₂ ω)
    (hmoment : Integrable (fun ω ↦ ‖X₂ ω‖ ^ 2) μ) :
    (mutualInformation μ X₂ Y₂).toReal ≤
      (n : ℝ) / 2 * Real.log (1 +
        (∫ ω, ‖X₂ ω‖ ^ 2 ∂μ) / (n : ℝ)) := by
  have hclean : mutualInformation μ X₂ (fun ω ↦ X₂ ω + Z₂ ω) ≠ ∞ :=
    rawAWGN_mi_ne_top_of_add_ae μ X₂ Z₂ (fun ω ↦ X₂ ω + Z₂ ω)
      hX₂ hZ₂ (hX₂.add hZ₂) hinput hnoise
      (Filter.Eventually.of_forall fun ω ↦ rfl) (hmoment.div_const 2)
  have hreal := ENNReal.toReal_mono hclean
    (originalInformation₂_le_rawAWGN_of_raw μ a X₁ X₂ Z₂ Y₂
      hX₁ hX₂ hZ₂ hinterference hchannel)
  have hcap : (mutualInformation μ X₂ (fun ω ↦ X₂ ω + Z₂ ω)).toReal ≤
      (n : ℝ) / 2 * Real.log (1 +
        (∫ ω, ‖X₂ ω‖ ^ 2 ∂μ) / (n : ℝ)) :=
    rawAWGN_mi_toReal_le_capacity_of_add_ae μ X₂ Z₂ (fun ω ↦ X₂ ω + Z₂ ω)
      hX₂ hZ₂ (hX₂.add hZ₂) hinput hnoise
      (Filter.Eventually.of_forall fun ω ↦ rfl) hmoment
  exact hreal.trans hcap

end
end GaussianZ.ReceiverTwoAWGN
