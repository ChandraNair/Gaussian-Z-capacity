import GaussianZ.RD.OriginalForward
import GaussianZ.Analysis.Intermediate.LateCloudMixture
import GaussianZ.Analysis.Contact
import GaussianZ.ConditionalInformation

/-!
# Finite-block Gaussian cross entropy

This file proves the Gaussian cross-entropy/deficit identity for the actual
finite-dimensional laws used by the physical block model.  It is a measure
identity, not a scalar surrogate for vector KL or differential entropy.
-/

namespace GaussianZ.PhysicalCoding.PricedBlock

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory GaussianZ
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

open GaussianZ.Analysis.Intermediate.LateCloudMixture
open GaussianZ.RD

variable {ι : Type*} [Fintype ι]

/-- The log density of the actual finite-dimensional Gaussian law is integrable
under any law with finite centered second moment. -/
theorem integrable_log_gaussianWeight
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    {w : ℝ} (hw : 0 < w) (q : EuclideanSpace ℝ ι)
    (hsecond : Integrable (fun y : EuclideanSpace ℝ ι => ‖y - q‖ ^ 2) P) :
    Integrable (fun y => Real.log (gaussianWeight w q y).toReal) P := by
  have hcenter : Integrable (fun y : EuclideanSpace ℝ ι => ‖q - y‖ ^ 2) P := by
    apply hsecond.congr
    exact ae_of_all _ fun y => by simp only [norm_sub_rev]
  simp_rw [log_gaussianWeight, gaussianLogDensity]
  exact (integrable_const _).sub (hcenter.div_const (2 * w))

/-- The volume log-likelihood ratio decomposes through the Gaussian reference,
with the genuine Gaussian log density as the correction. -/
theorem llr_volume_eq_gaussianLaw_add_logWeight
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    {w : ℝ} (hw : 0 < w) (q : EuclideanSpace ℝ ι)
    (hfin : klDiv P (gaussianLaw w q) ≠ ∞) :
    llr P (volume : Measure (EuclideanSpace ℝ ι)) =ᵐ[P]
      fun y => llr P (gaussianLaw w q) y +
        Real.log (gaussianWeight w q y).toReal := by
  letI := isProbabilityMeasure_gaussianLaw hw q
  have hPg : P ≪ gaussianLaw w q := (klDiv_ne_top_iff.mp hfin).1
  have hlog : llr P (gaussianLaw w q) =ᵐ[P]
      fun y => llr P volume y - Real.log (gaussianWeight w q y).toReal := by
    letI : IsProbabilityMeasure
        ((volume : Measure (EuclideanSpace ℝ ι)).withDensity
          (fun y : EuclideanSpace ℝ ι => gaussianWeight w q y)) := by
      change IsProbabilityMeasure (gaussianLaw w q)
      infer_instance
    rw [gaussianLaw]
    exact llr_withDensity_right_ae P volume _
      (measurable_gaussianWeight w).of_uncurry_left hPg
  filter_upwards [hlog] with y hy
  rw [hy]
  ring

/-- **Actual vector Gaussian cross entropy.**  Finite Gaussian KL supplies the
LLR integrability; no separate all-representatives or density-smoothness
hypothesis occurs.  The final term is the actual signed real KL deficit. -/
theorem differentialEntropy_gaussianLaw_deficit
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    {w : ℝ} (hw : 0 < w) (q : EuclideanSpace ℝ ι)
    (hfin : klDiv P (gaussianLaw w q) ≠ ∞)
    (hsecond : Integrable (fun y : EuclideanSpace ℝ ι => ‖y - q‖ ^ 2) P) :
    differentialEntropy P volume =
      Contact.entropy (Fintype.card ι) w +
        ((∫ y, ‖y - q‖ ^ 2 ∂P) - (Fintype.card ι : ℝ) * w) / (2 * w) -
        (klDiv P (gaussianLaw w q)).toReal := by
  letI := isProbabilityMeasure_gaussianLaw hw q
  have hPg : P ≪ gaussianLaw w q := (klDiv_ne_top_iff.mp hfin).1
  have hLG : Integrable (llr P (gaussianLaw w q)) P :=
    (klDiv_ne_top_iff.mp hfin).2
  have hweight := integrable_log_gaussianWeight P hw q hsecond
  have hdecomp := llr_volume_eq_gaussianLaw_add_logWeight P hw q hfin
  have hLV : Integrable (llr P (volume : Measure (EuclideanSpace ℝ ι))) P := by
    apply Integrable.congr (hLG.add hweight)
    exact hdecomp.symm
  have hweight_integral :
      (∫ y, Real.log (gaussianWeight w q y).toReal ∂P) =
        -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * w) -
          (∫ y, ‖y - q‖ ^ 2 ∂P) / (2 * w) := by
    have hcenter : Integrable (fun y : EuclideanSpace ℝ ι => ‖q - y‖ ^ 2) P := by
      apply hsecond.congr
      exact ae_of_all _ fun y => by simp only [norm_sub_rev]
    simp_rw [log_gaussianWeight, gaussianLogDensity]
    rw [integral_sub (integrable_const _) (hcenter.div_const _), integral_const,
      integral_div]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul]
    congr 2
    apply integral_congr_ae
    exact ae_of_all _ fun y => by simp only [norm_sub_rev]
  have hLV_integral :
      (∫ y, llr P (volume : Measure (EuclideanSpace ℝ ι)) y ∂P) =
        (klDiv P (gaussianLaw w q)).toReal +
          ∫ y, Real.log (gaussianWeight w q y).toReal ∂P := by
    rw [integral_congr_ae hdecomp, integral_add hLG hweight,
      InformationTheory.toReal_klDiv hPg hLG]
    simp [measureReal_def]
  have hlogprod : Real.log (2 * Real.pi * w) =
      Real.log (2 * Real.pi) + Real.log w :=
    Real.log_mul (by positivity) hw.ne'
  change -(∫ y, llr P (volume : Measure (EuclideanSpace ℝ ι)) y ∂P) = _
  rw [hLV_integral, hweight_integral, hlogprod]
  unfold Contact.entropy
  have hw0 : w ≠ 0 := hw.ne'
  field_simp
  ring


/-- Fiberwise cross entropy averaged over a genuine composition product.  The
Gaussian KL hypotheses are a.e. and integrable, not assertions about arbitrary
measurable-kernel representatives.  The centered trace is integrated over the
actual joint law, and the output entropy is proved integrable. -/
theorem integrable_and_integral_differentialEntropy_gaussianLaw_deficit
    {U : Type*} [MeasurableSpace U]
    (ν : Measure U) [IsProbabilityMeasure ν]
    (κ : Kernel U (EuclideanSpace ℝ ι)) [IsMarkovKernel κ]
    (m : U → EuclideanSpace ℝ ι) (hm : Measurable m)
    {w : ℝ} (hw : 0 < w)
    (hfin : ∀ᵐ u ∂ν, klDiv (κ u) (gaussianLaw w (m u)) ≠ ∞)
    (hD : Integrable (fun u => (klDiv (κ u) (gaussianLaw w (m u))).toReal) ν)
    (hsecond : Integrable (fun p : U × EuclideanSpace ℝ ι =>
      ‖p.2 - m p.1‖ ^ 2) (ν ⊗ₘ κ)) :
    Integrable (fun u => differentialEntropy (κ u) volume) ν ∧
      (∫ u, differentialEntropy (κ u) volume ∂ν) =
        Contact.entropy (Fintype.card ι) w +
          ((∫ p : U × EuclideanSpace ℝ ι, ‖p.2 - m p.1‖ ^ 2 ∂(ν ⊗ₘ κ)) -
            (Fintype.card ι : ℝ) * w) / (2 * w) -
          ∫ u, (klDiv (κ u) (gaussianLaw w (m u))).toReal ∂ν := by
  have hsecond_meas : AEStronglyMeasurable
      (fun p : U × EuclideanSpace ℝ ι => ‖p.2 - m p.1‖ ^ 2) (ν ⊗ₘ κ) := by
    fun_prop
  have hfiber : ∀ᵐ u ∂ν,
      Integrable (fun y : EuclideanSpace ℝ ι => ‖y - m u‖ ^ 2) (κ u) :=
    ((Measure.integrable_compProd_iff hsecond_meas).mp hsecond).1
  have htrace : Integrable
      (fun u => ∫ y : EuclideanSpace ℝ ι, ‖y - m u‖ ^ 2 ∂(κ u)) ν := by
    have hnorm := ((Measure.integrable_compProd_iff hsecond_meas).mp hsecond).2
    apply Integrable.congr hnorm
    exact ae_of_all _ fun u => by
      simp only [Real.norm_eq_abs]
      apply integral_congr_ae
      exact ae_of_all _ fun y => abs_of_nonneg (sq_nonneg _)
  have hpoint : ∀ᵐ u ∂ν, differentialEntropy (κ u) volume =
      Contact.entropy (Fintype.card ι) w +
        ((∫ y, ‖y - m u‖ ^ 2 ∂(κ u)) - (Fintype.card ι : ℝ) * w) /
          (2 * w) - (klDiv (κ u) (gaussianLaw w (m u))).toReal := by
    filter_upwards [hfin, hfiber] with u hu hmu
    exact differentialEntropy_gaussianLaw_deficit (κ u) hw (m u) hu hmu
  have hformula : Integrable (fun u =>
      Contact.entropy (Fintype.card ι) w +
        ((∫ y, ‖y - m u‖ ^ 2 ∂(κ u)) - (Fintype.card ι : ℝ) * w) /
          (2 * w) - (klDiv (κ u) (gaussianLaw w (m u))).toReal) ν :=
    ((integrable_const _).add
      (((htrace.sub (integrable_const _)).div_const (2 * w)))).sub hD
  have hentropy : Integrable (fun u => differentialEntropy (κ u) volume) ν :=
    Integrable.congr hformula (hpoint.mono fun _ h => h.symm)
  refine ⟨hentropy, ?_⟩
  rw [integral_congr_ae hpoint]
  have hbase : Integrable (fun u =>
      (∫ y, ‖y - m u‖ ^ 2 ∂(κ u)) - (Fintype.card ι : ℝ) * w) ν :=
    htrace.sub (integrable_const _)
  have hscaled : Integrable (fun u =>
      ((∫ y, ‖y - m u‖ ^ 2 ∂(κ u)) - (Fintype.card ι : ℝ) * w) /
        (2 * w)) ν := hbase.div_const (2 * w)
  have hmain :
      (∫ u, Contact.entropy (Fintype.card ι) w +
        ((∫ y, ‖y - m u‖ ^ 2 ∂(κ u)) - (Fintype.card ι : ℝ) * w) /
          (2 * w) - (klDiv (κ u) (gaussianLaw w (m u))).toReal ∂ν) =
        (∫ u, Contact.entropy (Fintype.card ι) w +
          ((∫ y, ‖y - m u‖ ^ 2 ∂(κ u)) - (Fintype.card ι : ℝ) * w) /
            (2 * w) ∂ν) -
          ∫ u, (klDiv (κ u) (gaussianLaw w (m u))).toReal ∂ν := by
    simpa only [Pi.add_apply] using integral_sub ((integrable_const
      (Contact.entropy (Fintype.card ι) w) (μ := ν)).add hscaled) hD
  have h₂ := integral_add (integrable_const (Contact.entropy (Fintype.card ι) w))
    hscaled
  have h₃ := integral_sub htrace
    (integrable_const ((Fintype.card ι : ℝ) * w) (μ := ν))
  have h₄ := integral_const (μ := ν) (Contact.entropy (Fintype.card ι) w)
  have h₅ := integral_div (μ := ν) (f := fun u =>
    (∫ y, ‖y - m u‖ ^ 2 ∂(κ u)) - (Fintype.card ι : ℝ) * w) (2 * w)
  have h₆ := integral_const (μ := ν) ((Fintype.card ι : ℝ) * w)
  rw [hmain, h₂, h₅, h₃, h₄, h₆]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    one_mul]
  rw [← Measure.integral_compProd hsecond]

/-- In the constant-reference case, finite joint KL is enough: it supplies the
a.e. conditional finiteness and the outer KL integrability used above. -/
theorem integral_differentialEntropy_gaussianLaw_deficit_of_joint_kl
    {U : Type*} [MeasurableSpace U]
    (ν : Measure U) [IsProbabilityMeasure ν]
    (κ : Kernel U (EuclideanSpace ℝ ι)) [IsMarkovKernel κ]
    {w : ℝ} (hw : 0 < w)
    (hjoint : klDiv (ν ⊗ₘ κ) (ν.prod (gaussianLaw w 0)) ≠ ∞)
    (hsecond : Integrable (fun p : U × EuclideanSpace ℝ ι =>
      ‖p.2‖ ^ 2) (ν ⊗ₘ κ)) :
    Integrable (fun u => differentialEntropy (κ u) volume) ν ∧
      (∫ u, differentialEntropy (κ u) volume ∂ν) =
        Contact.entropy (Fintype.card ι) w +
          ((∫ p : U × EuclideanSpace ℝ ι, ‖p.2‖ ^ 2 ∂(ν ⊗ₘ κ)) -
            (Fintype.card ι : ℝ) * w) / (2 * w) -
          ∫ u, (klDiv (κ u) (gaussianLaw w 0)).toReal ∂ν := by
  letI := isProbabilityMeasure_gaussianLaw hw (0 : EuclideanSpace ℝ ι)
  have href : klDiv (ν ⊗ₘ κ) (ν ⊗ₘ Kernel.const U (gaussianLaw w 0)) ≠ ∞ := by
    simpa only [Measure.compProd_const] using hjoint
  have hreg := GaussianZ.RD.Forward.kernel_kl_regular_of_compProd_ne_top
    ν κ (Kernel.const U (gaussianLaw w 0)) href
  have hsecond' : Integrable (fun p : U × EuclideanSpace ℝ ι =>
      ‖p.2 - (fun _ : U => (0 : EuclideanSpace ℝ ι)) p.1‖ ^ 2) (ν ⊗ₘ κ) := by
    simpa using hsecond
  simpa using integrable_and_integral_differentialEntropy_gaussianLaw_deficit
    ν κ (fun _ : U => (0 : EuclideanSpace ℝ ι)) measurable_const hw
      (by simpa only [Kernel.const_apply] using hreg.2.1)
      (by simpa only [Kernel.const_apply] using hreg.2.2) hsecond'



/-- **Priced deficit for actual block output laws.**  The four measures can be
marginals or almost-everywhere conditional output measures.  Their Gaussian
KL finiteness and centered second moments yield all four cross-entropy
identities in `prop:deficit`; the unconditional output KL remains explicit. -/
theorem exact_priced_deficit_of_gaussianLaws
    {a P₁ P₂ v β p₁ p₂ r : ℝ}
    (P₀ Pc₂ Pc₁ Pch : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Pc₂]
    [IsProbabilityMeasure Pc₁] [IsProbabilityMeasure Pch]
    (q : EuclideanSpace ℝ ι)
    (ha : 0 < a) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hv : 0 ≤ v)
    (hβ : β = Contact.weight a P₂ v)
    (hfin₀ : klDiv P₀ (gaussianLaw
      (P₁ + 1 / a ^ 2 + Contact.normalizedPower a P₂) 0) ≠ ∞)
    (hfin₂ : klDiv Pc₂ (gaussianLaw
      (v + 1 / a ^ 2 + Contact.normalizedPower a P₂) q) ≠ ∞)
    (hfin₁ : klDiv Pc₁ (gaussianLaw (1 + v) q) ≠ ∞)
    (hfinh : klDiv Pch (gaussianLaw (v + 1 / a ^ 2) q) ≠ ∞)
    (hsecond₀ : Integrable (fun y : EuclideanSpace ℝ ι => ‖y‖ ^ 2) P₀)
    (hsecond₂ : Integrable (fun y : EuclideanSpace ℝ ι => ‖y - q‖ ^ 2) Pc₂)
    (hsecond₁ : Integrable (fun y : EuclideanSpace ℝ ι => ‖y - q‖ ^ 2) Pc₁)
    (hsecondh : Integrable (fun y : EuclideanSpace ℝ ι => ‖y - q‖ ^ 2) Pch)
    (htrace₀ : (∫ y, ‖y‖ ^ 2 ∂P₀) =
      p₁ + p₂ + (Fintype.card ι : ℝ) * (1 / a ^ 2))
    (htrace₂ : (∫ y, ‖y - q‖ ^ 2 ∂Pc₂) =
      r + p₂ + (Fintype.card ι : ℝ) * (1 / a ^ 2))
    (htrace₁ : (∫ y, ‖y - q‖ ^ 2 ∂Pc₁) =
      r + (Fintype.card ι : ℝ))
    (htraceh : (∫ y, ‖y - q‖ ^ 2 ∂Pch) =
      r + (Fintype.card ι : ℝ) * (1 / a ^ 2)) :
    differentialEntropy P₀ volume + (β - 1) * differentialEntropy Pc₂ volume +
        differentialEntropy Pc₁ volume - β * differentialEntropy Pch volume -
        Contact.entropy (Fintype.card ι) 1 - Contact.price1 a P₁ P₂ * p₁ -
        Contact.price2 a P₁ P₂ v * p₂ -
        (Fintype.card ι : ℝ) * Contact.gaussianPricedValue a P₁ P₂ v =
      -(klDiv P₀ (gaussianLaw
        (P₁ + 1 / a ^ 2 + Contact.normalizedPower a P₂) 0)).toReal -
        Contact.residual β
          (klDiv Pc₁ (gaussianLaw (1 + v) q)).toReal
          (klDiv Pc₂ (gaussianLaw
            (v + 1 / a ^ 2 + Contact.normalizedPower a P₂) q)).toReal
          (klDiv Pch (gaussianLaw (v + 1 / a ^ 2) q)).toReal := by
  have hT : 0 < P₁ + 1 / a ^ 2 + Contact.normalizedPower a P₂ := by
    have hb : 0 < 1 / a ^ 2 := one_div_pos.mpr (sq_pos_of_pos ha)
    have hQ := Contact.normalizedPower_pos ha hP₂
    positivity
  have hB : 0 < v + 1 / a ^ 2 + Contact.normalizedPower a P₂ := by
    have hb : 0 < 1 / a ^ 2 := one_div_pos.mpr (sq_pos_of_pos ha)
    have hQ := Contact.normalizedPower_pos ha hP₂
    positivity
  have hA : 0 < 1 + v := by linarith
  have hV : 0 < v + 1 / a ^ 2 := by
    have hb : 0 < 1 / a ^ 2 := one_div_pos.mpr (sq_pos_of_pos ha)
    positivity
  apply Contact.exact_priced_deficit_of_crossEntropy (r := r) ha hP₁ hP₂ hv hβ
  · have h := differentialEntropy_gaussianLaw_deficit P₀ hT 0 hfin₀ (by
      simpa only [sub_zero] using hsecond₀)
    simp only [sub_zero] at h
    rw [htrace₀] at h
    convert h using 1 <;> ring
  · have h := differentialEntropy_gaussianLaw_deficit Pc₂ hB q hfin₂ hsecond₂
    rw [htrace₂] at h
    convert h using 1 <;> ring
  · have h := differentialEntropy_gaussianLaw_deficit Pc₁ hA q hfin₁ hsecond₁
    rw [htrace₁] at h
    convert h using 1 <;> ring
  · have h := differentialEntropy_gaussianLaw_deficit Pch hV q hfinh hsecondh
    rw [htraceh] at h
    convert h using 1 <;> ring

/-- Residual nonnegativity is used only after the exact law-level identity.
Both the residual and the genuine unconditional output KL are then dropped
with their correct signs. -/
theorem priced_combination_nonneg_of_gaussianLaws
    {a P₁ P₂ v β p₁ p₂ r : ℝ}
    (P₀ Pc₂ Pc₁ Pch : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Pc₂]
    [IsProbabilityMeasure Pc₁] [IsProbabilityMeasure Pch]
    (q : EuclideanSpace ℝ ι)
    (ha : 0 < a) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hv : 0 ≤ v)
    (hβ : β = Contact.weight a P₂ v)
    (hfin₀ : klDiv P₀ (gaussianLaw
      (P₁ + 1 / a ^ 2 + Contact.normalizedPower a P₂) 0) ≠ ∞)
    (hfin₂ : klDiv Pc₂ (gaussianLaw
      (v + 1 / a ^ 2 + Contact.normalizedPower a P₂) q) ≠ ∞)
    (hfin₁ : klDiv Pc₁ (gaussianLaw (1 + v) q) ≠ ∞)
    (hfinh : klDiv Pch (gaussianLaw (v + 1 / a ^ 2) q) ≠ ∞)
    (hsecond₀ : Integrable (fun y : EuclideanSpace ℝ ι => ‖y‖ ^ 2) P₀)
    (hsecond₂ : Integrable (fun y : EuclideanSpace ℝ ι => ‖y - q‖ ^ 2) Pc₂)
    (hsecond₁ : Integrable (fun y : EuclideanSpace ℝ ι => ‖y - q‖ ^ 2) Pc₁)
    (hsecondh : Integrable (fun y : EuclideanSpace ℝ ι => ‖y - q‖ ^ 2) Pch)
    (htrace₀ : (∫ y, ‖y‖ ^ 2 ∂P₀) =
      p₁ + p₂ + (Fintype.card ι : ℝ) * (1 / a ^ 2))
    (htrace₂ : (∫ y, ‖y - q‖ ^ 2 ∂Pc₂) =
      r + p₂ + (Fintype.card ι : ℝ) * (1 / a ^ 2))
    (htrace₁ : (∫ y, ‖y - q‖ ^ 2 ∂Pc₁) =
      r + (Fintype.card ι : ℝ))
    (htraceh : (∫ y, ‖y - q‖ ^ 2 ∂Pch) =
      r + (Fintype.card ι : ℝ) * (1 / a ^ 2))
    (hres : 0 ≤ Contact.residual β
      (klDiv Pc₁ (gaussianLaw (1 + v) q)).toReal
      (klDiv Pc₂ (gaussianLaw
        (v + 1 / a ^ 2 + Contact.normalizedPower a P₂) q)).toReal
      (klDiv Pch (gaussianLaw (v + 1 / a ^ 2) q)).toReal) :
    0 ≤ -(differentialEntropy P₀ volume + (β - 1) * differentialEntropy Pc₂ volume +
        differentialEntropy Pc₁ volume - β * differentialEntropy Pch volume -
        Contact.entropy (Fintype.card ι) 1 - Contact.price1 a P₁ P₂ * p₁ -
        Contact.price2 a P₁ P₂ v * p₂ -
        (Fintype.card ι : ℝ) * Contact.gaussianPricedValue a P₁ P₂ v) := by
  rw [exact_priced_deficit_of_gaussianLaws P₀ Pc₂ Pc₁ Pch q ha hP₁ hP₂ hv hβ
    hfin₀ hfin₂ hfin₁ hfinh hsecond₀ hsecond₂ hsecond₁ hsecondh
    htrace₀ htrace₂ htrace₁ htraceh]
  have hD₀ : 0 ≤ (klDiv P₀ (gaussianLaw
    (P₁ + 1 / a ^ 2 + Contact.normalizedPower a P₂) 0)).toReal :=
    ENNReal.toReal_nonneg
  linarith

/-- Exact centered block trace.  Global centering lowers total expected power
by the squared norm of the mean; no coordinate independence is used. -/
theorem integral_centered_norm_sq
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → E)
    (hX : Integrable X μ) (hX2 : Integrable (fun ω => ‖X ω‖ ^ 2) μ) :
    Integrable (fun ω => ‖X ω - ∫ x, X x ∂μ‖ ^ 2) μ ∧
      (∫ ω, ‖X ω - ∫ x, X x ∂μ‖ ^ 2 ∂μ) =
        (∫ ω, ‖X ω‖ ^ 2 ∂μ) - ‖∫ x, X x ∂μ‖ ^ 2 := by
  let m : E := ∫ x, X x ∂μ
  have hinner : Integrable (fun ω => inner ℝ m (X ω)) μ :=
    (innerSL ℝ m).integrable_comp hX
  have hpoint : (fun ω => ‖X ω - m‖ ^ 2) = fun ω =>
      ‖X ω‖ ^ 2 - 2 * inner ℝ m (X ω) + ‖m‖ ^ 2 := by
    funext ω
    rw [norm_sub_sq_real, real_inner_comm]
  have hcentered : Integrable (fun ω => ‖X ω - m‖ ^ 2) μ := by
    rw [hpoint]
    exact (hX2.sub (hinner.const_mul 2)).add (integrable_const _)
  have hint : (∫ ω, ‖X ω - m‖ ^ 2 ∂μ) =
      (∫ ω, ‖X ω‖ ^ 2 ∂μ) - ‖m‖ ^ 2 := by
    rw [hpoint]
    have hadd : (∫ ω, ‖X ω‖ ^ 2 - 2 * inner ℝ m (X ω) + ‖m‖ ^ 2 ∂μ) =
        (∫ ω, ‖X ω‖ ^ 2 - 2 * inner ℝ m (X ω) ∂μ) + ∫ _ω, ‖m‖ ^ 2 ∂μ := by
      simpa only [Pi.add_apply, Pi.sub_apply] using
        integral_add (hX2.sub (hinner.const_mul 2)) (integrable_const (μ := μ) (‖m‖ ^ 2))
    have hsub : (∫ ω, ‖X ω‖ ^ 2 - 2 * inner ℝ m (X ω) ∂μ) =
        (∫ ω, ‖X ω‖ ^ 2 ∂μ) - ∫ ω, 2 * inner ℝ m (X ω) ∂μ := by
      simpa only [Pi.sub_apply] using
        integral_sub hX2 (hinner.const_mul 2)
    rw [hadd, hsub, integral_const_mul, integral_const, integral_inner hX]
    simp only [m, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul, real_inner_self_eq_norm_sq]
    ring
  simpa only [m] using And.intro hcentered hint

/-- The nonnegative power drop from global centering. -/
theorem integral_centered_norm_sq_le
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → E)
    (hX : Integrable X μ) (hX2 : Integrable (fun ω => ‖X ω‖ ^ 2) μ) :
    (∫ ω, ‖X ω - ∫ x, X x ∂μ‖ ^ 2 ∂μ) ≤ ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
  rw [(integral_centered_norm_sq μ X hX hX2).2]
  exact sub_le_self _ (sq_nonneg _)

end
end GaussianZ.PhysicalCoding.PricedBlock

#print axioms GaussianZ.PhysicalCoding.PricedBlock.integrable_log_gaussianWeight
#print axioms GaussianZ.PhysicalCoding.PricedBlock.llr_volume_eq_gaussianLaw_add_logWeight
#print axioms GaussianZ.PhysicalCoding.PricedBlock.differentialEntropy_gaussianLaw_deficit
#print axioms GaussianZ.PhysicalCoding.PricedBlock.integrable_and_integral_differentialEntropy_gaussianLaw_deficit
#print axioms GaussianZ.PhysicalCoding.PricedBlock.integral_differentialEntropy_gaussianLaw_deficit_of_joint_kl
#print axioms GaussianZ.PhysicalCoding.PricedBlock.integral_centered_norm_sq
#print axioms GaussianZ.PhysicalCoding.PricedBlock.integral_centered_norm_sq_le
#print axioms GaussianZ.PhysicalCoding.PricedBlock.exact_priced_deficit_of_gaussianLaws
#print axioms GaussianZ.PhysicalCoding.PricedBlock.priced_combination_nonneg_of_gaussianLaws
