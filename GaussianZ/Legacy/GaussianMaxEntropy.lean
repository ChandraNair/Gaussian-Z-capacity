import Mathlib

/-!
# Gaussian reference cross-entropy and maximum entropy

This file uses the measure-theoretic `InformationTheory.klDiv`, not a scalar
alias for divergence or mutual information.  Differential entropy is defined
only as the displayed integral of the log Radon--Nikodym density; the main
theorems explicitly assume the absolute continuity and integrability needed
for that expression.
-/

namespace GaussianZ.PointwisePower

noncomputable section

open Real MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Topology

/-- Differential entropy of a real law, in the density-integrable convention.
The theorems below supply `μ ≪ volume` and log-density integrability. -/
noncomputable def differentialEntropy (μ : Measure ℝ) : ℝ :=
  -∫ x, Real.log ((μ.rnDeriv volume x).toReal) ∂μ

/-- The logarithm of Mathlib's nondegenerate real Gaussian density. -/
theorem log_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    Real.log (gaussianPDFReal m v x) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) -
        (x - m) ^ 2 / (2 * (v : ℝ)) := by
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hA : (0 : ℝ) < 2 * Real.pi * (v : ℝ) := by positivity
  have hsqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA)
  rw [gaussianPDFReal, Real.log_mul (inv_ne_zero hsqrt) (Real.exp_ne_zero _),
    Real.log_inv, Real.log_sqrt hA.le, Real.log_exp]
  ring

/-- For an arbitrary real law with a density, the log-likelihood ratio to a
nondegenerate Gaussian is the log density plus the Gaussian quadratic
cross-entropy.  Both absolute-continuity directions enter the RN chain rule. -/
theorem llr_gaussianReal_ae (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ ≪ (volume : Measure ℝ)) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (fun x ↦ llr μ (gaussianReal m v) x) =ᵐ[μ]
      fun x ↦ Real.log ((μ.rnDeriv volume x).toReal) +
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) +
        (x - m) ^ 2 / (2 * (v : ℝ)) := by
  have hvolg : (volume : Measure ℝ) ≪ gaussianReal m v :=
    gaussianReal_absolutelyContinuous' m hv
  have hgvol : gaussianReal m v ≪ (volume : Measure ℝ) :=
    gaussianReal_absolutelyContinuous m hv
  have hμg : μ ≪ gaussianReal m v := hμ.trans hvolg
  have hchain := hμg.ae_le (Measure.rnDeriv_mul_rnDeriv (μ := μ)
    (ν := (volume : Measure ℝ)) (κ := gaussianReal m v) hμ)
  have hinv := hμg.ae_le (Measure.inv_rnDeriv hgvol)
  have hgauss := hμ.ae_le (rnDeriv_gaussianReal m v)
  have hpos := Measure.rnDeriv_pos hμ
  have hfin := hμ.ae_le (Measure.rnDeriv_ne_top μ volume)
  filter_upwards [hchain, hinv, hgauss, hpos, hfin] with x hxchain hxinv hxgauss hxpos hxfin
  simp only [Pi.mul_apply, Pi.inv_apply] at hxchain hxinv
  rw [llr_def]
  change Real.log ((μ.rnDeriv (gaussianReal m v) x).toReal) = _
  rw [← hxchain, ← hxinv, hxgauss]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, toReal_gaussianPDF]
  have hpdf : gaussianPDFReal m v x ≠ 0 := (gaussianPDFReal_pos m v x hv).ne'
  have hxposR : ((μ.rnDeriv volume x).toReal) ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hxpos.ne', hxfin⟩
  rw [← div_eq_mul_inv, Real.log_div hxposR hpdf,
    log_gaussianPDFReal m hv x]
  ring

/-- Exact Gaussian cross-entropy/KL identity.  The `klDiv` on the left is the
actual measure divergence.  Finiteness follows from the two displayed
integrability hypotheses, and no final capacity inequality is assumed. -/
theorem toReal_klDiv_gaussianReal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ ≪ (volume : Measure ℝ)) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hlog : Integrable (fun x ↦ Real.log ((μ.rnDeriv volume x).toReal)) μ)
    (hsq : Integrable (fun x ↦ (x - m) ^ 2) μ) :
    (InformationTheory.klDiv μ (gaussianReal m v)).toReal =
      -differentialEntropy μ + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) +
        (∫ x, (x - m) ^ 2 ∂μ) / (2 * (v : ℝ)) := by
  have hvolg : (volume : Measure ℝ) ≪ gaussianReal m v :=
    gaussianReal_absolutelyContinuous' m hv
  have hμg : μ ≪ gaussianReal m v := hμ.trans hvolg
  let c : ℝ := (1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ))
  have hconst : Integrable (fun _ : ℝ ↦ c) μ := integrable_const c
  have hquad : Integrable (fun x ↦ (x - m) ^ 2 / (2 * (v : ℝ))) μ :=
    hsq.div_const _
  have hllr : Integrable (llr μ (gaussianReal m v)) μ := by
    apply Integrable.congr (hlog.add hconst |>.add hquad)
    exact (llr_gaussianReal_ae μ hμ m hv).symm
  rw [InformationTheory.toReal_klDiv hμg hllr]
  have hmass : (gaussianReal m v).real Set.univ = μ.real Set.univ := by simp
  rw [hmass]
  simp only [add_sub_cancel_right]
  have heq0 := llr_gaussianReal_ae μ hμ m hv
  have heq : (fun x ↦ llr μ (gaussianReal m v) x) =ᵐ[μ]
      fun x ↦ Real.log ((μ.rnDeriv volume x).toReal) +
        (c + (x - m) ^ 2 / (2 * (v : ℝ))) := by
    filter_upwards [heq0] with x hx
    dsimp [c]
    rw [hx]
    ring
  rw [integral_congr_ae heq]
  have hsplit₁ := integral_add hlog (hconst.add hquad)
  have hsplit₂ := integral_add hconst hquad
  simp only [Pi.add_apply] at hsplit₁ hsplit₂
  rw [hsplit₁, hsplit₂, integral_const, integral_div]
  have huniv : μ.real Set.univ = 1 := by simp
  simp only [huniv, smul_eq_mul, one_mul]
  dsimp [c, differentialEntropy]
  ring

/-- Equivalent cross-entropy form with the output-marginal KL on the positive
side of the entropy budget. -/
theorem differentialEntropy_add_klDiv_gaussianReal
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ ≪ (volume : Measure ℝ)) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hlog : Integrable (fun x ↦ Real.log ((μ.rnDeriv volume x).toReal)) μ)
    (hsq : Integrable (fun x ↦ (x - m) ^ 2) μ) :
    differentialEntropy μ + (InformationTheory.klDiv μ (gaussianReal m v)).toReal =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) +
        (∫ x, (x - m) ^ 2 ∂μ) / (2 * (v : ℝ)) := by
  have hid := toReal_klDiv_gaussianReal μ hμ m hv hlog hsq
  linarith

/-- Gaussian maximum entropy, with exact second-moment/KL hypotheses. -/
theorem differentialEntropy_le_gaussian (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ ≪ (volume : Measure ℝ)) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hlog : Integrable (fun x ↦ Real.log ((μ.rnDeriv volume x).toReal)) μ)
    (hsq : Integrable (fun x ↦ (x - m) ^ 2) μ)
    (hmoment : (∫ x, (x - m) ^ 2 ∂μ) ≤ (v : ℝ)) :
    differentialEntropy μ ≤
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) + 1 / 2 := by
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hid := toReal_klDiv_gaussianReal μ hμ m hv hlog hsq
  have hnonneg : 0 ≤ (InformationTheory.klDiv μ (gaussianReal m v)).toReal :=
    ENNReal.toReal_nonneg
  have hq : (∫ x, (x - m) ^ 2 ∂μ) / (2 * (v : ℝ)) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (v : ℝ))).2
    nlinarith
  dsimp [differentialEntropy] at hid ⊢
  linarith

/-- Unit-noise Gaussian entropy, written in the natural-log convention. -/
noncomputable def standardGaussianEntropy : ℝ :=
  (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1)

/-- The actual differential entropy of a nondegenerate real Gaussian. -/
theorem differentialEntropy_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    differentialEntropy (gaussianReal m v) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) + 1 / 2 := by
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hγvol : gaussianReal m v ≪ (volume : Measure ℝ) :=
    gaussianReal_absolutelyContinuous m hv
  have hsq : Integrable (fun x ↦ (x - m) ^ 2) (gaussianReal m v) := by
    have hid : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal m v) := IsGaussian.memLp_two_id
    have hm : MemLp (fun _ : ℝ ↦ -m) 2 (gaussianReal m v) := memLp_const (-m)
    have hsub : MemLp (fun x : ℝ ↦ x - m) 2 (gaussianReal m v) := by
      apply MemLp.ae_eq (μ := gaussianReal m v) (p := 2)
        (f := (fun x : ℝ ↦ x) + (fun _ : ℝ ↦ -m))
      · exact Filter.Eventually.of_forall (fun x ↦ by simp only [Pi.add_apply, sub_eq_add_neg])
      · exact hid.add hm
    exact hsub.integrable_sq
  have hmoment : (∫ x, (x - m) ^ 2 ∂(gaussianReal m v)) = (v : ℝ) := by
    have hvar := variance_eq_integral (μ := gaussianReal m v) (X := fun x : ℝ ↦ x)
      (by fun_prop)
    rw [integral_id_gaussianReal, variance_fun_id_gaussianReal] at hvar
    exact hvar.symm
  have hlogeq : (fun x ↦ Real.log (((gaussianReal m v).rnDeriv volume x).toReal)) =ᵐ[gaussianReal m v]
      fun x ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) -
        (x - m) ^ 2 / (2 * (v : ℝ)) := by
    have hpdf := hγvol.ae_le (rnDeriv_gaussianReal m v)
    filter_upwards [hpdf] with x hx
    rw [hx, toReal_gaussianPDF, log_gaussianPDFReal m hv x]
  have hlog : Integrable
      (fun x ↦ Real.log (((gaussianReal m v).rnDeriv volume x).toReal))
      (gaussianReal m v) := by
    apply Integrable.congr
      ((integrable_const (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)))).sub
        (hsq.div_const (2 * (v : ℝ))))
    exact hlogeq.symm
  have hid := toReal_klDiv_gaussianReal (gaussianReal m v) hγvol m hv hlog hsq
  rw [InformationTheory.klDiv_self, ENNReal.toReal_zero, hmoment] at hid
  have hq : (v : ℝ) / (2 * (v : ℝ)) = 1 / 2 := by field_simp
  rw [hq] at hid
  dsimp [differentialEntropy] at hid ⊢
  linarith

/-- In particular, the unit-noise entropy constant used below is exactly the
entropy of Mathlib's standard Gaussian law, not an arbitrary real parameter. -/
theorem differentialEntropy_standardGaussian :
    differentialEntropy (gaussianReal 0 1) = standardGaussianEntropy := by
  rw [differentialEntropy_gaussianReal 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  rw [standardGaussianEntropy]
  rw [Real.log_mul (by positivity : 2 * Real.pi ≠ 0) (Real.exp_ne_zero 1), Real.log_exp]
  norm_num only [NNReal.coe_one, mul_one]
  ring

/-- Actual mutual information of a joint input/output law as KL(joint||product). -/
noncomputable def jointMutualInformation {𝒳 : Type*} [MeasurableSpace 𝒳]
    (ρ : Measure (𝒳 × ℝ)) : ℝ≥0∞ :=
  InformationTheory.klDiv ρ ((ρ.map Prod.fst).prod (ρ.map Prod.snd))

/-- Exact scalar AWGN reference deficit for an actual joint input/output law.
The hypothesis `hInfo` is precisely the channel identity
`I = h(Y) - h(Z)`; it is not a restatement of the desired capacity bound.
The output-density hypotheses finance the proved Gaussian cross-entropy
identity, while `hpower` is the expected second-moment budget. -/
theorem awgn_reference_deficit {𝒳 : Type*} [MeasurableSpace 𝒳]
    (ρ : Measure (𝒳 × ℝ)) [IsProbabilityMeasure ρ]
    {P : ℝ} (hP : 0 ≤ P) (v : ℝ≥0) (hvP : (v : ℝ) = 1 + P)
    (_hMIfin : jointMutualInformation ρ ≠ ∞)
    (hInfo : (jointMutualInformation ρ).toReal =
      differentialEntropy (ρ.map Prod.snd) - standardGaussianEntropy)
    (hμ : (ρ.map Prod.snd) ≪ (volume : Measure ℝ))
    (hlog : Integrable
      (fun x ↦ Real.log (((ρ.map Prod.snd).rnDeriv volume x).toReal))
      (ρ.map Prod.snd))
    (hsq : Integrable (fun x ↦ (x - 0) ^ 2) (ρ.map Prod.snd)) :
    (jointMutualInformation ρ).toReal +
        (InformationTheory.klDiv (ρ.map Prod.snd) (gaussianReal 0 v)).toReal +
        (((v : ℝ) - ∫ x, x ^ 2 ∂(ρ.map Prod.snd)) / (2 * (v : ℝ))) =
      (1 / 2 : ℝ) * Real.log (1 + P) := by
  letI : IsProbabilityMeasure (ρ.map Prod.snd) := by
    constructor
    rw [Measure.map_apply measurable_snd MeasurableSet.univ]
    simp
  have hvR : (0 : ℝ) < (v : ℝ) := by rw [hvP]; linarith
  have hv : v ≠ 0 := by exact_mod_cast (ne_of_gt hvR)
  have hid := differentialEntropy_add_klDiv_gaussianReal
    (ρ.map Prod.snd) hμ 0 hv hlog hsq
  have hlogs : (1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) -
      standardGaussianEntropy = (1 / 2 : ℝ) * Real.log (v : ℝ) - 1 / 2 := by
    rw [standardGaussianEntropy, Real.log_mul (by positivity : 2 * Real.pi ≠ 0)
      (ne_of_gt hvR), Real.log_mul (by positivity : 2 * Real.pi ≠ 0) (Real.exp_ne_zero 1),
      Real.log_exp]
    ring
  rw [hInfo]
  have hsimple : (∫ x, (x - 0) ^ 2 ∂(ρ.map Prod.snd)) = ∫ x, x ^ 2 ∂(ρ.map Prod.snd) := by
    congr 1
    funext x
    ring
  rw [hsimple] at hid
  rw [← hvP]
  field_simp [ne_of_gt hvR] at hid ⊢
  linear_combination hid + (2 * (v : ℝ)) * hlogs

/-- The average-power scalar AWGN upper bound on actual mutual information.
The unused-power and output-reference-KL terms in `awgn_reference_deficit`
are both nonnegative, so dropping them is sign-safe and explicit. -/
theorem awgn_mutualInformation_le_capacity {𝒳 : Type*} [MeasurableSpace 𝒳]
    (ρ : Measure (𝒳 × ℝ)) [IsProbabilityMeasure ρ]
    {P : ℝ} (hP : 0 ≤ P) (v : ℝ≥0) (hvP : (v : ℝ) = 1 + P)
    (hMIfin : jointMutualInformation ρ ≠ ∞)
    (hInfo : (jointMutualInformation ρ).toReal =
      differentialEntropy (ρ.map Prod.snd) - standardGaussianEntropy)
    (hμ : (ρ.map Prod.snd) ≪ (volume : Measure ℝ))
    (hlog : Integrable
      (fun x ↦ Real.log (((ρ.map Prod.snd).rnDeriv volume x).toReal))
      (ρ.map Prod.snd))
    (hsq : Integrable (fun x ↦ (x - 0) ^ 2) (ρ.map Prod.snd))
    (hpower : (∫ x, x ^ 2 ∂(ρ.map Prod.snd)) ≤ 1 + P) :
    (jointMutualInformation ρ).toReal ≤ (1 / 2 : ℝ) * Real.log (1 + P) := by
  have hdef := awgn_reference_deficit ρ hP v hvP hMIfin hInfo hμ hlog hsq
  have hvR : (0 : ℝ) < (v : ℝ) := by rw [hvP]; linarith
  have hp' : (∫ x, x ^ 2 ∂(ρ.map Prod.snd)) ≤ (v : ℝ) := by
    rw [hvP]
    exact hpower
  have hs : 0 ≤ ((v : ℝ) - ∫ x, x ^ 2 ∂(ρ.map Prod.snd)) / (2 * (v : ℝ)) :=
    div_nonneg (sub_nonneg.mpr hp') (by positivity)
  have hD : 0 ≤
      (InformationTheory.klDiv (ρ.map Prod.snd) (gaussianReal 0 v)).toReal :=
    ENNReal.toReal_nonneg
  linarith

end
end GaussianZ.PointwisePower

#print axioms GaussianZ.PointwisePower.log_gaussianPDFReal
#print axioms GaussianZ.PointwisePower.llr_gaussianReal_ae
#print axioms GaussianZ.PointwisePower.toReal_klDiv_gaussianReal
#print axioms GaussianZ.PointwisePower.differentialEntropy_add_klDiv_gaussianReal
#print axioms GaussianZ.PointwisePower.differentialEntropy_le_gaussian
#print axioms GaussianZ.PointwisePower.differentialEntropy_gaussianReal
#print axioms GaussianZ.PointwisePower.differentialEntropy_standardGaussian

#print axioms GaussianZ.PointwisePower.jointMutualInformation
#print axioms GaussianZ.PointwisePower.awgn_reference_deficit
#print axioms GaussianZ.PointwisePower.awgn_mutualInformation_le_capacity
