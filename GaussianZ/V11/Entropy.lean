import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Differential entropy and Gaussian cross-entropy

The total real-valued differential entropy is interpreted only with an
integrability hypothesis. In particular, none of these theorems silently
replaces infinite relative entropy by its real part.

The generic quadratic-reference result is valid for arbitrary measurable
spaces and σ-finite base measures. The scalar specialization uses Mathlib's
actual Gaussian density rather than assuming its formula.
-/

noncomputable section

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GaussianZ.V11.Entropy

/-- Differential entropy in nats relative to a specified base measure. -/
def differentialEntropy {α : Type*} [MeasurableSpace α]
    (P base : Measure α) : ℝ :=
  -∫ x, llr P base x ∂P

/-- The logarithm of the Radon–Nikodym chain rule, valid P-a.e. -/
theorem llr_chain {α : Type*} [MeasurableSpace α]
    (P Q base : Measure α) [SigmaFinite P] [SigmaFinite Q] [SigmaFinite base]
    (hPQ : P ≪ Q) (hQbase : Q ≪ base) :
    llr P base =ᵐ[P] fun x => llr P Q x + llr Q base x := by
  have hPbase := hPQ.trans hQbase
  filter_upwards [
    hPbase.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := base) hPQ),
    Measure.rnDeriv_pos hPQ,
    hPQ.ae_le (Measure.rnDeriv_pos hQbase),
    hPQ.ae_le (Measure.rnDeriv_lt_top P Q),
    hPbase.ae_le (Measure.rnDeriv_lt_top Q base)] with x hmul hPQpos hQbasepos hPQtop hQbasetop
  change P.rnDeriv Q x * Q.rnDeriv base x = P.rnDeriv base x at hmul
  simp only [llr, ← hmul, ENNReal.toReal_mul]
  exact Real.log_mul (ENNReal.toReal_pos hPQpos.ne' hPQtop.ne).ne'
    (ENNReal.toReal_pos hQbasepos.ne' hQbasetop.ne).ne'

/-- Probability cross-entropy identity, with finiteness of KL proved from the
integrability of the trial's log-density and of the cross log-density. -/
theorem crossEntropy_identity {α : Type*} [MeasurableSpace α]
    (P Q base : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [SigmaFinite base] (hPQ : P ≪ Q) (hQbase : Q ≪ base)
    (hSelf : Integrable (llr P base) P) (hCross : Integrable (llr Q base) P) :
    klDiv P Q ≠ ∞ ∧
      differentialEntropy P base =
        -(∫ x, llr Q base x ∂P) - (klDiv P Q).toReal := by
  have hEq : llr P Q =ᵐ[P] fun x => llr P base x - llr Q base x := by
    filter_upwards [llr_chain P Q base hPQ hQbase] with x hx
    change llr P base x = llr P Q x + llr Q base x at hx
    rw [hx, add_sub_cancel_right]
  have hInt : Integrable (llr P Q) P := (hSelf.sub hCross).congr hEq.symm
  refine ⟨klDiv_ne_top hPQ hInt, ?_⟩
  rw [toReal_klDiv_of_measure_eq hPQ (by simp), integral_congr_ae hEq,
    integral_sub hSelf hCross, differentialEntropy]
  ring

/-- Integration of a quadratic log-reference density under a trial distribution.
The underlying cost can be a squared displacement in any finite dimension. -/
theorem quadratic_crossEntropy {α : Type*} [MeasurableSpace α]
    (P Q base : Measure α) [IsProbabilityMeasure P]
    (cost : α → ℝ) (c v : ℝ) (hPbase : P ≪ base)
    (hLog : llr Q base =ᵐ[base] fun x => -c - cost x / (2 * v))
    (hCost : Integrable cost P) :
    Integrable (llr Q base) P ∧
      -(∫ x, llr Q base x ∂P) = c + (∫ x, cost x ∂P) / (2 * v) := by
  have hEq : llr Q base =ᵐ[P] fun x => -c - cost x / (2 * v) := hPbase.ae_le hLog
  have hInt := (integrable_const (-c)).sub (hCost.div_const (2 * v))
  refine ⟨hInt.congr hEq.symm, ?_⟩
  rw [integral_congr_ae hEq, integral_sub (integrable_const (-c)) (hCost.div_const (2 * v)),
    integral_const, integral_div]
  simp [measureReal_def]
  ring

/-- Differential entropy minus the entropy of a reference with a quadratic
log-density. The identity depends only on the difference between the quadratic
moments, so the Gaussian normalizing constant disappears. -/
theorem entropy_sub_quadratic_reference {α : Type*} [MeasurableSpace α]
    (P Q base : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [SigmaFinite base] (cost : α → ℝ) (c v : ℝ)
    (hPQ : P ≪ Q) (hQbase : Q ≪ base)
    (hLog : llr Q base =ᵐ[base] fun x => -c - cost x / (2 * v))
    (hCostP : Integrable cost P) (hCostQ : Integrable cost Q)
    (hSelf : Integrable (llr P base) P) :
    klDiv P Q ≠ ∞ ∧
      differentialEntropy P base - differentialEntropy Q base =
        ((∫ x, cost x ∂P) - (∫ x, cost x ∂Q)) / (2 * v) -
          (klDiv P Q).toReal := by
  obtain ⟨hIntP, hCrossP⟩ :=
    quadratic_crossEntropy P Q base cost c v (hPQ.trans hQbase) hLog hCostP
  obtain ⟨_, hCrossQ⟩ :=
    quadratic_crossEntropy Q Q base cost c v hQbase hLog hCostQ
  obtain ⟨hFin, hEntP⟩ := crossEntropy_identity P Q base hPQ hQbase hSelf hIntP
  refine ⟨hFin, ?_⟩
  rw [hEntP, hCrossP, differentialEntropy, hCrossQ, sub_div]
  ring

/-- The actual scalar Gaussian density has the required quadratic logarithm. -/
theorem log_gaussianPDFReal (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) :
    Real.log (gaussianPDFReal m v x) =
      -Real.log (2 * Real.pi * (v : ℝ)) / 2 - (x - m)^2 / (2 * (v : ℝ)) := by
  have hv_pos : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hpos : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  have hsqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hpos)
  rw [gaussianPDFReal, Real.log_mul (inv_ne_zero hsqrt) (Real.exp_ne_zero _),
    Real.log_inv, Real.log_sqrt hpos.le, Real.log_exp]
  ring

/-- Radon–Nikodym density of Mathlib's Gaussian measure, in logarithmic form. -/
theorem gaussian_llr_ae (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    llr (gaussianReal m v) volume =ᵐ[volume] fun x =>
      -(Real.log (2 * Real.pi * (v : ℝ)) / 2) - (x - m)^2 / (2 * (v : ℝ)) := by
  filter_upwards [rnDeriv_gaussianReal m v] with x hx
  rw [llr, hx, toReal_gaussianPDF, log_gaussianPDFReal m v hv x]
  ring

/-- The centered second moment of a Gaussian is finite. -/
theorem gaussian_centered_square_integrable (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => (x - m)^2) (gaussianReal m v) := by
  have hLp : MemLp (fun x : ℝ => x - m) 2 (gaussianReal m v) := by
    change MemLp (id - fun _ : ℝ => m) 2 (gaussianReal m v)
    exact (memLp_id_gaussianReal (μ := m) (v := v) 2).sub (memLp_const m)
  exact hLp.integrable_sq

theorem gaussian_centered_square_integral (m : ℝ) (v : ℝ≥0) :
    (∫ x, (x - m)^2 ∂gaussianReal m v) = (v : ℝ) := by
  have hvar := variance_fun_id_gaussianReal (μ := m) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
  simpa only [integral_id_gaussianReal] using hvar

/-- The entropy of the scalar Gaussian measure. -/
theorem entropy_gaussian (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    Integrable (llr (gaussianReal m v) volume) (gaussianReal m v) ∧
    differentialEntropy (gaussianReal m v) volume =
      Real.log (2 * Real.pi * (v : ℝ)) / 2 + 1 / 2 := by
  obtain ⟨hInt, hCross⟩ := quadratic_crossEntropy (gaussianReal m v)
    (gaussianReal m v) volume (fun x => (x - m)^2)
    (Real.log (2 * Real.pi * (v : ℝ)) / 2) (v : ℝ)
    (gaussianReal_absolutelyContinuous m hv) (gaussian_llr_ae m v hv)
    (gaussian_centered_square_integrable m v)
  refine ⟨hInt, ?_⟩
  have hvReal : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hDiv : (v : ℝ) / (2 * (v : ℝ)) = 1 / 2 := by field_simp [hvReal]
  rw [differentialEntropy, hCross, gaussian_centered_square_integral, hDiv]

/-- The scalar Gaussian cross-entropy expansion used in Part 1. If m equals the
trial mean, its quadratic moment is exactly its variance. -/
theorem entropy_sub_gaussian_entropy
    (P : Measure ℝ) [IsProbabilityMeasure P] (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (hAc : P ≪ volume) (hMoment : Integrable (fun x : ℝ => (x - m)^2) P)
    (hSelf : Integrable (llr P volume) P) :
    klDiv P (gaussianReal m v) ≠ ∞ ∧
    differentialEntropy P volume - differentialEntropy (gaussianReal m v) volume =
      ((∫ x, (x - m)^2 ∂P) - (v : ℝ)) / (2 * (v : ℝ)) -
          (klDiv P (gaussianReal m v)).toReal := by
  obtain ⟨hFin, hEnt⟩ :=
    entropy_sub_quadratic_reference P (gaussianReal m v) volume
      (fun x => (x - m)^2) (Real.log (2 * Real.pi * (v : ℝ)) / 2) (v : ℝ)
      (hAc.trans (gaussianReal_absolutelyContinuous' m hv))
      (gaussianReal_absolutelyContinuous m hv) (gaussian_llr_ae m v hv)
      hMoment (gaussian_centered_square_integrable m v) hSelf
  rw [gaussian_centered_square_integral] at hEnt
  exact ⟨hFin, hEnt⟩

/-- A finite upper bound on the log-density, together with finite cross
log-density against a probability reference, implies integrability of the
trial log-density. The negative tail is controlled by the inverse likelihood
ratio, whose integral is bounded by the reference measure's mass. -/
theorem integrable_llr_of_upper_bound {α : Type*} [MeasurableSpace α]
    (P Q base : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [SigmaFinite base] (hPQ : P ≪ Q) (hQbase : Q ≪ base)
    (hCross : Integrable (llr Q base) P) (M : ℝ)
    (hBound : ∀ᵐ x ∂P, llr P base x ≤ M) :
    Integrable (llr P base) P := by
  have hRN : Integrable (fun x => (Q.rnDeriv P x).toReal) P := by
    simpa only [integrableOn_univ] using
      (Measure.integrableOn_toReal_rnDeriv (μ := Q) (ν := P) (s := Set.univ)
        (measure_ne_top Q Set.univ))
  have hExp : Integrable (fun x => Real.exp (-llr P Q x)) P :=
    hRN.congr (exp_neg_llr hPQ).symm
  have hDom : Integrable (fun x => |M| + |llr Q base x| + Real.exp (-llr P Q x)) P :=
    ((integrable_const |M|).add hCross.abs).add hExp
  refine hDom.mono' (measurable_llr P base).aestronglyMeasurable ?_
  filter_upwards [hBound, llr_chain P Q base hPQ hQbase] with x hx hchain
  change llr P base x = llr P Q x + llr Q base x at hchain
  rw [Real.norm_eq_abs, abs_le]
  have hNegCross : -llr Q base x ≤ |llr Q base x| := neg_le_abs _
  have hNegRatio : -llr P Q x ≤ Real.exp (-llr P Q x) := by
    linarith [Real.add_one_le_exp (-llr P Q x)]
  constructor
  · linarith [abs_nonneg M]
  · linarith [le_abs_self M, abs_nonneg (llr Q base x), Real.exp_pos (-llr P Q x)]

/-- A real distribution with a bounded density and finite second moment has
finite differential entropy. The Gaussian reference is used only to control
the negative part of the trial log-density. -/
theorem integrable_llr_of_bounded_density
    (P : Measure ℝ) [IsProbabilityMeasure P] (m M : ℝ)
    (hAc : P ≪ volume) (hMoment : Integrable (fun x : ℝ => (x - m)^2) P)
    (hBound : ∀ᵐ x ∂P, (P.rnDeriv volume x).toReal ≤ M) :
    Integrable (llr P volume) P := by
  have hOne : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hLogBound : ∀ᵐ x ∂P, llr P volume x ≤ Real.log M := by
    filter_upwards [hBound, Measure.rnDeriv_pos hAc,
      hAc.ae_le (Measure.rnDeriv_lt_top P volume)] with x hx hpos htop
    exact Real.log_le_log (ENNReal.toReal_pos hpos.ne' htop.ne) hx
  obtain ⟨hCross, _⟩ := quadratic_crossEntropy P (gaussianReal m 1) volume
    (fun x => (x - m)^2) (Real.log (2 * Real.pi * (1 : ℝ≥0)) / 2) (1 : ℝ)
    hAc (gaussian_llr_ae m 1 hOne) hMoment
  exact integrable_llr_of_upper_bound P (gaussianReal m 1) volume
    (hAc.trans (gaussianReal_absolutelyContinuous' m hOne))
    (gaussianReal_absolutelyContinuous m hOne) hCross (Real.log M) hLogBound

end GaussianZ.V11.Entropy
