import GaussianZ.RD.GaussianAtomVariation
import GaussianZ.RD.GaussianCloudMGF
import GaussianZ.RD.CloudReference
import GaussianZ.Analysis.Intermediate.CloudBounds

/-!
# Forward Gaussian-cloud variation

This is a partial Track F development. It proves the one-sided atom-variation
limit by monotone convergence, discharges normalized-cloud log integrability
from raw second moments, integrates the actual Gaussian KL identity to obtain
`J_ξ = F(K_ξ) + D(output_ξ || ξ)`, and composes these with the existing backward
Gaussian-shift MGF theorem.

The strongest statements deliberately retain output self-consistency, finite
joint/output KL hypotheses, and optimality of the actual cloud-trial objective
on atom mixtures. They do not assert RD attainment, derive the forward-Gibbs
law for an arbitrary RD minimizer, or prove a capacity theorem. The zero-
coordinate case is included explicitly; `ell = 0` is outside the Gaussian
nondegeneracy hypothesis rather than being handled by `log 0` conventions.
-/

namespace GaussianZ.RD.Forward

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace Topology

/-- The logarithmic difference quotient in the one-atom reference variation. -/
def atomLogRatio (a ε : ℝ) : ℝ := Real.log (1 + ε * a) / ε

/-- Concavity of `log` shows that the difference quotient increases as the
atom weight decreases. This uses no differentiability at the one-sided endpoint. -/
lemma atomLogRatio_le_of_le {a δ ε : ℝ} (ha : -1 ≤ a)
    (hδ : 0 < δ) (hδε : δ ≤ ε) (hε : ε < 1) :
    atomLogRatio a ε ≤ atomLogRatio a δ := by
  have hε0 : 0 < ε := hδ.trans_le hδε
  have hεa : 0 < 1 + ε * a := by
    have hmul := mul_le_mul_of_nonneg_left ha hε0.le
    nlinarith
  have hc0 : 0 ≤ δ / ε := div_nonneg hδ.le hε0.le
  have hc1 : δ / ε ≤ 1 := (div_le_one hε0).2 hδε
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 : ℝ) ∈ Set.Ioi 0 by simp)
    (show 1 + ε * a ∈ Set.Ioi 0 by exact hεa)
    (show 0 ≤ 1 - δ / ε by linarith) hc0
    (show (1 - δ / ε) + δ / ε = 1 by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
  have hid : (1 - δ / ε) * 1 + (δ / ε) * (1 + ε * a) = 1 + δ * a := by
    field_simp [hε0.ne']
    <;> ring
  rw [hid] at hconc
  unfold atomLogRatio
  calc
    Real.log (1 + ε * a) / ε = ((δ / ε) * Real.log (1 + ε * a)) / δ := by
      field_simp [hδ.ne', hε0.ne']
      <;> ring
    _ ≤ Real.log (1 + δ * a) / δ := div_le_div_of_nonneg_right hconc hδ.le

/-- The canonical sequence of atom weights in `(0,1/2]`. -/
def variationEps (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹

lemma variationEps_pos (n : ℕ) : 0 < variationEps n := by
  unfold variationEps
  positivity

lemma variationEps_lt_one (n : ℕ) : variationEps n < 1 := by
  have h := variationEps_pos n
  unfold variationEps at h ⊢
  have hn : (1 : ℝ) < (n : ℝ) + 2 := by
    have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  exact inv_lt_one_of_one_lt₀ hn

lemma variationEps_le_half (n : ℕ) : variationEps n ≤ 1 / 2 := by
  unfold variationEps
  have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by
    have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hn
  norm_num at hi ⊢
  exact hi

lemma variationEps_antitone : Antitone variationEps := by
  intro n m hnm
  unfold variationEps
  have hn : (n : ℝ) + 2 ≤ (m : ℝ) + 2 := by
    have hcast : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    linarith
  exact inv_anti₀ (by positivity) hn

lemma tendsto_atomLogRatio_variationEps (a : ℝ) :
    Tendsto (fun n ↦ atomLogRatio a (variationEps n)) atTop (𝓝 a) := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have h := (Real.tendsto_mul_log_one_add_div_atTop a).comp hn
  apply h.congr'
  filter_upwards [] with n
  unfold atomLogRatio variationEps
  have hn0 : (n : ℝ) + 2 ≠ 0 := by positivity
  simp only [Function.comp_apply]
  field_simp [hn0]
  <;> ring_nf

lemma monotone_atomLogRatio_variationEps {a : ℝ} (ha : -1 ≤ a) :
    Monotone (fun n ↦ atomLogRatio a (variationEps n)) := by
  intro n m hnm
  exact atomLogRatio_le_of_le ha (variationEps_pos m)
    (variationEps_antitone hnm) (variationEps_lt_one n)

end
end GaussianZ.RD.Forward

namespace GaussianZ.RD.Forward

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Monotone convergence turns the one-sided logarithmic comparison bounds
into a bound on the action ratio itself. No integrability of `r` is assumed. -/
theorem lintegral_ofReal_le_one_of_atom_variation
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : Ω → ℝ)
    (hr0 : ∀ ω, 0 ≤ r ω)
    (hint : ∀ n, Integrable (fun ω ↦ atomLogRatio (r ω - 1) (variationEps n)) μ)
    (hopt : ∀ n, (∫ ω, atomLogRatio (r ω - 1) (variationEps n) ∂μ) ≤ 0) :
    (∫⁻ ω, ENNReal.ofReal (r ω) ∂μ) ≤ 1 := by
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ENNReal.ofReal (atomLogRatio (r ω - 1) (variationEps n) + 2)
  have hg_lower (n : ℕ) (ω : Ω) :
      -2 ≤ atomLogRatio (r ω - 1) (variationEps n) := by
    unfold atomLogRatio
    exact neg_two_le_atom_log_ratio (by linarith [hr0 ω])
      (variationEps_pos n) (variationEps_le_half n)
  have hf_int (n : ℕ) : Integrable
      (fun ω ↦ atomLogRatio (r ω - 1) (variationEps n) + 2) μ :=
    (hint n).add (integrable_const 2)
  have hf_bound (n : ℕ) : (∫⁻ ω, f n ω ∂μ) ≤ 2 := by
    have hreal : (∫ ω, (atomLogRatio (r ω - 1) (variationEps n) + 2) ∂μ) ≤ 2 := by
      rw [integral_add (hint n) (integrable_const 2)]
      have hconst : (∫ _ω : Ω, (2 : ℝ) ∂μ) = 2 := by simp
      rw [hconst]
      linarith [hopt n]
    have hnonneg : 0 ≤ᵐ[μ] fun ω ↦ atomLogRatio (r ω - 1) (variationEps n) + 2 :=
      ae_of_all _ fun ω ↦ by
        change (0 : ℝ) ≤ atomLogRatio (r ω - 1) (variationEps n) + 2
        linarith [hg_lower n ω]
    change (∫⁻ ω, ENNReal.ofReal
      (atomLogRatio (r ω - 1) (variationEps n) + 2) ∂μ) ≤ 2
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_int n) hnonneg]
    simpa using ENNReal.ofReal_le_ofReal hreal
  have hf_mono : ∀ᵐ ω ∂μ, Monotone fun n ↦ f n ω := by
    filter_upwards [] with ω n m hnm
    apply ENNReal.ofReal_le_ofReal
    have hg := monotone_atomLogRatio_variationEps (a := r ω - 1)
      (by linarith [hr0 ω]) hnm
    linarith
  have hf_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop
      (𝓝 (ENNReal.ofReal (r ω + 1))) := by
    filter_upwards [] with ω
    have hlim := (tendsto_atomLogRatio_variationEps (r ω - 1)).add_const 2
    have hreal : Tendsto
        (fun n ↦ atomLogRatio (r ω - 1) (variationEps n) + 2) atTop
        (𝓝 (r ω + 1)) := by
      convert hlim using 1 <;> ring_nf
    exact (ENNReal.continuous_ofReal.tendsto _).comp hreal
  have hlim := lintegral_tendsto_of_tendsto_of_monotone
    (μ := μ) (f := f) (F := fun ω ↦ ENNReal.ofReal (r ω + 1))
    (fun n ↦ (hf_int n).aemeasurable.ennreal_ofReal) hf_mono hf_tendsto
  have hlim_bound : (∫⁻ ω, ENNReal.ofReal (r ω + 1) ∂μ) ≤ 2 :=
    le_of_tendsto hlim (Eventually.of_forall hf_bound)
  have hsplit : (∫⁻ ω, ENNReal.ofReal (r ω + 1) ∂μ) =
      (∫⁻ ω, ENNReal.ofReal (r ω) ∂μ) + 1 := by
    calc
      (∫⁻ ω, ENNReal.ofReal (r ω + 1) ∂μ) =
          ∫⁻ ω, (ENNReal.ofReal (r ω) + 1) ∂μ := by
        apply lintegral_congr
        intro ω
        rw [ENNReal.ofReal_add (hr0 ω) zero_le_one, ENNReal.ofReal_one]
      _ = (∫⁻ ω, ENNReal.ofReal (r ω) ∂μ) + 1 := by
        rw [lintegral_add_right _ measurable_const]
        simp
  rw [hsplit] at hlim_bound
  have htwo : (∫⁻ ω, ENNReal.ofReal (r ω) ∂μ) + 1 ≤ 1 + 1 := by
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact hlim_bound
  exact (WithTop.add_le_add_iff_right (show (1 : WithTop ℝ≥0) ≠ ⊤ by simp)).mp htwo

end
end GaussianZ.RD.Forward

namespace GaussianZ.RD.Forward

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace Topology

variable {Y Q : Type*} [MeasurableSpace Y] [MeasurableSpace Q]

lemma atomRatio_eq_normalizedCloudDensity_toReal
    (ξ : Measure Q) (w : Y → Q → ℝ≥0∞) (y : Y) (j : Q) :
    atomRatio ξ w y j = (normalizedCloudDensity ξ w y j).toReal := by
  simp [atomRatio, normalizedCloudDensity, div_eq_mul_inv, ENNReal.toReal_mul,
    mul_comm]

variable {ι : Type*} [Fintype ι]

lemma ofReal_atomRatio_gaussian
    (ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) (y j : EuclideanSpace ℝ ι) :
    ENNReal.ofReal (atomRatio ξ (gaussianWeight ell) y j) =
      normalizedCloudDensity ξ (gaussianWeight ell) y j := by
  rw [atomRatio_eq_normalizedCloudDensity_toReal]
  apply ENNReal.ofReal_toReal
  apply ENNReal.mul_ne_top
  · exact ENNReal.inv_ne_top.mpr (gaussianCloudMass_pos ξ ell y).ne'
  · exact ENNReal.ofReal_ne_top

lemma measurable_atomRatio_gaussian
    (ξ : Measure (EuclideanSpace ℝ ι)) [SFinite ξ] (ell : ℝ)
    (j : EuclideanSpace ℝ ι) :
    Measurable (fun y ↦ atomRatio ξ (gaussianWeight ell) y j) := by
  simp_rw [atomRatio_eq_normalizedCloudDensity_toReal]
  exact (measurable_normalizedGaussianWeight_left ξ ell j).ennreal_toReal

lemma gaussian_atomLogRatio_eq_log_div
    (ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) (n : ℕ) (j y : EuclideanSpace ℝ ι) :
    atomLogRatio (atomRatio ξ (gaussianWeight ell) y j - 1) (variationEps n) =
      Real.log (gaussianCloud (atomMixture ξ (variationEps n) j) ell y /
        gaussianCloud ξ ell y) / variationEps n := by
  symm
  exact atomMixture_log_div ξ (measurable_gaussianWeight ell)
    (variationEps_pos n) ((variationEps_le_half n).trans (by norm_num)) j y
    (gaussianCloudMass_pos ξ ell y).ne' (gaussianCloudMass_lt_top ξ hell y).ne
    ENNReal.ofReal_ne_top

/-- The reference value whose minimization is proved from RD optimality and the
cloud KL chain rule. The final dimension-dependent constant is retained. -/
def gaussianReferenceValue (μ ξ : Measure (EuclideanSpace ℝ ι)) (ell : ℝ) : ℝ :=
  (∫ y, -Real.log (gaussianCloud ξ ell y) ∂μ) -
    (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * ell)

/-- Reference optimality on one-atom mixtures, together with the finiteness of
those reference values, implies the source's all-action inequality. This is the
forward variational step; it does not postulate the all-action estimate. -/
theorem gaussian_all_actions_of_reference_optimality
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hbase : Integrable (fun y ↦ Real.log (gaussianCloud ξ ell y)) μ)
    (hmix : ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
      Integrable (fun y ↦ Real.log (gaussianCloud (atomMixture ξ (variationEps n) j) ell y)) μ)
    (hopt : ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
      gaussianReferenceValue μ ξ ell ≤
        gaussianReferenceValue μ (atomMixture ξ (variationEps n) j) ell) :
    ∀ j : EuclideanSpace ℝ ι,
      (∫⁻ y, normalizedCloudDensity ξ (gaussianWeight ell) y j ∂μ) ≤ 1 := by
  intro j
  have hint_ratio (n : ℕ) :
      (fun y ↦ atomLogRatio (atomRatio ξ (gaussianWeight ell) y j - 1) (variationEps n)) =
        (fun y ↦ (Real.log (gaussianCloud (atomMixture ξ (variationEps n) j) ell y) -
          Real.log (gaussianCloud ξ ell y)) / variationEps n) := by
    letI : IsProbabilityMeasure (atomMixture ξ (variationEps n) j) :=
      isProbabilityMeasure_atomMixture ξ (variationEps_pos n).le
        ((variationEps_le_half n).trans (by norm_num)) j
    funext y
    rw [gaussian_atomLogRatio_eq_log_div ξ hell]
    rw [Real.log_div (gaussianCloud_pos (atomMixture ξ (variationEps n) j) hell y).ne'
      (gaussianCloud_pos ξ hell y).ne']
  have hint (n : ℕ) : Integrable
      (fun y ↦ atomLogRatio (atomRatio ξ (gaussianWeight ell) y j - 1) (variationEps n)) μ := by
    rw [hint_ratio n]
    exact ((hmix j n).sub hbase).div_const _
  have hopt_ratio (n : ℕ) :
      (∫ y, atomLogRatio (atomRatio ξ (gaussianWeight ell) y j - 1) (variationEps n) ∂μ) ≤ 0 := by
    rw [hint_ratio n, integral_div, integral_sub (hmix j n) hbase]
    have hop := hopt j n
    unfold gaussianReferenceValue at hop
    rw [integral_neg, integral_neg] at hop
    apply div_nonpos_of_nonpos_of_nonneg _ (variationEps_pos n).le
    linarith
  have hbound := lintegral_ofReal_le_one_of_atom_variation μ
    (fun y ↦ atomRatio ξ (gaussianWeight ell) y j)
    (fun y ↦ atomRatio_nonneg ξ (gaussianWeight ell) y j) hint hopt_ratio
  calc
    (∫⁻ y, normalizedCloudDensity ξ (gaussianWeight ell) y j ∂μ) =
        ∫⁻ y, ENNReal.ofReal (atomRatio ξ (gaussianWeight ell) y j) ∂μ := by
      apply lintegral_congr
      intro y
      exact (ofReal_atomRatio_gaussian ξ hell y j).symm
    _ ≤ 1 := hbound

end
end GaussianZ.RD.Forward

namespace GaussianZ.RD.Forward

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace Topology

variable {ι : Type*} [Fintype ι]

/-- Exact relation between the normalized Gaussian cloud and the unnormalized
intermediate-cloud integral. -/
lemma gaussianCloud_eq_exp_mul_cloudIntegral
    (ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ξ]
    (ell : ℝ) (y : EuclideanSpace ℝ ι) :
    gaussianCloud ξ ell y =
      Real.exp (-(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * ell)) *
        Analysis.Intermediate.cloudIntegral ξ ell y := by
  rw [gaussianCloud_eq_integral, Analysis.Intermediate.cloudIntegral,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with j
  rw [Analysis.Intermediate.gaussianKernel, gaussianLogDensity, ← Real.exp_add]
  congr 1
  ring

lemma log_gaussianCloud_eq
    (ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) (y : EuclideanSpace ℝ ι) :
    Real.log (gaussianCloud ξ ell y) =
      -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * ell) -
        Analysis.Intermediate.cloudLog ξ ell y := by
  rw [gaussianCloud_eq_exp_mul_cloudIntegral,
    Real.log_mul (Real.exp_pos _).ne'
      (Analysis.Intermediate.cloudIntegral_pos ξ hell y).ne', Real.log_exp]
  unfold Analysis.Intermediate.cloudLog
  ring

/-- Cross-input finite second moments suffice for integrability of the
logarithm of an arbitrary normalized Gaussian reference cloud. -/
lemma integrable_log_gaussianCloud_of_secondMoment
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ) :
    Integrable (fun y ↦ Real.log (gaussianCloud ξ ell y)) μ := by
  let C : ℝ := -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * ell)
  let M : EuclideanSpace ℝ ι → ℝ := fun y ↦
    |C| + (‖y‖ ^ 2 + ∫ q, ‖q‖ ^ 2 ∂ξ) / ell
  have hM : Integrable M μ :=
    (integrable_const |C|).add ((hμ.add (integrable_const _)).div_const ell)
  apply Integrable.mono' hM
  · simp_rw [log_gaussianCloud_eq ξ hell]
    exact (continuous_const.sub (Analysis.Intermediate.continuous_cloudLog ξ hell)).aestronglyMeasurable
  · filter_upwards [] with y
    have hnonneg := Analysis.Intermediate.cloudLog_nonneg ξ hell y
    have hupper := Analysis.Intermediate.cloudLog_le_secondMoment_majorant ξ hell hξ y
    rw [log_gaussianCloud_eq ξ hell, Real.norm_eq_abs]
    change |C - Analysis.Intermediate.cloudLog ξ ell y| ≤
      |C| + (‖y‖ ^ 2 + ∫ q, ‖q‖ ^ 2 ∂ξ) / ell
    have habs := abs_sub C (Analysis.Intermediate.cloudLog ξ ell y)
    rw [abs_of_nonneg hnonneg] at habs
    calc
      |C - Analysis.Intermediate.cloudLog ξ ell y| ≤ |C| + Analysis.Intermediate.cloudLog ξ ell y := habs
      _ ≤ |C| + (‖y‖ ^ 2 + ∫ q, ‖q‖ ^ 2 ∂ξ) / ell := by gcongr

lemma integrable_norm_sq_atomMixture
    (ξ : Measure (EuclideanSpace ℝ ι))
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ)
    (ε : ℝ) (j : EuclideanSpace ℝ ι) :
    Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) (atomMixture ξ ε j) := by
  unfold atomMixture
  exact (hξ.smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- The complete forward atom-variation implication from finite raw second
moments and reference-value optimality to the all-action estimate. -/
theorem gaussian_all_actions_of_secondMoment_reference_optimality
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ)
    (hopt : ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
      gaussianReferenceValue μ ξ ell ≤
        gaussianReferenceValue μ (atomMixture ξ (variationEps n) j) ell) :
    ∀ j : EuclideanSpace ℝ ι,
      (∫⁻ y, normalizedCloudDensity ξ (gaussianWeight ell) y j ∂μ) ≤ 1 := by
  apply gaussian_all_actions_of_reference_optimality μ ξ hell
  · exact integrable_log_gaussianCloud_of_secondMoment μ ξ hell hμ hξ
  · intro j n
    letI : IsProbabilityMeasure (atomMixture ξ (variationEps n) j) :=
      isProbabilityMeasure_atomMixture ξ (variationEps_pos n).le
        ((variationEps_le_half n).trans (by norm_num)) j
    exact integrable_log_gaussianCloud_of_secondMoment μ
      (atomMixture ξ (variationEps n) j) hell hμ
      (integrable_norm_sq_atomMixture ξ hξ (variationEps n) j)
  · exact hopt

end
end GaussianZ.RD.Forward

namespace GaussianZ.RD.Forward

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace Topology

variable {ι : Type*} [Fintype ι]

/-- Forward reference optimality and finite second moments imply the backward
conditional MGF estimate through the existing Gaussian shift identity. -/
theorem gaussian_backward_mgf_le_of_secondMoment_reference_optimality
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ)
    (hopt : ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
      gaussianReferenceValue μ ξ ell ≤
        gaussianReferenceValue μ (atomMixture ξ (variationEps n) j) ell)
    (q t : EuclideanSpace ℝ ι) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (⟪t, y - q⟫_ℝ))
      ∂(backwardCloudMeasure μ ξ (gaussianWeight ell) q)) ≤
        ENNReal.ofReal (Real.exp (ell * ‖t‖ ^ 2 / 2)) := by
  exact gaussian_backward_mgf_le_of_all_actions μ ξ hell q t
    (gaussian_all_actions_of_secondMoment_reference_optimality μ ξ hell hμ hξ hopt)

/-- In particular the backward exponential moment is genuinely integrable;
no nonintegrable-integral convention enters the MGF comparison. -/
theorem integrable_exp_inner_backwardCloud_of_secondMoment_reference_optimality
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ)
    (hopt : ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
      gaussianReferenceValue μ ξ ell ≤
        gaussianReferenceValue μ (atomMixture ξ (variationEps n) j) ell)
    (q t : EuclideanSpace ℝ ι) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ Real.exp (⟪t, y - q⟫_ℝ))
      (backwardCloudMeasure μ ξ (gaussianWeight ell) q) := by
  exact integrable_exp_inner_backwardCloud_of_all_actions μ ξ hell q t
    (gaussian_all_actions_of_secondMoment_reference_optimality μ ξ hell hμ hξ hopt)

/-- Explicit zero-coordinate regression: the proof and its second-moment
regularity apply without a positive-dimension side condition. -/
theorem gaussian_all_actions_empty
    (μ ξ : Measure (EuclideanSpace ℝ Empty))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ Empty ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ Empty ↦ ‖q‖ ^ 2) ξ)
    (hopt : ∀ (j : EuclideanSpace ℝ Empty) (n : ℕ),
      gaussianReferenceValue μ ξ ell ≤
        gaussianReferenceValue μ (atomMixture ξ (variationEps n) j) ell)
    (j : EuclideanSpace ℝ Empty) :
    (∫⁻ y, normalizedCloudDensity ξ (gaussianWeight ell) y j ∂μ) ≤ 1 :=
  gaussian_all_actions_of_secondMoment_reference_optimality μ ξ hell hμ hξ hopt j

#print axioms GaussianZ.RD.Forward.atomLogRatio_le_of_le
#print axioms GaussianZ.RD.Forward.tendsto_atomLogRatio_variationEps
#print axioms GaussianZ.RD.Forward.lintegral_ofReal_le_one_of_atom_variation
#print axioms GaussianZ.RD.Forward.integrable_log_gaussianCloud_of_secondMoment
#print axioms GaussianZ.RD.Forward.gaussian_all_actions_of_reference_optimality
#print axioms GaussianZ.RD.Forward.gaussian_all_actions_of_secondMoment_reference_optimality
#print axioms GaussianZ.RD.Forward.gaussian_backward_mgf_le_of_secondMoment_reference_optimality
#print axioms GaussianZ.RD.Forward.integrable_exp_inner_backwardCloud_of_secondMoment_reference_optimality
#print axioms GaussianZ.RD.Forward.gaussian_all_actions_empty

end
end GaussianZ.RD.Forward

namespace GaussianZ.RD.Forward

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace Topology

variable {ι : Type*} [Fintype ι]

/-- The actual channel-form objective of the normalized Gaussian cloud trial:
mutual information plus expected distortion. -/
def cloudTrialObjective (μ ξ : Measure (EuclideanSpace ℝ ι)) [SFinite ξ] (ell : ℝ) : ℝ :=
  (klDiv (μ ⊗ₘ cloudKernel ξ (gaussianWeight ell))
    (μ.prod (cloudOutput μ ξ (gaussianWeight ell)))).toReal +
  ∫ y, (∫ q, ‖y - q‖ ^ 2 / (2 * ell)
    ∂(cloudKernel ξ (gaussianWeight ell) y)) ∂μ

/-- Integrating the pointwise Gaussian posterior identity and applying the
actual averaged/output KL chain gives `J_ξ = F(K_ξ) + D(output_ξ || ξ)`.
Every finiteness premise is stated before any `toReal` is used. -/
theorem gaussianReferenceValue_eq_cloudTrialObjective_add_output_kl
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ)
    (h_info : klDiv (μ ⊗ₘ cloudKernel ξ (gaussianWeight ell))
      (μ.prod (cloudOutput μ ξ (gaussianWeight ell))) ≠ ∞)
    (h_marginal : klDiv (cloudOutput μ ξ (gaussianWeight ell)) ξ ≠ ∞) :
    gaussianReferenceValue μ ξ ell = cloudTrialObjective μ ξ ell +
      (klDiv (cloudOutput μ ξ (gaussianWeight ell)) ξ).toReal := by
  letI := isMarkovKernel_gaussianCloud ξ hell
  let C : ℝ := (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * ell)
  let D : EuclideanSpace ℝ ι → ℝ := fun y ↦
    ∫ q, ‖y - q‖ ^ 2 / (2 * ell) ∂(cloudKernel ξ (gaussianWeight ell) y)
  let K : EuclideanSpace ℝ ι → ℝ := fun y ↦
    (klDiv (cloudKernel ξ (gaussianWeight ell) y) ξ).toReal
  let L : EuclideanSpace ℝ ι → ℝ := fun y ↦
    -Real.log (gaussianCloud ξ ell y) - C
  have hpoint (y : EuclideanSpace ℝ ι) : K y + D y = L y := by
    simpa only [K, D, L] using gaussianCloud_kl_add_distortion_of_secondMoment ξ hell y hξ
  have hdist (y : EuclideanSpace ℝ ι) : Integrable (fun q ↦ ‖y - q‖ ^ 2 / (2 * ell))
      (cloudKernel ξ (gaussianWeight ell) y) :=
    gaussianCloud_distortion_integrable_of_secondMoment ξ hell y hξ
  have hlog := integrable_log_gaussianCloud_of_secondMoment μ ξ hell hμ hξ
  have hL : Integrable L μ := by
    exact hlog.neg.sub (integrable_const C)
  have hD_meas : AEStronglyMeasurable D μ := by
    have hFm : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖p.1 - p.2‖ ^ 2 / (2 * ell))
        (μ ⊗ₘ cloudKernel ξ (gaussianWeight ell)) := by fun_prop
    simpa [D] using hFm.integral_kernel_compProd
  have hD : Integrable D μ := by
    apply Integrable.mono' hL hD_meas
    filter_upwards [] with y
    have hD0 : 0 ≤ D y := by
      apply integral_nonneg
      intro q
      positivity
    rw [Real.norm_of_nonneg hD0]
    have hp := hpoint y
    have hk : 0 ≤ K y := ENNReal.toReal_nonneg
    dsimp only [L] at hp ⊢
    linarith
  have hK : Integrable K μ := by
    have heq : K = fun y ↦ L y - D y := by
      funext y
      have hp := hpoint y
      linarith
    rw [heq]
    exact hL.sub hD
  have hK_ne_top (y : EuclideanSpace ℝ ι) :
      klDiv (cloudKernel ξ (gaussianWeight ell) y) ξ ≠ ∞ :=
    klDiv_gaussianCloud_ne_top_of_secondMoment ξ hell y hξ
  have hchain := cloud_conditional_kl_ne_top_and_toReal_eq μ ξ ξ h_info h_marginal
  have hK_measurable : AEMeasurable (fun y ↦ klDiv (cloudKernel ξ (gaussianWeight ell) y) ξ) μ := by
    have hreal : AEMeasurable (fun y ↦ (klDiv (cloudKernel ξ (gaussianWeight ell) y) ξ).toReal) μ := by
      simpa only [K] using hK.1.aemeasurable
    exact hreal.ennreal_ofReal.congr (ae_of_all _ fun y ↦ ENNReal.ofReal_toReal (hK_ne_top y))
  have hK_integral : (∫ y, K y ∂μ) =
      (klDiv (μ ⊗ₘ cloudKernel ξ (gaussianWeight ell))
        (μ.prod (cloudOutput μ ξ (gaussianWeight ell)))).toReal +
      (klDiv (cloudOutput μ ξ (gaussianWeight ell)) ξ).toReal := by
    calc
      (∫ y, K y ∂μ) = (∫⁻ y, klDiv (cloudKernel ξ (gaussianWeight ell) y) ξ ∂μ).toReal := by
        exact integral_toReal hK_measurable
          (ae_of_all _ fun y ↦ (hK_ne_top y).lt_top)
      _ = _ := hchain.2
  have hmain : (∫ y, -Real.log (gaussianCloud ξ ell y) ∂μ) - C =
      (klDiv (μ ⊗ₘ cloudKernel ξ (gaussianWeight ell))
        (μ.prod (cloudOutput μ ξ (gaussianWeight ell)))).toReal +
      (∫ y, D y ∂μ) + (klDiv (cloudOutput μ ξ (gaussianWeight ell)) ξ).toReal := by
    calc
      (∫ y, -Real.log (gaussianCloud ξ ell y) ∂μ) - C = ∫ y, L y ∂μ := by
        dsimp only [L]
        symm
        simpa using (integral_sub hlog.neg (integrable_const C))
      _ = ∫ y, (K y + D y) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun y ↦ (hpoint y).symm
      _ = (∫ y, K y ∂μ) + (∫ y, D y ∂μ) := integral_add hK hD
      _ = _ := by rw [hK_integral]; ring
  unfold gaussianReferenceValue cloudTrialObjective
  simpa only [C, D] using hmain

end
end GaussianZ.RD.Forward

namespace GaussianZ.RD.Forward

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace Topology

variable {ι : Type*} [Fintype ι]

/-- Every weight in the designated variation sequence gives a genuine
probability mixture, hence the `SFinite` instance needed by KL statements. -/
instance sfiniteAtomMixtureVariationEps
    (ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ξ]
    (n : ℕ) (j : EuclideanSpace ℝ ι) :
    SFinite (atomMixture ξ (variationEps n) j) := by
  letI : IsProbabilityMeasure (atomMixture ξ (variationEps n) j) :=
    isProbabilityMeasure_atomMixture ξ (variationEps_pos n).le
      ((variationEps_le_half n).trans (by norm_num)) j
  infer_instance

/-- Cloud-trial optimality and marginal self-consistency imply reference-value
optimality on every atom mixture. -/
theorem gaussianReferenceValue_le_atomMixture_of_cloudTrial_optimality
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ)
    (hself : cloudOutput μ ξ (gaussianWeight ell) = ξ)
    (h_info_base : klDiv (μ ⊗ₘ cloudKernel ξ (gaussianWeight ell))
      (μ.prod (cloudOutput μ ξ (gaussianWeight ell))) ≠ ∞)
    (h_info : ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
      klDiv (μ ⊗ₘ cloudKernel (atomMixture ξ (variationEps n) j) (gaussianWeight ell))
        (μ.prod (cloudOutput μ (atomMixture ξ (variationEps n) j) (gaussianWeight ell))) ≠ ∞)
    (h_marginal : ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
      klDiv (cloudOutput μ (atomMixture ξ (variationEps n) j) (gaussianWeight ell))
        (atomMixture ξ (variationEps n) j) ≠ ∞)
    (h_opt : ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
      cloudTrialObjective μ ξ ell ≤
        cloudTrialObjective μ (atomMixture ξ (variationEps n) j) ell) :
    ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
      gaussianReferenceValue μ ξ ell ≤
        gaussianReferenceValue μ (atomMixture ξ (variationEps n) j) ell := by
  intro j n
  letI : IsProbabilityMeasure (atomMixture ξ (variationEps n) j) :=
    isProbabilityMeasure_atomMixture ξ (variationEps_pos n).le
      ((variationEps_le_half n).trans (by norm_num)) j
  have hbaseJ : gaussianReferenceValue μ ξ ell = cloudTrialObjective μ ξ ell := by
    have h := gaussianReferenceValue_eq_cloudTrialObjective_add_output_kl
      μ ξ hell hμ hξ h_info_base (by simp [hself])
    rw [hself, klDiv_self] at h
    simpa using h
  have hmixJ := gaussianReferenceValue_eq_cloudTrialObjective_add_output_kl
    μ (atomMixture ξ (variationEps n) j) hell hμ
    (integrable_norm_sq_atomMixture ξ hξ (variationEps n) j)
    (h_info j n) (h_marginal j n)
  rw [hbaseJ, hmixJ]
  exact (h_opt j n).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)

/-- The composed forward cloud chain: raw second moments, self-consistency,
finite joint/output KLs, and actual cloud-trial RD optimality yield every
all-action bound. -/
theorem gaussian_all_actions_of_cloudTrial_optimality
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ)
    (hself : cloudOutput μ ξ (gaussianWeight ell) = ξ)
    (h_info_base : klDiv (μ ⊗ₘ cloudKernel ξ (gaussianWeight ell))
      (μ.prod (cloudOutput μ ξ (gaussianWeight ell))) ≠ ∞)
    (h_info : ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
      klDiv (μ ⊗ₘ cloudKernel (atomMixture ξ (variationEps n) j) (gaussianWeight ell))
        (μ.prod (cloudOutput μ (atomMixture ξ (variationEps n) j) (gaussianWeight ell))) ≠ ∞)
    (h_marginal : ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
      klDiv (cloudOutput μ (atomMixture ξ (variationEps n) j) (gaussianWeight ell))
        (atomMixture ξ (variationEps n) j) ≠ ∞)
    (h_opt : ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
      cloudTrialObjective μ ξ ell ≤
        cloudTrialObjective μ (atomMixture ξ (variationEps n) j) ell) :
    ∀ j : EuclideanSpace ℝ ι,
      (∫⁻ y, normalizedCloudDensity ξ (gaussianWeight ell) y j ∂μ) ≤ 1 := by
  exact gaussian_all_actions_of_secondMoment_reference_optimality μ ξ hell hμ hξ
    (gaussianReferenceValue_le_atomMixture_of_cloudTrial_optimality
      μ ξ hell hμ hξ hself h_info_base h_info h_marginal h_opt)

#print axioms GaussianZ.RD.Forward.gaussianReferenceValue_eq_cloudTrialObjective_add_output_kl
#print axioms GaussianZ.RD.Forward.gaussianReferenceValue_le_atomMixture_of_cloudTrial_optimality
#print axioms GaussianZ.RD.Forward.gaussian_all_actions_of_cloudTrial_optimality

end
end GaussianZ.RD.Forward

namespace GaussianZ.RD.Forward

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace Topology

variable {ι : Type*} [Fintype ι]

/-- Endpoint of the verified segment: cloud-trial RD optimality implies the
actual backward conditional Gaussian-MGF bound. -/
theorem gaussian_backward_mgf_le_of_cloudTrial_optimality
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ)
    (hself : cloudOutput μ ξ (gaussianWeight ell) = ξ)
    (h_info_base : klDiv (μ ⊗ₘ cloudKernel ξ (gaussianWeight ell))
      (μ.prod (cloudOutput μ ξ (gaussianWeight ell))) ≠ ∞)
    (h_info : ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
      klDiv (μ ⊗ₘ cloudKernel (atomMixture ξ (variationEps n) j) (gaussianWeight ell))
        (μ.prod (cloudOutput μ (atomMixture ξ (variationEps n) j) (gaussianWeight ell))) ≠ ∞)
    (h_marginal : ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
      klDiv (cloudOutput μ (atomMixture ξ (variationEps n) j) (gaussianWeight ell))
        (atomMixture ξ (variationEps n) j) ≠ ∞)
    (h_opt : ∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
      cloudTrialObjective μ ξ ell ≤
        cloudTrialObjective μ (atomMixture ξ (variationEps n) j) ell)
    (q t : EuclideanSpace ℝ ι) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (⟪t, y - q⟫_ℝ))
      ∂(backwardCloudMeasure μ ξ (gaussianWeight ell) q)) ≤
        ENNReal.ofReal (Real.exp (ell * ‖t‖ ^ 2 / 2)) := by
  exact gaussian_backward_mgf_le_of_all_actions μ ξ hell q t
    (gaussian_all_actions_of_cloudTrial_optimality
      μ ξ hell hμ hξ hself h_info_base h_info h_marginal h_opt)

#print axioms GaussianZ.RD.Forward.gaussian_backward_mgf_le_of_cloudTrial_optimality

end
end GaussianZ.RD.Forward
