import GaussianZ.Analysis.Intermediate.Gaussian.GaussianMGF

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

namespace GaussianZ.Analysis.Intermediate

noncomputable section

/-- Exact post-noise kernel obtained by averaging the synthetic-width kernel
against a centered isotropic Gaussian MGF, together with its noise
integrability. -/
theorem integrable_and_integral_preKernel_noise_eq_postKernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (η ν : Measure E) [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
    {N ℓ r : ℝ} (hN : 0 ≤ N) (hℓ : 0 < ℓ) (hr : 0 < r)
    (hmgf : ∀ t : E, Integrable (fun n : E ↦ Real.exp (inner ℝ t n)) η ∧
      (∫ n, Real.exp (inner ℝ t n) ∂η) = Real.exp (N * ‖t‖ ^ 2 / 2))
    (q z j : E) :
    Integrable (fun n : E ↦ tiltedKernel ℓ r r q (z + n) j) η ∧
      (∫ n, tiltedKernel ℓ r r q (z + n) j ∂η) =
        tiltedKernel ℓ (r - N * r ^ 2 / ℓ) r q z j := by
  let C : ℝ := Real.exp (-r * ‖q - j‖ ^ 2 / (2 * ℓ) - r * inner ℝ z (q - j) / ℓ)
  let t : E := (-r / ℓ) • (q - j)
  have hdecomp : (fun n : E ↦ tiltedKernel ℓ r r q (z + n) j) =
      (fun n : E ↦ C * Real.exp (inner ℝ t n)) := by
    funext n
    unfold tiltedKernel C t
    rw [← Real.exp_add]
    congr 1
    rw [real_inner_smul_left]
    rw [show inner ℝ (z + n) (q - j) = inner ℝ z (q - j) + inner ℝ n (q - j) by
      exact inner_add_left _ _ _]
    rw [real_inner_comm n (q - j)]
    field_simp
    ring
  have hi : Integrable (fun n : E ↦ tiltedKernel ℓ r r q (z + n) j) η := by
    rw [hdecomp]
    exact (hmgf t).1.const_mul C
  refine ⟨hi, ?_⟩
  rw [hdecomp, integral_const_mul, (hmgf t).2]
  unfold tiltedKernel C t
  rw [← Real.exp_add]
  congr 1
  simp only [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hr,
    abs_of_pos hℓ, mul_pow, div_pow]
  field_simp
  ring

/-- Integral-only form of the preceding exact averaging theorem. -/
theorem integral_preKernel_noise_eq_postKernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (η ν : Measure E) [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
    {N ℓ r : ℝ} (hN : 0 ≤ N) (hℓ : 0 < ℓ) (hr : 0 < r)
    (hmgf : ∀ t : E, Integrable (fun n : E ↦ Real.exp (inner ℝ t n)) η ∧
      (∫ n, Real.exp (inner ℝ t n) ∂η) = Real.exp (N * ‖t‖ ^ 2 / 2))
    (q z j : E) :
    (∫ n, tiltedKernel ℓ r r q (z + n) j ∂η) =
      tiltedKernel ℓ (r - N * r ^ 2 / ℓ) r q z j :=
  (integrable_and_integral_preKernel_noise_eq_postKernel η ν hN hℓ hr hmgf q z j).2

/-- Conditional Jensen for the actual independent post-noise averaging.  The
positive post-noise coefficient supplies exactly the remaining cloud-kernel
integrability; all other integrability follows from second moments and the
exact MGF. -/
theorem postNoiseLog_le_integral_preNoiseLog
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (η ν : Measure E) [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
    {N ℓ r : ℝ} (hN : 0 ≤ N) (hℓ : 0 < ℓ) (hr : 0 < r)
    (hc : 0 < r - N * r ^ 2 / ℓ)
    (hsecond : Integrable (fun j : E ↦ ‖j‖ ^ 2) ν)
    (hN2 : Integrable (fun n : E ↦ ‖n‖ ^ 2) η)
    (hmgf : ∀ t : E, Integrable (fun n : E ↦ Real.exp (inner ℝ t n)) η ∧
      (∫ n, Real.exp (inner ℝ t n) ∂η) = Real.exp (N * ‖t‖ ^ 2 / 2))
    (q z : E) :
    tiltedLog ν ℓ (r - N * r ^ 2 / ℓ) r q z ≤
      ∫ n, tiltedLog ν ℓ r r q (z + n) ∂η := by
  let F : E → E → ℝ := fun n j ↦ tiltedKernel ℓ r r q (z + n) j
  have hFmeas : AEStronglyMeasurable (fun p : E × E ↦ F p.1 p.2) (η.prod ν) := by
    unfold F tiltedKernel
    fun_prop
  have hFjoint : Integrable (fun p : E × E ↦ F p.1 p.2) (η.prod ν) := by
    apply (integrable_prod_iff' hFmeas).2
    constructor
    · filter_upwards [] with j
      exact (integrable_and_integral_preKernel_noise_eq_postKernel
        η ν hN hℓ hr hmgf q z j).1
    · have houter : (fun j : E ↦ ∫ n, ‖F n j‖ ∂η) =
          (fun j : E ↦ tiltedKernel ℓ (r - N * r ^ 2 / ℓ) r q z j) := by
        funext j
        calc
          (∫ n, ‖F n j‖ ∂η) = ∫ n, F n j ∂η := by
            apply integral_congr_ae
            filter_upwards [] with n
            exact Real.norm_of_nonneg (tiltedKernel_pos ℓ r r q (z + n) j).le
          _ = tiltedKernel ℓ (r - N * r ^ 2 / ℓ) r q z j :=
            (integrable_and_integral_preKernel_noise_eq_postKernel
              η ν hN hℓ hr hmgf q z j).2
      rw [houter]
      exact integrable_tiltedKernel ν hℓ hc q z
  have hpre : Integrable (fun n : E ↦ tiltedIntegral ν ℓ r r q (z + n)) η :=
    hFjoint.integral_prod_left
  let shift : E → E := fun n ↦ z + n
  letI : IsProbabilityMeasure (η.map shift) := by infer_instance
  have hnormadd : Integrable (fun n : E ↦ ‖shift n‖ ^ 2) η := by
    apply ((integrable_const (2 * ‖z‖ ^ 2)).add (hN2.const_mul 2)).mono'
    · exact (by fun_prop : StronglyMeasurable (fun n : E ↦ ‖shift n‖ ^ 2)).aestronglyMeasurable
    · filter_upwards [] with n
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [shift, sub_neg_eq_add, norm_neg, Pi.add_apply] using
        (RD.norm_sub_sq_le_two z (-n))
  have hZ2shift : Integrable (fun x : E ↦ ‖x‖ ^ 2) (η.map shift) := by
    have hiff := integrable_map_measure (μ := η) (f := shift) (g := fun x : E ↦ ‖x‖ ^ 2)
      (by fun_prop) (by fun_prop)
    apply hiff.mpr
    simpa only [Function.comp_def] using hnormadd
  have hGshift : Integrable (fun x : E ↦ tiltedLog ν ℓ r r q x) (η.map shift) :=
    integrable_tiltedLog_output_of_secondMoment (η.map shift) ν hℓ hr r q hsecond hZ2shift
  have hG : Integrable (fun n : E ↦ tiltedLog ν ℓ r r q (z + n)) η := by
    have hmeas : StronglyMeasurable (fun x : E ↦ tiltedLog ν ℓ r r q x) :=
      (measurable_tiltedLog_right ν ℓ r r q).stronglyMeasurable
    have hiff := integrable_map_measure (μ := η) (f := shift)
      (g := fun x : E ↦ tiltedLog ν ℓ r r q x) hmeas.aestronglyMeasurable
      (measurable_const_add z).aemeasurable
    apply hiff.mp hGshift |>.congr
    filter_upwards [] with n
    simp only [Function.comp_def, shift]
  have hlogplain : Integrable
      (fun n : E ↦ Real.log (tiltedIntegral ν ℓ r r q (z + n))) η := by
    have heq : (fun n : E ↦ Real.log (tiltedIntegral ν ℓ r r q (z + n))) =
        -(fun n : E ↦ tiltedLog ν ℓ r r q (z + n)) := by
      funext n
      simp [tiltedLog]
    rw [heq]
    exact hG.neg
  have hfpos : ∀ n : E, 0 < tiltedIntegral ν ℓ r r q (z + n) :=
    fun n ↦ tiltedIntegral_pos ν hℓ hr q (z + n)
  have hsupp : Function.support (fun n : E ↦ tiltedIntegral ν ℓ r r q (z + n)) =
      Set.univ := Set.eq_univ_of_forall fun n ↦ (hfpos n).ne'
  have hm : 0 < ∫ n, tiltedIntegral ν ℓ r r q (z + n) ∂η :=
    (integral_pos_iff_support_of_nonneg (fun n ↦ (hfpos n).le) hpre).2 (by
      rw [hsupp]
      simp)
  have hfubini : (∫ n, tiltedIntegral ν ℓ r r q (z + n) ∂η) =
      tiltedIntegral ν ℓ (r - N * r ^ 2 / ℓ) r q z := by
    calc
      (∫ n, tiltedIntegral ν ℓ r r q (z + n) ∂η) =
          ∫ p : E × E, F p.1 p.2 ∂(η.prod ν) := (integral_prod _ hFjoint).symm
      _ = ∫ j, ∫ n, F n j ∂η ∂ν := integral_prod_symm _ hFjoint
      _ = ∫ j, tiltedKernel ℓ (r - N * r ^ 2 / ℓ) r q z j ∂ν := by
        apply integral_congr_ae
        filter_upwards [] with j
        exact (integrable_and_integral_preKernel_noise_eq_postKernel
          η ν hN hℓ hr hmgf q z j).2
      _ = tiltedIntegral ν ℓ (r - N * r ^ 2 / ℓ) r q z := rfl
  calc
    tiltedLog ν ℓ (r - N * r ^ 2 / ℓ) r q z =
        -Real.log (∫ n, tiltedIntegral ν ℓ r r q (z + n) ∂η) := by
      rw [hfubini, tiltedLog]
    _ ≤ ∫ n, -Real.log (tiltedIntegral ν ℓ r r q (z + n)) ∂η :=
      neg_log_integral_le_integral_neg_log η _ hfpos hpre hlogplain hm
    _ = ∫ n, tiltedLog ν ℓ r r q (z + n) ∂η := rfl

end
end GaussianZ.Analysis.Intermediate
