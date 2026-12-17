import GaussianZ.Analysis.OUDeBruijn
import GaussianZ.Analysis.OUEndpoints

namespace GaussianZ.OUModel.Dissipation
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
open GaussianZ.OUModel GaussianZ.OUModel.DeBruijn
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma integrable_gaussian_residual_linear_volume {v : ℝ≥0} (hv : v ≠ 0)
    (m w : E) : Integrable (fun y : E ↦
      vectorGaussianDensity v m y * inner ℝ (y - m) w) volume := by
  letI : NeZero v := ⟨hv⟩
  have hi : Integrable (fun y : E ↦ inner ℝ (y - m) w) (vectorGaussianMeasure v m) := by
    rw [vectorGaussianMeasure_eq_map_stdGaussian hv m]
    apply (integrable_map_measure (μ := stdGaussian E)
      (f := fun g : E ↦ Real.sqrt (v : ℝ) • g + m)
      (g := fun y : E ↦ inner ℝ (y - m) w) (by fun_prop) (by fun_prop)).2
    have hid : Integrable (fun g : E ↦ g) (stdGaussian E) := IsGaussian.integrable_id
    have hb : Integrable (fun g : E ↦ inner ℝ g w) (stdGaussian E) :=
      hid.inner_const w
    simpa only [Function.comp_def, add_sub_cancel_right, real_inner_smul_left,
      smul_eq_mul] using hb.const_mul (Real.sqrt (v : ℝ))
  rw [vectorGaussianMeasure, integrable_withDensity_iff
    (measurable_vectorGaussianDensity v m).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hi
  apply hi.congr
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (vectorGaussianDensity_pos hv m y).le]
  ring

lemma integral_gaussian_residual_linear_volume {v : ℝ≥0} (hv : v ≠ 0)
    (m w : E) : (∫ y : E, vectorGaussianDensity v m y * inner ℝ (y - m) w ∂volume) = 0 := by
  letI : NeZero v := ⟨hv⟩
  calc
    (∫ y : E, vectorGaussianDensity v m y * inner ℝ (y - m) w ∂volume) =
        ∫ y : E, inner ℝ (y - m) w ∂(vectorGaussianMeasure v m) := by
      rw [vectorGaussianMeasure, integral_withDensity_eq_integral_toReal_smul
        (measurable_vectorGaussianDensity v m).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards with y
      rw [ENNReal.toReal_ofReal (vectorGaussianDensity_pos hv m y).le]
      rfl
    _ = ∫ g : E, inner ℝ (Real.sqrt (v : ℝ) • g + m - m) w ∂(stdGaussian E) := by
      rw [vectorGaussianMeasure_eq_map_stdGaussian hv m]
      exact integral_map (by fun_prop) (by fun_prop)
    _ = 0 := by
      simp only [add_sub_cancel_right, real_inner_smul_left, smul_eq_mul,
        integral_const_mul]
      rw [show (∫ g : E, inner ℝ g w ∂(stdGaussian E)) = 0 by
        have heq : (fun g : E ↦ inner ℝ g w) = fun g ↦ inner ℝ w (id g) := by
          funext g
          exact real_inner_comm _ _
        rw [heq, integral_inner IsGaussian.integrable_id]
        simp [integral_id_stdGaussian]]
      ring

lemma integrable_gaussian_residual_sq_volume {v : ℝ≥0} (hv : v ≠ 0)
    (m : E) : Integrable (fun y : E ↦
      vectorGaussianDensity v m y * ‖y - m‖ ^ 2) volume := by
  letI : NeZero v := ⟨hv⟩
  have hi : Integrable (fun y : E ↦ ‖y - m‖ ^ 2) (vectorGaussianMeasure v m) := by
    rw [vectorGaussianMeasure_eq_map_stdGaussian hv m]
    apply (integrable_map_measure (μ := stdGaussian E)
      (f := fun g : E ↦ Real.sqrt (v : ℝ) • g + m)
      (g := fun y : E ↦ ‖y - m‖ ^ 2) (by fun_prop) (by fun_prop)).2
    have hb : Integrable (fun g : E ↦ ‖g‖ ^ 2) (stdGaussian E) := by
      simpa using (IsGaussian.memLp_two_id.norm.integrable_sq (μ := stdGaussian E))
    simpa only [Function.comp_def, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (NNReal.zero_le_coe)] using
        hb.const_mul (v : ℝ)
  rw [vectorGaussianMeasure, integrable_withDensity_iff
    (measurable_vectorGaussianDensity v m).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hi
  apply hi.congr
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (vectorGaussianDensity_pos hv m y).le]
  ring

lemma integral_gaussian_residual_sq_volume {v : ℝ≥0} (hv : v ≠ 0)
    (m : E) : (∫ y : E, vectorGaussianDensity v m y * ‖y - m‖ ^ 2 ∂volume) =
      (v : ℝ) * Module.finrank ℝ E := by
  letI : NeZero v := ⟨hv⟩
  calc
    (∫ y : E, vectorGaussianDensity v m y * ‖y - m‖ ^ 2 ∂volume) =
        ∫ y : E, ‖y - m‖ ^ 2 ∂(vectorGaussianMeasure v m) := by
      rw [vectorGaussianMeasure, integral_withDensity_eq_integral_toReal_smul
        (measurable_vectorGaussianDensity v m).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards with y
      rw [ENNReal.toReal_ofReal (vectorGaussianDensity_pos hv m y).le]
      rfl
    _ = ∫ g : E, ‖Real.sqrt (v : ℝ) • g + m - m‖ ^ 2 ∂(stdGaussian E) := by
      rw [vectorGaussianMeasure_eq_map_stdGaussian hv m]
      exact integral_map (by fun_prop) (by fun_prop)
    _ = (v : ℝ) * Module.finrank ℝ E := by
      simp only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (NNReal.zero_le_coe),
        integral_const_mul, integral_norm_sq_stdGaussian_vector]

lemma integral_ouGaussianDensityDeriv_kernel {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (h : E) : (∫ y : E, ouGaussianDensityDeriv z h y ∂volume) = 0 := by
  let v : ℝ≥0 := ouNoiseVariance z
  let m : E := Real.sqrt z • h
  have hv : v ≠ 0 := ouNoiseVariance_ne_zero hz1
  have hvreal : (v : ℝ) = 1 - z := ouNoiseVariance_coe hz1.le
  have hi0 := integrable_vectorGaussianDensity_volume hv m
  have hi1 := integrable_gaussian_residual_linear_volume hv m h
  have hi2 := integrable_gaussian_residual_sq_volume hv m
  rw [show (fun y : E ↦ ouGaussianDensityDeriv z h y) = fun y ↦
      (Module.finrank ℝ E : ℝ) / (2 * (1 - z)) * vectorGaussianDensity v m y +
      (2 * Real.sqrt z * (1 - z))⁻¹ *
        (vectorGaussianDensity v m y * inner ℝ (y - m) h) -
      (2 * (1 - z) ^ 2)⁻¹ * (vectorGaussianDensity v m y * ‖y - m‖ ^ 2) by
    funext y
    rw [ouGaussianDensityDeriv, ouGaussianDensity]
    dsimp [v, m]
    ring]
  have hsub : (∫ y : E,
      (Module.finrank ℝ E : ℝ) / (2 * (1 - z)) * vectorGaussianDensity v m y +
      (2 * Real.sqrt z * (1 - z))⁻¹ *
        (vectorGaussianDensity v m y * inner ℝ (y - m) h) -
      (2 * (1 - z) ^ 2)⁻¹ * (vectorGaussianDensity v m y * ‖y - m‖ ^ 2) ∂volume) =
      (∫ y : E,
        (Module.finrank ℝ E : ℝ) / (2 * (1 - z)) * vectorGaussianDensity v m y +
        (2 * Real.sqrt z * (1 - z))⁻¹ *
          (vectorGaussianDensity v m y * inner ℝ (y - m) h) ∂volume) -
      ∫ y : E, (2 * (1 - z) ^ 2)⁻¹ *
        (vectorGaussianDensity v m y * ‖y - m‖ ^ 2) ∂volume := by
    exact integral_sub ((hi0.const_mul _).add (hi1.const_mul _)) (hi2.const_mul _)
  have hadd : (∫ y : E,
      (Module.finrank ℝ E : ℝ) / (2 * (1 - z)) * vectorGaussianDensity v m y +
      (2 * Real.sqrt z * (1 - z))⁻¹ *
        (vectorGaussianDensity v m y * inner ℝ (y - m) h) ∂volume) =
      (∫ y : E, (Module.finrank ℝ E : ℝ) / (2 * (1 - z)) *
        vectorGaussianDensity v m y ∂volume) +
      ∫ y : E, (2 * Real.sqrt z * (1 - z))⁻¹ *
        (vectorGaussianDensity v m y * inner ℝ (y - m) h) ∂volume := by
    exact integral_add (hi0.const_mul _) (hi1.const_mul _)
  rw [hsub, hadd, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_vectorGaussianDensity hv m, integral_gaussian_residual_linear_volume hv m h,
    integral_gaussian_residual_sq_volume hv m]
  have hvpos : 0 < 1 - z := sub_pos.mpr hz1
  change _ = 0
  rw [hvreal]
  field_simp
  ring

/-- Joint output/input Gaussian density has a genuine product integral. -/
lemma integrable_joint_gaussianDensity (μ : Measure E) [IsProbabilityMeasure μ]
    {a : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun p : E × E ↦ vectorGaussianDensity v (a • p.2) p.1) (volume.prod μ) := by
  letI : NeZero v := ⟨hv⟩
  have hi : Integrable (fun _ : E × E ↦ (1 : ℝ)) (vectorInputOutputLaw μ a v) :=
    integrable_const _
  rw [vectorInputOutputLaw_eq_withDensity, integrable_withDensity_iff
    (measurable_vectorGaussianDensity_outputInput a v).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hi
  apply hi.congr
  filter_upwards with p
  rw [ENNReal.toReal_ofReal (vectorGaussianDensity_pos hv _ _).le]
  ring

/-- Joint integrability of the density times the centered linear residual. -/
lemma integrable_joint_gaussianDensity_residual_linear
    (μ : Measure E) [IsProbabilityMeasure μ] {a : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) :
    Integrable (fun p : E × E ↦ vectorGaussianDensity v (a • p.2) p.1 *
      inner ℝ (p.1 - a • p.2) p.2) (volume.prod μ) := by
  letI : NeZero v := ⟨hv⟩
  have hid : Integrable (fun h : E ↦ h) μ := by
    have hm : MemLp (fun h : E ↦ h) 2 μ :=
      (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hsecond
    exact hm.integrable (by norm_num)
  have hg : Integrable (fun g : E ↦ g) (stdGaussian E) := IsGaussian.integrable_id
  have hb : Integrable (fun p : E × E ↦ inner ℝ p.2 p.1) (μ.prod (stdGaussian E)) := by
    apply Integrable.op_fst_snd (op := fun h g : E ↦ inner ℝ g h)
      (continuous_inner.comp (continuous_snd.prodMk continuous_fst)) ?_ hid hg
    refine ⟨1, fun h g ↦ ?_⟩
    change |inner ℝ g h| ≤ 1 * ‖h‖ * ‖g‖
    calc
      |inner ℝ g h| ≤ ‖g‖ * ‖h‖ := abs_real_inner_le_norm _ _
      _ = 1 * ‖h‖ * ‖g‖ := by ring
  have hi : Integrable (fun p : E × E ↦ inner ℝ (p.1 - a • p.2) p.2)
      (vectorInputOutputLaw μ a v) := by
    unfold vectorInputOutputLaw
    apply (integrable_map_measure (μ := μ.prod (stdGaussian E))
      (f := fun p : E × E ↦ (a • p.1 + Real.sqrt (v : ℝ) • p.2, p.1))
      (g := fun p : E × E ↦ inner ℝ (p.1 - a • p.2) p.2)
      (by fun_prop) (by fun_prop)).2
    simpa only [Function.comp_def, add_sub_cancel_left, real_inner_smul_left,
      smul_eq_mul] using hb.const_mul (Real.sqrt (v : ℝ))
  rw [vectorInputOutputLaw_eq_withDensity, integrable_withDensity_iff
    (measurable_vectorGaussianDensity_outputInput a v).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hi
  apply hi.congr
  filter_upwards with p
  rw [ENNReal.toReal_ofReal (vectorGaussianDensity_pos hv _ _).le]
  ring

/-- Joint integrability of the density times the squared centered residual. -/
lemma integrable_joint_gaussianDensity_residual_sq
    (μ : Measure E) [IsProbabilityMeasure μ] {a : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun p : E × E ↦ vectorGaussianDensity v (a • p.2) p.1 *
      ‖p.1 - a • p.2‖ ^ 2) (volume.prod μ) := by
  letI : NeZero v := ⟨hv⟩
  have hg : Integrable (fun g : E ↦ ‖g‖ ^ 2) (stdGaussian E) := by
    simpa using (IsGaussian.memLp_two_id.norm.integrable_sq (μ := stdGaussian E))
  have hi : Integrable (fun p : E × E ↦ ‖p.1 - a • p.2‖ ^ 2)
      (vectorInputOutputLaw μ a v) := by
    unfold vectorInputOutputLaw
    apply (integrable_map_measure (μ := μ.prod (stdGaussian E))
      (f := fun p : E × E ↦ (a • p.1 + Real.sqrt (v : ℝ) • p.2, p.1))
      (g := fun p : E × E ↦ ‖p.1 - a • p.2‖ ^ 2)
      (by fun_prop) (by fun_prop)).2
    simpa only [Function.comp_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (NNReal.zero_le_coe)] using
        (hg.comp_snd μ).const_mul (v : ℝ)
  rw [vectorInputOutputLaw_eq_withDensity, integrable_withDensity_iff
    (measurable_vectorGaussianDensity_outputInput a v).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hi
  apply hi.congr
  filter_upwards with p
  rw [ENNReal.toReal_ofReal (vectorGaussianDensity_pos hv _ _).le]
  ring

/-- The actual mixture time derivative is jointly integrable in output and source. -/
lemma integrable_ouGaussianDensityDeriv_prod
    (μ : Measure E) [IsProbabilityMeasure μ] {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) :
    Integrable (fun p : E × E ↦ ouGaussianDensityDeriv z p.2 p.1) (volume.prod μ) := by
  have hv := ouNoiseVariance_ne_zero hz1
  have hi0 := integrable_joint_gaussianDensity μ (a := Real.sqrt z) hv
  have hi1 := integrable_joint_gaussianDensity_residual_linear μ (a := Real.sqrt z) hv hsecond
  have hi2 := integrable_joint_gaussianDensity_residual_sq μ (a := Real.sqrt z) hv
  rw [show (fun p : E × E ↦ ouGaussianDensityDeriv z p.2 p.1) = fun p ↦
      (Module.finrank ℝ E : ℝ) / (2 * (1 - z)) *
        vectorGaussianDensity (ouNoiseVariance z) (Real.sqrt z • p.2) p.1 +
      (2 * Real.sqrt z * (1 - z))⁻¹ *
        (vectorGaussianDensity (ouNoiseVariance z) (Real.sqrt z • p.2) p.1 *
          inner ℝ (p.1 - Real.sqrt z • p.2) p.2) -
      (2 * (1 - z) ^ 2)⁻¹ *
        (vectorGaussianDensity (ouNoiseVariance z) (Real.sqrt z • p.2) p.1 *
          ‖p.1 - Real.sqrt z • p.2‖ ^ 2) by
    funext p
    rw [ouGaussianDensityDeriv, ouGaussianDensity]
    ring]
  exact ((hi0.const_mul _).add (hi1.const_mul _)).sub (hi2.const_mul _)

/-- The zero-mass derivative for the actual source-mixed OU density. -/
theorem integral_volume_ouGaussianDensityDeriv_mixture
    (μ : Measure E) [IsProbabilityMeasure μ] {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) :
    (∫ y : E, (∫ h : E, ouGaussianDensityDeriv z h y ∂μ) ∂volume) = 0 := by
  have hj := integrable_ouGaussianDensityDeriv_prod μ hz0 hz1 hsecond
  have hs := integral_integral_swap (f := fun y h : E ↦ ouGaussianDensityDeriv z h y) hj
  rw [hs]
  simp_rw [integral_ouGaussianDensityDeriv_kernel hz0 hz1]
  simp

end
end GaussianZ.OUModel.Dissipation

#print axioms GaussianZ.OUModel.Dissipation.integral_ouGaussianDensityDeriv_kernel
#print axioms GaussianZ.OUModel.Dissipation.integrable_ouGaussianDensityDeriv_prod
#print axioms GaussianZ.OUModel.Dissipation.integral_volume_ouGaussianDensityDeriv_mixture
