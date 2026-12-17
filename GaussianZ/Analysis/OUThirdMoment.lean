import GaussianZ.Analysis.OUNoncompactLimit
import GaussianZ.Analysis.OUInteriorLogBound

namespace GaussianZ.OUModel.Dissipation

noncomputable section
set_option maxHeartbeats 800000

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
open GaussianZ.OUModel GaussianZ.OUModel.DeBruijn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The elementary polynomial envelope used after the OU input/output change
of variables.  Cubic source moments and quartic Gaussian moments suffice. -/
lemma cubic_quartic_majorant {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (1 + u * v + v ^ 2) * (1 + 2 * (u ^ 2 + v ^ 2)) ≤
      3 * (1 + u + u ^ 2 + u ^ 3) * (1 + v + v ^ 2 + v ^ 3 + v ^ 4) := by
  have hp (i j : ℕ) : 0 ≤ u ^ i * v ^ j :=
    mul_nonneg (pow_nonneg hu _) (pow_nonneg hv _)
  nlinarith [hp 0 0, hp 0 1, hp 0 2, hp 0 3, hp 0 4,
    hp 1 0, hp 1 1, hp 1 2, hp 1 3, hp 1 4,
    hp 2 0, hp 2 1, hp 2 2, hp 2 3, hp 2 4,
    hp 3 0, hp 3 1, hp 3 2, hp 3 3, hp 3 4]

lemma integrable_cubic_envelope (μ : Measure E) [IsFiniteMeasure μ]
    (hthird : Integrable (fun h : E ↦ ‖h‖ ^ 3) μ) :
    Integrable (fun h : E ↦ 1 + ‖h‖ + ‖h‖ ^ 2 + ‖h‖ ^ 3) μ := by
  have hfirst : Integrable (fun h : E ↦ ‖h‖) μ := by
    have h := integrable_norm_pow_of_le (f := fun h : E ↦ h)
      (by fun_prop) (show 1 ≤ 3 by norm_num) hthird
    simpa using h
  have hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ :=
    integrable_norm_pow_of_le (f := fun h : E ↦ h) (by fun_prop)
      (show 2 ≤ 3 by norm_num) hthird
  exact (((integrable_const 1).add hfirst).add hsecond).add hthird

lemma integrable_quartic_envelope_stdGaussian :
    Integrable (fun g : E ↦ 1 + ‖g‖ + ‖g‖ ^ 2 + ‖g‖ ^ 3 + ‖g‖ ^ 4)
      (stdGaussian E) := by
  have hfourth : Integrable (fun g : E ↦ ‖g‖ ^ 4) (stdGaussian E) := by
    have hm : MemLp (id : E → E) 4 (stdGaussian E) :=
      IsGaussian.memLp_id (stdGaussian E) 4 (by simp)
    exact hm.integrable_norm_pow (by norm_num)
  have hfirst : Integrable (fun g : E ↦ ‖g‖) (stdGaussian E) := by
    have h := integrable_norm_pow_of_le (f := fun g : E ↦ g)
      (by fun_prop) (show 1 ≤ 4 by norm_num) hfourth
    simpa using h
  have hsecond : Integrable (fun g : E ↦ ‖g‖ ^ 2) (stdGaussian E) :=
    integrable_norm_pow_of_le (f := fun g : E ↦ g) (by fun_prop)
      (show 2 ≤ 4 by norm_num) hfourth
  have hthird : Integrable (fun g : E ↦ ‖g‖ ^ 3) (stdGaussian E) :=
    integrable_norm_pow_of_le (f := fun g : E ↦ g) (by fun_prop)
      (show 3 ≤ 4 by norm_num) hfourth
  exact ((((integrable_const 1).add hfirst).add hsecond).add hthird).add hfourth

end
end GaussianZ.OUModel.Dissipation

#print axioms GaussianZ.OUModel.Dissipation.cubic_quartic_majorant
#print axioms GaussianZ.OUModel.Dissipation.integrable_cubic_envelope
#print axioms GaussianZ.OUModel.Dissipation.integrable_quartic_envelope_stdGaussian

namespace GaussianZ.OUModel.Dissipation

noncomputable section
set_option maxHeartbeats 800000

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
open GaussianZ.OUModel GaussianZ.OUModel.DeBruijn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- After transport to the genuine input/output law, the OU derivative times
`1 + ‖y‖²` is jointly integrable.  The third source moment controls exactly
the term containing `inner (y - √z h) h`; the other terms need only lower
source moments. -/
lemma integrable_joint_ouGaussianDensityDeriv_mul_quadratic
    (μ : Measure E) [IsProbabilityMeasure μ] {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1)
    (hthird : Integrable (fun h : E ↦ ‖h‖ ^ 3) μ) :
    Integrable (fun p : E × E ↦
      ouGaussianDensityDeriv z p.2 p.1 * (1 + ‖p.1‖ ^ 2)) (volume.prod μ) := by
  let a : ℝ := Real.sqrt z
  let v : ℝ≥0 := ouNoiseVariance z
  let s : ℝ := Real.sqrt (v : ℝ)
  let A : ℝ := (Module.finrank ℝ E : ℝ) / (2 * (1 - z)) +
    1 / (2 * Real.sqrt z * (1 - z)) + 1 / (2 * (1 - z) ^ 2)
  let Q : E × E → ℝ := fun p ↦
    ((Module.finrank ℝ E : ℝ) / (2 * (1 - z)) +
      inner ℝ (p.1 - a • p.2) p.2 / (2 * Real.sqrt z * (1 - z)) -
      ‖p.1 - a • p.2‖ ^ 2 / (2 * (1 - z) ^ 2)) * (1 + ‖p.1‖ ^ 2)
  have ha : 0 < a := Real.sqrt_pos.mpr hz0
  have ha1 : a ≤ 1 := Real.sqrt_le_one.mpr hz1.le
  have hvreal : (v : ℝ) = 1 - z := ouNoiseVariance_coe hz1.le
  have hvpos : 0 < (v : ℝ) := by rw [hvreal]; exact sub_pos.mpr hz1
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    rw [hvreal]
    linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hAd : (Module.finrank ℝ E : ℝ) / (2 * (1 - z)) ≤ A := by
    dsimp [A]
    have h₁ : 0 ≤ 1 / (2 * Real.sqrt z * (1 - z)) := by positivity
    have h₂ : 0 ≤ 1 / (2 * (1 - z) ^ 2) := by positivity
    linarith
  have hAi : 1 / (2 * Real.sqrt z * (1 - z)) ≤ A := by
    dsimp [A]
    have h₁ : 0 ≤ (Module.finrank ℝ E : ℝ) / (2 * (1 - z)) := by positivity
    have h₂ : 0 ≤ 1 / (2 * (1 - z) ^ 2) := by positivity
    linarith
  have hAq : 1 / (2 * (1 - z) ^ 2) ≤ A := by
    dsimp [A]
    have h₁ : 0 ≤ (Module.finrank ℝ E : ℝ) / (2 * (1 - z)) := by positivity
    have h₂ : 0 ≤ 1 / (2 * Real.sqrt z * (1 - z)) := by positivity
    linarith
  have hH := integrable_cubic_envelope μ hthird
  have hG := integrable_quartic_envelope_stdGaussian (E := E)
  have hmajor (h g : E) :
      ‖Q (a • h + s • g, h)‖ ≤
        (3 * A) * ((1 + ‖h‖ + ‖h‖ ^ 2 + ‖h‖ ^ 3) *
          (1 + ‖g‖ + ‖g‖ ^ 2 + ‖g‖ ^ 3 + ‖g‖ ^ 4)) := by
    have hrnorm : ‖s • g‖ ≤ ‖g‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hs1 (norm_nonneg g)
    have hy : ‖a • h + s • g‖ ^ 2 ≤ 2 * (‖h‖ ^ 2 + ‖g‖ ^ 2) := by
      calc
        _ ≤ (‖a • h‖ + ‖s • g‖) ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
        _ ≤ (‖h‖ + ‖g‖) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity) _ 2
          have hah : ‖a • h‖ ≤ ‖h‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
            simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (norm_nonneg h)
          exact add_le_add hah hrnorm
        _ ≤ _ := by nlinarith [sq_nonneg (‖h‖ - ‖g‖)]
    have hD : ‖(Module.finrank ℝ E : ℝ) / (2 * (1 - z))‖ ≤ A * 1 := by
      rw [Real.norm_of_nonneg (by positivity), mul_one]
      exact hAd
    have hI : ‖inner ℝ (s • g) h / (2 * Real.sqrt z * (1 - z))‖ ≤
        A * (‖h‖ * ‖g‖) := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity :
        0 < 2 * Real.sqrt z * (1 - z))]
      calc
        |inner ℝ (s • g) h| / (2 * Real.sqrt z * (1 - z)) ≤
            (‖h‖ * ‖g‖) / (2 * Real.sqrt z * (1 - z)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          calc
            |inner ℝ (s • g) h| ≤ ‖s • g‖ * ‖h‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖g‖ * ‖h‖ := mul_le_mul_of_nonneg_right hrnorm (norm_nonneg h)
            _ = ‖h‖ * ‖g‖ := by ring
        _ = (1 / (2 * Real.sqrt z * (1 - z))) * (‖h‖ * ‖g‖) := by ring
        _ ≤ A * (‖h‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_right hAi (by positivity)
    have hQ : ‖‖s • g‖ ^ 2 / (2 * (1 - z) ^ 2)‖ ≤ A * ‖g‖ ^ 2 := by
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        ‖s • g‖ ^ 2 / (2 * (1 - z) ^ 2) ≤ ‖g‖ ^ 2 / (2 * (1 - z) ^ 2) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact pow_le_pow_left₀ (norm_nonneg _) hrnorm 2
        _ = (1 / (2 * (1 - z) ^ 2)) * ‖g‖ ^ 2 := by ring
        _ ≤ A * ‖g‖ ^ 2 := mul_le_mul_of_nonneg_right hAq (by positivity)
    have hR : ‖(Module.finrank ℝ E : ℝ) / (2 * (1 - z)) +
        inner ℝ (s • g) h / (2 * Real.sqrt z * (1 - z)) -
        ‖s • g‖ ^ 2 / (2 * (1 - z) ^ 2)‖ ≤
          A * (1 + ‖h‖ * ‖g‖ + ‖g‖ ^ 2) := by
      calc
        _ ≤ ‖(Module.finrank ℝ E : ℝ) / (2 * (1 - z)) +
            inner ℝ (s • g) h / (2 * Real.sqrt z * (1 - z))‖ +
            ‖‖s • g‖ ^ 2 / (2 * (1 - z) ^ 2)‖ := norm_sub_le _ _
        _ ≤ (‖(Module.finrank ℝ E : ℝ) / (2 * (1 - z))‖ +
            ‖inner ℝ (s • g) h / (2 * Real.sqrt z * (1 - z))‖) +
            ‖‖s • g‖ ^ 2 / (2 * (1 - z) ^ 2)‖ := by
          exact add_le_add (norm_add_le _ _) (le_refl _)
        _ ≤ A * 1 + A * (‖h‖ * ‖g‖) + A * ‖g‖ ^ 2 :=
          add_le_add (add_le_add hD hI) hQ
        _ = _ := by ring
    dsimp [Q]
    simp only [add_sub_cancel_left]
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 + ‖a • h + s • g‖ ^ 2 by positivity)]
    calc
      _ ≤ (A * (1 + ‖h‖ * ‖g‖ + ‖g‖ ^ 2)) *
          (1 + 2 * (‖h‖ ^ 2 + ‖g‖ ^ 2)) := by
        exact mul_le_mul hR (add_le_add (le_refl 1) hy) (by positivity) (by positivity)
      _ ≤ A * (3 * (1 + ‖h‖ + ‖h‖ ^ 2 + ‖h‖ ^ 3) *
          (1 + ‖g‖ + ‖g‖ ^ 2 + ‖g‖ ^ 3 + ‖g‖ ^ 4)) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hA.le
        convert cubic_quartic_majorant (norm_nonneg h) (norm_nonneg g) using 1 <;> ring
      _ = _ := by ring
  have hpre : Integrable (fun p : E × E ↦ Q (a • p.1 + s • p.2, p.1))
      (μ.prod (stdGaussian E)) := by
    apply ((hH.mul_prod hG).const_mul (3 * A)).mono'
    · dsimp [Q]
      fun_prop
    · filter_upwards with p
      exact hmajor p.1 p.2
  have hi : Integrable Q (vectorInputOutputLaw μ a v) := by
    unfold vectorInputOutputLaw
    apply (integrable_map_measure (μ := μ.prod (stdGaussian E))
      (f := fun p : E × E ↦ (a • p.1 + s • p.2, p.1)) (g := Q)
      (by dsimp [Q]; fun_prop) (by fun_prop)).2
    exact hpre
  letI : NeZero v := ⟨ouNoiseVariance_ne_zero hz1⟩
  rw [vectorInputOutputLaw_eq_withDensity, integrable_withDensity_iff
    (measurable_vectorGaussianDensity_outputInput a v).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hi
  apply hi.congr
  filter_upwards with p
  rw [ENNReal.toReal_ofReal (vectorGaussianDensity_pos (NeZero.ne v) _ _).le]
  dsimp [Q, ouGaussianDensityDeriv, ouGaussianDensity]
  change _ = vectorGaussianDensity v (Real.sqrt z • p.2) p.1 * _ * _
  dsimp [a] at *
  ring

end
end GaussianZ.OUModel.Dissipation

#print axioms GaussianZ.OUModel.Dissipation.integrable_joint_ouGaussianDensityDeriv_mul_quadratic

namespace GaussianZ.OUModel.Dissipation

noncomputable section
set_option maxHeartbeats 800000

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
open GaussianZ.OUModel GaussianZ.OUModel.DeBruijn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Third source moments give genuine joint integrability of the Gaussian
OU derivative against the actual log likelihood ratio. -/
lemma integrable_joint_ouGaussianDensityDeriv_mul_logRatio
    (μ : Measure E) [IsProbabilityMeasure μ] {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1)
    (hthird : Integrable (fun h : E ↦ ‖h‖ ^ 3) μ) :
    Integrable (fun p : E × E ↦
      ouGaussianDensityDeriv z p.2 p.1 * ouLogRatio μ z p.1) (volume.prod μ) := by
  have hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ :=
    integrable_norm_pow_of_le (f := fun h : E ↦ h) (by fun_prop)
      (show 2 ≤ 3 by norm_num) hthird
  obtain ⟨C, hC⟩ := exists_quadratic_bound_ouLogRatio μ hsecond hz0 hz1
  have hC0 : 0 ≤ C := by
    have h := (abs_nonneg (ouLogRatio μ z (0 : E))).trans (hC 0)
    simpa using h
  have hquad := integrable_joint_ouGaussianDensityDeriv_mul_quadratic
    μ hz0 hz1 hthird
  apply (hquad.norm.const_mul C).mono'
  · apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · unfold ouGaussianDensityDeriv ouGaussianDensity vectorGaussianDensity
      fun_prop
    · exact (measurable_ouLogRatio μ z).comp measurable_fst
  · filter_upwards with p
    calc
      ‖ouGaussianDensityDeriv z p.2 p.1 * ouLogRatio μ z p.1‖ =
          ‖ouGaussianDensityDeriv z p.2 p.1‖ * |ouLogRatio μ z p.1| := by
        simp only [norm_mul, Real.norm_eq_abs]
      _ ≤ ‖ouGaussianDensityDeriv z p.2 p.1‖ * (C * (1 + ‖p.1‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hC p.1) (norm_nonneg _)
      _ = C * ‖ouGaussianDensityDeriv z p.2 p.1 * (1 + ‖p.1‖ ^ 2)‖ := by
        simp only [norm_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0,
          abs_of_nonneg (show 0 ≤ 1 + ‖p.1‖ ^ 2 by positivity)]
        ring

/-- **Fixed-time NoncompactLimit output hypothesis.**  This is genuine output
integrability of `q'_z L_z`, obtained by projecting the proved joint integral;
it is not an interval-uniform majorant. -/
theorem integrable_noncompactLimit_output_of_thirdMoment
    (μ : Measure E) [IsProbabilityMeasure μ] {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1)
    (hthird : Integrable (fun h : E ↦ ‖h‖ ^ 3) μ) :
    Integrable (fun y : E ↦
      (∫ h : E, ouDensityTimeDeriv z h y ∂μ) * ouLogRatio μ z y) volume := by
  have hj := integrable_joint_ouGaussianDensityDeriv_mul_logRatio μ hz0 hz1 hthird
  have hp := hj.integral_prod_left
  simpa only [integral_mul_const, ouDensityTimeDeriv] using hp

/-- The full fixed-time product-rule integrand is integrable as well: the
second summand is the already known second-moment `q'_z` integrability. -/
theorem integrable_ouVolumeCrossEntropyDeriv_of_thirdMoment
    (μ : Measure E) [IsProbabilityMeasure μ] {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1)
    (hthird : Integrable (fun h : E ↦ ‖h‖ ^ 3) μ) :
    Integrable (ouVolumeCrossEntropyDeriv μ z) volume := by
  have hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ :=
    integrable_norm_pow_of_le (f := fun h : E ↦ h) (by fun_prop)
      (show 2 ≤ 3 by norm_num) hthird
  have hout := integrable_noncompactLimit_output_of_thirdMoment μ hz0 hz1 hthird
  have hD := integrable_ouVolumeTimeDeriv_volume μ hz0 hz1 hsecond
  apply (hout.add hD).congr
  filter_upwards with y
  rw [ouVolumeCrossEntropyDeriv_eq_timeDeriv_mul_add_one μ hz1]
  dsimp [ouVolumeTimeDeriv, ouDensityTimeDeriv]
  ring

/-- Under a third source moment, the actual noncompact weak identity is now
available at each interior time through the existing cutoff/DCT reduction. -/
theorem noncompactWeak_of_thirdMoment
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1)
    (hthird : Integrable (fun h : E ↦ ‖h‖ ^ 3) μ) :
    (2 * z) * (∫ y : E, ouVolumeTimeDeriv μ z y * ouLogRatio μ z y ∂volume) =
      z * ouConditionalSourceScoreSq μ s z := by
  apply integral_two_z_timeDeriv_mul_logRatio_eq_zMulConditional_of_integrable
    μ s hz0 hz1
  exact integrable_noncompactLimit_output_of_thirdMoment μ hz0 hz1 hthird

end
end GaussianZ.OUModel.Dissipation

#print axioms GaussianZ.OUModel.Dissipation.integrable_joint_ouGaussianDensityDeriv_mul_logRatio
#print axioms GaussianZ.OUModel.Dissipation.integrable_noncompactLimit_output_of_thirdMoment
#print axioms GaussianZ.OUModel.Dissipation.integrable_ouVolumeCrossEntropyDeriv_of_thirdMoment
#print axioms GaussianZ.OUModel.Dissipation.noncompactWeak_of_thirdMoment
