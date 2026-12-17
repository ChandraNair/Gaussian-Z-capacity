import GaussianZ.PhysicalConditionalSmoothing
import GaussianZ.OriginalInformation

/-!
# Standard Gaussian conditional smoothing

Finite-product Haar densities and output log-density integrability from actual
second moments.  No finiteness field of a code is used.
-/

namespace GaussianZ.PhysicalGaussianSmoothing

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real InformationTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace

open GaussianZ GaussianZ.ConditionalSmoothing GaussianZ.ConditionalInformation
open GaussianZ.OriginalInformation

/-- Transport of a density through a measurable equivalence. -/
theorem map_withDensity_equiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (e : A ≃ᵐ B) (μ : Measure A) (f : A → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, setLIntegral_map hs (hf.comp e.symm.measurable) e.measurable]
  apply setLIntegral_congr_fun_ae (e.measurable hs)
  exact ae_of_all _ fun x _ ↦ by
    simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]

/-- Product of the scalar unit-Gaussian densities on a finite coordinate space. -/
noncomputable def piStdGaussianDensity {n : ℕ} (x : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ i, gaussianPDF 0 1 (x i)

lemma measurable_piStdGaussianDensity {n : ℕ} : Measurable (@piStdGaussianDensity n) := by
  unfold piStdGaussianDensity
  fun_prop

/-- Exact finite-coordinate standard-Gaussian Haar density, including `n = 0`. -/
theorem pi_stdGaussian_eq_withDensity (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
      volume.withDensity (@piStdGaussianDensity n) := by
  induction n with
  | zero =>
      rw [Measure.pi_of_empty, Measure.volume_pi_eq_dirac, dirac_withDensity]
      simp [piStdGaussianDensity]
  | succ n ih =>
      let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      apply e.measurableEmbedding.map_injective
      dsimp only [e]
      rw [(measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) 0).map_eq]
      rw [map_withDensity_equiv, (volume_preserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ ℝ) 0).map_eq]
      nth_rewrite 1 [gaussianReal_of_var_ne_zero 0 one_ne_zero]
      rw [ih, prod_withDensity
        (measurable_gaussianPDF 0 1) measurable_piStdGaussianDensity]
      congr 1
      · funext z
        simp only [Function.comp_apply, piStdGaussianDensity,
          MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [Fin.prod_univ_succAbove _ 0]
        simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove]
      · exact measurable_piStdGaussianDensity

end
end GaussianZ.PhysicalGaussianSmoothing

namespace GaussianZ.PhysicalGaussianSmoothing

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real InformationTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace

open GaussianZ GaussianZ.ConditionalSmoothing GaussianZ.ConditionalInformation
open GaussianZ.OriginalInformation

/-- Standard Gaussian density on the inner-product block, transported from coordinates. -/
noncomputable def blockStdGaussianDensity {n : ℕ} (x : Block n) : ℝ≥0∞ :=
  piStdGaussianDensity ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm x)

lemma measurable_blockStdGaussianDensity {n : ℕ} :
    Measurable (@blockStdGaussianDensity n) :=
  measurable_piStdGaussianDensity.comp (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable

/-- Exact Haar-density representation of `stdGaussian (Block n)`. -/
theorem stdGaussian_block_eq_withDensity {n : ℕ} :
    stdGaussian (Block n) = volume.withDensity (@blockStdGaussianDensity n) := by
  let e : (Fin n → ℝ) ≃ᵐ Block n := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  calc
    stdGaussian (Block n) = (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map e :=
      map_pi_eq_stdGaussian.symm
    _ = (volume.withDensity (@piStdGaussianDensity n)).map e := by
      rw [pi_stdGaussian_eq_withDensity]
    _ = (volume.map e).withDensity (piStdGaussianDensity ∘ e.symm) :=
      map_withDensity_equiv e volume piStdGaussianDensity measurable_piStdGaussianDensity
    _ = volume.withDensity (@blockStdGaussianDensity n) := by
      have hvol : Measure.map e (volume : Measure (Fin n → ℝ)) = volume := by
        exact (PiLp.volume_preserving_toLp (Fin n)).map_eq
      rw [hvol]
      rfl

/-- Positivity of the coordinate density at every point, including `n = 0`. -/
lemma piStdGaussianDensity_pos {n : ℕ} (x : Fin n → ℝ) :
    0 < piStdGaussianDensity x := by
  unfold piStdGaussianDensity
  rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ (gaussianPDF_pos 0 one_ne_zero (x i)).ne'

lemma blockStdGaussianDensity_pos {n : ℕ} (x : Block n) :
    0 < blockStdGaussianDensity x :=
  piStdGaussianDensity_pos _

/-- Haar measure is also absolutely continuous with respect to the block Gaussian. -/
theorem volume_absolutelyContinuous_stdGaussian_block {n : ℕ} :
    (volume : Measure (Block n)) ≪ stdGaussian (Block n) := by
  rw [stdGaussian_block_eq_withDensity]
  exact withDensity_absolutelyContinuous' measurable_blockStdGaussianDensity.aemeasurable
    (ae_of_all _ fun x ↦ (blockStdGaussianDensity_pos x).ne')

/-- Pointwise logarithm of the finite-product density. -/
lemma log_piStdGaussianDensity {n : ℕ} (x : Fin n → ℝ) :
    Real.log (piStdGaussianDensity x).toReal =
      ∑ i, (-(1 / 2 : ℝ) * Real.log (2 * Real.pi) - (x i) ^ 2 / 2) := by
  rw [piStdGaussianDensity, ENNReal.toReal_prod]
  simp_rw [toReal_gaussianPDF]
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro i hi
    simpa using GaussianZ.log_gaussianPDFReal_channel 0 one_ne_zero (x i)
  · intro i hi
    exact (gaussianPDFReal_pos 0 1 (x i) one_ne_zero).ne'

/-- The noise log-density is integrable under the actual finite-coordinate Gaussian law. -/
theorem integrable_log_piStdGaussianDensity {n : ℕ} :
    Integrable (fun x ↦ Real.log (piStdGaussianDensity x).toReal)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  have hint : Integrable (fun x : Fin n → ℝ ↦
      ∑ i, (-(1 / 2 : ℝ) * Real.log (2 * Real.pi) - (x i) ^ 2 / 2))
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
    apply integrable_finset_sum
    intro i hi
    have hquad : Integrable (fun x : Fin n → ℝ ↦ (x i) ^ 2)
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
      simpa using integrable_comp_eval
        (μ := fun _ : Fin n ↦ gaussianReal 0 1) (i := i)
        (f := fun x : ℝ ↦ (x - 0) ^ 2)
        (GaussianZ.integrable_sub_self_sq_gaussianReal_channel 0 1)
    exact (integrable_const _).sub (hquad.div_const 2)
  apply Integrable.congr hint
  filter_upwards with x
  exact (log_piStdGaussianDensity x).symm

lemma integrable_norm_sq_stdGaussian {n : ℕ} :
    Integrable (fun x : Block n ↦ ‖x‖ ^ 2) (stdGaussian (Block n)) := by
  simpa using (IsGaussian.memLp_two_id.norm.integrable_sq (μ := stdGaussian (Block n)))

/-- Block form of noise log-density integrability. -/
theorem integrable_log_blockStdGaussianDensity {n : ℕ} :
    Integrable (fun x ↦ Real.log (blockStdGaussianDensity x).toReal)
      (stdGaussian (Block n)) := by
  let e : (Fin n → ℝ) ≃ᵐ Block n := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hiff := integrable_map_measure (μ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
    (f := e) (g := fun x ↦ Real.log (blockStdGaussianDensity x).toReal)
    ((Real.measurable_log.comp measurable_blockStdGaussianDensity.ennreal_toReal).stronglyMeasurable.aestronglyMeasurable)
    e.measurable.aemeasurable
  have hstd : Measure.map e (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
      stdGaussian (Block n) := by
    exact map_pi_eq_stdGaussian
  rw [hstd] at hiff
  apply hiff.mpr
  simpa only [Function.comp_def, blockStdGaussianDensity, e,
    MeasurableEquiv.symm_apply_apply] using
      (integrable_log_piStdGaussianDensity (n := n))

/-- The same quadratic log-density formula is integrable under any law with a
finite second moment. -/
lemma integrable_log_blockStdGaussianDensity_of_secondMoment {n : ℕ}
    (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hsecond : Integrable (fun x : Block n ↦ ‖x‖ ^ 2) ρ) :
    Integrable (fun x ↦ Real.log (blockStdGaussianDensity x).toReal) ρ := by
  let e : (Fin n → ℝ) ≃ᵐ Block n := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hcoord : Integrable (fun x : Block n ↦
      ∑ i, (-(1 / 2 : ℝ) * Real.log (2 * Real.pi) - ((e.symm x) i) ^ 2 / 2)) ρ := by
    apply integrable_finset_sum
    intro i hi
    have hiint : Integrable (fun x : Block n ↦ ((e.symm x) i) ^ 2) ρ := by
      apply Integrable.mono' (hsecond.const_mul 1)
      · fun_prop
      · filter_upwards with x
        have hnorm : ‖x‖ ^ 2 = ∑ j, ((e.symm x) j) ^ 2 := by
          exact EuclideanSpace.real_norm_sq_eq x
        have hle : ((e.symm x) i) ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [hnorm]
          exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (((e.symm x) j))) (Finset.mem_univ i)
        simpa only [one_mul, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg (((e.symm x) i)))] using hle
    exact (integrable_const _).sub (hiint.div_const 2)
  apply Integrable.congr hcoord
  filter_upwards with x
  rw [blockStdGaussianDensity, log_piStdGaussianDensity]

end
end GaussianZ.PhysicalGaussianSmoothing

namespace GaussianZ.PhysicalGaussianSmoothing

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real InformationTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace

open GaussianZ GaussianZ.ConditionalSmoothing GaussianZ.ConditionalInformation
open GaussianZ.OriginalInformation

lemma blockStdGaussianDensity_ne_top {n : ℕ} (x : Block n) :
    blockStdGaussianDensity x ≠ ∞ := by
  unfold blockStdGaussianDensity piStdGaussianDensity
  exact ENNReal.prod_ne_top fun i _ ↦ gaussianPDF_ne_top

/-- Finite KL against the standard block Gaussian and a finite second moment
make the output Haar log-density genuinely integrable. -/
theorem integrable_log_rnDeriv_of_klDiv_stdGaussian_ne_top {n : ℕ}
    (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hkl : InformationTheory.klDiv ρ (stdGaussian (Block n)) ≠ ∞)
    (hsecond : Integrable (fun x : Block n ↦ ‖x‖ ^ 2) ρ) :
    Integrable (fun y ↦ Real.log (ρ.rnDeriv volume y).toReal) ρ := by
  let γ : Measure (Block n) := stdGaussian (Block n)
  haveI : SigmaFinite γ := by dsimp only [γ]; infer_instance
  have hργ : ρ ≪ γ := (InformationTheory.klDiv_ne_top_iff.mp hkl).1
  have hllr : Integrable (llr ρ γ) ρ := (InformationTheory.klDiv_ne_top_iff.mp hkl).2
  have hγvol : γ ≪ (volume : Measure (Block n)) := by
    rw [show γ = stdGaussian (Block n) from rfl, stdGaussian_block_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hρvol : ρ ≪ (volume : Measure (Block n)) := hργ.trans hγvol
  have hchain : ρ.rnDeriv γ * γ.rnDeriv volume =ᵐ[ρ] ρ.rnDeriv volume :=
    hργ.ae_le (Measure.rnDeriv_mul_rnDeriv' hγvol)
  have hnoise_deriv : γ.rnDeriv volume =ᵐ[volume] @blockStdGaussianDensity n := by
    rw [show γ = stdGaussian (Block n) from rfl, stdGaussian_block_eq_withDensity]
    exact Measure.rnDeriv_withDensity _ measurable_blockStdGaussianDensity
  have hnoise_derivρ : γ.rnDeriv volume =ᵐ[ρ] @blockStdGaussianDensity n :=
    hρvol.ae_le hnoise_deriv
  have hlogγ : Integrable (fun y ↦ Real.log (blockStdGaussianDensity y).toReal) ρ :=
    integrable_log_blockStdGaussianDensity_of_secondMoment ρ hsecond
  apply Integrable.congr (hllr.add hlogγ)
  filter_upwards [hchain, Measure.rnDeriv_pos hργ,
    hργ.ae_le (Measure.rnDeriv_ne_top ρ γ), hnoise_derivρ] with y hchain hpos htop hnoise
  have hfirst : (ρ.rnDeriv γ y).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hpos.ne', htop⟩
  have hsecond' : (blockStdGaussianDensity y).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨
      (blockStdGaussianDensity_pos y).ne', blockStdGaussianDensity_ne_top y⟩
  change llr ρ γ y + Real.log (blockStdGaussianDensity y).toReal =
    Real.log (ρ.rnDeriv volume y).toReal
  rw [← hchain]
  simp only [Pi.mul_apply, llr, hnoise, ENNReal.toReal_mul]
  exact (Real.log_mul hfirst hsecond').symm

end
end GaussianZ.PhysicalGaussianSmoothing

namespace GaussianZ.PhysicalGaussianSmoothing

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real InformationTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace

open GaussianZ GaussianZ.ConditionalSmoothing GaussianZ.ConditionalInformation
open GaussianZ.OriginalInformation GaussianZ.RegularChannel

lemma integrable_of_integrable_div_two {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (h : Integrable (fun ω ↦ f ω / 2) μ) :
    Integrable f μ := by
  apply Integrable.congr (h.mul_const 2)
  filter_upwards with ω
  ring

/-- Actual joint law of an arbitrary shift and standard block noise, as a
composition-product with the Gaussian-shift kernel. -/
lemma additiveJoint_stdGaussian_eq_compProd {n : ℕ}
    (μ : Measure (Block n)) [IsProbabilityMeasure μ]
    (f : Block n → Block n) (hf : Measurable f) :
    additiveJoint μ (stdGaussian (Block n)) f hf = μ ⊗ₘ shiftedAWGNKernel f hf := by
  exact map_sender_output_prod μ (stdGaussian (Block n))
    (fun p ↦ f p.1 + p.2) ((hf.comp measurable_fst).add measurable_snd)

/-- Output marginal of an actual shifted standard-Gaussian experiment. -/
lemma additiveJoint_stdGaussian_snd {n : ℕ}
    (μ : Measure (Block n)) [IsProbabilityMeasure μ]
    (f : Block n → Block n) (hf : Measurable f) :
    (additiveJoint μ (stdGaussian (Block n)) f hf).snd =
      (μ.prod (stdGaussian (Block n))).map (fun p ↦ f p.1 + p.2) := by
  rw [Measure.snd, additiveJoint, Measure.map_map measurable_snd
    (additiveShear f hf).measurable]
  rfl

/-- The output of a shifted standard-Gaussian channel has finite second moment
whenever its input has the required half-second-moment integrability. -/
theorem integrable_norm_sq_additiveJoint_stdGaussian_snd {n : ℕ}
    (μ : Measure (Block n)) [IsProbabilityMeasure μ]
    (f : Block n → Block n) (hf : Measurable f)
    (hmoment : Integrable (fun x ↦ ‖f x‖ ^ 2 / 2) μ) :
    Integrable (fun y : Block n ↦ ‖y‖ ^ 2)
      (additiveJoint μ (stdGaussian (Block n)) f hf).snd := by
  rw [additiveJoint_stdGaussian_snd μ f hf]
  have hmoment_full : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
    integrable_of_integrable_div_two μ _ hmoment
  have hout_half : Integrable (fun p : Block n × Block n ↦ ‖f p.1 + p.2‖ ^ 2 / 2)
      (μ.prod (stdGaussian (Block n))) := by
    simpa only [one_smul] using
      (integrable_add_smul_norm_sq_div_two (μ.prod (stdGaussian (Block n))) 1
        (fun p ↦ f p.1) (fun p ↦ p.2) (hf.comp measurable_fst) measurable_snd
        (hmoment_full.comp_fst (stdGaussian (Block n)))
        (integrable_norm_sq_stdGaussian.comp_snd μ))
  have hout_full : Integrable (fun p : Block n × Block n ↦ ‖f p.1 + p.2‖ ^ 2)
      (μ.prod (stdGaussian (Block n))) :=
    integrable_of_integrable_div_two _ _ hout_half
  exact (integrable_map_measure (μ := μ.prod (stdGaussian (Block n)))
    (f := fun p ↦ f p.1 + p.2) (g := fun y : Block n ↦ ‖y‖ ^ 2)
    (by fun_prop) ((hf.comp measurable_fst).add measurable_snd).aemeasurable).mpr hout_full

/-- Complete output-log premise from a fiber's actual half-second moment. -/
theorem integrable_log_additiveJoint_stdGaussian_snd {n : ℕ}
    (μ : Measure (Block n)) [IsProbabilityMeasure μ]
    (f : Block n → Block n) (hf : Measurable f)
    (hmoment : Integrable (fun x ↦ ‖f x‖ ^ 2 / 2) μ) :
    Integrable
      (fun y ↦ Real.log (((additiveJoint μ (stdGaussian (Block n)) f hf).snd.rnDeriv
        volume y).toReal))
      (additiveJoint μ (stdGaussian (Block n)) f hf).snd := by
  have hkl : InformationTheory.klDiv
      (additiveJoint μ (stdGaussian (Block n)) f hf).snd (stdGaussian (Block n)) ≠ ∞ := by
    rw [additiveJoint_stdGaussian_eq_compProd μ f hf]
    exact (GaussianZ.InformationFiniteness.klDiv_mi_ne_top_of_reference_ne_top μ
      (shiftedAWGNKernel f hf) (stdGaussian (Block n))
      (klDiv_compProd_shiftedAWGN_ne_top μ f hf hmoment)).2
  exact integrable_log_rnDeriv_of_klDiv_stdGaussian_ne_top _ hkl
    (integrable_norm_sq_additiveJoint_stdGaussian_snd μ f hf hmoment)

end
end GaussianZ.PhysicalGaussianSmoothing

namespace GaussianZ.PhysicalGaussianSmoothing

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real InformationTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace

open GaussianZ GaussianZ.ConditionalSmoothing GaussianZ.ConditionalInformation
open GaussianZ.OriginalInformation GaussianZ.RegularChannel

/-- Conditional standard-Gaussian smoothing with every density and output-log
premise derived from one genuine joint second moment.  The regular-kernel
integrability conclusion is necessarily almost everywhere. -/
theorem condMutualInformation_additiveJoint_stdGaussian_eq_lintegral {n : ℕ}
    (ρ : Measure (Block n × Block n)) [IsProbabilityMeasure ρ] (a : ℝ)
    (hmoment : Integrable (fun p : Block n × Block n ↦ ‖a • p.2 + p.1‖ ^ 2 / 2) ρ) :
    let γ : Measure (Block n) := stdGaussian (Block n)
    let f : Block n → Block n → Block n := fun x u ↦ a • u + x
    let J : Kernel (Block n) (Block n × Block n) := conditionalAdditiveKernel
      (condDistrib Prod.snd Prod.fst ρ) γ f (by fun_prop)
    condMutualInformation (ρ.map Prod.fst) J = ∫⁻ x,
      ENNReal.ofReal (differentialEntropy (J x).snd volume - differentialEntropy γ volume)
      ∂(ρ.map Prod.fst) := by
  dsimp only
  let γ : Measure (Block n) := stdGaussian (Block n)
  let f : Block n → Block n → Block n := fun x u ↦ a • u + x
  let κ : Kernel (Block n) (Block n) := condDistrib Prod.snd Prod.fst ρ
  let hf : Measurable (Function.uncurry f) := by fun_prop
  let J : Kernel (Block n) (Block n × Block n) := conditionalAdditiveKernel κ γ f hf
  have hmoment_id : Integrable (fun p : Block n × Block n ↦ ‖a • p.2 + p.1‖ ^ 2 / 2)
      (ρ.map fun p ↦ (p.1, p.2)) := by simpa using hmoment
  have hmcond := hmoment_id.condDistrib_ae_map
    (X := Prod.fst) (Y := Prod.snd) measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hlogout : ∀ᵐ x ∂(ρ.map Prod.fst), Integrable
      (fun y ↦ Real.log (((J x).snd.rnDeriv volume y).toReal)) (J x).snd := by
    filter_upwards [hmcond] with x hx
    have hx' : Integrable (fun u : Block n ↦ ‖f x u‖ ^ 2 / 2) (κ x) := by
      simpa only [f, κ] using hx
    rw [show J x = additiveJoint (κ x) γ (f x) (hf.comp measurable_prodMk_left) from
      conditionalAdditiveKernel_apply κ γ f hf x]
    exact integrable_log_additiveJoint_stdGaussian_snd (κ x) (f x)
      (hf.comp measurable_prodMk_left) hx'
  apply condMutualInformation_additiveJoint_eq_lintegral_of_ae volume
    (ρ.map Prod.fst) J κ γ f (fun x ↦ hf.comp measurable_prodMk_left)
    (ae_of_all _ fun x ↦ conditionalAdditiveKernel_apply κ γ f hf x)
    (@blockStdGaussianDensity n) measurable_blockStdGaussianDensity
    (by exact stdGaussian_block_eq_withDensity)
    (by exact volume_absolutelyContinuous_stdGaussian_block)
    (by exact integrable_log_blockStdGaussianDensity)
    hlogout

end
end GaussianZ.PhysicalGaussianSmoothing

namespace GaussianZ.PhysicalGaussianSmoothing

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real InformationTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace

open GaussianZ GaussianZ.FiniteCode GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.RegularChannel GaussianZ.ConditionalInformation GaussianZ.ConditionalSmoothing

/-- The original receiver-2 conditional information identity, with the standard
Gaussian Haar package and every output-fiber logarithm proved from the raw
codeword second moments.  Only the physically correct a.e. fiber assertion is
used. -/
theorem physical_cmi₂_eq_lintegral_entropy_of_raw {n : ℕ}
    (C : FiniteTwoUserBlockCode n) {a : ℝ} (P : GaussianZPhysicalCode C a) :
    let ρ : Measure (Block n × Block n) := C.law.map fun ω ↦ (C.X₂ ω, C.X₁ ω)
    let f : Block n → Block n → Block n := fun x u ↦ a • u + x
    let J : Kernel (Block n) (Block n × Block n) := conditionalAdditiveKernel
      (condDistrib Prod.snd Prod.fst ρ) (stdGaussian (Block n)) f (by fun_prop)
    cmi C.law C.X₂ C.X₁ C.Y₂ = ∫⁻ x,
      ENNReal.ofReal (differentialEntropy (J x).snd volume -
        differentialEntropy (stdGaussian (Block n)) volume) ∂(C.law.map C.X₂) := by
  dsimp only
  let ρ : Measure (Block n × Block n) := C.law.map fun ω ↦ (C.X₂ ω, C.X₁ ω)
  let f : Block n → Block n → Block n := fun x u ↦ a • u + x
  let hf : Measurable (Function.uncurry f) := by fun_prop
  let J : Kernel (Block n) (Block n × Block n) := conditionalAdditiveKernel
    (condDistrib Prod.snd Prod.fst ρ) (stdGaussian (Block n)) f hf
  have hmraw : Integrable (fun ω ↦ ‖a • C.X₁ ω + C.X₂ ω‖ ^ 2 / 2) C.law :=
    OriginalInformation.integrable_add_smul_norm_sq_div_two C.law a C.X₁ C.X₂
      C.X₁_measurable C.X₂_measurable C.integrable_X₁ C.integrable_X₂
  have hmoment : Integrable (fun p : Block n × Block n ↦ ‖a • p.2 + p.1‖ ^ 2 / 2) ρ := by
    have hiff := integrable_map_measure (μ := C.law)
      (f := fun ω ↦ (C.X₂ ω, C.X₁ ω))
      (g := fun p : Block n × Block n ↦ ‖a • p.2 + p.1‖ ^ 2 / 2)
      (by fun_prop) (C.X₂_measurable.prodMk C.X₁_measurable).aemeasurable
    apply hiff.mpr
    simpa only [Function.comp_def, f] using hmraw
  have hsmooth := condMutualInformation_additiveJoint_stdGaussian_eq_lintegral ρ a hmoment
  have hcmi := PhysicalCoding.physical_cmi₂_eq_condMutualInformation_additive C P
  rw [P.noise₂_law] at hcmi
  rw [hcmi]
  have hfst : ρ.map Prod.fst = C.law.map C.X₂ := by
    dsimp only [ρ]
    rw [Measure.map_map measurable_fst (C.X₂_measurable.prodMk C.X₁_measurable)]
    rfl
  rw [← hfst]
  exact hsmooth

/-- Density normalization is also explicit in the zero-dimensional block. -/
@[simp] lemma blockStdGaussianDensity_zero (x : Block 0) :
    blockStdGaussianDensity x = 1 := by
  simp [blockStdGaussianDensity, piStdGaussianDensity]

/-- The zero-block identity is independent of all the preceding density and
integrability arguments. -/
theorem physical_cmi₂_zero_block_regression {C : FiniteTwoUserBlockCode 0} {a : ℝ}
    (P : GaussianZPhysicalCode C a) : cmi C.law C.X₂ C.X₁ C.Y₂ = 0 :=
  PhysicalCoding.physical_cmi₂_zero_block P

end
end GaussianZ.PhysicalGaussianSmoothing
