import GaussianZ.Analysis.OUDataProcessing
import GaussianZ.Analysis.OUFiniteFisher
import GaussianZ.Analysis.FiniteFisherMoments
import GaussianZ.ReceiverTwoAWGN

/-!
# OU small-noise endpoint from an exact Gaussian channel bound

This file proves the averaged Gaussian-fiber bound for the actual OU channel.
The Gaussian calculation is transported from the project's exact product
formula; no new entropy or KL axiom is introduced.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators

open GaussianZ.RegularChannel GaussianZ.ReceiverTwoAWGN

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Sum coordinates in an orthonormal basis, as a measurable equivalence. -/
noncomputable def coordinateSumEquiv (b : OrthonormalBasis ι ℝ E) : (ι → ℝ) ≃ᵐ E :=
  (MeasurableEquiv.toLp 2 (ι → ℝ)).trans b.repr.symm.toMeasurableEquiv

lemma coordinateSumEquiv_apply (b : OrthonormalBasis ι ℝ E) (x : ι → ℝ) :
    coordinateSumEquiv b x = ∑ i, x i • b i := by
  change b.repr.symm (WithLp.toLp 2 x) = _
  exact b.equiv_apply_euclideanSpace (WithLp.toLp 2 x)

lemma map_coordinateSumEquiv_stdGaussian (b : OrthonormalBasis ι ℝ E) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (coordinateSumEquiv b) =
      stdGaussian E := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  congr 1
  funext x
  exact coordinateSumEquiv_apply b x

/-- Pointwise scalar multiplication on finite coordinates. -/
noncomputable def coordinateMulEquiv (c : ℝ) (hc : c ≠ 0) : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
  (Homeomorph.piCongrRight fun _ : ι ↦ Homeomorph.mulLeft₀ c hc).toMeasurableEquiv

lemma coordinateMulEquiv_apply (c : ℝ) (hc : c ≠ 0) (x : ι → ℝ) (i : ι) :
    coordinateMulEquiv c hc x i = c * x i := rfl

lemma coordinateMulEquiv_coe (c : ℝ) (hc : c ≠ 0) :
    (coordinateMulEquiv (ι := ι) c hc : (ι → ℝ) → (ι → ℝ)) = fun x i ↦ c * x i := rfl

/-- Exact isotropic Gaussian/reference KL in any finite-dimensional real
inner-product space. -/
theorem klDiv_vectorGaussianMeasure_stdGaussian {v : ℝ≥0} (hv : v ≠ 0) (m : E) :
    klDiv (vectorGaussianMeasure v m) (stdGaussian E) =
      ENNReal.ofReal ((‖m‖ ^ 2 + (Module.finrank ℝ E : ℝ) *
        ((v : ℝ) - 1 - Real.log (v : ℝ))) / 2) := by
  let b := stdOrthonormalBasis ℝ E
  let c : ℝ := Real.sqrt (v : ℝ)
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hc : 0 < c := Real.sqrt_pos.mpr hvpos
  have hc0 : c ≠ 0 := hc.ne'
  have hc2 : c ^ 2 = (v : ℝ) := Real.sq_sqrt hvpos.le
  let x : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ inner ℝ (b i) m / c
  let ec : (Fin (Module.finrank ℝ E) → ℝ) ≃ᵐ (Fin (Module.finrank ℝ E) → ℝ) :=
    coordinateMulEquiv c hc0
  let eb := coordinateSumEquiv b
  let e := ec.trans eb
  have hvi : (v⁻¹ : ℝ≥0) ≠ 0 := inv_ne_zero hv
  have hbase := klDiv_pi_gaussianReal_mean_shift_variance x hvi
  have hvar : (c ^ 2).toNNReal * v⁻¹ = 1 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg c), NNReal.coe_one]
    change c ^ 2 * ((v⁻¹ : ℝ≥0) : ℝ) = 1
    rw [show ((v⁻¹ : ℝ≥0) : ℝ) = (v : ℝ)⁻¹ by rfl, hc2]
    field_simp
  have hvar' : (c ^ 2).toNNReal * 1 = v := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg c), NNReal.coe_one]
    simpa only [mul_one] using hc2
  have hA : (Measure.pi fun i ↦ gaussianReal (x i) 1).map ec =
      Measure.pi fun i ↦ gaussianReal (inner ℝ (b i) m) v := by
    rw [show (ec : (Fin (Module.finrank ℝ E) → ℝ) →
      (Fin (Module.finrank ℝ E) → ℝ)) = fun r i ↦ c * r i from
        coordinateMulEquiv_coe c hc0]
    rw [Measure.pi_map_pi (fun i ↦ (measurable_const_mul c).aemeasurable)]
    congr 1
    funext i
    rw [gaussianReal_map_const_mul]
    rw [← Real.toNNReal_of_nonneg (sq_nonneg c), hvar']
    congr 1
    dsimp [x]
    field_simp
  have hB : (Measure.pi fun _ : Fin (Module.finrank ℝ E) ↦
      gaussianReal 0 (v⁻¹ : ℝ≥0)).map ec =
      Measure.pi fun _ : Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1 := by
    rw [show (ec : (Fin (Module.finrank ℝ E) → ℝ) →
      (Fin (Module.finrank ℝ E) → ℝ)) = fun r i ↦ c * r i from
        coordinateMulEquiv_coe c hc0]
    rw [Measure.pi_map_pi (fun i ↦ (measurable_const_mul c).aemeasurable)]
    congr 1
    funext i
    rw [gaussianReal_map_const_mul]
    rw [← Real.toNNReal_of_nonneg (sq_nonneg c), hvar]
    simp
  have hstd : (Measure.pi fun _ : Fin (Module.finrank ℝ E) ↦
      gaussianReal 0 1).map eb = stdGaussian E := map_coordinateSumEquiv_stdGaussian b
  have hprod : (Measure.pi fun i ↦ gaussianReal (inner ℝ (b i) m) v) =
      (Measure.pi fun _ : Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1).map
        (fun r i ↦ c * r i + inner ℝ (b i) m) := by
    symm
    calc
      (Measure.pi fun _ : Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1).map
          (fun r i ↦ c * r i + inner ℝ (b i) m) =
          Measure.pi fun i ↦ (gaussianReal 0 1).map
            (fun y : ℝ ↦ c * y + inner ℝ (b i) m) := by
        simpa only using (Measure.pi_map_pi
          (μ := fun _ : Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1)
          (f := fun i (y : ℝ) ↦ c * y + inner ℝ (b i) m)
          (fun i ↦ by fun_prop))
      _ = Measure.pi fun i ↦ gaussianReal (inner ℝ (b i) m) v := by
        congr 1
        funext i
        rw [show (fun y : ℝ ↦ c * y + inner ℝ (b i) m) =
          (fun y ↦ inner ℝ (b i) m + y) ∘ (fun y ↦ c * y) by
            funext y; simp only [Function.comp_apply]; ring]
        rw [← Measure.map_map (by fun_prop) (by fun_prop),
          gaussianReal_map_const_mul, gaussianReal_map_const_add]
        rw [← Real.toNNReal_of_nonneg (sq_nonneg c), hvar']
        simp
  have hm : (Measure.pi fun i ↦ gaussianReal (inner ℝ (b i) m) v).map eb =
      vectorGaussianMeasure v m := by
    rw [hprod, Measure.map_map (by fun_prop) (by fun_prop)]
    calc
      (Measure.map (⇑eb ∘ fun r i ↦ c * r i + inner ℝ (b i) m)
          (Measure.pi fun _ : Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1)) =
          (stdGaussian E).map (fun g ↦ c • g + m) := by
        rw [← hstd, Measure.map_map (by fun_prop) (by fun_prop)]
        congr 1
        funext r
        change coordinateSumEquiv b (fun i ↦ c * r i + inner ℝ (b i) m) =
          c • coordinateSumEquiv b r + m
        rw [coordinateSumEquiv_apply, coordinateSumEquiv_apply]
        simp only [add_smul, smul_smul, Finset.smul_sum]
        rw [Finset.sum_add_distrib]
        have hmrepr : (∑ i, inner ℝ (b i) m • b i) = m := by
          simpa only [OrthonormalBasis.repr_apply_apply, real_inner_comm] using b.sum_repr m
        rw [hmrepr]
      _ = vectorGaussianMeasure v m := (vectorGaussianMeasure_eq_map_stdGaussian hv m).symm
  have hvect : (Measure.pi fun i ↦ gaussianReal (x i) 1).map e =
      vectorGaussianMeasure v m := by
    change (Measure.pi fun i ↦ gaussianReal (x i) 1).map (eb ∘ ec) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), hA, hm]
  have href : (Measure.pi fun _ : Fin (Module.finrank ℝ E) ↦
      gaussianReal 0 (v⁻¹ : ℝ≥0)).map e = stdGaussian E := by
    change (Measure.pi fun _ : Fin (Module.finrank ℝ E) ↦
      gaussianReal 0 (v⁻¹ : ℝ≥0)).map (eb ∘ ec) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), hB, hstd]
  rw [← hvect, ← href, GaussianZ.WeightedInformation.klDiv_map_measurableEquiv,
    hbase]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · congr 1
    have hrealv : ((v⁻¹ : ℝ≥0) : ℝ) = (v : ℝ)⁻¹ := rfl
    have hxc (i : Fin (Module.finrank ℝ E)) : x i ^ 2 / (2 * (v : ℝ)⁻¹) =
        (inner ℝ (b i) m) ^ 2 / 2 := by
      dsimp [x, c]
      field_simp [ne_of_gt hvpos, ne_of_gt hc]
      nlinarith [hc2]
    have hcoord (i : Fin (Module.finrank ℝ E)) : coordinateDeficit (x i) v⁻¹ =
        (inner ℝ (b i) m) ^ 2 / 2 +
          (((v : ℝ) - 1 - Real.log (v : ℝ)) / 2) := by
      rw [coordinateDeficit, hrealv, Real.log_inv]
      rw [show (1 + x i ^ 2) / (2 * (v : ℝ)⁻¹) =
        1 / (2 * (v : ℝ)⁻¹) + x i ^ 2 / (2 * (v : ℝ)⁻¹) by ring, hxc]
      field_simp [ne_of_gt hvpos]
      ring
    simp_rw [hcoord]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_div, b.sum_sq_inner_right]
    ring
  · intro i hi
    exact coordinateDeficit_nonneg (x i) hvi

/-- Every nondegenerate explicit vector Gaussian is absolutely continuous
with respect to the standard Gaussian. -/
lemma vectorGaussianMeasure_absolutelyContinuous_stdGaussian {v : ℝ≥0}
    (hv : v ≠ 0) (m : E) : vectorGaussianMeasure v m ≪ stdGaussian E := by
  rw [stdGaussian_eq_vectorGaussianMeasure]
  unfold vectorGaussianMeasure
  exact (withDensity_absolutelyContinuous _ _).trans
    (withDensity_absolutelyContinuous'
      (measurable_vectorGaussianDensity 1 0).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr
        (vectorGaussianDensity_pos one_ne_zero 0 x)).ne'))

/-- The actual conditional Gaussian channel in the OU coupling. -/
noncomputable def ouChannelKernel (z : ℝ) : Kernel E E :=
  memorylessKernel (stdGaussian E) (ouMap z) (measurable_ouMap z)

instance ouChannelKernel_isMarkov (z : ℝ) : IsMarkovKernel (ouChannelKernel (E := E) z) := by
  rw [ouChannelKernel]
  infer_instance

instance ouChannelKernel_isFinite (z : ℝ) : IsFiniteKernel (ouChannelKernel (E := E) z) := by
  rw [ouChannelKernel]
  infer_instance

lemma ouChannelKernel_apply {z : ℝ} (hz1 : z < 1) (h : E) :
    ouChannelKernel z h = vectorGaussianMeasure (ouNoiseVariance z) (Real.sqrt z • h) := by
  letI : NeZero (ouNoiseVariance z) := ⟨ouNoiseVariance_ne_zero hz1⟩
  rw [ouChannelKernel, memorylessKernel_apply_measure]
  change (stdGaussian E).map (fun g ↦ Real.sqrt z • h + Real.sqrt (1 - z) • g) = _
  rw [← ouNoiseVariance_coe hz1.le]
  exact map_affine_stdGaussian_vector (Real.sqrt z) (ouNoiseVariance z) h

lemma snd_compProd_ouChannelKernel (μ : Measure E) [IsProbabilityMeasure μ] (z : ℝ) :
    (μ ⊗ₘ ouChannelKernel z).snd = ouLaw μ z := by
  have hj := map_sender_output_prod μ (stdGaussian E) (ouMap z) (measurable_ouMap z)
  have hs := congrArg (fun ρ : Measure (E × E) ↦ ρ.map Prod.snd) hj
  rw [Measure.map_map measurable_snd (measurable_fst.prodMk (measurable_ouMap z))] at hs
  change ouLaw μ z = (μ ⊗ₘ ouChannelKernel z).snd at hs
  exact hs.symm

/-- Exact joint-reference divergence of the OU input/output law, written as an
integrated `ofReal` bound. -/
theorem klDiv_compProd_ouChannelKernel (μ : Measure E) [IsProbabilityMeasure μ]
    (hH2 : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    klDiv (μ ⊗ₘ ouChannelKernel z) (μ.prod (stdGaussian E)) =
      ENNReal.ofReal ((z * (∫ h : E, ‖h‖ ^ 2 ∂μ) +
        (Module.finrank ℝ E : ℝ) * (-z - Real.log (1 - z))) / 2) := by
  letI : NeZero (ouNoiseVariance z) := ⟨ouNoiseVariance_ne_zero hz1⟩
  have hvpos : (0 : ℝ) < ouNoiseVariance z := by
    exact_mod_cast (pos_iff_ne_zero.mpr (ouNoiseVariance_ne_zero hz1))
  have hvar : 0 ≤ (ouNoiseVariance z : ℝ) - 1 - Real.log (ouNoiseVariance z : ℝ) :=
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos hvpos)
  have hfiber (h : E) : ouChannelKernel z h ≪ stdGaussian E := by
    rw [ouChannelKernel_apply hz1]
    exact vectorGaussianMeasure_absolutelyContinuous_stdGaussian
      (ouNoiseVariance_ne_zero hz1) _
  have hac : μ ⊗ₘ ouChannelKernel z ≪
      μ ⊗ₘ Kernel.const E (stdGaussian E) :=
    Measure.absolutelyContinuous_compProd_right_iff.2 (ae_of_all μ hfiber)
  rw [← Measure.compProd_const]
  rw [GaussianZ.RD.klDiv_compProd_right_eq_lintegral μ (ouChannelKernel z)
    (Kernel.const E (stdGaussian E)) hac]
  have hpoint (h : E) : klDiv (ouChannelKernel z h) (stdGaussian E) =
      ENNReal.ofReal ((z * ‖h‖ ^ 2 + (Module.finrank ℝ E : ℝ) *
        (-z - Real.log (1 - z))) / 2) := by
    rw [ouChannelKernel_apply hz1,
      klDiv_vectorGaussianMeasure_stdGaussian (ouNoiseVariance_ne_zero hz1)]
    congr 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hz0, ouNoiseVariance_coe hz1.le]
    ring
  simp only [Kernel.const_apply]
  simp_rw [hpoint]
  let C : ℝ := (Module.finrank ℝ E : ℝ) * (-z - Real.log (1 - z))
  have hC : C = (Module.finrank ℝ E : ℝ) *
      ((ouNoiseVariance z : ℝ) - 1 - Real.log (ouNoiseVariance z : ℝ)) := by
    dsimp [C]
    rw [ouNoiseVariance_coe hz1.le]
    ring
  have hCv : 0 ≤ C := by rw [hC]; positivity
  let f : E → ℝ := fun h ↦ (z * ‖h‖ ^ 2 + C) / 2
  have hfint : Integrable f μ := ((hH2.const_mul z).add (integrable_const C)).div_const 2
  have hfnonneg : 0 ≤ᵐ[μ] f := ae_of_all μ fun h ↦ by
    dsimp [f]
    positivity
  change (∫⁻ h, ENNReal.ofReal (f h) ∂μ) = ENNReal.ofReal ((z *
    (∫ h : E, ‖h‖ ^ 2 ∂μ) + C) / 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hfint hfnonneg]
  congr 1
  dsimp [f]
  rw [integral_div, integral_add (hH2.const_mul z) (integrable_const C),
    integral_const_mul, integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- **Small-noise endpoint bound for the actual OU deficit.** Only the finite
source second moment is assumed. -/
theorem two_mul_ouDeficit_le_smallNoise (μ : Measure E) [IsProbabilityMeasure μ]
    (hH2 : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    2 * ouDeficit μ z ≤ z * (∫ h : E, ‖h‖ ^ 2 ∂μ) +
      (Module.finrank ℝ E : ℝ) * (-z - Real.log (1 - z)) := by
  have hjoint := klDiv_compProd_ouChannelKernel μ hH2 hz0 hz1
  have hdpi := klDiv_map_le (μ ⊗ₘ ouChannelKernel z) (μ.prod (stdGaussian E)) measurable_snd
  change klDiv (μ ⊗ₘ ouChannelKernel z).snd
    ((μ.prod (stdGaussian E)).map Prod.snd) ≤ _ at hdpi
  rw [snd_compProd_ouChannelKernel μ z] at hdpi
  have href : (μ.prod (stdGaussian E)).map Prod.snd = stdGaussian E := by
    simpa only [measure_univ, one_smul] using
      (Measure.map_snd_prod (μ := μ) (ν := stdGaussian E))
  rw [href] at hdpi
  rw [hjoint] at hdpi
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdpi
  have hvpos : 0 < 1 - z := sub_pos.mpr hz1
  have hvar : 0 ≤ -z - Real.log (1 - z) := by
    have hl := Real.log_le_sub_one_of_pos hvpos
    linarith
  have hM : 0 ≤ ∫ h : E, ‖h‖ ^ 2 ∂μ :=
    integral_nonneg fun h ↦ sq_nonneg ‖h‖
  have hbound : 0 ≤ (z * (∫ h : E, ‖h‖ ^ 2 ∂μ) +
      (Module.finrank ℝ E : ℝ) * (-z - Real.log (1 - z))) / 2 := by positivity
  rw [ENNReal.toReal_ofReal hbound] at hreal
  change 2 * (klDiv (ouLaw μ z) (stdGaussian E)).toReal ≤ _
  linarith

/-- The OU deficit tends to zero from the right. The bound is available
eventually on `0 ≤ z < 1`; the value at zero is separately the genuine
`ouDeficit_zero` theorem from the public OU model. -/
theorem tendsto_ouDeficit_zero_right (μ : Measure E) [IsProbabilityMeasure μ]
    (hH2 : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) :
    Tendsto (ouDeficit μ) (𝓝[≥] 0) (𝓝 0) := by
  let M : ℝ := ∫ h : E, ‖h‖ ^ 2 ∂μ
  let d : ℝ := Module.finrank ℝ E
  let B : ℝ → ℝ := fun z ↦ (z * M + d * (-z - Real.log (1 - z))) / 2
  have hcont : ContinuousAt B 0 := by
    dsimp only [B]
    fun_prop (disch := norm_num)
  have hBzero : B 0 = 0 := by simp [B]
  have hB : Tendsto B (𝓝[≥] 0) (𝓝 0) := by
    have ht : Tendsto B (𝓝 0) (𝓝 0) := by simpa only [hBzero] using hcont.tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  apply squeeze_zero' (g := B)
  · exact Eventually.of_forall fun z ↦ ENNReal.toReal_nonneg
  · have h1 : ∀ᶠ z : ℝ in 𝓝 (0 : ℝ), z < 1 := eventually_lt_nhds (by norm_num)
    filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds : 𝓝[≥] (0 : ℝ) ≤ 𝓝 0) h1]
      with z hz0 hz1
    have h := two_mul_ouDeficit_le_smallNoise μ hH2 hz0 hz1
    dsimp [B, M, d]
    change ouDeficit μ z ≤ _
    linarith
  · exact hB

/-- Finite original relative Fisher information supplies the second moment for
small-noise entropy convergence; no separate moment or MGF premise is added. -/
theorem tendsto_ouDeficit_zero_right_smoothFiniteRelativeFisher
    (μ : Measure E) [IsProbabilityMeasure μ]
    (h : SmoothFiniteRelativeFisherSetting μ) :
    Tendsto (ouDeficit μ) (𝓝[≥] 0) (𝓝 0) :=
  tendsto_ouDeficit_zero_right μ
    (integrable_norm_sq_of_smoothFiniteRelativeFisherSetting μ h)

end
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.klDiv_vectorGaussianMeasure_stdGaussian
#print axioms GaussianZ.OUModel.vectorGaussianMeasure_absolutelyContinuous_stdGaussian
#print axioms GaussianZ.OUModel.klDiv_compProd_ouChannelKernel
#print axioms GaussianZ.OUModel.two_mul_ouDeficit_le_smallNoise
