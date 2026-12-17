import GaussianZ.Analysis.FiniteFisherHighDimension

/-!
# Rank-one Fisher endpoint through a Gaussian product lift

Adding an independent real standard Gaussian produces a `WithLp 2` product
of rank two.  Its relative score is the original score in the first coordinate
and zero in the second.  The product KL chain rule returns the original law.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "F" => WithLp 2 (E × ℝ)

/-- Product density on the Euclidean `WithLp` product. -/
def productDensityWithRealGaussian (p : E → ℝ) (X : F) : ℝ :=
  p X.fst * vectorGaussianDensity 1 0 X.snd

lemma productDensityWithRealGaussian_pos {p : E → ℝ}
    (hp : ∀ x, 0 < p x) (X : F) : 0 < productDensityWithRealGaussian p X :=
  mul_pos (hp X.fst) (vectorGaussianDensity_pos one_ne_zero 0 X.snd)

lemma productDensityWithRealGaussian_contDiff {p : E → ℝ}
    (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (productDensityWithRealGaussian p) := by
  exact (hp.comp (WithLp.fstL 2 ℝ E ℝ).contDiff).mul
    ((contDiff_vectorGaussianDensity (E := ℝ) 1 0).comp
      (WithLp.sndL 2 ℝ E ℝ).contDiff)

lemma fderiv_log_productDensityWithRealGaussian {p : E → ℝ}
    (hp : ContDiff ℝ ∞ p) (hppos : ∀ x, 0 < p x) (X : F) :
    fderiv ℝ (fun Y ↦ Real.log (productDensityWithRealGaussian p Y)) X =
      (fderiv ℝ (fun x ↦ Real.log (p x)) X.fst).comp (WithLp.fstL 2 ℝ E ℝ) +
      (fderiv ℝ (fun y ↦ Real.log (vectorGaussianDensity 1 0 y)) X.snd).comp
        (WithLp.sndL 2 ℝ E ℝ) := by
  have hlp : HasFDerivAt (fun Y : F ↦ Real.log (p Y.fst))
      ((fderiv ℝ (fun x ↦ Real.log (p x)) X.fst).comp (WithLp.fstL 2 ℝ E ℝ)) X := by
    exact ((contDiff_log_density hp hppos).differentiable (by simp) X.fst).hasFDerivAt.comp X
      (WithLp.fstL 2 ℝ E ℝ).hasFDerivAt
  have hlg : HasFDerivAt (fun Y : F ↦ Real.log (vectorGaussianDensity 1 0 Y.snd))
      ((fderiv ℝ (fun y ↦ Real.log (vectorGaussianDensity 1 0 y)) X.snd).comp
        (WithLp.sndL 2 ℝ E ℝ)) X := by
    exact ((contDiff_log_density (contDiff_vectorGaussianDensity (E := ℝ) 1 0)
      (fun y ↦ vectorGaussianDensity_pos one_ne_zero 0 y)).differentiable
        (by simp) X.snd).hasFDerivAt.comp X (WithLp.sndL 2 ℝ E ℝ).hasFDerivAt
  have hsum := hlp.add hlg
  rw [show (fun Y ↦ Real.log (productDensityWithRealGaussian p Y)) =
      (fun Y ↦ Real.log (p Y.fst) + Real.log (vectorGaussianDensity 1 0 Y.snd)) from by
    funext Y
    rw [productDensityWithRealGaussian, Real.log_mul (hppos Y.fst).ne'
      (vectorGaussianDensity_pos one_ne_zero 0 Y.snd).ne']]
  exact hsum.fderiv

lemma densityRelativeScore_productDensityWithRealGaussian {p : E → ℝ}
    (hp : ContDiff ℝ ∞ p) (hppos : ∀ x, 0 < p x) (X : F) :
    densityRelativeScore (productDensityWithRealGaussian p) X =
      WithLp.toLp 2 (densityRelativeScore p X.fst, 0) := by
  rw [densityRelativeScore, fderiv_log_productDensityWithRealGaussian hp hppos]
  apply (InnerProductSpace.toDual ℝ F).injective
  ext v
  have hg := densityRelativeScore_vectorGaussian_unit (E := ℝ) 0 X.snd
  rw [densityRelativeScore] at hg
  have hgv := congrArg (fun z : ℝ ↦ inner ℝ z v.snd) hg
  simp only [map_add, inner_add_left, InnerProductSpace.toDual_symm_apply, map_zero,
    inner_zero_left] at hgv
  simp only [map_add, InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, WithLp.fstL_apply,
    WithLp.sndL_apply, WithLp.prod_inner_apply, InnerProductSpace.toDual_symm_apply,
    inner_zero_left, add_zero]
  dsimp only [densityRelativeScore]
  rw [inner_add_left, InnerProductSpace.toDual_symm_apply]
  change (fderiv ℝ (fun x ↦ Real.log (p x)) X.fst) v.fst +
      (fderiv ℝ (fun y ↦ Real.log (vectorGaussianDensity 1 0 y)) X.snd) v.snd +
      (inner ℝ X.fst v.fst + inner ℝ X.snd v.snd) =
    (fderiv ℝ (fun x ↦ Real.log (p x)) X.fst) v.fst + inner ℝ X.fst v.fst
  linarith

/-- Mapping a density through a measurable equivalence, with no finiteness
assumption on its integral. -/
theorem map_withDensity_equiv_fisher {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) (f : X → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, setLIntegral_map hs (hf.comp e.symm.measurable) e.measurable]
  apply setLIntegral_congr_fun_ae (e.measurable hs)
  exact ae_of_all _ fun x _ ↦ by simp

lemma stdGaussian_L2Prod_real :
    ((stdGaussian E).prod (stdGaussian ℝ)).map (WithLp.toLp 2) = stdGaussian F := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian,
    charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  norm_cast
  rw [show ‖t‖ ^ 2 = ‖t.ofLp.1‖ ^ 2 + ‖t.ofLp.2‖ ^ 2 from
    WithLp.prod_norm_sq_eq_of_L2 t]
  ring

/-- Lift a smooth finite-Fisher setting by an independent real Gaussian. -/
def smoothFiniteRelativeFisherSetting_productReal
    {μ : Measure E} [IsProbabilityMeasure μ]
    (h : SmoothFiniteRelativeFisherSetting μ) :
    SmoothFiniteRelativeFisherSetting ((μ.prod (stdGaussian ℝ)).map (WithLp.toLp 2)) where
  density := productDensityWithRealGaussian h.density
  density_law := by
    conv_lhs => rw [h.density_law]
    rw [stdGaussian_eq_vectorGaussianMeasure, vectorGaussianMeasure,
      prod_withDensity h.density_contDiff.continuous.measurable.ennreal_ofReal
        (measurable_vectorGaussianDensity 1 0).ennreal_ofReal]
    change Measure.map (MeasurableEquiv.toLp 2 (E × ℝ)) _ = _
    rw [(map_withDensity_equiv_fisher (MeasurableEquiv.toLp 2 (E × ℝ)) _
        (fun z : E × ℝ ↦ ENNReal.ofReal (h.density z.1) *
          ENNReal.ofReal (vectorGaussianDensity 1 0 z.2))
        ((h.density_contDiff.continuous.measurable.ennreal_ofReal.comp measurable_fst).mul
          ((measurable_vectorGaussianDensity 1 0).ennreal_ofReal.comp measurable_snd))),
      ]
    have hvol : Measure.map (MeasurableEquiv.toLp 2 (E × ℝ))
        ((volume : Measure E).prod (volume : Measure ℝ)) = (volume : Measure F) := by
      change Measure.map (WithLp.toLp 2) (volume : Measure (E × ℝ)) = volume
      exact (WithLp.volume_preserving_toLp E ℝ).map_eq
    rw [hvol]
    congr 1
    funext X
    simp only [Function.comp_apply, productDensityWithRealGaussian]
    rw [ENNReal.ofReal_mul (h.density_positive _).le]
    rfl
  density_positive := productDensityWithRealGaussian_pos h.density_positive
  density_contDiff := productDensityWithRealGaussian_contDiff h.density_contDiff
  finiteRelativeFisher := by
    let e : (E × ℝ) ≃ᵐ F := MeasurableEquiv.toLp 2 (E × ℝ)
    have hcont : Continuous (densityRelativeScore (productDensityWithRealGaussian h.density)) :=
      continuous_densityRelativeScore (productDensityWithRealGaussian_contDiff h.density_contDiff)
        (productDensityWithRealGaussian_pos h.density_positive)
    have hi : Integrable (fun z : E × ℝ ↦ ‖densityRelativeScore h.density z.1‖ ^ 2)
        (μ.prod (stdGaussian ℝ)) := h.finiteRelativeFisher.comp_fst (stdGaussian ℝ)
    unfold FiniteRelativeFisher
    apply (integrable_map_measure (μ := μ.prod (stdGaussian ℝ)) (f := e)
      (g := fun X ↦ ‖densityRelativeScore (productDensityWithRealGaussian h.density) X‖ ^ 2)
      (hcont.norm.pow 2).aestronglyMeasurable e.measurable.aemeasurable).mpr
    have he (z : E × ℝ) :
        ‖densityRelativeScore (productDensityWithRealGaussian h.density) (e z)‖ ^ 2 =
          ‖densityRelativeScore h.density z.1‖ ^ 2 := by
      rw [densityRelativeScore_productDensityWithRealGaussian h.density_contDiff
        h.density_positive]
      change ‖WithLp.toLp 2 (densityRelativeScore h.density z.1, (0 : ℝ))‖ ^ 2 = _
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp
    simpa only [Function.comp_def, e, he] using hi

/-- **Rank-one endpoint.** -/
theorem klDiv_stdGaussian_ne_top_smoothFiniteRelativeFisher_of_finrank_eq_one
    {μ : Measure E} [IsProbabilityMeasure μ]
    (h : SmoothFiniteRelativeFisherSetting μ) (hdim : Module.finrank ℝ E = 1) :
    klDiv μ (stdGaussian E) ≠ (∞ : ℝ≥0∞) := by
  let hprod := smoothFiniteRelativeFisherSetting_productReal h
  have hdimProd : 2 ≤ Module.finrank ℝ F := by
    rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod, hdim]
    simp
  have hfin := klDiv_stdGaussian_ne_top_smoothFiniteRelativeFisher_of_two_le_finrank hprod hdimProd
  rw [← stdGaussian_L2Prod_real] at hfin
  let e : (E × ℝ) ≃ᵐ F := MeasurableEquiv.toLp 2 (E × ℝ)
  change klDiv ((μ.prod (stdGaussian ℝ)).map e)
    (((stdGaussian E).prod (stdGaussian ℝ)).map e) ≠ (∞ : ℝ≥0∞) at hfin
  rw [klDiv_map_measurableEquiv _ _ e] at hfin
  rw [← Measure.compProd_const, ← Measure.compProd_const,
    klDiv_compProd_eq_add, klDiv_self, add_zero] at hfin
  exact hfin

end
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.densityRelativeScore_productDensityWithRealGaussian
#print axioms GaussianZ.OUModel.smoothFiniteRelativeFisherSetting_productReal
#print axioms GaussianZ.OUModel.klDiv_stdGaussian_ne_top_smoothFiniteRelativeFisher_of_finrank_eq_one
