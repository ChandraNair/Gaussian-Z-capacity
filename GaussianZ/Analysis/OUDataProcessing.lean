import GaussianZ.Analysis.FiniteRotationInformation

/-!
# Gaussian-reference data processing along the OU rotation

For `0 ≤ z ≤ 1`, the planar rotation with coefficients
`(√z, √(1-z))` is orthogonal.  Its first coordinate is the OU map, so KL data
processing proves `D_z ≤ D_H`, including both endpoints.  This is a finite-KL
result only: no score, entropy derivative, or contraction claim is made.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The symmetric orthogonal rotation whose first coordinate is the OU map. -/
def ouRotation (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    WithLp 2 (E × E) ≃ₗᵢ[ℝ] WithLp 2 (E × E) := by
  let c : ℝ := Real.sqrt z
  let s : ℝ := Real.sqrt (1 - z)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = z := Real.sq_sqrt hz0
  have hs2 : s ^ 2 = 1 - z := Real.sq_sqrt (sub_nonneg.mpr hz1)
  have hsum : c * c + s * s = 1 := by nlinarith
  let r : WithLp 2 (E × E) → WithLp 2 (E × E) := fun p ↦
    WithLp.toLp 2 (c • p.fst + s • p.snd, s • p.fst - c • p.snd)
  have hr_inv : ∀ p, r (r p) = p := by
    intro p
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · dsimp [r]
      calc
        c • (c • p.fst + s • p.snd) + s • (s • p.fst - c • p.snd) =
            (c * c + s * s) • p.fst + (c * s - s * c) • p.snd := by
          simp only [smul_add, smul_sub, smul_smul]
          module
        _ = p.fst := by rw [hsum, show c * s - s * c = 0 by ring]; simp
    · dsimp [r]
      calc
        s • (c • p.fst + s • p.snd) - c • (s • p.fst - c • p.snd) =
            (s * c - c * s) • p.fst + (s * s + c * c) • p.snd := by
          simp only [smul_add, smul_sub, smul_smul]
          module
        _ = p.snd := by rw [add_comm (s * s), hsum, show s * c - c * s = 0 by ring]; simp
  refine {
    toFun := r
    invFun := r
    left_inv := hr_inv
    right_inv := hr_inv
    map_add' := ?_
    map_smul' := ?_
    norm_map' := ?_ }
  · intro p q
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> dsimp [r] <;> simp [smul_add, add_add_add_comm,
      add_sub_add_comm]
  · intro a p
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · dsimp [r]
      simp [smul_smul, mul_comm]
    · dsimp [r]
      simp [smul_smul, mul_comm]
      module
  · intro p
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖c • p.fst + s • p.snd‖ ^ 2 + ‖s • p.fst - c • p.snd‖ ^ 2 =
      ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2
    rw [norm_add_sq_real, norm_sub_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0, abs_of_nonneg hs0,
      mul_pow, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm p.snd p.fst]
    nlinarith

@[simp] theorem ouRotation_apply (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (p : WithLp 2 (E × E)) :
    ouRotation z hz0 hz1 p = WithLp.toLp 2
      (Real.sqrt z • p.fst + Real.sqrt (1 - z) • p.snd,
        Real.sqrt (1 - z) • p.fst - Real.sqrt z • p.snd) := rfl

section Gaussian

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Plain-pair version of the same rotation. -/
def ouPair (z : ℝ) : E × E → E × E := fun p ↦
  (ouMap z p, Real.sqrt (1 - z) • p.1 - Real.sqrt z • p.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem toLp_ouPair (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (p : E × E) :
    WithLp.toLp 2 (ouPair z p) = ouRotation z hz0 hz1 (WithLp.toLp 2 p) := rfl

theorem measurable_ouPair (z : ℝ) : Measurable (ouPair z : E × E → E × E) := by
  unfold ouPair ouMap
  fun_prop

/-- The independent standard Gaussian pair is invariant under every OU
rotation in the source range. -/
theorem map_ouPair_stdGaussian (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ((stdGaussian E).prod (stdGaussian E)).map (ouPair z) =
      (stdGaussian E).prod (stdGaussian E) := by
  apply (MeasurableEquiv.toLp 2 (E × E)).map_measurableEquiv_injective
  calc
    (((stdGaussian E).prod (stdGaussian E)).map (ouPair z)).map
        (WithLp.toLp 2) =
        (((stdGaussian E).prod (stdGaussian E)).map (WithLp.toLp 2)).map
          (ouRotation z hz0 hz1) := by
      rw [Measure.map_map (WithLp.measurable_toLp 2 (E × E)) (measurable_ouPair z),
        Measure.map_map (ouRotation z hz0 hz1).continuous.measurable
          (WithLp.measurable_toLp 2 (E × E))]
      rfl
    _ = stdGaussian (WithLp 2 (E × E)) := by
      rw [stdGaussian_L2Prod, stdGaussian_map]
    _ = ((stdGaussian E).prod (stdGaussian E)).map (WithLp.toLp 2) :=
      stdGaussian_L2Prod.symm

/-- The OU map preserves the standard Gaussian law. -/
theorem map_ouMap_stdGaussian (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ((stdGaussian E).prod (stdGaussian E)).map (ouMap z) = stdGaussian E := by
  have hfun : ouMap (E := E) z = Prod.fst ∘ ouPair z := rfl
  rw [hfun, ← Measure.map_map measurable_fst (measurable_ouPair z),
    map_ouPair_stdGaussian z hz0 hz1]
  simpa only [measure_univ, one_smul] using
    (Measure.map_fst_prod (μ := stdGaussian E) (ν := stdGaussian E))

/-- Gaussian-reference KL is nonincreasing along the actual OU channel for
all `0 ≤ z ≤ 1`, with no smoothness or finiteness assumption. -/
theorem klDiv_ouLaw_le (μ : Measure E) [IsProbabilityMeasure μ]
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    klDiv (ouLaw μ z) (stdGaussian E) ≤ klDiv μ (stdGaussian E) := by
  have hprod : klDiv (μ.prod (stdGaussian E))
      ((stdGaussian E).prod (stdGaussian E)) = klDiv μ (stdGaussian E) := by
    rw [← Measure.compProd_const, ← Measure.compProd_const]
    rw [klDiv_compProd_eq_add, klDiv_self, add_zero]
  calc
    klDiv (ouLaw μ z) (stdGaussian E) =
        klDiv ((μ.prod (stdGaussian E)).map (ouMap z))
          (((stdGaussian E).prod (stdGaussian E)).map (ouMap z)) := by
      rw [map_ouMap_stdGaussian z hz0 hz1]
      rfl
    _ ≤ klDiv (μ.prod (stdGaussian E))
        ((stdGaussian E).prod (stdGaussian E)) :=
      klDiv_map_le _ _ (measurable_ouMap z)
    _ = klDiv μ (stdGaussian E) := hprod

/-- Consequently finite original KL supplies every intermediate OU KL,
not only the half-time value used by the rotated pair. -/
theorem klDiv_ouLaw_ne_top_of_kl_ne_top (μ : Measure E) [IsProbabilityMeasure μ]
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hD : klDiv μ (stdGaussian E) ≠ ∞) :
    klDiv (ouLaw μ z) (stdGaussian E) ≠ ∞ :=
  ne_top_of_le_ne_top hD (klDiv_ouLaw_le μ z hz0 hz1)

#print axioms GaussianZ.OUModel.ouRotation
#print axioms GaussianZ.OUModel.map_ouPair_stdGaussian
#print axioms GaussianZ.OUModel.map_ouMap_stdGaussian
#print axioms GaussianZ.OUModel.klDiv_ouLaw_le
#print axioms GaussianZ.OUModel.klDiv_ouLaw_ne_top_of_kl_ne_top

end Gaussian
end
end GaussianZ.OUModel
