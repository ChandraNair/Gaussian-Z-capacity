import GaussianZ.Analysis.FisherInterface
import GaussianZ.Analysis.OUDataProcessing
import GaussianZ.Analysis.OUReassembly

/-!
# Independent audit of the half-rotation source boundary

This file does not assert strengthened log-Sobolev or OU contraction. It
checks the exact conditional-KL averaging identity and compiles bounded
Gaussian and coefficient sanity cases.
-/

namespace GaussianZ.OUModel.Referee

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

open GaussianZ.OUModel

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Finite original Gaussian-reference KL makes the rotated conditional KLs
 genuinely integrable, and their integral is exactly the rotated mutual
 information. Both the extended and real forms are retained explicitly. -/
theorem rotationInformation_average_of_kl_ne_top
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hD : klDiv μ (stdGaussian E) ≠ ∞) :
    Integrable
      (fun y ↦ (klDiv ((rotatedPairLaw μ).condKernel y)
        (ouLaw μ (1 / 2))).toReal) (ouLaw μ (1 / 2)) ∧
    rotationInformation μ =
      ∫⁻ y, klDiv ((rotatedPairLaw μ).condKernel y) (ouLaw μ (1 / 2))
        ∂(ouLaw μ (1 / 2)) ∧
    (rotationInformation μ).toReal =
      ∫ y, (klDiv ((rotatedPairLaw μ).condKernel y)
        (ouLaw μ (1 / 2))).toReal ∂(ouLaw μ (1 / 2)) := by
  let P : Measure (E × E) := rotatedPairLaw μ
  let η : Kernel E E := Kernel.const E P.snd
  have hfst : P.fst = ouLaw μ (1 / 2) := rotatedPairLaw_fst μ
  have hsnd : P.snd = ouLaw μ (1 / 2) := rotatedPairLaw_snd μ
  have hJ : klDiv P (P.fst.prod P.snd) ≠ ∞ := by
    have h := (rotationInformation_ne_top_and_identity_of_kl_ne_top μ hD).1
    simpa only [rotationInformation, GaussianZ.jointMutualInformation, P,
      Measure.fst, Measure.snd] using h
  have hfin : klDiv (P.fst ⊗ₘ P.condKernel) (P.fst ⊗ₘ η) ≠ ∞ := by
    rw [Measure.IsCondKernel.disintegrate, Measure.compProd_const]
    exact hJ
  obtain ⟨hmeas, hfin_ae, hint⟩ :=
    GaussianZ.RD.Forward.kernel_kl_regular_of_compProd_ne_top
      P.fst P.condKernel η hfin
  have hac : P.fst ⊗ₘ P.condKernel ≪ P.fst ⊗ₘ η :=
    (klDiv_ne_top_iff.mp hfin).1
  have hchain : klDiv P (P.fst.prod P.snd) =
      ∫⁻ y, klDiv (P.condKernel y) P.snd ∂P.fst := by
    have h := GaussianZ.RD.klDiv_compProd_right_eq_lintegral
      P.fst P.condKernel η hac
    rw [Measure.IsCondKernel.disintegrate, Measure.compProd_const] at h
    exact h
  have havg : rotationInformation μ =
      ∫⁻ y, klDiv ((rotatedPairLaw μ).condKernel y) (ouLaw μ (1 / 2))
        ∂(ouLaw μ (1 / 2)) := by
    change klDiv P (P.fst.prod P.snd) = _
    rw [hchain, hfst, hsnd]
  have hmeas0 : AEMeasurable (fun y ↦ klDiv (P.condKernel y) P.snd) P.fst := by
    simpa only [η, Kernel.const_apply] using hmeas
  have hfin_ae0 : ∀ᵐ y ∂P.fst, klDiv (P.condKernel y) P.snd ≠ ∞ := by
    simpa only [η, Kernel.const_apply] using hfin_ae
  have hint0 : Integrable (fun y ↦ (klDiv (P.condKernel y) P.snd).toReal) P.fst := by
    simpa only [η, Kernel.const_apply] using hint
  have hmeas' : AEMeasurable
      (fun y ↦ klDiv ((rotatedPairLaw μ).condKernel y) (ouLaw μ (1 / 2)))
      (ouLaw μ (1 / 2)) := by
    change AEMeasurable (fun y ↦ klDiv (P.condKernel y) (ouLaw μ (1 / 2)))
      (ouLaw μ (1 / 2))
    simpa only [hfst, hsnd] using hmeas0
  have hfin_ae' : ∀ᵐ y ∂ouLaw μ (1 / 2),
      klDiv ((rotatedPairLaw μ).condKernel y) (ouLaw μ (1 / 2)) ≠ ∞ := by
    change ∀ᵐ y ∂ouLaw μ (1 / 2), klDiv (P.condKernel y) (ouLaw μ (1 / 2)) ≠ ∞
    simpa only [hfst, hsnd] using hfin_ae0
  have hint' : Integrable
      (fun y ↦ (klDiv ((rotatedPairLaw μ).condKernel y)
        (ouLaw μ (1 / 2))).toReal) (ouLaw μ (1 / 2)) := by
    change Integrable (fun y ↦ (klDiv (P.condKernel y) (ouLaw μ (1 / 2))).toReal)
      (ouLaw μ (1 / 2))
    simpa only [hfst, hsnd] using hint0
  refine ⟨hint', havg, ?_⟩
  calc
    (rotationInformation μ).toReal =
        (∫⁻ y, klDiv ((rotatedPairLaw μ).condKernel y) (ouLaw μ (1 / 2))
          ∂(ouLaw μ (1 / 2))).toReal := congrArg ENNReal.toReal havg
    _ = ∫ y, (klDiv ((rotatedPairLaw μ).condKernel y)
        (ouLaw μ (1 / 2))).toReal ∂(ouLaw μ (1 / 2)) :=
      (integral_toReal hmeas' (hfin_ae'.mono fun _ hy ↦ hy.lt_top)).symm

/-- For the actual residual `H_- | H_+`, the conditional average is
 `D_H - 2 D_half`. The alternative alias `D_H - D_half` is incompatible
 with the frozen identity `D_H = J + 2 D_half` unless `D_half = 0`. -/
theorem conditional_kl_average_eq_original_sub_two_half
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hD : klDiv μ (stdGaussian E) ≠ ∞) :
    (∫ y, (klDiv ((rotatedPairLaw μ).condKernel y)
        (ouLaw μ (1 / 2))).toReal ∂(ouLaw μ (1 / 2))) =
      (klDiv μ (stdGaussian E)).toReal - 2 *
        (klDiv (ouLaw μ (1 / 2)) (stdGaussian E)).toReal := by
  have hrot := (rotationInformation_ne_top_and_identity_of_kl_ne_top μ hD).2.2
  have havg := (rotationInformation_average_of_kl_ne_top μ hD).2.2
  rw [havg] at hrot
  rw [hrot]
  ring

/-- A real unit-variance vector Gaussian is the ordinary `gaussianReal`. -/
lemma vectorGaussianMeasure_real_unit (m : ℝ) :
    vectorGaussianMeasure (E := ℝ) 1 m = gaussianReal m 1 := by
  rw [vectorGaussianMeasure_eq_map_stdGaussian one_ne_zero]
  simp only [NNReal.coe_one, Real.sqrt_one, one_smul]
  rw [stdGaussian_real_eq]
  simpa using gaussianReal_map_add_const (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) m

/-- OU evolution translates a unit-variance Gaussian mean by exactly `√z`. -/
lemma ouLaw_vectorGaussian_unit (m : E) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ouLaw (vectorGaussianMeasure 1 m) z =
      vectorGaussianMeasure 1 (Real.sqrt z • m) := by
  let γ : Measure E := stdGaussian E
  let T : E → E := fun g ↦ g + m
  have hμ : vectorGaussianMeasure (E := E) 1 m = γ.map T := by
    dsimp only [γ, T]
    simpa using vectorGaussianMeasure_eq_map_stdGaussian
      (E := E) (v := (1 : ℝ≥0)) one_ne_zero m
  have hprod : (γ.map T).prod γ =
      (γ.prod γ).map (Prod.map T id) := by
    simpa using Measure.map_prod_map γ γ (f := T) (g := id)
      (by fun_prop) (by fun_prop)
  calc
    ouLaw (vectorGaussianMeasure 1 m) z = ((γ.map T).prod γ).map (ouMap z) := by
      rw [hμ]
      rfl
    _ = ((γ.prod γ).map (Prod.map T id)).map (ouMap z) := by rw [hprod]
    _ = (γ.prod γ).map (fun p ↦ ouMap z (T p.1, p.2)) := by
      rw [Measure.map_map (measurable_ouMap z) (by fun_prop)]
      rfl
    _ = ((γ.prod γ).map (ouMap z)).map (fun w ↦ w + Real.sqrt z • m) := by
      rw [Measure.map_map (by fun_prop) (measurable_ouMap z)]
      congr 1
      funext p
      simp only [Function.comp_apply, T, ouMap, smul_add]
      abel
    _ = γ.map (fun w ↦ w + Real.sqrt z • m) := by
      rw [show (γ.prod γ).map (ouMap z) = stdGaussian E from
        map_ouMap_stdGaussian z hz0 hz1]
    _ = vectorGaussianMeasure 1 (Real.sqrt z • m) := by
      dsimp only [γ]
      simpa using (vectorGaussianMeasure_eq_map_stdGaussian
        (E := E) (v := (1 : ℝ≥0)) one_ne_zero (Real.sqrt z • m)).symm

/-- Scalar specialization of the exact OU Gaussian mean map. -/
lemma ouLaw_gaussianReal_unit (m z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ouLaw (gaussianReal m 1) z = gaussianReal (Real.sqrt z * m) 1 := by
  rw [← vectorGaussianMeasure_real_unit, ouLaw_vectorGaussian_unit _ _ hz0 hz1,
    vectorGaussianMeasure_real_unit]
  rfl

/-- Exact nonzero Gaussian mean-shift check of the half-rotation identity. -/
theorem gaussianReal_mean_shift_rotation_sanity (m : ℝ) :
    klDiv (gaussianReal m 1) (stdGaussian ℝ) = ENNReal.ofReal (m ^ 2 / 2) ∧
    klDiv (ouLaw (gaussianReal m 1) (1 / 2)) (stdGaussian ℝ) =
      ENNReal.ofReal (m ^ 2 / 4) ∧
    rotationInformation (gaussianReal m 1) = 0 := by
  have hDvalue : klDiv (gaussianReal m 1) (stdGaussian ℝ) =
      ENNReal.ofReal (m ^ 2 / 2) := by
    rw [stdGaussian_real_eq]
    exact GaussianZ.GaussianReference.klDiv_gaussianReal_mean_shift m
  have hhalf : klDiv (ouLaw (gaussianReal m 1) (1 / 2)) (stdGaussian ℝ) =
      ENNReal.ofReal (m ^ 2 / 4) := by
    rw [stdGaussian_real_eq, ouLaw_gaussianReal_unit m (1 / 2)
      (by norm_num) (by norm_num),
      GaussianZ.GaussianReference.klDiv_gaussianReal_mean_shift]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  have hD : klDiv (gaussianReal m 1) (stdGaussian ℝ) ≠ ∞ := by
    rw [hDvalue]
    exact ENNReal.ofReal_ne_top
  have hJfin := (rotationInformation_ne_top_and_identity_of_kl_ne_top
    (gaussianReal m 1) hD).1
  have hid := (rotationInformation_ne_top_and_identity_of_kl_ne_top
    (gaussianReal m 1) hD).2.2
  rw [hDvalue, hhalf, ENNReal.toReal_ofReal (by positivity : 0 ≤ m ^ 2 / 2),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ m ^ 2 / 4)] at hid
  have hJreal : (rotationInformation (gaussianReal m 1)).toReal = 0 := by
    nlinarith
  have hJof := ENNReal.ofReal_toReal hJfin
  rw [hJreal, ENNReal.ofReal_zero] at hJof
  exact ⟨hDvalue, hhalf, hJof.symm⟩

/-- A discriminating nonzero example for the source-boundary audit: at mean
 one, the actual residual average is zero, while `D_H - D_half` is `1/4`.
 The correct formula `D_H - 2 D_half` gives zero. -/
theorem gaussianReal_mean_one_rejects_incorrect_average_alias :
    (∫ y, (klDiv ((rotatedPairLaw (gaussianReal 1 1)).condKernel y)
        (ouLaw (gaussianReal 1 1) (1 / 2))).toReal
        ∂(ouLaw (gaussianReal 1 1) (1 / 2))) = 0 ∧
    (klDiv (gaussianReal 1 1) (stdGaussian ℝ)).toReal -
      (klDiv (ouLaw (gaussianReal 1 1) (1 / 2)) (stdGaussian ℝ)).toReal = 1 / 4 := by
  obtain ⟨hD, hhalf, hJ⟩ := gaussianReal_mean_shift_rotation_sanity 1
  have hDfin : klDiv (gaussianReal 1 1) (stdGaussian ℝ) ≠ ∞ := by
    rw [hD]
    exact ENNReal.ofReal_ne_top
  have havg := (rotationInformation_average_of_kl_ne_top
    (gaussianReal 1 1) hDfin).2.2
  rw [hJ] at havg
  refine ⟨by simpa using havg.symm, ?_⟩
  rw [hD, hhalf]
  norm_num [ENNReal.toReal_ofReal]

/-- The standard Gaussian fixes both sides of every strengthened-LSI
 coefficient at zero, for the actual public density and Fisher definitions. -/
theorem standardGaussian_strengthened_lsi_equality {K : ℝ} (_hK : 1 ≤ K) :
    2 * (1 + 1 / (K + 2)) * (klDiv (stdGaussian E) (stdGaussian E)).toReal =
      relativeFisher (stdGaussian E) (vectorGaussianDensity 1 0) := by
  rw [klDiv_self, relativeFisher_stdGaussian]
  simp

/-- The half-OU law of a standard Gaussian is itself standard Gaussian. -/
theorem standardGaussian_half_law :
    ouLaw (stdGaussian E) (1 / 2) = stdGaussian E := by
  exact map_ouMap_stdGaussian (1 / 2) (by norm_num) (by norm_num)

/-- In particular, all three entries in the exact rotation identity vanish on
 the standard Gaussian, without a division or a `toReal ∞` shortcut. -/
theorem standardGaussian_rotation_identity_zero :
    rotationInformation (stdGaussian E) = 0 ∧
      klDiv (ouLaw (stdGaussian E) (1 / 2)) (stdGaussian E) = 0 := by
  rw [standardGaussian_half_law, klDiv_self]
  exact ⟨rotationInformation_stdGaussian, rfl⟩

/-- Concrete averaged-fiber sanity case: every conditional KL is integrable
 in aggregate and the exact integral vanishes for standard Gaussian input. -/
theorem standardGaussian_conditional_average_zero :
    (∫ y, (klDiv ((rotatedPairLaw (stdGaussian E)).condKernel y)
        (ouLaw (stdGaussian E) (1 / 2))).toReal
        ∂(ouLaw (stdGaussian E) (1 / 2))) = 0 := by
  have hD : klDiv (stdGaussian E) (stdGaussian E) ≠ ∞ := by simp
  have h := (rotationInformation_average_of_kl_ne_top (stdGaussian E) hD).2.2
  rw [rotationInformation_stdGaussian] at h
  simpa using h.symm

/-- The manuscript's `11/10` exponent is precisely the `K = 8` instance. -/
theorem frozen_rotation_exponent :
    1 + 1 / ((8 : ℝ) + 2) = 11 / 10 := by norm_num

theorem frozen_rotation_exponent_apply (z : ℝ) :
    z ^ (1 + 1 / ((8 : ℝ) + 2)) = z ^ (11 / 10 : ℝ) := by
  rw [frozen_rotation_exponent]

/-- The public physical coefficient object also specializes literally to the
 manuscript's `contactWeight * signalFraction^(11/10)`. -/
theorem physical_frozen_coefficient_formula (A N Q : ℝ) :
    GaussianZ.OU.coefficient A N Q 8 =
      GaussianZ.OU.contactWeight A N Q *
        GaussianZ.OU.signalFraction A N ^ (11 / 10 : ℝ) := by
  unfold GaussianZ.OU.coefficient
  rw [frozen_rotation_exponent]

#print axioms GaussianZ.OUModel.Referee.rotationInformation_average_of_kl_ne_top
#print axioms GaussianZ.OUModel.Referee.conditional_kl_average_eq_original_sub_two_half
#print axioms GaussianZ.OUModel.Referee.vectorGaussianMeasure_real_unit
#print axioms GaussianZ.OUModel.Referee.ouLaw_vectorGaussian_unit
#print axioms GaussianZ.OUModel.Referee.ouLaw_gaussianReal_unit
#print axioms GaussianZ.OUModel.Referee.gaussianReal_mean_shift_rotation_sanity
#print axioms GaussianZ.OUModel.Referee.gaussianReal_mean_one_rejects_incorrect_average_alias
#print axioms GaussianZ.OUModel.Referee.standardGaussian_strengthened_lsi_equality
#print axioms GaussianZ.OUModel.Referee.standardGaussian_half_law
#print axioms GaussianZ.OUModel.Referee.standardGaussian_rotation_identity_zero
#print axioms GaussianZ.OUModel.Referee.standardGaussian_conditional_average_zero
#print axioms GaussianZ.OUModel.Referee.frozen_rotation_exponent
#print axioms GaussianZ.OUModel.Referee.frozen_rotation_exponent_apply
#print axioms GaussianZ.OUModel.Referee.physical_frozen_coefficient_formula

end
end GaussianZ.OUModel.Referee
