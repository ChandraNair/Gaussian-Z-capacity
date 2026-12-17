import GaussianZ.Analysis.OUDeBruijn

namespace GaussianZ.OUModel.DeBruijn
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
open GaussianZ.OUModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Pointwise flux form of the Gaussian OU time derivative.  The sum is the
coordinate divergence in the standard orthonormal basis.  No integrability or
integration-by-parts assertion is hidden in this algebraic identity. -/
theorem two_z_mul_ouDensityTimeDeriv_eq_neg_divergence_flux
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (h y : E) :
    (2 * z) * ouDensityTimeDeriv z h y =
      -∑ i : Fin (Module.finrank ℝ E),
        fderiv ℝ (fun x : E ↦
          vectorGaussianDensity (ouNoiseVariance z) (Real.sqrt z • h) x *
            inner ℝ (ouKernelRelativeScore z h x)
              ((stdOrthonormalBasis ℝ E) i)) y ((stdOrthonormalBasis ℝ E) i) := by
  let a : ℝ := Real.sqrt z
  let v : ℝ≥0 := ouNoiseVariance z
  let K : E → ℝ := vectorGaussianDensity v (a • h)
  let S : E → E := ouKernelRelativeScore z h
  let r : E := y - a • h
  let b := stdOrthonormalBasis ℝ E
  have ha : 0 < a := Real.sqrt_pos.mpr hz0
  have hv : v ≠ 0 := ouNoiseVariance_ne_zero hz1
  have hvreal : (v : ℝ) = 1 - z := ouNoiseVariance_coe hz1.le
  have hvpos : (0 : ℝ) < v := by rw [hvreal]; exact sub_pos.mpr hz1
  have hza : a ^ 2 = z := Real.sq_sqrt hz0.le
  have hSderiv : HasFDerivAt S
      ((1 - (v : ℝ)⁻¹) • ContinuousLinearMap.id ℝ E) y := by
    have hlin : HasFDerivAt
        (fun x : E ↦ (1 - (v : ℝ)⁻¹) • x +
          (((v : ℝ)⁻¹ * a) • h))
        ((1 - (v : ℝ)⁻¹) • ContinuousLinearMap.id ℝ E) y :=
      ((hasFDerivAt_id y).const_smul (1 - (v : ℝ)⁻¹)).add_const _
    convert hlin using 1
    funext x
    dsimp [S, ouKernelRelativeScore, a, v]
    rw [← hvreal]
    module
  have hcoord (i : Fin (Module.finrank ℝ E)) :
      fderiv ℝ (fun x : E ↦ K x * inner ℝ (S x) (b i)) y (b i) =
        -(v : ℝ)⁻¹ * K y * inner ℝ (b i) r * inner ℝ (S y) (b i) +
          K y * (1 - (v : ℝ)⁻¹) := by
    have hinner : HasFDerivAt (fun x : E ↦ inner ℝ (S x) (b i))
        ((1 - (v : ℝ)⁻¹) • innerSL ℝ (b i)) y := by
      have hi := hSderiv.inner ℝ (hasFDerivAt_const (b i) y)
      convert hi using 1
      ext u
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, smul_apply,
        ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul,
        zero_apply, inner_zero_right, real_inner_smul_left,
        zero_add]
      rw [real_inner_comm u (b i)]
    have hp := (hasFDerivAt_vectorGaussianDensity hv (a • h) y).mul hinner
    change HasFDerivAt (fun x : E ↦ K x * inner ℝ (S x) (b i)) _ y at hp
    rw [hp.fderiv]
    simp only [add_apply, smul_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    dsimp [K, r]
    rw [real_inner_comm (b i) (a • h - y)]
    simp only [inner_sub_right, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]
    ring
  have hsum :
      (∑ i : Fin (Module.finrank ℝ E),
        fderiv ℝ (fun x : E ↦ K x * inner ℝ (S x) (b i)) y (b i)) =
        K y * (-(v : ℝ)⁻¹ * inner ℝ r (S y) +
          (Module.finrank ℝ E : ℝ) * (1 - (v : ℝ)⁻¹)) := by
    simp_rw [hcoord]
    have hb : (∑ i : Fin (Module.finrank ℝ E),
        inner ℝ (b i) r * inner ℝ (S y) (b i)) = inner ℝ r (S y) := by
      calc
        _ = ∑ i : Fin (Module.finrank ℝ E),
            inner ℝ r (b i) * inner ℝ (b i) (S y) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [real_inner_comm r (b i), real_inner_comm (S y) (b i)]
        _ = _ := b.sum_inner_mul_inner r (S y)
    have hfirst :
        (∑ i : Fin (Module.finrank ℝ E),
          -(v : ℝ)⁻¹ * K y * inner ℝ (b i) r * inner ℝ (S y) (b i)) =
          -(v : ℝ)⁻¹ * K y * inner ℝ r (S y) := by
      calc
        _ = (-(v : ℝ)⁻¹ * K y) * ∑ i : Fin (Module.finrank ℝ E),
            inner ℝ (b i) r * inner ℝ (S y) (b i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [hb]
    rw [Finset.sum_add_distrib, hfirst]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  change (2 * z) * ouDensityTimeDeriv z h y = -∑ i : Fin (Module.finrank ℝ E),
    fderiv ℝ (fun x : E ↦ K x * inner ℝ (S x) (b i)) y (b i)
  rw [hsum]
  have hrS : inner ℝ r (S y) = inner ℝ r y - (v : ℝ)⁻¹ * ‖r‖ ^ 2 := by
    dsimp [S, ouKernelRelativeScore]
    rw [← hvreal]
    change inner ℝ r (y - (v : ℝ)⁻¹ • r) = _
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hrS]
  have hy : y = a • h + r := by dsimp [r]; abel
  have haeq : Real.sqrt z = a := rfl
  rw [ouDensityTimeDeriv, GaussianZ.OUModel.ouGaussianDensityDeriv,
    GaussianZ.OUModel.ouGaussianDensity, haeq, ← hvreal]
  change (2 * z) * (K y * ((Module.finrank ℝ E : ℝ) / (2 * (v : ℝ)) +
    inner ℝ r h / (2 * a * (v : ℝ)) - ‖r‖ ^ 2 / (2 * (v : ℝ) ^ 2))) = _
  have hvne : (v : ℝ) ≠ 0 := ne_of_gt hvpos
  have hane : a ≠ 0 := ha.ne'
  have hzav : z = 1 - (v : ℝ) := by rw [hvreal]; ring
  rw [hzav]
  have hrw : inner ℝ r y = a * inner ℝ r h + ‖r‖ ^ 2 := by
    nth_rw 1 [hy]
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hrw]
  field_simp [hvne, hane]
  ring_nf
  have hza' : a ^ 2 = 1 - (v : ℝ) := hza.trans hzav
  linear_combination (-(v : ℝ) * K y * inner ℝ r h) * hza'

end
end GaussianZ.OUModel.DeBruijn

#print axioms GaussianZ.OUModel.DeBruijn.two_z_mul_ouDensityTimeDeriv_eq_neg_divergence_flux
