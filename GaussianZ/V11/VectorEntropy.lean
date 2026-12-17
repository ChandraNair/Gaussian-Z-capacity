import GaussianZ.V11.GaussianTrial
import GaussianZ.V11.Entropy
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The isotropic Gaussian density and entropy in arbitrary dimension

We identify the actual Mathlib multivariate Gaussian distribution with the
pushforward of independent scalar Gaussians, prove its density by Fubini and
the volume-preserving Euclidean coordinate equivalence, and integrate its
log-density. All identities are for positive scalar variance.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Complex WithLp
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace GaussianZ.V11

/-- Independent real coordinates with the given mean vector and variance give
the isotropic Gaussian. -/
theorem isotropicGaussian_eq_map_pi_gaussianReal {n : ℕ} (m : Block n) {v : ℝ}
    (hv : 0 ≤ v) :
    isotropicGaussian m v =
      (Measure.pi (fun i : Fin n => gaussianReal (m i) v.toNNReal)).map (toLp 2) := by
  apply Measure.ext_of_charFun
  funext t
  unfold isotropicGaussian
  rw [charFun_multivariateGaussian (isotropic_posSemidef hv), charFun_pi]
  simp_rw [charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  have hquad : t.ofLp ⬝ᵥ (v • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ t.ofLp =
      v * ∑ i : Fin n, (t i)^2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hquad]
  simp only [PiLp.inner_apply, Real.inner_apply, Real.coe_toNNReal _ hv,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]

/-- The product of scalar Gaussians has the product of their scalar densities. -/
theorem pi_gaussianReal_eq_withDensity {n : ℕ} (m : Fin n → ℝ) (v : ℝ≥0)
    (hv : v ≠ 0) :
    Measure.pi (fun i : Fin n => gaussianReal (m i) v) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal (m i) v (x i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hRestr : (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi s) =
      Measure.pi (fun i : Fin n => (volume : Measure ℝ).restrict (s i)) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [hRestr]
  have hInt (i : Fin n) : Integrable (gaussianPDFReal (m i) v)
      ((volume : Measure ℝ).restrict (s i)) :=
    (integrable_gaussianPDFReal _ _).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hInt)
    (ae_of_all _ (fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _))]
  rw [integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  apply Finset.prod_congr rfl
  intro i hi
  exact (gaussianReal_apply_eq_integral (m i) hv (s i)).symm

/-- The product of scalar Gaussian densities is the exponential of the
quadratic Euclidean log-density. -/
theorem gaussianPDFReal_prod {n : ℕ} (m : Block n) {v : ℝ} (hv : 0 < v)
    (x : Fin n → ℝ) :
    (∏ i : Fin n, gaussianPDFReal (m i) v.toNNReal (x i)) =
      Real.exp (-(n : ℝ) * Real.log (2 * Real.pi * v) / 2 -
        ‖toLp 2 x - m‖ ^ 2 / (2 * v)) := by
  have hvNN : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  calc
    (∏ i : Fin n, gaussianPDFReal (m i) v.toNNReal (x i)) =
        ∏ i : Fin n, Real.exp (Real.log (gaussianPDFReal (m i) v.toNNReal (x i))) := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [Real.exp_log (gaussianPDFReal_pos _ _ _ hvNN)]
    _ = Real.exp (∑ i : Fin n, Real.log (gaussianPDFReal (m i) v.toNNReal (x i))) := by
      rw [Real.exp_sum]
    _ = _ := by
      congr 1
      simp_rw [Entropy.log_gaussianPDFReal _ _ hvNN, Real.coe_toNNReal _ hv.le]
      have hNorm : ‖toLp 2 x - m‖^2 = ∑ i : Fin n, (x i - m i)^2 :=
        EuclideanSpace.real_norm_sq_eq (toLp 2 x - m)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, hNorm]
      ring

/-- The actual Gaussian measure on the Euclidean block has its standard
Lebesgue density. -/
theorem isotropicGaussian_eq_withDensity {n : ℕ} (m : Block n) {v : ℝ} (hv : 0 < v) :
    isotropicGaussian m v = volume.withDensity
      (fun x => ENNReal.ofReal (Real.exp (-(n : ℝ) * Real.log (2 * Real.pi * v) / 2 -
        ‖x - m‖ ^ 2 / (2 * v)))) := by
  have hvNN : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  rw [isotropicGaussian_eq_map_pi_gaussianReal m hv.le,
    pi_gaussianReal_eq_withDensity (fun i => m i) v.toNNReal hvNN]
  ext s hs
  have hg : Measurable (toLp 2 : (Fin n → ℝ) → Block n) := by fun_prop
  rw [Measure.map_apply hg hs, withDensity_apply _ (hg hs), withDensity_apply _ hs]
  rw [← (PiLp.volume_preserving_toLp (Fin n)).map_eq, setLIntegral_map hs (by fun_prop) hg]
  apply lintegral_congr
  intro x
  rw [gaussianPDFReal_prod m hv x]

/-- Absolute continuity in both directions for positive-variance isotropic
Gaussians and Lebesgue measure. -/
theorem isotropicGaussian_ac_volume {n : ℕ} (m : Block n) {v : ℝ} (hv : 0 < v) :
    isotropicGaussian m v ≪ volume := by
  rw [isotropicGaussian_eq_withDensity m hv]
  exact withDensity_absolutelyContinuous _ _

theorem volume_ac_isotropicGaussian {n : ℕ} (m : Block n) {v : ℝ} (hv : 0 < v) :
    volume ≪ isotropicGaussian m v := by
  rw [isotropicGaussian_eq_withDensity m hv]
  refine withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun x => ?_)
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

/-- The Radon–Nikodym derivative is the positive Gaussian density. -/
theorem isotropicGaussian_rnDeriv_ae {n : ℕ} (m : Block n) {v : ℝ} (hv : 0 < v) :
    (isotropicGaussian m v).rnDeriv volume =ᵐ[volume] fun x =>
      ENNReal.ofReal (Real.exp (-(n : ℝ) * Real.log (2 * Real.pi * v) / 2 -
        ‖x - m‖ ^ 2 / (2 * v))) := by
  rw [isotropicGaussian_eq_withDensity m hv]
  apply Measure.rnDeriv_withDensity
  fun_prop

/-- The log-density of the isotropic Gaussian is quadratic. -/
theorem isotropicGaussian_llr_ae {n : ℕ} (m : Block n) {v : ℝ} (hv : 0 < v) :
    llr (isotropicGaussian m v) volume =ᵐ[volume] fun x =>
      -(n : ℝ) * Real.log (2 * Real.pi * v) / 2 - ‖x - m‖ ^ 2 / (2 * v) := by
  filter_upwards [isotropicGaussian_rnDeriv_ae m hv] with x hx
  rw [llr, hx, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

/-- The squared centered Euclidean displacement of an isotropic Gaussian is
integrable. -/
theorem isotropicGaussian_centered_square_integrable {n : ℕ} (m : Block n) (v : ℝ) :
    Integrable (fun x => ‖x - m‖ ^ 2) (isotropicGaussian m v) := by
  unfold isotropicGaussian
  have hLp : MemLp (fun x : Block n => x - m) 2 (multivariateGaussian m (v • 1)) := by
    change MemLp (id - fun _ : Block n => m) 2 (multivariateGaussian m (v • 1))
    exact IsGaussian.memLp_two_id.sub (memLp_const m)
  exact hLp.integrable_norm_pow' (p := 2)

/-- The centered quadratic moment of an isotropic Gaussian is n times its
scalar variance. -/
theorem isotropicGaussian_centered_square_integral {n : ℕ} (m : Block n) {v : ℝ}
    (hv : 0 ≤ v) :
    (∫ x, ‖x - m‖ ^ 2 ∂isotropicGaussian m v) = (n : ℝ) * v := by
  have hMap : (isotropicGaussian m v).map (fun x => x - m) = isotropicGaussian 0 v := by
    have h := isotropicGaussian_map_add (-m) m v
    simpa only [sub_eq_add_neg, add_comm, neg_add_cancel, add_neg_cancel] using h
  calc
    _ = ∫ x, ‖x‖ ^ 2 ∂((isotropicGaussian m v).map (fun x => x - m)) := by
      rw [integral_map (by fun_prop) (by fun_prop)]
    _ = (n : ℝ) * v := by
      rw [hMap]
      exact secondMoment_isotropicGaussian_zero hv

/-- Positive-variance isotropic Gaussians have finite differential entropy and
the classical n-dimensional entropy formula. -/
theorem isotropicGaussian_entropy {n : ℕ} (m : Block n) {v : ℝ} (hv : 0 < v) :
    HasFiniteDifferentialEntropy (isotropicGaussian m v) ∧
    differentialEntropy (isotropicGaussian m v) = gaussianEntropy n v := by
  let P := isotropicGaussian m v
  have hAc := isotropicGaussian_ac_volume m hv
  have hLog : llr P volume =ᵐ[volume] fun x =>
      -((n : ℝ) * Real.log (2 * Real.pi * v) / 2) - ‖x - m‖ ^ 2 / (2 * v) := by
    filter_upwards [isotropicGaussian_llr_ae m hv] with x hx
    rw [hx]
    ring
  obtain ⟨hi,hEq⟩ := Entropy.quadratic_crossEntropy P P volume (fun x => ‖x - m‖ ^ 2)
    ((n : ℝ) * Real.log (2 * Real.pi * v) / 2) v hAc hLog
    (isotropicGaussian_centered_square_integrable m v)
  refine ⟨⟨hAc,hi⟩, ?_⟩
  change -(∫ x, llr P volume x ∂P) = gaussianEntropy n v
  rw [hEq, isotropicGaussian_centered_square_integral m hv.le]
  unfold gaussianEntropy
  rw [show 2 * Real.pi * Real.exp 1 * v = (2 * Real.pi * v) * Real.exp 1 by ring,
    Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
  field_simp [hv.ne']

/-- The formerly explicit Gaussian entropy hypothesis is now a theorem. -/
theorem gaussianEntropyFormula (n : ℕ) : GaussianEntropyFormula n := by
  intro m v hv
  exact (isotropicGaussian_entropy m hv).2

end GaussianZ.V11
