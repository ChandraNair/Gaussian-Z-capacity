import GaussianZ.V11.Model
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Verified Gaussian superposition measure identities

This file identifies the input and output distributions and their moments for
Gaussian superposition trials. It does not assume the differential-entropy
formula in its measure identities.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal RealInnerProductSpace

namespace GaussianZ.V11

/-- Any nonnegative multiple of the identity covariance is positive semidefinite. -/
theorem isotropic_posSemidef {n : ℕ} {v : ℝ} (hv : 0 ≤ v) :
    (v • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul hv

/-- Independent addition of two isotropic Gaussians adds both means and variances. -/
theorem independentSum_isotropicGaussian {n : ℕ} (m₁ m₂ : Block n) {v₁ v₂ : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    independentSum (isotropicGaussian m₁ v₁) (isotropicGaussian m₂ v₂) =
      isotropicGaussian (m₁ + m₂) (v₁ + v₂) := by
  change (isotropicGaussian m₁ v₁).conv (isotropicGaussian m₂ v₂) = _
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv]
  unfold isotropicGaussian
  rw [charFun_multivariateGaussian (isotropic_posSemidef hv₁),
    charFun_multivariateGaussian (isotropic_posSemidef hv₂),
    charFun_multivariateGaussian (isotropic_posSemidef (add_nonneg hv₁ hv₂))]
  rw [← Complex.exp_add]
  congr 1
  simp only [add_smul, Matrix.add_mulVec, dotProduct_add, inner_add_right, Complex.ofReal_add]
  ring

/-- Translation of a Gaussian changes its mean without changing covariance. -/
theorem isotropicGaussian_map_add {n : ℕ} (u m : Block n) (v : ℝ) :
    (isotropicGaussian m v).map (fun x => u + x) = isotropicGaussian (u + m) v := by
  unfold isotropicGaussian multivariateGaussian
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  simp [add_assoc]

/-- Independent addition commutes with marginalization over the auxiliary. -/
theorem bind_addIndependent {n : ℕ} {U : Type*} [MeasurableSpace U]
    (P_U : Measure U) (κ : Kernel U (Block n)) (ν : Measure (Block n))
    [IsProbabilityMeasure P_U] [IsMarkovKernel κ] [IsProbabilityMeasure ν] :
    P_U.bind ⇑(addIndependent κ ν) = independentSum (P_U.bind ⇑κ) ν := by
  unfold addIndependent independentSum
  rw [← Measure.map_comp _ _ (by fun_prop)]
  congr 1
  rw [Measure.comp_eq_comp_const_apply, Kernel.prod_const_comp, Kernel.prod_apply,
    Kernel.const_apply, ← Measure.comp_eq_comp_const_apply]

/-- The actual Gaussian first-input marginal equals its prescribed Gaussian. -/
theorem gaussianTrial_P_X1 {n : ℕ} {p₁ p₂ P₁P : ℝ}
    (h : GaussianFeasible p₁ p₂ P₁P) :
    (gaussianTrial n p₁ p₂ P₁P).P_X1 = isotropicGaussian (0 : Block n) p₁ := by
  let P_U := isotropicGaussian (0 : Block n) (p₁ - P₁P)
  let P_X1P := isotropicGaussian (0 : Block n) P₁P
  let P_UX1P := P_U.prod P_X1P
  let f : Block n × Block n → Block n := fun p => p.1 + p.2
  have : IsProbabilityMeasure P_U := by dsimp [P_U]; infer_instance
  have : IsProbabilityMeasure P_X1P := by dsimp [P_X1P]; infer_instance
  have : IsProbabilityMeasure P_UX1P := by dsimp [P_UX1P]; infer_instance
  change P_U.bind ⇑(condDistrib f Prod.fst P_UX1P) = _
  have hmap : P_UX1P.map Prod.fst = P_U := by simp [P_UX1P]
  have hcomp := condDistrib_comp_map (μ := P_UX1P) (X := Prod.fst) (Y := f)
    (by fun_prop) (by fun_prop)
  have hcomp' : P_U.bind ⇑(condDistrib f Prod.fst P_UX1P) = P_UX1P.map f := by
    simpa only [hmap] using hcomp
  rw [hcomp']
  change independentSum (isotropicGaussian (0 : Block n) (p₁ - P₁P))
    (isotropicGaussian (0 : Block n) P₁P) = _
  rw [independentSum_isotropicGaussian _ _ (sub_nonneg.mpr h.2.2.2) h.2.2.1]
  simp

/-- The Gaussian trial first unconditional output has variance `p₁+1`. -/
theorem gaussianTrial_P_Y1 {n : ℕ} {p₁ p₂ P₁P : ℝ}
    (h : GaussianFeasible p₁ p₂ P₁P) :
    (gaussianTrial n p₁ p₂ P₁P).P_Y1 = isotropicGaussian (0 : Block n) (p₁+1) := by
  simp only [Trial.P_Y1, Trial.P_Y1_given_U, bind_addIndependent]
  change independentSum (gaussianTrial n p₁ p₂ P₁P).P_X1 (isotropicGaussian 0 1) = _
  rw [gaussianTrial_P_X1 h, independentSum_isotropicGaussian _ _ h.1 (by norm_num)]
  simp

/-- Gaussian intermediate output variance. -/
theorem gaussianTrial_P_T {n : ℕ} {p₁ p₂ P₁P N₂ : ℝ}
    (h : GaussianFeasible p₁ p₂ P₁P) (hN₂ : 0 ≤ N₂) :
    (gaussianTrial n p₁ p₂ P₁P).P_T N₂ =
      isotropicGaussian (0 : Block n) (p₁+1+N₂) := by
  simp only [Trial.P_T, Trial.P_T_given_U, bind_addIndependent]
  change independentSum (gaussianTrial n p₁ p₂ P₁P).P_Y1 (isotropicGaussian 0 N₂) = _
  rw [gaussianTrial_P_Y1 h, independentSum_isotropicGaussian _ _ (by linarith [h.1]) hN₂]
  simp

/-- Gaussian second unconditional output variance. -/
theorem gaussianTrial_P_Y2 {n : ℕ} {p₁ p₂ P₁P N₂ : ℝ}
    (h : GaussianFeasible p₁ p₂ P₁P) (hN₂ : 0 ≤ N₂) :
    (gaussianTrial n p₁ p₂ P₁P).P_Y2 N₂ =
      isotropicGaussian (0 : Block n) (p₁+1+N₂+p₂) := by
  simp only [Trial.P_Y2, Trial.P_Y2_given_U, bind_addIndependent]
  change independentSum ((gaussianTrial n p₁ p₂ P₁P).P_T N₂)
    (isotropicGaussian 0 p₂) = _
  rw [gaussianTrial_P_T h hN₂,
    independentSum_isotropicGaussian _ _ (by linarith [h.1]) h.2.1]
  simp

/-- The output of the identity-plus-independent kernel is an ordinary translate. -/
theorem addIndependent_id_apply {n : ℕ} (ν : Measure (Block n))
    [IsProbabilityMeasure ν] (u : Block n) :
    addIndependent Kernel.id ν u = ν.map (fun x => u + x) := by
  rw [addIndependent_apply, Kernel.id_apply, independentSum, Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The joint distribution of U and U+X for independent U and X. -/
theorem compProd_addIndependent_id {n : ℕ} (μ ν : Measure (Block n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ.compProd (addIndependent Kernel.id ν) =
      (μ.prod ν).map (fun p : Block n × Block n => (p.1, p.1 + p.2)) := by
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply ((by fun_prop : Measurable (fun p : Block n × Block n => (p.1, p.1+p.2))) hs)]
  congr 1
  ext u
  rw [addIndependent_id_apply, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

/-- Gaussian conditional first-input distribution, a.e. in the auxiliary state. -/
theorem gaussianTrial_P_X1_given_U_ae {n : ℕ} (p₁ p₂ P₁P : ℝ) :
    ∀ᵐ u ∂(gaussianTrial n p₁ p₂ P₁P).P_U,
      (gaussianTrial n p₁ p₂ P₁P).P_X1_given_U u = isotropicGaussian u P₁P := by
  let P_U := isotropicGaussian (0 : Block n) (p₁ - P₁P)
  let P_X1P := isotropicGaussian (0 : Block n) P₁P
  let P_UX1P := P_U.prod P_X1P
  let f : Block n × Block n → Block n := fun p => p.1 + p.2
  have : IsProbabilityMeasure P_U := by dsimp [P_U]; infer_instance
  have : IsProbabilityMeasure P_X1P := by dsimp [P_X1P]; infer_instance
  have : IsProbabilityMeasure P_UX1P := by dsimp [P_UX1P]; infer_instance
  change ∀ᵐ u ∂P_U, condDistrib f Prod.fst P_UX1P u = isotropicGaussian u P₁P
  have hmap : P_UX1P.map Prod.fst = P_U := by simp [P_UX1P]
  have h : condDistrib f Prod.fst P_UX1P =ᵐ[P_UX1P.map Prod.fst]
      addIndependent Kernel.id P_X1P := by
    apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (by fun_prop) (by fun_prop)
    rw [hmap, compProd_addIndependent_id]
  have h' : ∀ᵐ u ∂P_U, condDistrib f Prod.fst P_UX1P u = addIndependent Kernel.id P_X1P u := by
    simpa only [hmap, Filter.EventuallyEq] using h
  filter_upwards [h'] with u hu
  rw [hu, addIndependent_id_apply]
  change (isotropicGaussian (0 : Block n) P₁P).map (fun x => u + x) = _
  rw [isotropicGaussian_map_add]
  simp

/-- Gaussian conditional first output, a.e. in the auxiliary state. -/
theorem gaussianTrial_P_Y1_given_U_ae {n : ℕ} {p₁ p₂ P₁P : ℝ}
    (h : GaussianFeasible p₁ p₂ P₁P) :
    ∀ᵐ u ∂(gaussianTrial n p₁ p₂ P₁P).P_U,
      (gaussianTrial n p₁ p₂ P₁P).P_Y1_given_U u = isotropicGaussian u (P₁P + 1) := by
  filter_upwards [gaussianTrial_P_X1_given_U_ae (n:=n) p₁ p₂ P₁P] with u hu
  rw [Trial.P_Y1_given_U, addIndependent_apply, hu,
    independentSum_isotropicGaussian _ _ h.2.2.1 (by norm_num)]
  simp

/-- Gaussian conditional intermediate output, a.e. in the auxiliary state. -/
theorem gaussianTrial_P_T_given_U_ae {n : ℕ} {p₁ p₂ P₁P N₂ : ℝ}
    (h : GaussianFeasible p₁ p₂ P₁P) (hN₂ : 0 ≤ N₂) :
    ∀ᵐ u ∂(gaussianTrial n p₁ p₂ P₁P).P_U,
      (gaussianTrial n p₁ p₂ P₁P).P_T_given_U N₂ u =
        isotropicGaussian u (P₁P + 1 + N₂) := by
  filter_upwards [gaussianTrial_P_Y1_given_U_ae (n:=n) h] with u hu
  rw [Trial.P_T_given_U, addIndependent_apply, hu,
    independentSum_isotropicGaussian _ _ (by linarith [h.2.2.1]) hN₂]
  simp

/-- Gaussian conditional second output, a.e. in the auxiliary state. -/
theorem gaussianTrial_P_Y2_given_U_ae {n : ℕ} {p₁ p₂ P₁P N₂ : ℝ}
    (h : GaussianFeasible p₁ p₂ P₁P) (hN₂ : 0 ≤ N₂) :
    ∀ᵐ u ∂(gaussianTrial n p₁ p₂ P₁P).P_U,
      (gaussianTrial n p₁ p₂ P₁P).P_Y2_given_U N₂ u =
        isotropicGaussian u (P₁P + 1 + N₂ + p₂) := by
  filter_upwards [gaussianTrial_P_T_given_U_ae (n:=n) h hN₂] with u hu
  rw [Trial.P_Y2_given_U, addIndependent_apply, hu]
  change independentSum (isotropicGaussian u (P₁P+1+N₂)) (isotropicGaussian 0 p₂) = _
  rw [independentSum_isotropicGaussian _ _ (by linarith [h.2.2.1]) h.2.1]
  simp

/-- Every coordinate of an isotropic Gaussian is the expected real Gaussian. -/
theorem isotropicGaussian_map_coord {n : ℕ} (m : Block n) {v : ℝ} (hv : 0 ≤ v) (i : Fin n) :
    (isotropicGaussian m v).map (fun x => x i) = gaussianReal (m i) v.toNNReal := by
  unfold isotropicGaussian
  simpa using (measurePreserving_eval_multivariateGaussian (μ := m) (i := i)
    (isotropic_posSemidef hv)).map_eq

/-- The total second moment of a centered isotropic Gaussian is its dimension
multiplied by its scalar variance. -/
theorem secondMoment_isotropicGaussian_zero {n : ℕ} {v : ℝ} (hv : 0 ≤ v) :
    secondMoment (isotropicGaussian (0 : Block n) v) = (n : ℝ) * v := by
  let P := isotropicGaussian (0 : Block n) v
  have hmap (i : Fin n) : P.map (fun x => x i) = gaussianReal 0 v.toNNReal := by
    simpa [P] using isotropicGaussian_map_coord (0 : Block n) hv i
  have hcoord_integrable (i : Fin n) : Integrable (fun x : Block n => (x i)^2) P := by
    have h : Integrable (fun x : ℝ => x^2) (gaussianReal 0 v.toNNReal) :=
      (memLp_id_gaussianReal 2).integrable_sq
    rw [← hmap i] at h
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).1 h
  have hcoord (i : Fin n) : (∫ x : Block n, (x i)^2 ∂P) = v := by
    calc
      _ = ∫ y : ℝ, y^2 ∂(P.map (fun x => x i)) := by
        rw [integral_map (by fun_prop) (by fun_prop)]
      _ = v := by
        rw [hmap i]
        have h := variance_id_gaussianReal (μ:=0) (v:=v.toNNReal)
        rw [variance_eq_integral (by fun_prop)] at h
        simpa [integral_id_gaussianReal, Real.coe_toNNReal _ hv] using h
  change (∫ x, ‖x‖^2 ∂P) = _
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => hcoord_integrable i)]
  simp [hcoord]

/-- The prescribed Gaussian first-user trial power is the actual second moment. -/
theorem gaussianTrial_power_X1 {n : ℕ} {p₁ p₂ P₁P : ℝ}
    (h : GaussianFeasible p₁ p₂ P₁P) :
    secondMoment (gaussianTrial n p₁ p₂ P₁P).P_X1 = (n : ℝ) * p₁ := by
  rw [gaussianTrial_P_X1 h, secondMoment_isotropicGaussian_zero h.1]

/-- The prescribed Gaussian second-user trial power is the actual second moment. -/
theorem gaussianTrial_power_X2 {n : ℕ} {p₁ p₂ P₁P : ℝ}
    (h : GaussianFeasible p₁ p₂ P₁P) :
    secondMoment (gaussianTrial n p₁ p₂ P₁P).P_X2 = (n : ℝ) * p₂ :=
  secondMoment_isotropicGaussian_zero h.2.1

/-- This is the textbook isotropic Gaussian differential-entropy formula.
It is left as an explicit analytic hypothesis here, not an axiom. -/
def GaussianEntropyFormula (n : ℕ) : Prop :=
  ∀ (m : Block n) (v : ℝ), 0 < v →
    differentialEntropy (isotropicGaussian m v) = gaussianEntropy n v

/-- Once the Gaussian entropy formula is proved, a conditional Gaussian with
fixed covariance has the same entropy in every auxiliary state. -/
theorem conditional_gaussianEntropy {n : ℕ} (hEntropy : GaussianEntropyFormula n)
    (μ : Measure (Block n)) [IsProbabilityMeasure μ] (κ : Kernel (Block n) (Block n))
    (v : ℝ) (hv : 0 < v) (hκ : ∀ᵐ u ∂μ, κ u = isotropicGaussian u v) :
    conditionalDifferentialEntropy μ κ = gaussianEntropy n v := by
  unfold conditionalDifferentialEntropy
  have hEq : (fun u => differentialEntropy (κ u)) =ᵐ[μ] fun _ => gaussianEntropy n v := by
    filter_upwards [hκ] with u hu
    rw [hu, hEntropy u v hv]
  rw [integral_congr_ae hEq]
  simp

/-- Evaluation of the actual Gaussian trial, conditional only on the
standard positive-variance Gaussian differential-entropy formula. -/
theorem gaussianTrial_F_of_entropyFormula {n : ℕ} (hEntropy : GaussianEntropyFormula n)
    (β N₂ «λ₁» «λ₂» p₁ p₂ P₁P : ℝ) (h : GaussianFeasible p₁ p₂ P₁P) (hN₂ : 0 < N₂) :
    F β N₂ «λ₁» «λ₂» (gaussianTrial n p₁ p₂ P₁P) =
      F_G n β N₂ «λ₁» «λ₂» p₁ p₂ P₁P := by
  let t := gaussianTrial n p₁ p₂ P₁P
  have h₁ : conditionalDifferentialEntropy t.P_U t.P_Y1_given_U =
      gaussianEntropy n (P₁P+1) :=
    conditional_gaussianEntropy hEntropy _ _ _ (by linarith [h.2.2.1])
      (gaussianTrial_P_Y1_given_U_ae h)
  have hT : conditionalDifferentialEntropy t.P_U (t.P_T_given_U N₂) =
      gaussianEntropy n (P₁P+1+N₂) :=
    conditional_gaussianEntropy hEntropy _ _ _ (by linarith [h.2.2.1])
      (gaussianTrial_P_T_given_U_ae h hN₂.le)
  have h₂ : conditionalDifferentialEntropy t.P_U (t.P_Y2_given_U N₂) =
      gaussianEntropy n (P₁P+1+N₂+p₂) :=
    conditional_gaussianEntropy hEntropy _ _ _ (by linarith [h.2.2.1, h.2.1])
      (gaussianTrial_P_Y2_given_U_ae h hN₂.le)
  have hY2 : differentialEntropy (t.P_Y2 N₂) = gaussianEntropy n (p₁+1+N₂+p₂) := by
    change differentialEntropy ((gaussianTrial n p₁ p₂ P₁P).P_Y2 N₂) = _
    rw [gaussianTrial_P_Y2 h hN₂.le, hEntropy _ _ (by linarith [h.1, h.2.1])]
  change F β N₂ «λ₁» «λ₂» t = _
  unfold F F_G
  rw [hY2, h₂, h₁, hT]
  change _ - «λ₁» * secondMoment (gaussianTrial n p₁ p₂ P₁P).P_X1 -
    «λ₂» * secondMoment (gaussianTrial n p₁ p₂ P₁P).P_X2 = _
  rw [gaussianTrial_power_X1 h, gaussianTrial_power_X2 h]
  ring

/-- The top-level realization condition follows from the Gaussian entropy formula. -/
theorem gaussianValues_subset_trialValues_of_entropyFormula (n : ℕ)
    (hEntropy : GaussianEntropyFormula n) (β N₂ «λ₁» «λ₂» : ℝ) (hN₂ : 0 < N₂) :
    gaussianValues n β N₂ «λ₁» «λ₂» ⊆ trialValues n β N₂ «λ₁» «λ₂» := by
  rintro x ⟨p₁,p₂,P₁P,h,rfl⟩
  exact ⟨Block n, inferInstance, gaussianTrial n p₁ p₂ P₁P,
    (gaussianTrial_F_of_entropyFormula hEntropy β N₂ «λ₁» «λ₂» p₁ p₂ P₁P h hN₂).symm⟩

/-- Gaussian smoothing preserves a finite second moment for every trial.
The next theorem for Y₂ thereby also covers the additional independent input. -/
theorem Trial.finiteMoment_Y1 {n : ℕ} {U : Type*} [MeasurableSpace U] (t : Trial n U) :
    HasFiniteSecondMoment t.P_Y1 := by
  unfold Trial.P_Y1 Trial.P_Y1_given_U
  rw [bind_addIndependent]
  exact independentSum_finiteSecondMoment t.P_X1 (isotropicGaussian 0 1)
    t.finitePower_X1 (isotropicGaussian_finiteSecondMoment 0 1)

theorem Trial.finiteMoment_T {n : ℕ} {U : Type*} [MeasurableSpace U]
    (t : Trial n U) (N₂ : ℝ) : HasFiniteSecondMoment (t.P_T N₂) := by
  unfold Trial.P_T Trial.P_T_given_U
  rw [bind_addIndependent]
  exact independentSum_finiteSecondMoment t.P_Y1 (isotropicGaussian 0 N₂)
    t.finiteMoment_Y1 (isotropicGaussian_finiteSecondMoment 0 N₂)

theorem Trial.finiteMoment_Y2 {n : ℕ} {U : Type*} [MeasurableSpace U]
    (t : Trial n U) (N₂ : ℝ) : HasFiniteSecondMoment (t.P_Y2 N₂) := by
  unfold Trial.P_Y2 Trial.P_Y2_given_U
  rw [bind_addIndependent]
  exact independentSum_finiteSecondMoment (t.P_T N₂) t.P_X2
    (t.finiteMoment_T N₂) t.finitePower_X2

theorem Trial.finiteMoment_Y1_given_U_ae {n : ℕ} {U : Type*} [MeasurableSpace U]
    (t : Trial n U) : ∀ᵐ u ∂t.P_U, HasFiniteSecondMoment (t.P_Y1_given_U u) :=
  Measure.ae_integrable_of_integrable_comp t.finiteMoment_Y1

theorem Trial.finiteMoment_T_given_U_ae {n : ℕ} {U : Type*} [MeasurableSpace U]
    (t : Trial n U) (N₂ : ℝ) : ∀ᵐ u ∂t.P_U, HasFiniteSecondMoment (t.P_T_given_U N₂ u) :=
  Measure.ae_integrable_of_integrable_comp (t.finiteMoment_T N₂)

theorem Trial.finiteMoment_Y2_given_U_ae {n : ℕ} {U : Type*} [MeasurableSpace U]
    (t : Trial n U) (N₂ : ℝ) : ∀ᵐ u ∂t.P_U, HasFiniteSecondMoment (t.P_Y2_given_U N₂ u) :=
  Measure.ae_integrable_of_integrable_comp (t.finiteMoment_Y2 N₂)

end GaussianZ.V11
