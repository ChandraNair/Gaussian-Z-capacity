import GaussianZ.Analysis.SubGaussianMoments
import GaussianZ.Analysis.OUDissipationAssembly
import GaussianZ.Analysis.OUThirdMoment

namespace GaussianZ.OUModel.Dissipation

noncomputable section
set_option maxHeartbeats 800000

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
open GaussianZ.OUModel GaussianZ.OUModel.DeBruijn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The scalar bracket in the first OU Gaussian time derivative. -/
def ouDensityBracket (z : ℝ) (h y : E) : ℝ :=
  (Module.finrank ℝ E : ℝ) / (2 * (1 - z)) +
    inner ℝ (y - Real.sqrt z • h) h / (2 * Real.sqrt z * (1 - z)) -
    ‖y - Real.sqrt z • h‖ ^ 2 / (2 * (1 - z) ^ 2)

/-- Its exact time derivative. -/
def ouDensityBracketDeriv (z : ℝ) (h y : E) : ℝ :=
  (Module.finrank ℝ E : ℝ) / (2 * (1 - z) ^ 2) -
    ‖h‖ ^ 2 / (4 * z * (1 - z)) -
    inner ℝ (y - Real.sqrt z • h) h /
      (4 * z * Real.sqrt z * (1 - z)) +
    inner ℝ (y - Real.sqrt z • h) h /
      (Real.sqrt z * (1 - z) ^ 2) -
    ‖y - Real.sqrt z • h‖ ^ 2 / (1 - z) ^ 3

/-- The exact second time derivative of one OU Gaussian kernel. -/
def ouGaussianDensitySecondDeriv (z : ℝ) (h y : E) : ℝ :=
  ouGaussianDensity z h y *
    (ouDensityBracketDeriv z h y + (ouDensityBracket z h y) ^ 2)

lemma ouGaussianDensityDeriv_eq_mul_bracket (z : ℝ) (h y : E) :
    ouGaussianDensityDeriv z h y =
      ouGaussianDensity z h y * ouDensityBracket z h y := rfl

lemma hasDerivAt_ouDensityBracket {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (h y : E) :
    HasDerivAt (fun w ↦ ouDensityBracket w h y)
      (ouDensityBracketDeriv z h y) z := by
  have hs : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have hv : 0 < 1 - z := sub_pos.mpr hz1
  have hm := (Real.hasDerivAt_sqrt hz0.ne').smul_const h
  have hR := (hasDerivAt_const z y).sub hm
  have hu := hR.inner ℝ (hasDerivAt_const z h)
  have hq := hR.norm_sq
  have hA := (hasDerivAt_const z (Module.finrank ℝ E : ℝ)).div
    (((hasDerivAt_id z).const_sub (1 : ℝ)).const_mul 2) (by dsimp; positivity)
  have hI := hu.div (((Real.hasDerivAt_sqrt hz0.ne').const_mul 2).mul
    ((hasDerivAt_id z).const_sub (1 : ℝ))) (by dsimp; positivity)
  have hQ := hq.div ((((hasDerivAt_id z).const_sub (1 : ℝ)).pow 2).const_mul 2)
    (by dsimp; positivity)
  have hout := (hA.add hI).sub hQ
  convert hout using 1
  · funext w
    rfl
  dsimp [ouDensityBracketDeriv]
  simp only [id_eq, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply,
    zero_sub, inner_zero_right, inner_neg_right, zero_add,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    smul_eq_mul, inner_neg_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos hs] at *
  have hs2 : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz0.le
  have hs3 : Real.sqrt z ^ 3 = z * Real.sqrt z := by
    calc
      Real.sqrt z ^ 3 = Real.sqrt z ^ 2 * Real.sqrt z := by ring
      _ = _ := by rw [hs2]
  field_simp
  ring_nf
  simp only [hs3, hs2]
  ring

lemma hasDerivAt_ouGaussianDensityDeriv {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (h y : E) :
    HasDerivAt (fun w ↦ ouGaussianDensityDeriv w h y)
      (ouGaussianDensitySecondDeriv z h y) z := by
  have hd := hasDerivAt_ouGaussianDensity (E := E) hz0 hz1 h y
  have hb := hasDerivAt_ouDensityBracket (E := E) hz0 hz1 h y
  have hp := hd.mul hb
  apply hp.congr_deriv
  rw [ouGaussianDensitySecondDeriv, ouGaussianDensityDeriv_eq_mul_bracket]
  ring

end
end GaussianZ.OUModel.Dissipation

#print axioms GaussianZ.OUModel.Dissipation.hasDerivAt_ouDensityBracket
#print axioms GaussianZ.OUModel.Dissipation.hasDerivAt_ouGaussianDensityDeriv

namespace GaussianZ.OUModel.Dissipation

noncomputable section
set_option maxHeartbeats 800000

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
open GaussianZ.OUModel GaussianZ.OUModel.DeBruijn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma quartic_sixth_majorant {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (1 + u ^ 2 + 2 * (u * v) + v ^ 2 + (1 + u * v + v ^ 2) ^ 2) *
        (1 + 2 * (u ^ 2 + v ^ 2)) ≤
      12 * (1 + u + u ^ 2 + u ^ 3 + u ^ 4) *
        (1 + v + v ^ 2 + v ^ 3 + v ^ 4 + v ^ 5 + v ^ 6) := by
  have hp (i j : ℕ) : 0 ≤ u ^ i * v ^ j :=
    mul_nonneg (pow_nonneg hu _) (pow_nonneg hv _)
  nlinarith [hp 0 0, hp 0 1, hp 0 2, hp 0 3, hp 0 4, hp 0 5, hp 0 6,
    hp 1 0, hp 1 1, hp 1 2, hp 1 3, hp 1 4, hp 1 5, hp 1 6,
    hp 2 0, hp 2 1, hp 2 2, hp 2 3, hp 2 4, hp 2 5, hp 2 6,
    hp 3 0, hp 3 1, hp 3 2, hp 3 3, hp 3 4, hp 3 5, hp 3 6,
    hp 4 0, hp 4 1, hp 4 2, hp 4 3, hp 4 4, hp 4 5, hp 4 6]

lemma integrable_quartic_envelope (μ : Measure E) [IsFiniteMeasure μ]
    (hfourth : Integrable (fun h : E ↦ ‖h‖ ^ 4) μ) :
    Integrable (fun h : E ↦ 1 + ‖h‖ + ‖h‖ ^ 2 + ‖h‖ ^ 3 + ‖h‖ ^ 4) μ := by
  have hfirst : Integrable (fun h : E ↦ ‖h‖) μ := by
    have h := integrable_norm_pow_of_le (f := fun h : E ↦ h)
      (by fun_prop) (show 1 ≤ 4 by norm_num) hfourth
    simpa using h
  have hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ :=
    integrable_norm_pow_of_le (f := fun h : E ↦ h) (by fun_prop)
      (show 2 ≤ 4 by norm_num) hfourth
  have hthird : Integrable (fun h : E ↦ ‖h‖ ^ 3) μ :=
    integrable_norm_pow_of_le (f := fun h : E ↦ h) (by fun_prop)
      (show 3 ≤ 4 by norm_num) hfourth
  exact ((((integrable_const 1).add hfirst).add hsecond).add hthird).add hfourth

lemma integrable_sixth_envelope_stdGaussian :
    Integrable (fun g : E ↦
      1 + ‖g‖ + ‖g‖ ^ 2 + ‖g‖ ^ 3 + ‖g‖ ^ 4 + ‖g‖ ^ 5 + ‖g‖ ^ 6)
      (stdGaussian E) := by
  have hsixth : Integrable (fun g : E ↦ ‖g‖ ^ 6) (stdGaussian E) := by
    have hm : MemLp (id : E → E) 6 (stdGaussian E) :=
      IsGaussian.memLp_id (stdGaussian E) 6 (by simp)
    exact hm.integrable_norm_pow (by norm_num)
  have hfirst : Integrable (fun g : E ↦ ‖g‖) (stdGaussian E) := by
    have h := integrable_norm_pow_of_le (f := fun g : E ↦ g)
      (by fun_prop) (show 1 ≤ 6 by norm_num) hsixth
    simpa using h
  have hsecond : Integrable (fun g : E ↦ ‖g‖ ^ 2) (stdGaussian E) :=
    integrable_norm_pow_of_le (f := fun g : E ↦ g) (by fun_prop)
      (show 2 ≤ 6 by norm_num) hsixth
  have hthird : Integrable (fun g : E ↦ ‖g‖ ^ 3) (stdGaussian E) :=
    integrable_norm_pow_of_le (f := fun g : E ↦ g) (by fun_prop)
      (show 3 ≤ 6 by norm_num) hsixth
  have hfourth : Integrable (fun g : E ↦ ‖g‖ ^ 4) (stdGaussian E) :=
    integrable_norm_pow_of_le (f := fun g : E ↦ g) (by fun_prop)
      (show 4 ≤ 6 by norm_num) hsixth
  have hfifth : Integrable (fun g : E ↦ ‖g‖ ^ 5) (stdGaussian E) :=
    integrable_norm_pow_of_le (f := fun g : E ↦ g) (by fun_prop)
      (show 5 ≤ 6 by norm_num) hsixth
  exact ((((((integrable_const 1).add hfirst).add hsecond).add hthird).add
    hfourth).add hfifth).add hsixth

end
end GaussianZ.OUModel.Dissipation

#print axioms GaussianZ.OUModel.Dissipation.quartic_sixth_majorant
#print axioms GaussianZ.OUModel.Dissipation.integrable_quartic_envelope
#print axioms GaussianZ.OUModel.Dissipation.integrable_sixth_envelope_stdGaussian

namespace GaussianZ.OUModel.Dissipation

noncomputable section
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
open GaussianZ.OUModel GaussianZ.OUModel.DeBruijn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Time-dependent coefficient for the first derivative bracket. -/
def ouFirstTimeConstant (z : ℝ) : ℝ :=
  (Module.finrank ℝ E : ℝ) / (2 * (1 - z)) +
    1 / (2 * Real.sqrt z * (1 - z)) + 1 / (2 * (1 - z) ^ 2)

/-- Time-dependent coefficient for the second derivative bracket. -/
def ouSecondTimeConstant (z : ℝ) : ℝ :=
  (Module.finrank ℝ E : ℝ) / (2 * (1 - z) ^ 2) +
    1 / (4 * z * (1 - z)) + 1 / (4 * z * Real.sqrt z * (1 - z)) +
    1 / (Real.sqrt z * (1 - z) ^ 2) + 1 / (1 - z) ^ 3


/-- Uniform coefficient on `0 < a ≤ z ≤ b < 1` for the first bracket. -/
def ouFirstInteriorConstant (a b : ℝ) : ℝ :=
  (Module.finrank ℝ E : ℝ) / (2 * (1 - b)) +
    1 / (2 * Real.sqrt a * (1 - b)) + 1 / (2 * (1 - b) ^ 2)

/-- Uniform coefficient on `0 < a ≤ z ≤ b < 1` for the second bracket. -/
def ouSecondInteriorConstant (a b : ℝ) : ℝ :=
  (Module.finrank ℝ E : ℝ) / (2 * (1 - b) ^ 2) +
    1 / (4 * a * (1 - b)) + 1 / (4 * a * Real.sqrt a * (1 - b)) +
    1 / (Real.sqrt a * (1 - b) ^ 2) + 1 / (1 - b) ^ 3

/-- Fixed-time joint integrability and an explicit section-L1 bound for the
second OU kernel derivative with quadratic output weight. -/
lemma secondDeriv_joint_data
    (μ : Measure E) [IsProbabilityMeasure μ] {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1)
    (hfourth : Integrable (fun h : E ↦ ‖h‖ ^ 4) μ) :
    Integrable (fun p : E × E ↦
      ouGaussianDensitySecondDeriv z p.2 p.1 * (1 + ‖p.1‖ ^ 2))
      (volume.prod μ) ∧
    (∫ p : E × E, ‖ouGaussianDensitySecondDeriv z p.2 p.1 *
        (1 + ‖p.1‖ ^ 2)‖ ∂volume.prod μ) ≤
      (12 * (ouSecondTimeConstant (E := E) z + ouFirstTimeConstant (E := E) z ^ 2)) *
        (∫ h : E, (1 + ‖h‖ + ‖h‖ ^ 2 + ‖h‖ ^ 3 + ‖h‖ ^ 4) ∂μ) *
        (∫ g : E, (1 + ‖g‖ + ‖g‖ ^ 2 + ‖g‖ ^ 3 + ‖g‖ ^ 4 + ‖g‖ ^ 5 + ‖g‖ ^ 6)
          ∂stdGaussian E) := by
  let a : ℝ := Real.sqrt z
  let v : ℝ≥0 := ouNoiseVariance z
  let s : ℝ := Real.sqrt (v : ℝ)
  let A : ℝ := ouFirstTimeConstant (E := E) z
  let A₂ : ℝ := ouSecondTimeConstant (E := E) z
  let Q : E × E → ℝ := fun p ↦
    (ouDensityBracketDeriv z p.2 p.1 + (ouDensityBracket z p.2 p.1) ^ 2) *
      (1 + ‖p.1‖ ^ 2)
  have ha : 0 < a := Real.sqrt_pos.mpr hz0
  have ha1 : a ≤ 1 := Real.sqrt_le_one.mpr hz1.le
  have hvreal : (v : ℝ) = 1 - z := ouNoiseVariance_coe hz1.le
  have hvpos : 0 < (v : ℝ) := by rw [hvreal]; exact sub_pos.mpr hz1
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    rw [hvreal]
    linarith
  have hA : 0 < A := by dsimp [A, ouFirstTimeConstant]; positivity
  have hA₂ : 0 < A₂ := by dsimp [A₂, ouSecondTimeConstant]; positivity
  have hAd : (Module.finrank ℝ E : ℝ) / (2 * (1 - z)) ≤ A := by
    dsimp [A, ouFirstTimeConstant]
    have h₁ : 0 ≤ 1 / (2 * Real.sqrt z * (1 - z)) := by positivity
    have h₂ : 0 ≤ 1 / (2 * (1 - z) ^ 2) := by positivity
    linarith
  have hAi : 1 / (2 * Real.sqrt z * (1 - z)) ≤ A := by
    dsimp [A, ouFirstTimeConstant]
    have h₁ : 0 ≤ (Module.finrank ℝ E : ℝ) / (2 * (1 - z)) := by positivity
    have h₂ : 0 ≤ 1 / (2 * (1 - z) ^ 2) := by positivity
    linarith
  have hAq : 1 / (2 * (1 - z) ^ 2) ≤ A := by
    dsimp [A, ouFirstTimeConstant]
    have h₁ : 0 ≤ (Module.finrank ℝ E : ℝ) / (2 * (1 - z)) := by positivity
    have h₂ : 0 ≤ 1 / (2 * Real.sqrt z * (1 - z)) := by positivity
    linarith
  have hA₂d : (Module.finrank ℝ E : ℝ) / (2 * (1 - z) ^ 2) ≤ A₂ := by
    dsimp [A₂, ouSecondTimeConstant]
    have h : 0 ≤ 1 / (4 * z * (1 - z)) + 1 / (4 * z * Real.sqrt z * (1 - z)) +
    1 / (Real.sqrt z * (1 - z) ^ 2) + 1 / (1 - z) ^ 3 := by positivity
    linarith
  have hA₂h : 1 / (4 * z * (1 - z)) ≤ A₂ := by
    dsimp [A₂, ouSecondTimeConstant]
    have h : 0 ≤ (Module.finrank ℝ E : ℝ) / (2 * (1 - z) ^ 2) + 1 / (4 * z * Real.sqrt z * (1 - z)) +
    1 / (Real.sqrt z * (1 - z) ^ 2) + 1 / (1 - z) ^ 3 := by positivity
    linarith
  have hA₂i₁ : 1 / (4 * z * Real.sqrt z * (1 - z)) ≤ A₂ := by
    dsimp [A₂, ouSecondTimeConstant]
    have h : 0 ≤ (Module.finrank ℝ E : ℝ) / (2 * (1 - z) ^ 2) + 1 / (4 * z * (1 - z)) +
    1 / (Real.sqrt z * (1 - z) ^ 2) + 1 / (1 - z) ^ 3 := by positivity
    linarith
  have hA₂i₂ : 1 / (Real.sqrt z * (1 - z) ^ 2) ≤ A₂ := by
    dsimp [A₂, ouSecondTimeConstant]
    have h : 0 ≤ (Module.finrank ℝ E : ℝ) / (2 * (1 - z) ^ 2) + 1 / (4 * z * (1 - z)) +
    1 / (4 * z * Real.sqrt z * (1 - z)) + 1 / (1 - z) ^ 3 := by positivity
    linarith
  have hA₂q : 1 / (1 - z) ^ 3 ≤ A₂ := by
    dsimp [A₂, ouSecondTimeConstant]
    have h : 0 ≤ (Module.finrank ℝ E : ℝ) / (2 * (1 - z) ^ 2) + 1 / (4 * z * (1 - z)) +
    1 / (4 * z * Real.sqrt z * (1 - z)) + 1 / (Real.sqrt z * (1 - z) ^ 2) := by positivity
    linarith
  have hH := integrable_quartic_envelope μ hfourth
  have hG := integrable_sixth_envelope_stdGaussian (E := E)
  have hrnorm (g : E) : ‖s • g‖ ≤ ‖g‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs1 (norm_nonneg g)
  have hinner (h g : E) : ‖inner ℝ (s • g) h‖ ≤ ‖h‖ * ‖g‖ := by
    calc
      ‖inner ℝ (s • g) h‖ ≤ ‖s • g‖ * ‖h‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖g‖ * ‖h‖ := mul_le_mul_of_nonneg_right (hrnorm g) (norm_nonneg h)
      _ = ‖h‖ * ‖g‖ := by ring
  have hy (h g : E) : ‖a • h + s • g‖ ^ 2 ≤ 2 * (‖h‖ ^ 2 + ‖g‖ ^ 2) := by
    calc
      _ ≤ (‖a • h‖ + ‖s • g‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ (‖h‖ + ‖g‖) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity) _ 2
        have hah : ‖a • h‖ ≤ ‖h‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (norm_nonneg h)
        exact add_le_add hah (hrnorm g)
      _ ≤ _ := by nlinarith [sq_nonneg (‖h‖ - ‖g‖)]
  have hP (h g : E) : ‖ouDensityBracket z h (a • h + s • g)‖ ≤
      A * (1 + ‖h‖ * ‖g‖ + ‖g‖ ^ 2) := by
    have hD : ‖(Module.finrank ℝ E : ℝ) / (2 * (1 - z))‖ ≤ A * 1 := by
      rw [Real.norm_of_nonneg (by positivity), mul_one]
      exact hAd
    have hI : ‖inner ℝ (s • g) h / (2 * Real.sqrt z * (1 - z))‖ ≤
        A * (‖h‖ * ‖g‖) := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity :
        0 < 2 * Real.sqrt z * (1 - z))]
      calc
        _ ≤ (‖h‖ * ‖g‖) / (2 * Real.sqrt z * (1 - z)) :=
          div_le_div_of_nonneg_right (hinner h g) (by positivity)
        _ = (1 / (2 * Real.sqrt z * (1 - z))) * (‖h‖ * ‖g‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hAi (by positivity)
    have hQ : ‖‖s • g‖ ^ 2 / (2 * (1 - z) ^ 2)‖ ≤ A * ‖g‖ ^ 2 := by
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        _ ≤ ‖g‖ ^ 2 / (2 * (1 - z) ^ 2) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hrnorm g) 2)
            (by positivity)
        _ = (1 / (2 * (1 - z) ^ 2)) * ‖g‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hAq (by positivity)
    dsimp [ouDensityBracket, a]
    simp only [add_sub_cancel_left]
    calc
      _ ≤ ‖(Module.finrank ℝ E : ℝ) / (2 * (1 - z)) +
          inner ℝ (s • g) h / (2 * Real.sqrt z * (1 - z))‖ +
          ‖‖s • g‖ ^ 2 / (2 * (1 - z) ^ 2)‖ := norm_sub_le _ _
      _ ≤ (‖(Module.finrank ℝ E : ℝ) / (2 * (1 - z))‖ +
          ‖inner ℝ (s • g) h / (2 * Real.sqrt z * (1 - z))‖) +
          ‖‖s • g‖ ^ 2 / (2 * (1 - z) ^ 2)‖ := add_le_add (norm_add_le _ _) (le_refl _)
      _ ≤ A * 1 + A * (‖h‖ * ‖g‖) + A * ‖g‖ ^ 2 :=
        add_le_add (add_le_add hD hI) hQ
      _ = _ := by ring
  have hP' (h g : E) : ‖ouDensityBracketDeriv z h (a • h + s • g)‖ ≤
      A₂ * (1 + ‖h‖ ^ 2 + 2 * (‖h‖ * ‖g‖) + ‖g‖ ^ 2) := by
    have hD : ‖(Module.finrank ℝ E : ℝ) / (2 * (1 - z) ^ 2)‖ ≤ A₂ * 1 := by
      rw [Real.norm_of_nonneg (by positivity), mul_one]
      exact hA₂d
    have hH₂ : ‖‖h‖ ^ 2 / (4 * z * (1 - z))‖ ≤ A₂ * ‖h‖ ^ 2 := by
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        _ = (1 / (4 * z * (1 - z))) * ‖h‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hA₂h (by positivity)
    have hI₁ : ‖inner ℝ (s • g) h /
        (4 * z * Real.sqrt z * (1 - z))‖ ≤ A₂ * (‖h‖ * ‖g‖) := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity :
        0 < 4 * z * Real.sqrt z * (1 - z))]
      calc
        _ ≤ (‖h‖ * ‖g‖) / (4 * z * Real.sqrt z * (1 - z)) :=
          div_le_div_of_nonneg_right (hinner h g) (by positivity)
        _ = (1 / (4 * z * Real.sqrt z * (1 - z))) * (‖h‖ * ‖g‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hA₂i₁ (by positivity)
    have hI₂ : ‖inner ℝ (s • g) h /
        (Real.sqrt z * (1 - z) ^ 2)‖ ≤ A₂ * (‖h‖ * ‖g‖) := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity :
        0 < Real.sqrt z * (1 - z) ^ 2)]
      calc
        _ ≤ (‖h‖ * ‖g‖) / (Real.sqrt z * (1 - z) ^ 2) :=
          div_le_div_of_nonneg_right (hinner h g) (by positivity)
        _ = (1 / (Real.sqrt z * (1 - z) ^ 2)) * (‖h‖ * ‖g‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hA₂i₂ (by positivity)
    have hQ : ‖‖s • g‖ ^ 2 / (1 - z) ^ 3‖ ≤ A₂ * ‖g‖ ^ 2 := by
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        _ ≤ ‖g‖ ^ 2 / (1 - z) ^ 3 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hrnorm g) 2)
            (by positivity)
        _ = (1 / (1 - z) ^ 3) * ‖g‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hA₂q (by positivity)
    dsimp [ouDensityBracketDeriv, a]
    simp only [add_sub_cancel_left]
    calc
      _ ≤ ‖(Module.finrank ℝ E : ℝ) / (2 * (1 - z) ^ 2) -
          ‖h‖ ^ 2 / (4 * z * (1 - z)) -
          inner ℝ (s • g) h / (4 * z * Real.sqrt z * (1 - z)) +
          inner ℝ (s • g) h / (Real.sqrt z * (1 - z) ^ 2)‖ +
          ‖‖s • g‖ ^ 2 / (1 - z) ^ 3‖ := norm_sub_le _ _
      _ ≤ (‖(Module.finrank ℝ E : ℝ) / (2 * (1 - z) ^ 2) -
          ‖h‖ ^ 2 / (4 * z * (1 - z)) -
          inner ℝ (s • g) h / (4 * z * Real.sqrt z * (1 - z))‖ +
          ‖inner ℝ (s • g) h / (Real.sqrt z * (1 - z) ^ 2)‖) +
          ‖‖s • g‖ ^ 2 / (1 - z) ^ 3‖ :=
        add_le_add (norm_add_le _ _) (le_refl _)
      _ ≤ ((‖(Module.finrank ℝ E : ℝ) / (2 * (1 - z) ^ 2) -
          ‖h‖ ^ 2 / (4 * z * (1 - z))‖ +
          ‖inner ℝ (s • g) h / (4 * z * Real.sqrt z * (1 - z))‖) +
          ‖inner ℝ (s • g) h / (Real.sqrt z * (1 - z) ^ 2)‖) +
          ‖‖s • g‖ ^ 2 / (1 - z) ^ 3‖ := by
        gcongr
        exact norm_sub_le _ _
      _ ≤ (((‖(Module.finrank ℝ E : ℝ) / (2 * (1 - z) ^ 2)‖ +
          ‖‖h‖ ^ 2 / (4 * z * (1 - z))‖) +
          ‖inner ℝ (s • g) h / (4 * z * Real.sqrt z * (1 - z))‖) +
          ‖inner ℝ (s • g) h / (Real.sqrt z * (1 - z) ^ 2)‖) +
          ‖‖s • g‖ ^ 2 / (1 - z) ^ 3‖ := by
        gcongr
        exact norm_sub_le _ _
      _ ≤ (((A₂ * 1 + A₂ * ‖h‖ ^ 2) + A₂ * (‖h‖ * ‖g‖)) +
          A₂ * (‖h‖ * ‖g‖)) + A₂ * ‖g‖ ^ 2 := by gcongr
      _ = _ := by ring
  have hmajor (h g : E) : ‖Q (a • h + s • g, h)‖ ≤
      (12 * (A₂ + A ^ 2)) *
        ((1 + ‖h‖ + ‖h‖ ^ 2 + ‖h‖ ^ 3 + ‖h‖ ^ 4) *
          (1 + ‖g‖ + ‖g‖ ^ 2 + ‖g‖ ^ 3 + ‖g‖ ^ 4 + ‖g‖ ^ 5 + ‖g‖ ^ 6)) := by
    have hPs : ‖ouDensityBracket z h (a • h + s • g)‖ ^ 2 ≤
        A ^ 2 * (1 + ‖h‖ * ‖g‖ + ‖g‖ ^ 2) ^ 2 := by
      calc
        _ ≤ (A * (1 + ‖h‖ * ‖g‖ + ‖g‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hP h g) 2
        _ = _ := by ring
    have hsum : ‖ouDensityBracketDeriv z h (a • h + s • g) +
        (ouDensityBracket z h (a • h + s • g)) ^ 2‖ ≤
        (A₂ + A ^ 2) * ((1 + ‖h‖ ^ 2 + 2 * (‖h‖ * ‖g‖) + ‖g‖ ^ 2) +
          (1 + ‖h‖ * ‖g‖ + ‖g‖ ^ 2) ^ 2) := by
      calc
        _ ≤ ‖ouDensityBracketDeriv z h (a • h + s • g)‖ +
            ‖(ouDensityBracket z h (a • h + s • g)) ^ 2‖ := norm_add_le _ _
        _ = ‖ouDensityBracketDeriv z h (a • h + s • g)‖ +
            ‖ouDensityBracket z h (a • h + s • g)‖ ^ 2 := by
          simp only [Real.norm_eq_abs, abs_pow]
        _ ≤ A₂ * (1 + ‖h‖ ^ 2 + 2 * (‖h‖ * ‖g‖) + ‖g‖ ^ 2) +
            A ^ 2 * (1 + ‖h‖ * ‖g‖ + ‖g‖ ^ 2) ^ 2 := add_le_add (hP' h g) hPs
        _ ≤ _ := by
          have h₁ : 0 ≤ A₂ * (1 + ‖h‖ * ‖g‖ + ‖g‖ ^ 2) ^ 2 :=
            mul_nonneg hA₂.le (sq_nonneg _)
          have h₂ : 0 ≤ A ^ 2 *
              (1 + ‖h‖ ^ 2 + 2 * (‖h‖ * ‖g‖) + ‖g‖ ^ 2) :=
            mul_nonneg (sq_nonneg A) (by positivity)
          nlinarith
    dsimp [Q, a]
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 + ‖a • h + s • g‖ ^ 2 by positivity)]
    calc
      _ ≤ ((A₂ + A ^ 2) * ((1 + ‖h‖ ^ 2 + 2 * (‖h‖ * ‖g‖) + ‖g‖ ^ 2) +
          (1 + ‖h‖ * ‖g‖ + ‖g‖ ^ 2) ^ 2)) *
          (1 + 2 * (‖h‖ ^ 2 + ‖g‖ ^ 2)) :=
        mul_le_mul hsum (add_le_add (le_refl 1) (hy h g)) (by positivity) (by positivity)
      _ ≤ (A₂ + A ^ 2) * (12 *
          ((1 + ‖h‖ + ‖h‖ ^ 2 + ‖h‖ ^ 3 + ‖h‖ ^ 4) *
            (1 + ‖g‖ + ‖g‖ ^ 2 + ‖g‖ ^ 3 + ‖g‖ ^ 4 + ‖g‖ ^ 5 + ‖g‖ ^ 6))) := by
        conv_lhs => rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hp := quartic_sixth_majorant (norm_nonneg h) (norm_nonneg g)
        nlinarith [sq_nonneg (1 + ‖h‖ * ‖g‖ + ‖g‖ ^ 2),
          mul_nonneg (norm_nonneg h) (norm_nonneg g)]
      _ = _ := by ring
  have hpre : Integrable (fun p : E × E ↦ Q (a • p.1 + s • p.2, p.1))
      (μ.prod (stdGaussian E)) := by
    apply ((hH.mul_prod hG).const_mul (12 * (A₂ + A ^ 2))).mono'
    · dsimp [Q, ouDensityBracketDeriv, ouDensityBracket]
      fun_prop
    · filter_upwards with p
      exact hmajor p.1 p.2
  have hi : Integrable Q (vectorInputOutputLaw μ a v) := by
    unfold vectorInputOutputLaw
    apply (integrable_map_measure (μ := μ.prod (stdGaussian E))
      (f := fun p : E × E ↦ (a • p.1 + s • p.2, p.1)) (g := Q)
      (by dsimp [Q, ouDensityBracketDeriv, ouDensityBracket]; fun_prop)
      (by fun_prop)).2
    exact hpre
  letI : NeZero v := ⟨ouNoiseVariance_ne_zero hz1⟩
  rw [vectorInputOutputLaw_eq_withDensity, integrable_withDensity_iff
    (measurable_vectorGaussianDensity_outputInput a v).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hi
  have hf : Integrable (fun p : E × E ↦
      ouGaussianDensitySecondDeriv z p.2 p.1 * (1 + ‖p.1‖ ^ 2))
      (volume.prod μ) := by
    apply hi.congr
    filter_upwards with p
    rw [ENNReal.toReal_ofReal (vectorGaussianDensity_pos (NeZero.ne v) _ _).le]
    dsimp [Q, ouGaussianDensitySecondDeriv, ouGaussianDensity]
    change _ = vectorGaussianDensity v (Real.sqrt z • p.2) p.1 * _ * _
    dsimp [a] at *
    ring
  refine ⟨hf, ?_⟩
  let T : E × E → E × E := fun p ↦ (a • p.1 + s • p.2, p.1)
  have hQm : AEStronglyMeasurable (fun p : E × E ↦ ‖Q p‖)
      (vectorInputOutputLaw μ a v) := by
    apply Measurable.aestronglyMeasurable
    dsimp [Q, ouDensityBracketDeriv, ouDensityBracket]
    fun_prop
  have heq_map : (∫ p : E × E, ‖Q p‖ ∂vectorInputOutputLaw μ a v) =
      ∫ p : E × E, ‖Q (T p)‖ ∂μ.prod (stdGaussian E) := by
    unfold vectorInputOutputLaw
    exact integral_map (by fun_prop) hQm
  have heq_density : (∫ p : E × E, ‖ouGaussianDensitySecondDeriv z p.2 p.1 *
        (1 + ‖p.1‖ ^ 2)‖ ∂volume.prod μ) =
      ∫ p : E × E, ‖Q p‖ ∂vectorInputOutputLaw μ a v := by
    rw [vectorInputOutputLaw_eq_withDensity,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_vectorGaussianDensity_outputInput a v).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with p
    rw [ENNReal.toReal_ofReal (vectorGaussianDensity_pos (NeZero.ne v) _ _).le]
    dsimp [ouGaussianDensitySecondDeriv, Q, ouGaussianDensity, v, a]
    change ‖(vectorGaussianDensity v (a • p.2) p.1 *
      (ouDensityBracketDeriv z p.2 p.1 + (ouDensityBracket z p.2 p.1) ^ 2)) *
        (1 + ‖p.1‖ ^ 2)‖ = _
    simp only [norm_mul, Real.norm_of_nonneg (vectorGaussianDensity_nonneg _ _ _),
      smul_eq_mul]
    rw [abs_mul]
    simp only [Real.norm_eq_abs]
    ring
  rw [heq_density, heq_map]
  calc
    _ ≤ ∫ p : E × E, (12 * (A₂ + A ^ 2)) *
        ((1 + ‖p.1‖ + ‖p.1‖ ^ 2 + ‖p.1‖ ^ 3 + ‖p.1‖ ^ 4) *
          (1 + ‖p.2‖ + ‖p.2‖ ^ 2 + ‖p.2‖ ^ 3 + ‖p.2‖ ^ 4 + ‖p.2‖ ^ 5 + ‖p.2‖ ^ 6))
        ∂μ.prod (stdGaussian E) := by
      apply integral_mono hpre.norm ((hH.mul_prod hG).const_mul _)
      exact fun p ↦ hmajor p.1 p.2
    _ = _ := by
      rw [integral_const_mul, integral_prod_mul
        (fun h : E ↦ 1 + ‖h‖ + ‖h‖ ^ 2 + ‖h‖ ^ 3 + ‖h‖ ^ 4)
        (fun g : E ↦ 1 + ‖g‖ + ‖g‖ ^ 2 + ‖g‖ ^ 3 + ‖g‖ ^ 4 + ‖g‖ ^ 5 + ‖g‖ ^ 6)]
      dsimp [A, A₂]
      ring

end
end GaussianZ.OUModel.Dissipation

namespace GaussianZ.OUModel.Dissipation
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
open GaussianZ.OUModel GaussianZ.OUModel.DeBruijn
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma integrable_joint_ouGaussianDensitySecondDeriv_mul_quadratic
    (μ : Measure E) [IsProbabilityMeasure μ] {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1)
    (hfourth : Integrable (fun h : E ↦ ‖h‖ ^ 4) μ) :
    Integrable (fun p : E × E ↦
      ouGaussianDensitySecondDeriv z p.2 p.1 * (1 + ‖p.1‖ ^ 2))
      (volume.prod μ) :=
  (secondDeriv_joint_data μ hz0 hz1 hfourth).1

end
end GaussianZ.OUModel.Dissipation

#print axioms GaussianZ.OUModel.Dissipation.secondDeriv_joint_data
#print axioms GaussianZ.OUModel.Dissipation.integrable_joint_ouGaussianDensitySecondDeriv_mul_quadratic

namespace GaussianZ.OUModel.Dissipation
noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
open GaussianZ.OUModel GaussianZ.OUModel.DeBruijn
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma ouFirstTimeConstant_le_interior {a b z : ℝ} (ha : 0 < a) (hb : b < 1)
    (hz : z ∈ Set.Icc a b) :
    ouFirstTimeConstant (E := E) z ≤ ouFirstInteriorConstant (E := E) a b := by
  have hz0 : 0 < z := ha.trans_le hz.1
  have hz1 : z < 1 := hz.2.trans_lt hb
  have hs : Real.sqrt a ≤ Real.sqrt z := Real.sqrt_le_sqrt hz.1
  have hb0 : 0 < b := hz0.trans_le hz.2
  have hza : a ≤ z := hz.1
  have hzb : z ≤ b := hz.2
  unfold ouFirstTimeConstant ouFirstInteriorConstant
  gcongr <;> assumption

lemma ouSecondTimeConstant_le_interior {a b z : ℝ} (ha : 0 < a) (hb : b < 1)
    (hz : z ∈ Set.Icc a b) :
    ouSecondTimeConstant (E := E) z ≤ ouSecondInteriorConstant (E := E) a b := by
  have hz0 : 0 < z := ha.trans_le hz.1
  have hz1 : z < 1 := hz.2.trans_lt hb
  have hs : Real.sqrt a ≤ Real.sqrt z := Real.sqrt_le_sqrt hz.1
  have hb0 : 0 < b := hz0.trans_le hz.2
  have hza : a ≤ z := hz.1
  have hzb : z ≤ b := hz.2
  unfold ouSecondTimeConstant ouSecondInteriorConstant
  gcongr <;> assumption

/-- Genuine joint-time/output/source integrability on a compact interior time
interval.  This is stronger than a sequence of fixed-time statements and is
kept separate from the pointwise-uniform conclusion below. -/
lemma integrable_jointTime_ouGaussianDensitySecondDeriv_mul_quadratic
    (μ : Measure E) [IsProbabilityMeasure μ] {a b : ℝ}
    (ha : 0 < a) (hb : b < 1)
    (hfourth : Integrable (fun h : E ↦ ‖h‖ ^ 4) μ) :
    Integrable (fun q : ℝ × (E × E) ↦
      ouGaussianDensitySecondDeriv q.1 q.2.2 q.2.1 * (1 + ‖q.2.1‖ ^ 2))
      ((volume.restrict (Set.Icc a b)).prod (volume.prod μ)) := by
  let H : E → ℝ := fun h ↦ 1 + ‖h‖ + ‖h‖ ^ 2 + ‖h‖ ^ 3 + ‖h‖ ^ 4
  let G : E → ℝ := fun g ↦
    1 + ‖g‖ + ‖g‖ ^ 2 + ‖g‖ ^ 3 + ‖g‖ ^ 4 + ‖g‖ ^ 5 + ‖g‖ ^ 6
  let C : ℝ := 12 * (ouSecondInteriorConstant (E := E) a b +
    ouFirstInteriorConstant (E := E) a b ^ 2) * (∫ h, H h ∂μ) * (∫ g, G g ∂stdGaussian E)
  let N : ℝ → ℝ := fun z ↦ ∫ p : E × E,
    ‖ouGaussianDensitySecondDeriv z p.2 p.1 * (1 + ‖p.1‖ ^ 2)‖ ∂volume.prod μ
  have hFm : Measurable (fun q : ℝ × (E × E) ↦
      ouGaussianDensitySecondDeriv q.1 q.2.2 q.2.1 * (1 + ‖q.2.1‖ ^ 2)) := by
    unfold ouGaussianDensitySecondDeriv ouDensityBracketDeriv ouDensityBracket
      ouGaussianDensity vectorGaussianDensity vectorGaussianNormalizer ouNoiseVariance
    fun_prop
  have hNm : Measurable N := by
    apply StronglyMeasurable.measurable
    exact hFm.norm.stronglyMeasurable.integral_prod_right'
  have hH0 : 0 ≤ ∫ h, H h ∂μ := integral_nonneg fun h ↦ by dsimp [H]; positivity
  have hG0 : 0 ≤ ∫ g, G g ∂stdGaussian E :=
    integral_nonneg fun g ↦ by dsimp [G]; positivity
  have hNb (z : ℝ) (hz : z ∈ Set.Icc a b) : N z ≤ C := by
    have hz0 : 0 < z := ha.trans_le hz.1
    have hz1 : z < 1 := hz.2.trans_lt hb
    have hd := (secondDeriv_joint_data μ hz0 hz1 hfourth).2
    have hA := ouFirstTimeConstant_le_interior (E := E) ha hb hz
    have hA₂ := ouSecondTimeConstant_le_interior (E := E) ha hb hz
    have hA0 : 0 ≤ ouFirstTimeConstant (E := E) z := by
      unfold ouFirstTimeConstant
      positivity
    have hcoef : 12 * (ouSecondTimeConstant (E := E) z +
        ouFirstTimeConstant (E := E) z ^ 2) ≤
        12 * (ouSecondInteriorConstant (E := E) a b +
          ouFirstInteriorConstant (E := E) a b ^ 2) := by
      have hA0' : 0 ≤ ouFirstInteriorConstant (E := E) a b := by
        unfold ouFirstInteriorConstant
        positivity
      gcongr
    dsimp [N, C]
    exact hd.trans (by gcongr)
  letI : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    ⟨by simpa using (isCompact_Icc (a := a) (b := b)).measure_lt_top⟩
  apply (integrable_prod_iff hFm.aestronglyMeasurable).2
  constructor
  · filter_upwards [ae_restrict_of_forall_mem measurableSet_Icc
      (fun z hz ↦ secondDeriv_joint_data μ (ha.trans_le hz.1)
        (hz.2.trans_lt hb) hfourth |>.1)] with z hz
    exact hz
  · apply (integrable_const C).mono' hNm.aestronglyMeasurable
    filter_upwards [ae_restrict_of_forall_mem measurableSet_Icc hNb] with z hz
    have hN0 : 0 ≤ N z := integral_nonneg fun p ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hN0]
    exact hz

end
end GaussianZ.OUModel.Dissipation

#print axioms GaussianZ.OUModel.Dissipation.integrable_jointTime_ouGaussianDensitySecondDeriv_mul_quadratic

namespace GaussianZ.OUModel.Dissipation
noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
open GaussianZ.OUModel GaussianZ.OUModel.DeBruijn
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A fixed-output/source integrable envelope for the second time derivative.
It is used only for source sections; output integrability uses the preceding
joint-time Gaussian transport instead. -/
def ouLocalSecondDerivativeBound (a b : ℝ) (y h : E) : ℝ :=
  vectorGaussianNormalizer (E := E) (ouNoiseVariance b) *
    (ouSecondInteriorConstant (E := E) a b + ouFirstInteriorConstant (E := E) a b ^ 2) *
    (((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) ^ 2)

lemma norm_ouGaussianDensitySecondDeriv_le {a b z : ℝ} (ha : 0 < a) (hb : b < 1)
    (hz : z ∈ Set.Icc a b) (h y : E) :
    ‖ouGaussianDensitySecondDeriv z h y‖ ≤ ouLocalSecondDerivativeBound a b y h := by
  have hz0 : 0 < z := ha.trans_le hz.1
  have hz1 : z < 1 := hz.2.trans_lt hb
  have hF : 1 ≤ (1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2) := by
    have hy : 1 ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y, sq_nonneg ‖y‖]
    nlinarith [sq_nonneg ‖h‖, mul_nonneg (show 0 ≤ (1 + ‖y‖) ^ 2 by positivity)
      (show 0 ≤ 1 + ‖h‖ ^ 2 by positivity)]
  have hh : ‖h‖ ^ 2 ≤ (1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2) := by
    have hy : 1 ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y, sq_nonneg ‖y‖]
    nlinarith [sq_nonneg ‖h‖]
  have hr := sq_norm_ou_remainder_le hz0.le hz1.le h y
  have hri := norm_ou_remainder_mul_norm_le hz0.le hz1.le h y
  have hVz : 1 - b ≤ 1 - z := sub_le_sub_left hz.2 1
  have haS : Real.sqrt a ≤ Real.sqrt z := Real.sqrt_le_sqrt hz.1
  have hP : ‖ouDensityBracket z h y‖ ≤ ouFirstInteriorConstant (E := E) a b *
      ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) := by
    have hD : ‖(Module.finrank ℝ E : ℝ) / (2 * (1 - z))‖ ≤
        (Module.finrank ℝ E : ℝ) / (2 * (1 - b)) *
          ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) := by
      rw [Real.norm_of_nonneg (by positivity)]
      apply le_trans _ (le_mul_of_one_le_right (by positivity) hF)
      gcongr
    have hI : ‖inner ℝ (y - Real.sqrt z • h) h /
        (2 * Real.sqrt z * (1 - z))‖ ≤
        (1 / (2 * Real.sqrt a * (1 - b))) * ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity :
        0 < 2 * Real.sqrt z * (1 - z))]
      calc
        _ ≤ ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) /
            (2 * Real.sqrt z * (1 - z)) := by
          gcongr
          exact (abs_real_inner_le_norm _ _).trans hri
        _ ≤ ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) /
            (2 * Real.sqrt a * (1 - b)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          gcongr
        _ = _ := by ring
    have hQ : ‖‖y - Real.sqrt z • h‖ ^ 2 / (2 * (1 - z) ^ 2)‖ ≤
        (1 / (2 * (1 - b) ^ 2)) * ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) := by
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        _ ≤ ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) / (2 * (1 - z) ^ 2) := by gcongr
        _ ≤ ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) /
            (2 * (1 - b) ^ 2) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          gcongr
        _ = _ := by ring
    unfold ouDensityBracket ouFirstInteriorConstant
    calc
      _ ≤ (‖(Module.finrank ℝ E : ℝ) / (2 * (1 - z))‖ +
          ‖inner ℝ (y - Real.sqrt z • h) h / (2 * Real.sqrt z * (1 - z))‖) +
          ‖‖y - Real.sqrt z • h‖ ^ 2 / (2 * (1 - z) ^ 2)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
      _ ≤ _ := by
        rw [show ((Module.finrank ℝ E : ℝ) / (2 * (1 - b)) +
          1 / (2 * Real.sqrt a * (1 - b)) + 1 / (2 * (1 - b) ^ 2)) *
            ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) =
          (Module.finrank ℝ E : ℝ) / (2 * (1 - b)) * ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) +
          (1 / (2 * Real.sqrt a * (1 - b))) * ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) +
          (1 / (2 * (1 - b) ^ 2)) * ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) by ring]
        exact add_le_add (add_le_add hD hI) hQ
  have hP' : ‖ouDensityBracketDeriv z h y‖ ≤ ouSecondInteriorConstant (E := E) a b *
      ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) := by
    have hD : ‖(Module.finrank ℝ E : ℝ) / (2 * (1 - z) ^ 2)‖ ≤
        (Module.finrank ℝ E : ℝ) / (2 * (1 - b) ^ 2) *
          ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) := by
      rw [Real.norm_of_nonneg (by positivity)]
      apply le_trans _ (le_mul_of_one_le_right (by positivity) hF)
      gcongr
    have hH : ‖‖h‖ ^ 2 / (4 * z * (1 - z))‖ ≤
        (1 / (4 * a * (1 - b))) * ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) := by
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        _ ≤ ‖h‖ ^ 2 / (4 * a * (1 - b)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          gcongr <;> exact hz.1
        _ ≤ ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) / (4 * a * (1 - b)) := by gcongr
        _ = _ := by ring
    have hI₁ : ‖inner ℝ (y - Real.sqrt z • h) h /
        (4 * z * Real.sqrt z * (1 - z))‖ ≤
        (1 / (4 * a * Real.sqrt a * (1 - b))) * ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity :
        0 < 4 * z * Real.sqrt z * (1 - z))]
      calc
        _ ≤ ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) /
            (4 * z * Real.sqrt z * (1 - z)) := by
          gcongr
          exact (abs_real_inner_le_norm _ _).trans hri
        _ ≤ ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) /
            (4 * a * Real.sqrt a * (1 - b)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          gcongr <;> exact hz.1
        _ = _ := by ring
    have hI₂ : ‖inner ℝ (y - Real.sqrt z • h) h /
        (Real.sqrt z * (1 - z) ^ 2)‖ ≤
        (1 / (Real.sqrt a * (1 - b) ^ 2)) * ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity :
        0 < Real.sqrt z * (1 - z) ^ 2)]
      calc
        _ ≤ ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) /
            (Real.sqrt z * (1 - z) ^ 2) := by
          gcongr
          exact (abs_real_inner_le_norm _ _).trans hri
        _ ≤ ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) /
            (Real.sqrt a * (1 - b) ^ 2) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          gcongr
        _ = _ := by ring
    have hQ : ‖‖y - Real.sqrt z • h‖ ^ 2 / (1 - z) ^ 3‖ ≤
        (1 / (1 - b) ^ 3) * ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) := by
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        _ ≤ ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) / (1 - z) ^ 3 := by gcongr
        _ ≤ ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) / (1 - b) ^ 3 := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          gcongr
        _ = _ := by ring
    unfold ouDensityBracketDeriv ouSecondInteriorConstant
    calc
      _ ≤ (((‖(Module.finrank ℝ E : ℝ) / (2 * (1 - z) ^ 2)‖ +
          ‖‖h‖ ^ 2 / (4 * z * (1 - z))‖) +
          ‖inner ℝ (y - Real.sqrt z • h) h / (4 * z * Real.sqrt z * (1 - z))‖) +
          ‖inner ℝ (y - Real.sqrt z • h) h / (Real.sqrt z * (1 - z) ^ 2)‖) +
          ‖‖y - Real.sqrt z • h‖ ^ 2 / (1 - z) ^ 3‖ := by
        exact (norm_sub_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add
            ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (le_refl _)))
            (le_refl _))) (le_refl _))
      _ ≤ _ := by
        rw [show ((Module.finrank ℝ E : ℝ) / (2 * (1 - b) ^ 2) +
          1 / (4 * a * (1 - b)) + 1 / (4 * a * Real.sqrt a * (1 - b)) +
          1 / (Real.sqrt a * (1 - b) ^ 2) + 1 / (1 - b) ^ 3) *
            ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) =
          (((Module.finrank ℝ E : ℝ) / (2 * (1 - b) ^ 2) *
            ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) +
          (1 / (4 * a * (1 - b))) * ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2))) +
          (1 / (4 * a * Real.sqrt a * (1 - b))) * ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2))) +
          (1 / (Real.sqrt a * (1 - b) ^ 2)) * ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) +
          (1 / (1 - b) ^ 3) * ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) by ring]
        exact add_le_add (add_le_add (add_le_add (add_le_add hD hH) hI₁) hI₂) hQ
  have hPs : ‖ouDensityBracket z h y‖ ^ 2 ≤
      ouFirstInteriorConstant (E := E) a b ^ 2 *
        (((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) ^ 2) := by
    calc
      _ ≤ (ouFirstInteriorConstant (E := E) a b *
        ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hP 2
      _ = _ := by ring
  have hsum : ‖ouDensityBracketDeriv z h y + (ouDensityBracket z h y) ^ 2‖ ≤
      (ouSecondInteriorConstant (E := E) a b + ouFirstInteriorConstant (E := E) a b ^ 2) *
        (((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) ^ 2) := by
    have hP0 : 0 ≤ (1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2) := by positivity
    calc
      _ ≤ ‖ouDensityBracketDeriv z h y‖ + ‖(ouDensityBracket z h y) ^ 2‖ :=
        norm_add_le _ _
      _ = ‖ouDensityBracketDeriv z h y‖ + ‖ouDensityBracket z h y‖ ^ 2 := by
        simp only [Real.norm_eq_abs, abs_pow]
      _ ≤ ouSecondInteriorConstant (E := E) a b *
          ((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) +
          ouFirstInteriorConstant (E := E) a b ^ 2 *
            (((1 + ‖y‖) ^ 2 * (1 + ‖h‖ ^ 2)) ^ 2) := add_le_add hP' hPs
      _ ≤ _ := by
        have h₁ : 0 ≤ ouSecondInteriorConstant (E := E) a b := by
          unfold ouSecondInteriorConstant
          positivity
        nlinarith [mul_nonneg h₁ (mul_nonneg hP0 (sub_nonneg.mpr hF))]
  have hq : ouGaussianDensity z h y ≤
      vectorGaussianNormalizer (E := E) (ouNoiseVariance b) :=
    (vectorGaussianDensity_le_normalizer (ouNoiseVariance_ne_zero hz1) _ _).trans
      (vectorGaussianNormalizer_ou_le_of_le hz1 hb hz.2)
  have hd : 0 ≤ ouGaussianDensity z h y := vectorGaussianDensity_nonneg _ _ _
  rw [ouGaussianDensitySecondDeriv, norm_mul, Real.norm_of_nonneg hd]
  unfold ouLocalSecondDerivativeBound
  rw [mul_assoc]
  exact mul_le_mul hq hsum (norm_nonneg _)
    (vectorGaussianNormalizer_pos (ouNoiseVariance_ne_zero hb)).le

end
end GaussianZ.OUModel.Dissipation

#print axioms GaussianZ.OUModel.Dissipation.norm_ouGaussianDensitySecondDeriv_le

namespace GaussianZ.OUModel.Dissipation
noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
open GaussianZ.OUModel GaussianZ.OUModel.DeBruijn
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma integrable_ouLocalSecondDerivativeBound_source
    (μ : Measure E) [IsProbabilityMeasure μ] {a b : ℝ}
    (hfourth : Integrable (fun h : E ↦ ‖h‖ ^ 4) μ) (y : E) :
    Integrable (ouLocalSecondDerivativeBound a b y) μ := by
  have hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ :=
    integrable_norm_pow_of_le (f := fun h : E ↦ h) (by fun_prop)
      (show 2 ≤ 4 by norm_num) hfourth
  have hp : Integrable (fun h : E ↦ 1 + 2 * ‖h‖ ^ 2 + ‖h‖ ^ 4) μ :=
    (integrable_const 1).add (hsecond.const_mul 2) |>.add hfourth
  apply (hp.const_mul (vectorGaussianNormalizer (E := E) (ouNoiseVariance b) *
    (ouSecondInteriorConstant (E := E) a b + ouFirstInteriorConstant (E := E) a b ^ 2) *
    (1 + ‖y‖) ^ 4)).congr
  filter_upwards with h
  unfold ouLocalSecondDerivativeBound
  ring

/-- Every fixed-output source section of the time-integrated second derivative
is integrable, not merely almost every output section. -/
lemma integrable_time_secondDeriv_source
    (μ : Measure E) [IsProbabilityMeasure μ] {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hfourth : Integrable (fun h : E ↦ ‖h‖ ^ 4) μ) (y : E) :
    Integrable (fun h : E ↦ ∫ z in a..b,
      ‖ouGaussianDensitySecondDeriv z h y‖) μ := by
  let M : E → ℝ := ouLocalSecondDerivativeBound a b y
  have hM := integrable_ouLocalSecondDerivativeBound_source μ (a := a) (b := b) hfourth y
  have hFm : Measurable (fun q : ℝ × E ↦ ‖ouGaussianDensitySecondDeriv q.1 q.2 y‖) := by
    unfold ouGaussianDensitySecondDeriv ouDensityBracketDeriv ouDensityBracket
      ouGaussianDensity vectorGaussianDensity vectorGaussianNormalizer ouNoiseVariance
    fun_prop
  letI : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  have hj : Integrable (fun q : ℝ × E ↦ ‖ouGaussianDensitySecondDeriv q.1 q.2 y‖)
      ((volume.restrict (Set.Ioc a b)).prod μ) := by
    apply (integrable_prod_iff hFm.aestronglyMeasurable).2
    constructor
    · filter_upwards [ae_restrict_of_forall_mem measurableSet_Ioc
        (fun z hz ↦ (Set.mem_Icc.mpr ⟨hz.1.le, hz.2⟩ : z ∈ Set.Icc a b))] with z hz
      apply hM.mono' (by
        unfold ouGaussianDensitySecondDeriv ouDensityBracketDeriv ouDensityBracket
          ouGaussianDensity vectorGaussianDensity vectorGaussianNormalizer ouNoiseVariance
        fun_prop)
      filter_upwards with h
      simpa only [Real.norm_eq_abs, abs_abs] using
        norm_ouGaussianDensitySecondDeriv_le ha hb hz h y
    · let N : ℝ → ℝ := fun z ↦ ∫ h : E,
        ‖‖ouGaussianDensitySecondDeriv z h y‖‖ ∂μ
      have hNm : Measurable N := by
        apply StronglyMeasurable.measurable
        exact hFm.norm.stronglyMeasurable.integral_prod_right'
      have hbound : ∀ z ∈ Set.Ioc a b, ‖N z‖ ≤ ∫ h, M h ∂μ := by
        intro z hz
        have hzI : z ∈ Set.Icc a b := ⟨hz.1.le, hz.2⟩
        dsimp [N]
        rw [abs_of_nonneg (integral_nonneg fun h ↦ abs_nonneg _)]
        have hlo : Integrable (fun h : E ↦ ‖‖ouGaussianDensitySecondDeriv z h y‖‖) μ := by
          apply hM.mono' (by
            unfold ouGaussianDensitySecondDeriv ouDensityBracketDeriv ouDensityBracket
              ouGaussianDensity vectorGaussianDensity vectorGaussianNormalizer ouNoiseVariance
            fun_prop)
          filter_upwards with h
          simpa only [Real.norm_eq_abs, abs_abs] using
            norm_ouGaussianDensitySecondDeriv_le ha hb hzI h y
        exact integral_mono hlo hM (fun h ↦ by
          simpa only [Real.norm_eq_abs, abs_abs] using
            norm_ouGaussianDensitySecondDeriv_le ha hb hzI h y)
      change Integrable N ((volume : Measure ℝ).restrict (Set.Ioc a b))
      apply (integrable_const (∫ h, M h ∂μ)).mono' hNm.aestronglyMeasurable
      exact ae_restrict_of_forall_mem measurableSet_Ioc hbound
  have hp := hj.integral_prod_right
  apply hp.congr
  filter_upwards with h
  exact (intervalIntegral.integral_of_le hab).symm

/-- The source-first envelopes used to make a pointwise majorant. -/
noncomputable def ouFirstSourceEnvelope (μ : Measure E) [IsProbabilityMeasure μ]
    (z : ℝ) (y : E) : ℝ := ∫ h : E, ‖ouGaussianDensityDeriv z h y‖ ∂μ

noncomputable def ouSecondSourceEnvelope (μ : Measure E) [IsProbabilityMeasure μ]
    (a b : ℝ) (y : E) : ℝ := ∫ h : E, (∫ z in a..b,
  ‖ouGaussianDensitySecondDeriv z h y‖) ∂μ

lemma integrable_firstSourceEnvelope_mul_quadratic
    (μ : Measure E) [IsProbabilityMeasure μ] {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1)
    (hthird : Integrable (fun h : E ↦ ‖h‖ ^ 3) μ) :
    Integrable (fun y : E ↦ ouFirstSourceEnvelope μ z y * (1 + ‖y‖ ^ 2)) volume := by
  have hj := (integrable_joint_ouGaussianDensityDeriv_mul_quadratic μ hz0 hz1 hthird).norm
  have hp := hj.integral_prod_left
  apply hp.congr
  filter_upwards with y
  dsimp [ouFirstSourceEnvelope]
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with h
  simp only [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (show 0 ≤ 1 + ‖y‖ ^ 2 by positivity)]

lemma integrable_secondSourceEnvelope_mul_quadratic
    (μ : Measure E) [IsProbabilityMeasure μ] {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hfourth : Integrable (fun h : E ↦ ‖h‖ ^ 4) μ) :
    Integrable (fun y : E ↦ ouSecondSourceEnvelope μ a b y * (1 + ‖y‖ ^ 2)) volume := by
  have hj := integrable_jointTime_ouGaussianDensitySecondDeriv_mul_quadratic μ ha hb hfourth
  have hsub : ((volume : Measure ℝ).restrict (Set.Ioc a b)).prod (volume.prod μ) ≤
      ((volume : Measure ℝ).restrict (Set.Icc a b)).prod (volume.prod μ) :=
    Measure.prod_mono (α := ℝ) (β := E × E) (Measure.restrict_mono
      Set.Ioc_subset_Icc_self le_rfl) le_rfl
  have hp := (hj.norm.mono_measure hsub).integral_prod_right.integral_prod_left
  apply hp.congr
  filter_upwards with y
  dsimp [ouSecondSourceEnvelope]
  calc
    _ = ∫ h : E, (∫ z in Set.Ioc a b,
        |ouGaussianDensitySecondDeriv z h y| * (1 + ‖y‖ ^ 2)) ∂μ := by
      apply integral_congr_ae
      filter_upwards with h
      apply integral_congr_ae
      filter_upwards with z
      simp only [abs_mul, abs_of_nonneg (show 0 ≤ 1 + ‖y‖ ^ 2 by positivity)]
    _ = ∫ h : E, (∫ z in Set.Ioc a b,
        |ouGaussianDensitySecondDeriv z h y|) * (1 + ‖y‖ ^ 2) ∂μ := by
      apply integral_congr_ae
      filter_upwards with h
      rw [integral_mul_const]
    _ = ∫ h : E, (∫ z in a..b,
        |ouGaussianDensitySecondDeriv z h y|) * (1 + ‖y‖ ^ 2) ∂μ := by
      simp_rw [← intervalIntegral.integral_of_le hab]
    _ = _ := by rw [← integral_mul_const]

end
end GaussianZ.OUModel.Dissipation

#print axioms GaussianZ.OUModel.Dissipation.integrable_secondSourceEnvelope_mul_quadratic

namespace GaussianZ.OUModel.Dissipation
noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
open GaussianZ.OUModel GaussianZ.OUModel.DeBruijn
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma continuousOn_ouGaussianDensitySecondDeriv_time {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) (h y : E) :
    ContinuousOn (fun z ↦ ouGaussianDensitySecondDeriv z h y) (Set.Icc a b) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have hz0 : 0 < z := ha.trans_le hz.1
  have hz1 : z < 1 := hz.2.trans_lt hb
  have hd : ContinuousAt (fun z ↦ ouGaussianDensity z h y) z :=
    (hasDerivAt_ouGaussianDensity (E := E) hz0 hz1 h y).continuousAt
  have hb : ContinuousAt (fun z ↦ ouDensityBracket z h y) z :=
    (hasDerivAt_ouDensityBracket (E := E) hz0 hz1 h y).continuousAt
  have hb' : ContinuousAt (fun z ↦ ouDensityBracketDeriv z h y) z := by
    unfold ouDensityBracketDeriv
    fun_prop (disch := positivity)
  exact hd.mul (hb'.add (hb.pow 2))

/-- The one-kernel FTC bound, before any source integral. -/
lemma abs_ouGaussianDensityDeriv_le_endpoint_add_timeIntegral {a b w : ℝ}
    (ha : 0 < a) (hb : b < 1) (hw : w ∈ Set.Icc a b) (h y : E) :
    ‖ouGaussianDensityDeriv w h y‖ ≤ ‖ouGaussianDensityDeriv a h y‖ +
      ∫ z in a..b, ‖ouGaussianDensitySecondDeriv z h y‖ := by
  have hw0 : 0 < w := ha.trans_le hw.1
  have hw1 : w < 1 := hw.2.trans_lt hb
  have hcont := (continuousOn_ouGaussianDensitySecondDeriv_time ha hb h y).norm
  have hftc : (∫ z in a..w, ouGaussianDensitySecondDeriv z h y) =
      ouGaussianDensityDeriv w h y - ouGaussianDensityDeriv a h y := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro z hz
      rw [uIcc_of_le hw.1] at hz
      exact hasDerivAt_ouGaussianDensityDeriv (ha.trans_le hz.1)
        (hz.2.trans_lt hw1) h y
    · have hc : ContinuousOn (fun z ↦ ouGaussianDensitySecondDeriv z h y) (uIcc a w) := by
        simpa only [uIcc_of_le hw.1] using
          continuousOn_ouGaussianDensitySecondDeriv_time ha hw1 h y
      exact hc.intervalIntegrable
  calc
    ‖ouGaussianDensityDeriv w h y‖ =
        ‖ouGaussianDensityDeriv a h y +
          (ouGaussianDensityDeriv w h y - ouGaussianDensityDeriv a h y)‖ := by ring_nf
    _ ≤ ‖ouGaussianDensityDeriv a h y‖ +
        ‖ouGaussianDensityDeriv w h y - ouGaussianDensityDeriv a h y‖ := norm_add_le _ _
    _ = ‖ouGaussianDensityDeriv a h y‖ +
        ‖∫ z in a..w, ouGaussianDensitySecondDeriv z h y‖ := by rw [hftc]
    _ ≤ ‖ouGaussianDensityDeriv a h y‖ +
        ∫ z in a..w, ‖ouGaussianDensitySecondDeriv z h y‖ :=
      add_le_add (le_refl _) (intervalIntegral.norm_integral_le_integral_norm hw.1)
    _ ≤ _ := by
      apply add_le_add (le_refl _)
      apply intervalIntegral.integral_mono_interval (c := a) (a := a) (b := w) (d := b)
        le_rfl hw.1 hw.2
      · exact ae_of_all _ fun z ↦ norm_nonneg _
      · have hc : ContinuousOn (fun z ↦ ‖ouGaussianDensitySecondDeriv z h y‖) (uIcc a b) := by
          simpa only [uIcc_of_le (hw.1.trans hw.2)] using hcont
        exact hc.intervalIntegrable

lemma abs_ouVolumeTimeDeriv_le_sourceEnvelopes
    (μ : Measure E) [IsProbabilityMeasure μ] {a b w : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hw : w ∈ Set.Icc a b)
    (hfourth : Integrable (fun h : E ↦ ‖h‖ ^ 4) μ) (y : E) :
    ‖ouVolumeTimeDeriv μ w y‖ ≤
      ouFirstSourceEnvelope μ a y + ouSecondSourceEnvelope μ a b y := by
  have hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ :=
    integrable_norm_pow_of_le (f := fun h : E ↦ h) (by fun_prop)
      (show 2 ≤ 4 by norm_num) hfourth
  have hw0 : 0 < w := ha.trans_le hw.1
  have hw1 : w < 1 := hw.2.trans_lt hb
  have h1 := (integrable_ouGaussianDensityDeriv_and_hasDerivAt_vectorMixtureDensity_of_interior
    μ (show 0 < a from ha) (show a < 1 from hab.trans_lt hb) hsecond y).1.norm
  have h2 := integrable_time_secondDeriv_source μ ha hab hb hfourth y
  have hup : Integrable (fun h : E ↦ ‖ouGaussianDensityDeriv a h y‖ +
      ∫ z in a..b, ‖ouGaussianDensitySecondDeriv z h y‖) μ := h1.add h2
  have hwint := (integrable_ouGaussianDensityDeriv_and_hasDerivAt_vectorMixtureDensity_of_interior
    μ hw0 hw1 hsecond y).1.norm
  unfold ouVolumeTimeDeriv
  calc
    ‖∫ h : E, ouGaussianDensityDeriv w h y ∂μ‖ ≤
        ∫ h : E, ‖ouGaussianDensityDeriv w h y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ h : E, (‖ouGaussianDensityDeriv a h y‖ +
        ∫ z in a..b, ‖ouGaussianDensitySecondDeriv z h y‖) ∂μ := by
      apply integral_mono hwint hup
      exact fun h ↦ abs_ouGaussianDensityDeriv_le_endpoint_add_timeIntegral ha hb hw h y
    _ = _ := by
      rw [integral_add h1 h2]
      rfl

lemma integrable_firstSourceEnvelope
    (μ : Measure E) [IsProbabilityMeasure μ] {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1)
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) :
    Integrable (ouFirstSourceEnvelope μ z) volume := by
  have hp := (integrable_ouGaussianDensityDeriv_prod μ hz0 hz1 hsecond).norm.integral_prod_left
  apply hp.congr
  filter_upwards with y
  dsimp [ouFirstSourceEnvelope]

lemma integrable_secondSourceEnvelope
    (μ : Measure E) [IsProbabilityMeasure μ] {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hfourth : Integrable (fun h : E ↦ ‖h‖ ^ 4) μ) :
    Integrable (ouSecondSourceEnvelope μ a b) volume := by
  have hj := integrable_jointTime_ouGaussianDensitySecondDeriv_mul_quadratic μ ha hb hfourth
  have hFm : Measurable (fun q : ℝ × (E × E) ↦ ouGaussianDensitySecondDeriv q.1 q.2.2 q.2.1) := by
    unfold ouGaussianDensitySecondDeriv ouDensityBracketDeriv ouDensityBracket
      ouGaussianDensity vectorGaussianDensity vectorGaussianNormalizer ouNoiseVariance
    fun_prop
  have hu : Integrable (fun q : ℝ × (E × E) ↦ ouGaussianDensitySecondDeriv q.1 q.2.2 q.2.1)
      ((volume.restrict (Set.Icc a b)).prod (volume.prod μ)) := by
    apply hj.norm.mono' hFm.aestronglyMeasurable
    filter_upwards with q
    calc
      ‖ouGaussianDensitySecondDeriv q.1 q.2.2 q.2.1‖ ≤
          ‖ouGaussianDensitySecondDeriv q.1 q.2.2 q.2.1‖ * (1 + ‖q.2.1‖ ^ 2) := by
        have hq : 0 ≤ ‖q.2.1‖ ^ 2 := sq_nonneg _
        nlinarith [mul_nonneg (norm_nonneg (ouGaussianDensitySecondDeriv q.1 q.2.2 q.2.1)) hq]
      _ = ‖ouGaussianDensitySecondDeriv q.1 q.2.2 q.2.1 * (1 + ‖q.2.1‖ ^ 2)‖ := by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ 1 + ‖q.2.1‖ ^ 2 by positivity)]
  have hsub : ((volume : Measure ℝ).restrict (Set.Ioc a b)).prod (volume.prod μ) ≤
      ((volume : Measure ℝ).restrict (Set.Icc a b)).prod (volume.prod μ) :=
    Measure.prod_mono (α := ℝ) (β := E × E)
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) le_rfl
  have hp := (hu.norm.mono_measure hsub).integral_prod_right.integral_prod_left
  apply hp.congr
  filter_upwards with y
  dsimp [ouSecondSourceEnvelope]
  apply integral_congr_ae
  filter_upwards with h
  exact (intervalIntegral.integral_of_le hab).symm

/-- The genuine pointwise-time-uniform, volume-integrable majorant. -/
noncomputable def ouFourthMomentInteriorBound
    (μ : Measure E) [IsProbabilityMeasure μ] (a b C : ℝ) (y : E) : ℝ :=
  (ouFirstSourceEnvelope μ a y + ouSecondSourceEnvelope μ a b y) *
    (C * (1 + ‖y‖ ^ 2) + 1)

/-- A finite fourth source moment constructs the actual
`HasInteriorCrossEntropyBound` on every compact interior time interval. -/
theorem hasInteriorCrossEntropyBound_of_fourthMoment
    (μ : Measure E) [IsProbabilityMeasure μ] {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hfourth : Integrable (fun h : E ↦ ‖h‖ ^ 4) μ) :
    HasInteriorCrossEntropyBound μ a b := by
  have hthird : Integrable (fun h : E ↦ ‖h‖ ^ 3) μ :=
    integrable_norm_pow_of_le (f := fun h : E ↦ h) (by fun_prop)
      (show 3 ≤ 4 by norm_num) hfourth
  have hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ :=
    integrable_norm_pow_of_le (f := fun h : E ↦ h) (by fun_prop)
      (show 2 ≤ 4 by norm_num) hfourth
  obtain ⟨C, hC⟩ := exists_abs_ouLogRatio_le_interior μ hsecond ha hb
  have hC0 : 0 ≤ C := by
    have h := hC a ⟨le_rfl, hab.le⟩ (0 : E)
    have hn := abs_nonneg (ouLogRatio μ a (0 : E))
    simpa using hn.trans h
  refine ⟨ouFourthMomentInteriorBound μ a b C, ?_, ?_⟩
  · have h1 := integrable_firstSourceEnvelope_mul_quadratic μ ha (hab.trans hb) hthird
    have h2 := integrable_secondSourceEnvelope_mul_quadratic μ ha hab.le hb hfourth
    have h1u := integrable_firstSourceEnvelope μ ha (hab.trans hb) hsecond
    have h2u := integrable_secondSourceEnvelope μ ha hab.le hb hfourth
    have hwgt := (h1.add h2).const_mul C
    have hu := h1u.add h2u
    apply (hwgt.add hu).congr
    filter_upwards with y
    dsimp [ouFourthMomentInteriorBound]
    ring
  · intro y w hw
    have hw1 : w < 1 := hw.2.trans_lt hb
    rw [ouVolumeCrossEntropyDeriv_eq_timeDeriv_mul_add_one μ hw1]
    calc
      ‖ouVolumeTimeDeriv μ w y * (ouLogRatio μ w y + 1)‖ =
          ‖ouVolumeTimeDeriv μ w y‖ * |ouLogRatio μ w y + 1| := by
        simp only [norm_mul, Real.norm_eq_abs]
      _ ≤ ‖ouVolumeTimeDeriv μ w y‖ * (C * (1 + ‖y‖ ^ 2) + 1) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have htri : |ouLogRatio μ w y + 1| ≤ |ouLogRatio μ w y| + 1 := by
          simpa only [abs_one] using abs_add_le (ouLogRatio μ w y) 1
        exact htri.trans (add_le_add_left (hC w hw y) 1)
      _ ≤ (ouFirstSourceEnvelope μ a y + ouSecondSourceEnvelope μ a b y) *
          (C * (1 + ‖y‖ ^ 2) + 1) := by
        apply mul_le_mul_of_nonneg_right
          (abs_ouVolumeTimeDeriv_le_sourceEnvelopes μ ha hab.le hb hw hfourth y)
        positivity
      _ = ouFourthMomentInteriorBound μ a b C y := rfl

end
end GaussianZ.OUModel.Dissipation

namespace GaussianZ.OUModel.Dissipation
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
open GaussianZ.OUModel GaussianZ.OUModel.DeBruijn
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The frozen directional subgaussian-MGF premise supplies the fourth source
moment used by the interior-majorant constructor. -/
theorem hasInteriorCrossEntropyBound_of_subgaussianMGF
    (μ : Measure E) [IsProbabilityMeasure μ] {K : ℝ} (hK : 1 ≤ K)
    (h : HasSubgaussianMGF μ K) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    HasInteriorCrossEntropyBound μ a b :=
  hasInteriorCrossEntropyBound_of_fourthMoment μ ha hab hb
    (integrable_norm_pow_of_vector_hasSubgaussianMGF (zero_le_one.trans hK) h 4)

/-- Interior entropy dissipation under exactly the frozen MGF and finite-Fisher
hypotheses.  The noncompact weak identity is supplied by #162's third moment. -/
theorem hasDerivAt_ouDeficit_of_subgaussianMGF
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {K : ℝ} (hK : 1 ≤ K)
    (h : HasSubgaussianMGF μ K) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (ouDeficit μ) (ouConditionalSourceScoreSq μ s z / 2) z := by
  apply hasDerivAt_ouDeficit_interior_of_components μ s
    (fun ha hab hb ↦ hasInteriorCrossEntropyBound_of_subgaussianMGF μ hK h ha hab hb)
    (fun z hz0 hz1 ↦ noncompactWeak_of_thirdMoment μ s hz0 hz1
      (integrable_norm_pow_of_vector_hasSubgaussianMGF (zero_le_one.trans hK) h 3))
    hz0 hz1

/-- Exact entropy-production representation under the frozen MGF. -/
theorem integral_conditionalSourceScoreSq_div_two_of_subgaussianMGF
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {K : ℝ} (hK : 1 ≤ K)
    (h : HasSubgaussianMGF μ K) :
    (∫ z in (0 : ℝ)..1, ouConditionalSourceScoreSq μ s z / 2) = ouDeficit μ 1 := by
  apply integral_conditionalSourceScoreSq_div_two_of_components μ s
    (fun ha hab hb ↦ hasInteriorCrossEntropyBound_of_subgaussianMGF μ hK h ha hab hb)
    (fun z hz0 hz1 ↦ noncompactWeak_of_thirdMoment μ s hz0 hz1
      (integrable_norm_pow_of_vector_hasSubgaussianMGF (zero_le_one.trans hK) h 3))

/-- Ordinary Gaussian log-Sobolev inequality under the frozen MGF. -/
theorem klDiv_toReal_le_relativeFisher_div_two_of_subgaussianMGF
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {K : ℝ} (hK : 1 ≤ K)
    (h : HasSubgaussianMGF μ K) :
    (klDiv μ (stdGaussian E)).toReal ≤ relativeFisher μ s.density / 2 := by
  apply klDiv_toReal_le_relativeFisher_div_two_of_components μ s
    (fun ha hab hb ↦ hasInteriorCrossEntropyBound_of_subgaussianMGF μ hK h ha hab hb)
    (fun z hz0 hz1 ↦ noncompactWeak_of_thirdMoment μ s hz0 hz1
      (integrable_norm_pow_of_vector_hasSubgaussianMGF (zero_le_one.trans hK) h 3))

end
end GaussianZ.OUModel.Dissipation

#print axioms GaussianZ.OUModel.Dissipation.hasInteriorCrossEntropyBound_of_fourthMoment
#print axioms GaussianZ.OUModel.Dissipation.hasInteriorCrossEntropyBound_of_subgaussianMGF
#print axioms GaussianZ.OUModel.Dissipation.hasDerivAt_ouDeficit_of_subgaussianMGF
#print axioms GaussianZ.OUModel.Dissipation.integral_conditionalSourceScoreSq_div_two_of_subgaussianMGF
#print axioms GaussianZ.OUModel.Dissipation.klDiv_toReal_le_relativeFisher_div_two_of_subgaussianMGF
