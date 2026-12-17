import GaussianZ.V11.RotationMGF
import GaussianZ.V11.OUKernelTime
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# Exponential-square moments and Gaussian-tail domination

Directional subgaussianity is converted into a genuine exponential-square
moment by Gaussian averaging and Tonelli; there is no exchange of signed
integrals. A Gaussian likelihood, including any fixed polynomial moment
factor, then has a uniformly Gaussian-decaying bound over all attenuations
of magnitude at most one and all variances in (0,1].
-/
noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
namespace GaussianZ.V11.OUTailBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Exact Gaussian integration of the exponential of an inner product. -/
theorem stdGaussian_integral_exp_inner (u : E) :
    (∫ z, Real.exp ⟪u,z⟫ ∂stdGaussian E) = Real.exp (‖u‖^2/2) := by
  let L := innerSL ℝ u
  have hm : (stdGaussian E).map L = gaussianReal 0 (‖u‖₊ ^ 2) := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian]
    congr 1
    apply NNReal.coe_injective
    simp [L]
  have h := integral_map (μ:=stdGaussian E) (φ:=L) (by fun_prop)
    (Real.continuous_exp.aestronglyMeasurable : AEStronglyMeasurable Real.exp ((stdGaussian E).map L))
  rw [hm] at h
  change (∫ z, Real.exp (L z) ∂stdGaussian E) = _
  rw [← h]
  calc
    _ = mgf id (gaussianReal 0 (‖u‖₊ ^ 2)) 1 := by simp [mgf]
    _ = _ := by rw [mgf_id_gaussianReal]; simp

/-- Gaussian averaging of all linear exponential tests yields a square
exponential bound, first in the extended nonnegative reals. -/
theorem lintegral_expSq_le_gaussian (P : Measure E) [IsProbabilityMeasure P]
    (K : ℝ≥0) (hP : Rotation.HasDirectionalSubgaussianMGF id K P)
    {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a*‖x‖^2)) ∂P) ≤
      ∫⁻ z, ENNReal.ofReal (Real.exp ((K:ℝ)*a*‖z‖^2)) ∂stdGaussian E := by
  let r := Real.sqrt (2*a)
  have hr : r^2 = 2*a := Real.sq_sqrt (by positivity)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have heq (x : E) : (∫⁻ z, ENNReal.ofReal (Real.exp ⟪r • z,x⟫) ∂stdGaussian E) =
      ENNReal.ofReal (Real.exp (a*‖x‖^2)) := by
    have hinner (z : E) : ⟪r • z,x⟫ = ⟪r • x,z⟫ := by
      rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm z x]
    simp_rw [hinner]
    have hi := (Rotation.stdGaussian_directional_subgaussian (E:=E) (r • x)).integrable_exp_mul 1
    simp only [one_mul, id_eq] at hi
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => (Real.exp_pos _).le)),
      stdGaussian_integral_exp_inner, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr₀,
      mul_pow, hr]
    congr 2
    ring
  calc
    _ = ∫⁻ x, ∫⁻ z, ENNReal.ofReal (Real.exp ⟪r • z,x⟫) ∂stdGaussian E ∂P := by
      simp_rw [heq]
    _ = ∫⁻ z, ∫⁻ x, ENNReal.ofReal (Real.exp ⟪r • z,x⟫) ∂P ∂stdGaussian E :=
      lintegral_lintegral_swap (by fun_prop)
    _ ≤ _ := by
      apply lintegral_mono
      intro z
      change (∫⁻ x, ENNReal.ofReal (Real.exp ⟪r • z,x⟫) ∂P) ≤ _
      have hi := (hP (r • z)).integrable_exp_mul 1
      simp only [one_mul, id_eq] at hi
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => (Real.exp_pos _).le))]
      apply ENNReal.ofReal_le_ofReal
      have h := hP.exp_bound (r • z)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr₀, mul_pow, hr,
        show (K:ℝ)*(2*a*‖z‖^2)/2 = (K:ℝ)*a*‖z‖^2 by ring] at h
      exact h

/-- Directional subgaussianity implies an integrable positive exponential
of the squared norm, in every finite dimension. -/
theorem exists_integrable_expSq (P : Measure E) [IsProbabilityMeasure P]
    (K : ℝ≥0) (hP : Rotation.HasDirectionalSubgaussianMGF id K P) :
    ∃ a : ℝ, 0<a ∧ Integrable (fun x => Real.exp (a*‖x‖^2)) P := by
  obtain ⟨b,hb,hbInt⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  let a := b/((K:ℝ)+1)
  have ha : 0<a := by dsimp [a]; positivity
  refine ⟨a,ha,?_⟩
  have hka : (K:ℝ)*a ≤ b := by
    dsimp [a]
    have h := (div_le_iff₀ (show 0<(K:ℝ)+1 by positivity)).2 (show (K:ℝ)*b ≤ b*((K:ℝ)+1) by nlinarith)
    simpa [mul_div_assoc] using h
  have hG : Integrable (fun z : E => Real.exp ((K:ℝ)*a*‖z‖^2)) (stdGaussian E) := by
    refine hbInt.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hka (sq_nonneg _))
  have hfin : (∫⁻ z, ENNReal.ofReal (Real.exp ((K:ℝ)*a*‖z‖^2)) ∂stdGaussian E) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _ => (Real.exp_pos _).le))).1 hG.2
  refine ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _ => (Real.exp_pos _).le))).2 ?_⟩
  exact lt_of_le_of_lt (lintegral_expSq_le_gaussian P K hP ha.le) hfin

/-- A quadratic-polynomial factor used to dominate all first and second
Gaussian derivatives and the logarithm of a Gaussian convolution. -/
def poly (y x : E) : ℝ := 1 + ‖x‖^2 + ‖y‖^2

/-- A dimension-free polynomial-vs-exponential estimate. -/
theorem pow_le_exp_scaled {b u : ℝ} (hb : 0<b) (hu : 0≤u) (m : ℕ) :
    u^m ≤ ((m.factorial : ℝ)/b^m)*Real.exp (b*u) := by
  have hh := Real.pow_div_factorial_le_exp (x:=b*u) (mul_nonneg hb.le hu) m
  rw [mul_pow] at hh
  have hfact : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hmul := (div_le_iff₀ hfact).1 hh
  calc
    _ ≤ (Real.exp (b*u) * (m.factorial : ℝ)) / b^m :=
      (le_div_iff₀ (pow_pos hb m)).2 (by simpa [mul_comm (u^m) (b^m)] using hmul)
    _ = _ := by ring

/-- A Gaussian likelihood has a uniform exponential-square envelope in
both input and output when `0<v≤1` and the attenuation has magnitude ≤1. -/
theorem weight_le_exp_tail {b v s : ℝ} (hb : 0<b) (hb₈ : b≤1/8)
    (hv : 0<v) (hv₁ : v≤1) (hs : |s|≤1) (y x : E) :
    Score.weight v s y x ≤ Real.exp (-2*b*‖y‖^2 + 4*b*‖x‖^2) := by
  have htriangle : ‖y‖ ≤ ‖y-s • x‖ + ‖x‖ := by
    calc
      ‖y‖ = ‖(y-s • x)+s • x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y-s • x‖+‖s • x‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add le_rfl (by simpa using mul_le_mul_of_nonneg_right hs (norm_nonneg x))
  have hnorm : ‖y‖^2 ≤ 2*‖y-s • x‖^2+2*‖x‖^2 := by
    have h := (sq_le_sq₀ (norm_nonneg y) (by positivity)).2 htriangle
    nlinarith [sq_nonneg (‖y-s • x‖-‖x‖)]
  have hc : 4*b ≤ 1/(2*v) := by
    apply (le_div_iff₀ (by positivity : 0<2*v)).2
    have h := mul_le_mul_of_nonneg_left hv₁ (show 0≤8*b by positivity)
    nlinarith
  unfold Score.weight
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖y-s • x‖)
  have h₂ := mul_le_mul_of_nonneg_left hnorm (show 0≤2*b by positivity)
  ring_nf at h₁ h₂ ⊢
  linarith

/-- Constant for the uniform polynomial-weighted Gaussian tail estimate. -/
def polyFactor (b : ℝ) (m : ℕ) : ℝ := ((m.factorial:ℝ)/b^m)*Real.exp b

theorem polyFactor_pos {b : ℝ} (hb : 0<b) (m : ℕ) : 0<polyFactor b m := by
  unfold polyFactor
  have h : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  positivity

/-- Pointwise envelope including an arbitrary fixed polynomial power. -/
theorem poly_weight_le_exp_tail {b v s : ℝ} (hb : 0<b) (hb₈ : b≤1/8)
    (hv : 0<v) (hv₁ : v≤1) (hs : |s|≤1) (y x : E) (m : ℕ) :
    (poly y x)^m * Score.weight v s y x ≤
      polyFactor b m * Real.exp (-b*‖y‖^2) * Real.exp (5*b*‖x‖^2) := by
  have hp : 0≤poly y x := by unfold poly; positivity
  calc
    _ ≤ (((m.factorial:ℝ)/b^m)*Real.exp (b*poly y x)) *
        Real.exp (-2*b*‖y‖^2+4*b*‖x‖^2) :=
      mul_le_mul (pow_le_exp_scaled hb hp m) (weight_le_exp_tail hb hb₈ hv hv₁ hs y x)
        (Score.weight_pos _ _ _ _).le (by positivity)
    _ = _ := by
      unfold poly polyFactor
      rw [mul_assoc, ← Real.exp_add]
      have hh : b*(1+‖x‖^2+‖y‖^2)+(-2*b*‖y‖^2+4*b*‖x‖^2) =
          b + -b*‖y‖^2 + 5*b*‖x‖^2 := by ring
      rw [hh, Real.exp_add, Real.exp_add]
      ring

/-- A genuine expectation with a polynomial-weighted Gaussian likelihood
is integrable and uniformly dominated in the observation by one Gaussian
tail. The exponent is independent of attenuation and variance in (0,1]. -/
theorem weighted_tail_of_expSq (P : Measure E) [IsProbabilityMeasure P]
    {a b : ℝ} (hb : 0<b) (hb₈ : b≤1/8) (hba : 5*b≤a)
    (hP : Integrable (fun x : E => Real.exp (a*‖x‖^2)) P)
    (m : ℕ) (y : E) {v s : ℝ} (hv : 0<v) (hv₁ : v≤1) (hs : |s|≤1) :
    Integrable (fun x => (poly y x)^m * Score.weight v s y x) P ∧
    (∫ x, (poly y x)^m * Score.weight v s y x ∂P) ≤
      (polyFactor b m * (∫ x, Real.exp (a*‖x‖^2) ∂P)) * Real.exp (-b*‖y‖^2) := by
  let C := polyFactor b m * Real.exp (-b*‖y‖^2)
  have hC : 0<C := mul_pos (polyFactor_pos hb m) (Real.exp_pos _)
  have hfin := hP.const_mul C
  have hdom (x : E) : (poly y x)^m * Score.weight v s y x ≤ C*Real.exp (a*‖x‖^2) :=
    (poly_weight_le_exp_tail hb hb₈ hv hv₁ hs y x m).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hba (sq_nonneg _))) hC.le)
  have hInt : Integrable (fun x => (poly y x)^m * Score.weight v s y x) P := by
    apply hfin.mono'
    · unfold poly Score.weight
      fun_prop
    · refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by unfold poly; positivity) _)
        (Score.weight_pos _ _ _ _).le)]
      exact hdom x
  refine ⟨hInt,?_⟩
  calc
    _ ≤ ∫ x, C*Real.exp (a*‖x‖^2) ∂P := integral_mono hInt hfin hdom
    _ = _ := by rw [integral_const_mul]; dsimp [C]; ring

/-- Existence of one strictly positive tail exponent for every polynomial
power and every admissible Gaussian channel variance and attenuation. -/
theorem weighted_tail (P : Measure E) [IsProbabilityMeasure P]
    (K : ℝ≥0) (hP : Rotation.HasDirectionalSubgaussianMGF id K P) :
    ∃ b : ℝ, 0<b ∧ ∀ m : ℕ, ∃ C : ℝ, 0<C ∧ ∀ (y : E) (v s : ℝ),
      0<v → v≤1 → |s|≤1 → Integrable (fun x => (poly y x)^m*Score.weight v s y x) P ∧
      (∫ x, (poly y x)^m*Score.weight v s y x ∂P) ≤ C*Real.exp (-b*‖y‖^2) := by
  obtain ⟨a,ha,hInt⟩ := exists_integrable_expSq P K hP
  let b := min (1/8:ℝ) (a/5)
  have hb : 0<b := by dsimp [b]; exact lt_min (by norm_num) (by positivity)
  have hb₈ : b≤1/8 := min_le_left _ _
  have hba : 5*b≤a := by
    have h : b≤a/5 := min_le_right _ _
    linarith
  refine ⟨b,hb,fun m => ⟨polyFactor b m*(∫ x, Real.exp (a*‖x‖^2) ∂P),
    mul_pos (polyFactor_pos hb m) (integral_exp_pos hInt),?_⟩⟩
  intro y v s hv hv₁ hs
  exact weighted_tail_of_expSq P hb hb₈ hba hInt m y hv hv₁ hs

/-- Gaussian tails are Lebesgue integrable in every finite block dimension,
using the proved normalized isotropic Gaussian density. -/
theorem integrable_gaussian_tail {n : ℕ} {b : ℝ} (hb : 0<b) :
    Integrable (fun y : Block n => Real.exp (-b*‖y‖^2)) volume := by
  let v := 1/(2*b)
  have hv : 0<v := by dsimp [v]; positivity
  let C := Score.gaussianNormFactor n v
  have hC : 0<C := Score.gaussianNormFactor_pos n v
  have hG : isotropicGaussian (0 : Block n) v =
      volume.withDensity (fun y => ENNReal.ofReal (C*Real.exp (-b*‖y‖^2))) := by
    have h := Score.isotropicGaussian_eq_weight (0 : Block n) v 0 hv
    rw [zero_smul] at h
    rw [h]
    congr 1
    funext y
    unfold Score.weight
    rw [zero_smul,sub_zero]
    congr 2
    dsimp [v]
    field_simp
  have hMass := congrArg (fun Q : Measure (Block n) => Q Set.univ) hG
  rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hMass
  simp_rw [ENNReal.ofReal_mul hC.le] at hMass
  rw [lintegral_const_mul _ (by fun_prop)] at hMass
  have hfin : (∫⁻ y : Block n, ENNReal.ofReal (Real.exp (-b*‖y‖^2)) ∂volume) < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right (by rw [← hMass]; simp)
      (ENNReal.ofReal_ne_zero_iff.mpr hC)
  exact ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _ => (Real.exp_pos _).le))).2 hfin⟩

/-- Fixed polynomial factors do not spoil Lebesgue integrability of a
Gaussian tail. This is used for the extra quadratic log-density bound. -/
theorem integrable_poly_gaussian_tail {n : ℕ} {b : ℝ} (hb : 0<b) (m : ℕ) :
    Integrable (fun y : Block n => (1+‖y‖^2)^m * Real.exp (-b*‖y‖^2)) volume := by
  let d := b/2
  have hd : 0<d := by dsimp [d]; positivity
  have hi := integrable_gaussian_tail (n:=n) hd
  let C := polyFactor d m
  refine (hi.const_mul C).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0≤(1+‖y‖^2)^m*Real.exp (-b*‖y‖^2))]
  calc
    _ ≤ (((m.factorial : ℝ)/d^m)*Real.exp (d*(1+‖y‖^2))) * Real.exp (-b*‖y‖^2) :=
      mul_le_mul_of_nonneg_right (pow_le_exp_scaled hd (by positivity) m) (Real.exp_pos _).le
    _ = _ := by
      dsimp [C,polyFactor]
      rw [mul_assoc, ← Real.exp_add,
        show d*(1+‖y‖^2)+(-b*‖y‖^2) = d + (-d*‖y‖^2) by dsimp [d]; ring,
        Real.exp_add]
      ring

end GaussianZ.V11.OUTailBounds
