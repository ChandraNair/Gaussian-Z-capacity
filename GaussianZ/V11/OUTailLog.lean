import GaussianZ.V11.OUTailBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform logarithmic bounds for the actual Gaussian OU mixture. -/
noncomputable section
open MeasureTheory ProbabilityTheory GaussianZ.V11.Score
open scoped ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace GaussianZ.V11.OUTailBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

lemma residual_sq_le {s : ℝ} (hs : |s|≤1) (y x : E) :
    ‖y-s • x‖^2 ≤ 2*‖y‖^2+2*‖x‖^2 := by
  have hsmul : ‖s • x‖ ≤ ‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg x) hs
  have hnorm := (norm_sub_le y (s • x)).trans (add_le_add le_rfl hsmul)
  have hsq := (sq_le_sq₀ (norm_nonneg (y-s • x)) (by positivity)).2 hnorm
  nlinarith [sq_nonneg (‖y‖-‖x‖)]

/-- Jensen's inequality bounds the log-normalization uniformly away from
zero Gaussian variance, under only a second source moment. -/
theorem abs_log_partition_le (P : Measure E) [IsProbabilityMeasure P]
    (hP : Integrable (fun x : E => ‖x‖^2) P)
    {δ v s : ℝ} (hδ : 0<δ) (hv : δ≤v) (hs : |s|≤1) (y : E) :
    |Real.log (partition P v s y)| ≤
      (‖y‖^2 + ∫ x, ‖x‖^2 ∂P) / δ := by
  have hv₀ := lt_of_lt_of_le hδ hv
  have hIntBound : Integrable (fun x : E => 2*‖y‖^2+2*‖x‖^2) P :=
    (integrable_const _).add (hP.const_mul 2)
  have hi : Integrable (fun x => ‖y-s • x‖^2) P := by
    refine hIntBound.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact residual_sq_le hs y x
  have hInt : Integrable (fun x => -‖y-s • x‖^2/(2*v)) P := hi.neg.div_const _
  have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all P (fun x : E => Set.mem_univ (-‖y-s • x‖^2/(2*v)))) hInt
    (integrable_weight P v s hv₀ y)
  change Real.exp (∫ x, -‖y-s • x‖^2/(2*v) ∂P) ≤ partition P v s y at hJ
  have hlo := (Real.log_le_log_iff (Real.exp_pos _) (partition_pos P v s hv₀ y)).2 hJ
  rw [Real.log_exp,integral_div,integral_neg,neg_div] at hlo
  have hnormInt : (∫ x, ‖y-s • x‖^2 ∂P) ≤ 2*‖y‖^2+2*∫ x, ‖x‖^2 ∂P := by
    calc
      _ ≤ ∫ x : E, 2*‖y‖^2+2*‖x‖^2 ∂P := integral_mono hi hIntBound (residual_sq_le hs y)
      _ = _ := by rw [integral_add (integrable_const _) (hP.const_mul 2)]; simp [integral_const_mul]
  have hpart : partition P v s y ≤ 1 := by
    unfold partition
    calc
      _ ≤ ∫ x : E, (1:ℝ) ∂P := integral_mono (integrable_weight P v s hv₀ y)
        (integrable_const _) (weight_le_one _ _ hv₀ y)
      _ = _ := by simp
  have hsum : 0≤‖y‖^2+(∫ x, ‖x‖^2 ∂P) := add_nonneg (sq_nonneg _) (integral_nonneg (fun _=>sq_nonneg _))
  rw [abs_of_nonpos (Real.log_nonpos (partition_pos P v s hv₀ y).le hpart)]
  calc
    _ ≤ (∫ x, ‖y-s • x‖^2 ∂P)/(2*v) := by linarith
    _ ≤ (2*‖y‖^2+2*∫ x, ‖x‖^2 ∂P)/(2*v) :=
      div_le_div_of_nonneg_right hnormInt (by positivity)
    _ = (‖y‖^2+(∫ x, ‖x‖^2 ∂P))/v := by ring
    _ ≤ _ := div_le_div_of_nonneg_left hsum hδ hv

/-- Uniform logarithmic bound for the normalization factor when δ≤v≤1. -/
lemma abs_log_gaussianNormFactor_le (n : ℕ) {δ v : ℝ} (hδ : 0<δ) (hv : δ≤v) (hv₁ : v≤1) :
    |Real.log (gaussianNormFactor n v)| ≤
      (n:ℝ)/2 * (|Real.log (2*Real.pi*δ)| + |Real.log (2*Real.pi)|) := by
  have hv₀ := lt_of_lt_of_le hδ hv
  have hlo := Real.log_le_log (by positivity : 0<2*Real.pi*δ)
    (by gcongr : 2*Real.pi*δ≤2*Real.pi*v)
  have hhi := Real.log_le_log (by positivity : 0<2*Real.pi*v)
    (by nlinarith [mul_le_mul_of_nonneg_left hv₁ (show 0≤2*Real.pi by positivity)] : 2*Real.pi*v≤2*Real.pi)
  have h : |Real.log (2*Real.pi*v)| ≤ |Real.log (2*Real.pi*δ)| + |Real.log (2*Real.pi)| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log (2*Real.pi*δ)),abs_nonneg (Real.log (2*Real.pi))]
    · linarith [le_abs_self (Real.log (2*Real.pi)),abs_nonneg (Real.log (2*Real.pi*δ))]
  unfold gaussianNormFactor
  rw [Real.log_exp,abs_div,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg n),abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  calc
    _ ≤ (n:ℝ) * (|Real.log (2*Real.pi*δ)|+|Real.log (2*Real.pi)|)/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)) (by norm_num)
    _ = _ := by ring

/-- One constant for the actual normalized Gaussian mixture log-density
throughout any range δ≤v≤1 and |s|≤1. -/
theorem log_normalized_partition_bound {n : ℕ} (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x : Block n => ‖x‖^2) P) (δ : ℝ) (hδ : 0<δ) :
    ∃ C:ℝ,0<C ∧ ∀ (y : Block n) (v s : ℝ), δ≤v → v≤1 → |s|≤1 →
      |Real.log (gaussianNormFactor n v * partition P v s y)| ≤ C*(1+‖y‖^2) := by
  let A := (n:ℝ)/2 * (|Real.log (2*Real.pi*δ)|+|Real.log (2*Real.pi)|)
  let M := ∫ x, ‖x‖^2 ∂P
  have hM : 0≤M := integral_nonneg (fun _=>sq_nonneg _)
  have hA : 0≤A := by dsimp [A]; positivity
  let C := A+(1+M)/δ
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro y v s hv hv₁ hs
  have hv₀ := lt_of_lt_of_le hδ hv
  rw [Real.log_mul (gaussianNormFactor_pos n v).ne' (partition_pos P v s hv₀ y).ne']
  calc
    _ ≤ |Real.log (gaussianNormFactor n v)|+|Real.log (partition P v s y)| := abs_add_le _ _
    _ ≤ A+(‖y‖^2+M)/δ := add_le_add (abs_log_gaussianNormFactor_le n hδ hv hv₁)
      (abs_log_partition_le P hP hδ hv hs y)
    _ ≤ C*(1+‖y‖^2) := by
      dsimp [C]
      have h := mul_nonneg (show 0≤1+M*‖y‖^2 by positivity) (inv_nonneg.mpr hδ.le)
      have h₂ := mul_nonneg hA (sq_nonneg ‖y‖)
      ring_nf at h h₂ ⊢
      linarith

/-- The logarithmic factor in entropy dissipation has a uniform quadratic
bound for normalized mixture densities on the same parameter range. -/
theorem logRelative_normalized_partition_bound {n : ℕ} (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x : Block n => ‖x‖^2) P) (δ : ℝ) (hδ : 0<δ) (c : ℝ) :
    ∃ C:ℝ,0<C ∧ ∀ (y : Block n) (v s : ℝ), δ≤v → v≤1 → |s|≤1 →
      |Dissipation.logRelative (fun y' => gaussianNormFactor n v*partition P v s y') c y+1|
       ≤ C*(1+‖y‖^2) := by
  obtain ⟨A,hA,hbound⟩ := log_normalized_partition_bound P hP δ hδ
  refine ⟨A+|c+1|+1/2,by positivity,?_⟩
  intro y v s hv hv₁ hs
  unfold Dissipation.logRelative
  have heq : Real.log (gaussianNormFactor n v*partition P v s y)+‖y‖^2/2+c+1 =
      Real.log (gaussianNormFactor n v*partition P v s y)+‖y‖^2/2+(c+1) := by ring
  rw [heq]
  calc
    _ ≤ |Real.log (gaussianNormFactor n v*partition P v s y)|+|‖y‖^2/2|+|c+1| := by
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ A*(1+‖y‖^2)+‖y‖^2/2+|c+1| := by
      rw [abs_of_nonneg (by positivity:0≤‖y‖^2/2)]
      exact add_le_add (add_le_add (hbound y v s hv hv₁ hs) le_rfl) le_rfl
    _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg (c+1)) (sq_nonneg ‖y‖)]

end GaussianZ.V11.OUTailBounds
