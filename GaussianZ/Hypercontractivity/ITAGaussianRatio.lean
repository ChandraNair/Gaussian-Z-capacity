/-
# The Gaussian ratio bound of the midpoint remark

This file formalises the numerical remark in Section 4.4 of the manuscript.
For `H ~ N(0, K I_d)` the quantities `D_h(1/2)` and `I(H_+; H_-)` are explicit,

    D_h(1/2) = (d/2) ((K - 1)/2 - log((K + 1)/2)),
    I(H_+; H_-) = d log((K + 1)/(2 sqrt K)),

and the ratio `2 D_h(1/2) / I(H_+; H_-) / (K + 1)` equals `A(y)/B(y)` at
`y = (K - 1)/(K + 1)`, where `A(y) = y + (1 - y) log(1 - y)` and
`B(y) = -log(1 - y^2)`.  The main theorem `gaussian_ratio_bound` proves

    2 D_h(1/2) <= (5363 / 10000) (K + 1) I(H_+; H_-)   for all K >= 1.

The scalar inequality is proved by splitting at `y = 9/10`.  On `[9/10, 1)` we use
`A(y) <= y^2` and the first six terms of `B`.  On `[0, 9/10]` we use the partial
series lower bounds `truncA` and `truncB`; after multiplying by `13860` and dividing
by `y^2`, the required nonnegativity of a degree-11 polynomial `polyP` is certified
exactly by positive Bernstein coefficients on the three intervals `[0,2/5]`,
`[2/5,17/40]`, `[17/40,9/10]`.
-/

import GaussianZ.Hypercontractivity.ITALogSobolev

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal InnerProductSpace

namespace GaussianZ.ITAGaussianRatio

open GaussianZ.V11 GaussianZ.ITALogSobolev GaussianZ.ITARotation

/-! ## Partial sums of the logarithmic series -/

/-- Truncated series upper bound for `y + (1-y) log(1-y)`. -/
def truncA (y : ℝ) : ℝ :=
  y - (1 - y) * ∑ k ∈ Finset.range 12, y ^ (k + 1) / (k + 1)

/-- Truncated series lower bound for `-log(1-y^2)`. -/
def truncB (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 6, y ^ (2 * (j + 1)) / (j + 1)

lemma sum_range_le_neg_log_one_sub {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, y ^ (k + 1) / (k + 1) ≤ -Real.log (1 - y) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := y) (by rwa [abs_of_nonneg hy0])
  rw [← h.tsum_eq]
  refine h.summable.sum_le_tsum (Finset.range N) ?_
  intro i _
  positivity

lemma sum_range_sq_le_neg_log_one_sub_sq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, y ^ (2 * (k + 1)) / (k + 1) ≤ -Real.log (1 - y ^ 2) := by
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  have hy2lt : y ^ 2 < 1 := by nlinarith [hy0, hy1, sq_nonneg (1 - y)]
  have h := sum_range_le_neg_log_one_sub hy2 hy2lt N
  simpa [pow_mul] using h

lemma truncA_le_A {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    y + (1 - y) * Real.log (1 - y) ≤ truncA y := by
  have h := sum_range_le_neg_log_one_sub hy0 hy1 12
  have hmul := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hy1.le)
  unfold truncA
  nlinarith [hmul]

lemma truncB_le_B {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    truncB y ≤ -Real.log (1 - y ^ 2) := by
  unfold truncB
  exact sum_range_sq_le_neg_log_one_sub_sq hy0 hy1 6

lemma truncB_nonneg (y : ℝ) : 0 ≤ truncB y := by
  unfold truncB
  apply Finset.sum_nonneg
  intro j _
  rw [show y ^ (2 * (j + 1)) = (y ^ 2) ^ (j + 1) by rw [pow_mul]]
  positivity

lemma truncA_eq_poly (y : ℝ) :
    truncA y = y - (1 - y) * (y + y^2/2 + y^3/3 + y^4/4 + y^5/5 + y^6/6
      + y^7/7 + y^8/8 + y^9/9 + y^10/10 + y^11/11 + y^12/12) := by
  simp only [truncA, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma truncB_eq_poly (y : ℝ) :
    truncB y = y^2 + y^4/2 + y^6/3 + y^8/4 + y^10/5 + y^12/6 := by
  simp only [truncB, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-! ## The degree-11 polynomial and its Bernstein certificates -/

/-- `13860 * (5363 * truncB y - 10000 * truncA y) = y^2 * polyP y`. -/
def polyP (y : ℝ) : ℝ :=
  -11550000*y^11 + 11338530*y^10 - 1260000*y^9 + 13326236*y^8 - 1925000*y^7
    + 16107795*y^6 - 3300000*y^5 + 20157060*y^4 - 6930000*y^3 + 25615590*y^2
    - 23100000*y + 5031180

lemma poly_identity (y : ℝ) :
    (13860 : ℝ) * (5363 * truncB y - 10000 * truncA y) = y ^ 2 * polyP y := by
  rw [truncA_eq_poly, truncB_eq_poly]
  simp only [polyP]
  field_simp
  ring

/-- Coefficients of `polyP` on `[0, 2/5]` in the Bernstein basis `t^k (1-t)^{11-k}`. -/
private def bernC1 : Fin 12 → ℝ := ![
  245663085937500, 2251122070312500, 9199872773437500, 22011114726562500,
  33984524371875000, 35128832165625000, 24326073993375000, 10895208685625000,
  2872162521739500, 343672644718500, 1692553117100, 15352238100]

/-- Coefficients of `polyP` on `[2/5, 17/40]` in the Bernstein basis `t^k (1-t)^{11-k}`. -/
private def bernC2 : Fin 12 → ℝ := ![
  131874721119810355200, 632603267501863731200, 10065069275770519552000, 84186631004498165760000,
  343556357818729627648000, 821214418390335016140800, 1257345513070505196748800, 1278790343438192779264000,
  864660667399492501760000, 375065099038373426496000, 94756845186166978590800, 10627232332883371712800]

/-- Coefficients of `polyP` on `[17/40, 9/10]` in the Bernstein basis `t^k (1-t)^{11-k}`. -/
private def bernC3 : Fin 12 → ℝ := ![
  10627232332883371712800, 537611054697169183590800, 9121600368852466001616000, 62128243557330166980640000,
  231455337946427291423744000, 539742880786428090241228800, 838676740189900661533900800, 889165564769781585297408000,
  639493090578022898073600000, 299815952066039743905792000, 82881404259181376254771200, 10247202877950546621235200]

lemma bernstein_fin_nonneg (n : ℕ) (c : Fin (n + 1) → ℝ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc : ∀ k, 0 ≤ c k) :
    0 ≤ ∑ k : Fin (n + 1), c k * t ^ (k : ℕ) * (1 - t) ^ (n - (k : ℕ)) := by
  refine Finset.sum_nonneg ?_
  intro k _
  exact mul_nonneg (mul_nonneg (hc k) (pow_nonneg ht0 _))
    (pow_nonneg (sub_nonneg.mpr ht1) _)

lemma bernC1_nonneg : ∀ k : Fin 12, 0 ≤ bernC1 k := by
  intro k; fin_cases k <;> simp [bernC1]

lemma bernC2_nonneg : ∀ k : Fin 12, 0 ≤ bernC2 k := by
  intro k; fin_cases k <;> simp [bernC2]

lemma bernC3_nonneg : ∀ k : Fin 12, 0 ≤ bernC3 k := by
  intro k; fin_cases k <;> simp [bernC3]

private lemma bern_identity_one (t : ℝ) :
    (5 : ℝ)^11 * polyP ((2 * t) / 5) =
      ∑ k : Fin 12, bernC1 k * t ^ (k : ℕ) * (1 - t) ^ (11 - (k : ℕ)) := by
  simp only [polyP, Fin.sum_univ_succ]
  simp only [bernC1, Fin.val_zero, Fin.val_succ, pow_zero, Nat.sub_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

private lemma bern_identity_two (t : ℝ) :
    (40 : ℝ)^11 * polyP ((16 + t) / 40) =
      ∑ k : Fin 12, bernC2 k * t ^ (k : ℕ) * (1 - t) ^ (11 - (k : ℕ)) := by
  simp only [polyP, Fin.sum_univ_succ]
  simp only [bernC2, Fin.val_zero, Fin.val_succ, pow_zero, Nat.sub_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

private lemma bern_identity_three (t : ℝ) :
    (40 : ℝ)^11 * polyP ((17 + 19 * t) / 40) =
      ∑ k : Fin 12, bernC3 k * t ^ (k : ℕ) * (1 - t) ^ (11 - (k : ℕ)) := by
  simp only [polyP, Fin.sum_univ_succ]
  simp only [bernC3, Fin.val_zero, Fin.val_succ, pow_zero, Nat.sub_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

private lemma polyP_nonneg_first {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 2 / 5) :
    0 ≤ polyP y := by
  set t : ℝ := (5 / 2) * y with htdef
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [htdef]; linarith
  have hy : y = (2 * t) / 5 := by rw [htdef]; ring
  have hsum : 0 ≤ ∑ k : Fin 12,
      bernC1 k * t ^ (k : ℕ) * (1 - t) ^ (11 - (k : ℕ)) :=
    bernstein_fin_nonneg 11 bernC1 t ht0 ht1 bernC1_nonneg
  have hpos : 0 ≤ (5 : ℝ)^11 * polyP y := by
    rw [hy, bern_identity_one]
    exact hsum
  have h5 : (0 : ℝ) < (5 : ℝ)^11 := by positivity
  nlinarith [hpos, h5]

private lemma polyP_nonneg_second {y : ℝ} (hy0 : 2 / 5 ≤ y) (hy1 : y ≤ 17 / 40) :
    0 ≤ polyP y := by
  set t : ℝ := 40 * y - 16 with htdef
  have ht0 : 0 ≤ t := by rw [htdef]; linarith
  have ht1 : t ≤ 1 := by rw [htdef]; linarith
  have hy : y = (16 + t) / 40 := by rw [htdef]; ring
  have hsum : 0 ≤ ∑ k : Fin 12,
      bernC2 k * t ^ (k : ℕ) * (1 - t) ^ (11 - (k : ℕ)) :=
    bernstein_fin_nonneg 11 bernC2 t ht0 ht1 bernC2_nonneg
  have hpos : 0 ≤ (40 : ℝ)^11 * polyP y := by
    rw [hy, bern_identity_two]
    exact hsum
  have h40 : (0 : ℝ) < (40 : ℝ)^11 := by positivity
  nlinarith [hpos, h40]

private lemma polyP_nonneg_third {y : ℝ} (hy0 : 17 / 40 ≤ y) (hy1 : y ≤ 9 / 10) :
    0 ≤ polyP y := by
  set t : ℝ := (40 * y - 17) / 19 with htdef
  have ht0 : 0 ≤ t := by rw [htdef]; linarith
  have ht1 : t ≤ 1 := by rw [htdef]; linarith
  have hy : y = (17 + 19 * t) / 40 := by rw [htdef]; ring
  have hsum : 0 ≤ ∑ k : Fin 12,
      bernC3 k * t ^ (k : ℕ) * (1 - t) ^ (11 - (k : ℕ)) :=
    bernstein_fin_nonneg 11 bernC3 t ht0 ht1 bernC3_nonneg
  have hpos : 0 ≤ (40 : ℝ)^11 * polyP y := by
    rw [hy, bern_identity_three]
    exact hsum
  have h40 : (0 : ℝ) < (40 : ℝ)^11 := by positivity
  nlinarith [hpos, h40]

/-- `polyP` is nonnegative on `[0, 9/10]`. -/
lemma polyP_nonneg {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 9 / 10) : 0 ≤ polyP y := by
  by_cases h : y ≤ 2 / 5
  · exact polyP_nonneg_first hy0 h
  · have h' : 2 / 5 < y := lt_of_not_ge h
    by_cases h2 : y ≤ 17 / 40
    · exact polyP_nonneg_second h'.le h2
    · have h2' : 17 / 40 < y := lt_of_not_ge h2
      exact polyP_nonneg_third h2'.le hy1

lemma truncA_ineq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 9 / 10) :
    (10000 : ℝ) * truncA y ≤ 5363 * truncB y := by
  have hP := polyP_nonneg hy0 hy1
  have hprod : 0 ≤ y ^ 2 * polyP y := mul_nonneg (sq_nonneg y) hP
  rw [← poly_identity] at hprod
  nlinarith [hprod]

/-! ## The scalar inequality in `y = (K-1)/(K+1)` -/

lemma low_region_bound {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 9 / 10) :
    y + (1 - y) * Real.log (1 - y) ≤ (5363 / 10000) * (-Real.log (1 - y ^ 2)) := by
  have hy1' : y < 1 := by linarith
  have hA := truncA_le_A hy0 hy1'
  have hB := truncB_le_B hy0 hy1'
  have hG := truncA_ineq hy0 hy1
  have h1 : (10000 : ℝ) * (y + (1 - y) * Real.log (1 - y)) ≤ 10000 * truncA y := by
    nlinarith [hA]
  have h2 : (5363 : ℝ) * truncB y ≤ 5363 * (-Real.log (1 - y ^ 2)) := by
    nlinarith [hB]
  linarith

/-- First six terms of the expansion of `B(y) = -log(1-y^2)`. -/
def sixTerm (y : ℝ) : ℝ := ∑ j ∈ Finset.range 6, y ^ (2 * j) / (j + 1)

lemma truncB_eq_mul_sixTerm (y : ℝ) : truncB y = y ^ 2 * sixTerm y := by
  unfold truncB sixTerm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hp : 2 * (j + 1) = 2 + 2 * j := by ring
  rw [hp, ← mul_div_assoc, ← pow_add]

lemma sixTerm_mono {y : ℝ} (hy : 9 / 10 ≤ y) : sixTerm (9 / 10) ≤ sixTerm y := by
  unfold sixTerm
  apply Finset.sum_le_sum
  intro j _
  have hpow : (9 / 10 : ℝ) ^ (2 * j) ≤ y ^ (2 * j) :=
    pow_le_pow_left₀ (by norm_num) hy (2 * j)
  exact div_le_div_of_nonneg_right hpow (by positivity)

lemma sixTerm_at_nine_tenths : (19 / 10 : ℝ) ≤ sixTerm (9 / 10) := by
  unfold sixTerm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma high_region_bound {y : ℝ} (hy0 : 9 / 10 ≤ y) (hy1 : y < 1) :
    y + (1 - y) * Real.log (1 - y) ≤ (5363 / 10000) * (-Real.log (1 - y ^ 2)) := by
  have hlog : Real.log (1 - y) ≤ -y := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - y)
    linarith
  have hA : y + (1 - y) * Real.log (1 - y) ≤ y ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 1 - y)
    nlinarith [hmul]
  have hB : truncB y ≤ -Real.log (1 - y ^ 2) := truncB_le_B (by linarith) hy1
  have hS : (19 / 10 : ℝ) ≤ sixTerm y := le_trans sixTerm_at_nine_tenths (sixTerm_mono hy0)
  have hBpos : 0 ≤ -Real.log (1 - y ^ 2) := le_trans (truncB_nonneg y) hB
  have hy2mul : (19 / 10) * y ^ 2 ≤ truncB y := by
    rw [truncB_eq_mul_sixTerm]
    calc (19 / 10) * y ^ 2 = y ^ 2 * (19 / 10) := by ring
      _ ≤ y ^ 2 * sixTerm y := mul_le_mul_of_nonneg_left hS (sq_nonneg y)
  have hAy2 : y ^ 2 ≤ (10 / 19) * truncB y := by nlinarith [hy2mul]
  have hfrac : (10 / 19 : ℝ) ≤ 5363 / 10000 := by norm_num
  have hconst : (10 / 19) * truncB y ≤ (5363 / 10000) * truncB y :=
    mul_le_mul_of_nonneg_right hfrac (truncB_nonneg y)
  have hB' : (5363 / 10000) * truncB y ≤ (5363 / 10000) * (-Real.log (1 - y ^ 2)) :=
    mul_le_mul_of_nonneg_left hB (by norm_num)
  linarith

/-- The scalar inequality behind the remark: for `0 ≤ y < 1`,
`A(y) ≤ (5363/10000) B(y)`. -/
theorem ratio_bound_real {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    y + (1 - y) * Real.log (1 - y) ≤ (5363 / 10000) * (-Real.log (1 - y ^ 2)) := by
  by_cases h : y ≤ 9 / 10
  · exact low_region_bound hy0 h
  · exact high_region_bound (le_of_not_ge h) hy1


/-! ## A quantitative witness near the maximum -/

/-- Upper bound for `-log(1-y)` from the alternating remainder estimate. -/
lemma neg_log_le_sum_range_add {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (N : ℕ) :
    -Real.log (1 - y) ≤
      (∑ k ∈ Finset.range N, y ^ (k + 1) / (k + 1)) + y ^ (N + 1) / (1 - y) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := y) (by rwa [abs_of_nonneg hy0]) N
  rw [abs_of_nonneg hy0] at h
  have h2 := (abs_le.mp h).1
  linarith

/-- Lower bound for `A(y) = y + (1-y) log(1-y)` from the same remainder estimate. -/
lemma truncA_sub_le_A {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    truncA y - y ^ 13 ≤ y + (1 - y) * Real.log (1 - y) := by
  have h := neg_log_le_sum_range_add hy0 hy1 12
  have hmul := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hy1.le)
  have hsplit : (1 - y) * ((∑ k ∈ Finset.range 12, y ^ (k + 1) / (k + 1)) + y ^ 13 / (1 - y))
      = (1 - y) * ∑ k ∈ Finset.range 12, y ^ (k + 1) / (k + 1) + y ^ 13 := by
    field_simp [show 1 - y ≠ 0 by linarith]
  rw [hsplit] at hmul
  have hneg : (1 - y) * (-Real.log (1 - y)) = -((1 - y) * Real.log (1 - y)) := by ring
  unfold truncA
  linarith [hmul, hneg]

/-- Upper bound for `B(y) = -log(1-y^2)` from the same remainder estimate. -/
lemma neg_log_le_truncB_add {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    -Real.log (1 - y ^ 2) ≤ truncB y + y ^ 14 / (1 - y ^ 2) := by
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  have hy2lt : y ^ 2 < 1 := by nlinarith [hy0, hy1, sq_nonneg (1 - y)]
  have h := Real.abs_log_sub_add_sum_range_le (x := y ^ 2) (by rwa [abs_of_nonneg hy2]) 6
  rw [abs_of_nonneg hy2] at h
  have h2 := (abs_le.mp h).1
  have hsum : (∑ i ∈ Finset.range 6, (y ^ 2) ^ (i + 1) / (↑i + 1)) = truncB y := by
    unfold truncB
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_mul]
  rw [hsum] at h2
  have hy14 : (y ^ 2) ^ 7 = y ^ 14 := by
    calc (y ^ 2) ^ 7 = y ^ (2 * 7) := (pow_mul y 2 7).symm
      _ = y ^ 14 := by norm_num
  rw [hy14] at h2
  linarith

/-- Exact rational check at `y = 2/5` (`K = 7/3`). -/
lemma witness_ineq :
    (5362 / 10000 : ℝ) *
        (truncB (2 / 5) + (2 / 5) ^ 14 / (1 - (2 / 5) ^ 2))
      < truncA (2 / 5) - (2 / 5) ^ 13 := by
  rw [truncA_eq_poly, truncB_eq_poly]
  norm_num

/-- At `y = 2/5` (corresponding to `K = 7/3`) the ratio exceeds `0.5362`. -/
theorem ratio_gt_at_two_fifths :
    (5362 / 10000 : ℝ) <
      ((2 / 5 : ℝ) + (1 - 2 / 5) * Real.log (1 - 2 / 5)) /
        (-Real.log (1 - (2 / 5 : ℝ) ^ 2)) := by
  have hy0 : (0 : ℝ) ≤ 2 / 5 := by norm_num
  have hy1 : (2 / 5 : ℝ) < 1 := by norm_num
  have hBpos : 0 < -Real.log (1 - (2 / 5 : ℝ) ^ 2) := by
    have h1 : 0 < 1 - (2 / 5 : ℝ) ^ 2 := by norm_num
    have h2 : 1 - (2 / 5 : ℝ) ^ 2 < 1 := by norm_num
    have := Real.log_neg h1 h2
    linarith
  have hA_lo := truncA_sub_le_A hy0 hy1
  have hB_hi := neg_log_le_truncB_add hy0 hy1
  have hw := witness_ineq
  have hB' : (5362 / 10000 : ℝ) * (-Real.log (1 - (2 / 5 : ℝ) ^ 2))
      ≤ (5362 / 10000) * (truncB (2 / 5) + (2 / 5) ^ 14 / (1 - (2 / 5) ^ 2)) :=
    mul_le_mul_of_nonneg_left hB_hi (by norm_num)
  rw [lt_div_iff₀ hBpos]
  linarith [hA_lo, hB', hw]

/-- `A(y)` expressed through `K`, with `y = (K-1)/(K+1)`. -/
lemma scalar_y_eq (K : ℝ) (hK : 1 ≤ K) :
    (K - 1) / (K + 1) + (1 - (K - 1) / (K + 1)) *
        Real.log (1 - (K - 1) / (K + 1)) =
      (1 - (K - 1) / (K + 1)) * ((K - 1) / 2 - Real.log ((K + 1) / 2)) := by
  have hKp : 0 < K + 1 := by linarith
  let y : ℝ := (K - 1) / (K + 1)
  have h1my : 1 - y = 2 / (K + 1) := by
    dsimp [y]; field_simp; ring
  have hlog1 : Real.log (1 - y) = -Real.log ((K + 1) / 2) := by
    rw [h1my, show 2 / (K + 1) = ((K + 1) / 2)⁻¹ by field_simp, Real.log_inv]
  have hA : y + (1 - y) * Real.log (1 - y) =
      (1 - y) * ((K - 1) / 2 - Real.log ((K + 1) / 2)) := by
    rw [hlog1]
    dsimp [y]
    field_simp
    ring
  simpa [y] using hA

/-- `B(y)` expressed through `K`, with `y = (K-1)/(K+1)`. -/
lemma scalar_y_sq_eq (K : ℝ) (hK : 1 ≤ K) :
    -Real.log (1 - ((K - 1) / (K + 1)) ^ 2) =
      2 * Real.log ((K + 1) / (2 * Real.sqrt K)) := by
  have hK0 : 0 < K := by linarith
  have hKp : 0 < K + 1 := by linarith
  let y : ℝ := (K - 1) / (K + 1)
  have hBeq : -Real.log (1 - y ^ 2) =
      2 * Real.log ((K + 1) / (2 * Real.sqrt K)) := by
    have hy2 : 1 - y ^ 2 = 4 * K / (K + 1) ^ 2 := by
      dsimp [y]; field_simp; ring
    rw [hy2]
    have h4K : (0 : ℝ) < 4 * K := by positivity
    have hsq : (0 : ℝ) < (K + 1) ^ 2 := by positivity
    have hsqK : (0 : ℝ) < 2 * Real.sqrt K := by positivity
    rw [Real.log_div h4K.ne' hsq.ne', Real.log_mul (by norm_num) hK0.ne',
      Real.log_pow]
    have hmain : Real.log ((K + 1) / (2 * Real.sqrt K)) =
        Real.log (K + 1) - Real.log (2 * Real.sqrt K) :=
      Real.log_div hKp.ne' hsqK.ne'
    rw [hmain, Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hK0).ne',
      Real.log_sqrt hK0.le]
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [h4]
    ring
  simpa [y] using hBeq

/-- The scalar inequality in the Gaussian parameter `K ≥ 1`. -/
theorem scalar_bound {K : ℝ} (hK : 1 ≤ K) :
    (K - 1) / 2 - Real.log ((K + 1) / 2) ≤
      (5363 / 10000) * (K + 1) * Real.log ((K + 1) / (2 * Real.sqrt K)) := by
  have hKp : 0 < K + 1 := by linarith
  let y : ℝ := (K - 1) / (K + 1)
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hKp.le
  have hy1 : y < 1 := by
    rw [div_lt_one hKp]
    linarith
  have h1my : 1 - y = 2 / (K + 1) := by
    dsimp [y]; field_simp; ring
  have hAeq : y + (1 - y) * Real.log (1 - y) =
      (1 - y) * ((K - 1) / 2 - Real.log ((K + 1) / 2)) := by
    simpa [y] using scalar_y_eq K hK
  have hBeq : -Real.log (1 - y ^ 2) =
      2 * Real.log ((K + 1) / (2 * Real.sqrt K)) := by
    simpa [y] using scalar_y_sq_eq K hK
  have hscalar := ratio_bound_real hy0 hy1
  rw [hAeq, hBeq] at hscalar
  have hmul := mul_le_mul_of_nonneg_left hscalar hKp.le
  have hprod : (K + 1) * (1 - y) = 2 := by
    rw [h1my]; field_simp
  have h2 : (K + 1) * ((1 - y) * ((K - 1) / 2 - Real.log ((K + 1) / 2))) =
      2 * ((K - 1) / 2 - Real.log ((K + 1) / 2)) := by
    rw [← mul_assoc, hprod]
  have h3 : (K + 1) * ((5363 / 10000) * (2 * Real.log ((K + 1) / (2 * Real.sqrt K)))) =
      2 * ((5363 / 10000) * (K + 1) * Real.log ((K + 1) / (2 * Real.sqrt K))) := by
    ring
  linarith

/-- At `K = 7/3` the normalized ratio exceeds `0.5362` (the maximum is near `K = 2.3`). -/
theorem ratio_witness_seven_thirds :
    (5362 / 10000 : ℝ) <
      (((7 / 3 : ℝ) - 1) / 2 - Real.log (((7 / 3 : ℝ) + 1) / 2)) /
        (((7 / 3 : ℝ) + 1) *
          Real.log (((7 / 3 : ℝ) + 1) / (2 * Real.sqrt (7 / 3 : ℝ)))) := by
  have hK : (1 : ℝ) ≤ 7 / 3 := by norm_num
  have hA := scalar_y_eq (7 / 3) hK
  have hB := scalar_y_sq_eq (7 / 3) hK
  norm_num at hA hB
  norm_num
  have hN : (2 / 3 - Real.log (5 / 3 : ℝ)) =
      (5 / 3) * (2 / 5 + 3 / 5 * Real.log (3 / 5 : ℝ)) := by
    linarith [hA]
  have hD : (10 / 3 : ℝ) * Real.log (10 / 3 / (2 * (Real.sqrt 7 / Real.sqrt 3))) =
      (5 / 3) * (-Real.log (21 / 25 : ℝ)) := by
    linarith [hB]
  have hBpos : 0 < -Real.log (21 / 25 : ℝ) := by
    have h1 : 0 < (21 / 25 : ℝ) := by norm_num
    have h2 : (21 / 25 : ℝ) < 1 := by norm_num
    have := Real.log_neg h1 h2
    linarith
  rw [hN, hD]
  have hfrac : ((5 / 3 : ℝ) * (2 / 5 + 3 / 5 * Real.log (3 / 5 : ℝ))) /
        ((5 / 3) * (-Real.log (21 / 25 : ℝ))) =
      (2 / 5 + 3 / 5 * Real.log (3 / 5 : ℝ)) / (-Real.log (21 / 25 : ℝ)) := by
    field_simp [hBpos.ne']
  rw [hfrac]
  have hw := ratio_gt_at_two_fifths
  norm_num at hw
  exact hw

/-! ## The isotropic Gaussian computation -/

/-- OU smoothing of a centered isotropic Gaussian is again centered isotropic, with
variance `z K + (1-z)`. -/
lemma ouSmoothing_isotropicGaussian (n : ℕ) (K z : ℝ) (hK : 0 ≤ K) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) :
    ouSmoothing (isotropicGaussian (0 : Block n) K) z =
      isotropicGaussian (0 : Block n) (z * K + (1 - z)) := by
  rw [GaussianZ.V11.OUEndpoints.ouSmoothing_eq_independentSum _ z hz1,
    GaussianZ.V11.isotropicGaussian_zero_map_smul (Real.sqrt z) K hK, Real.sq_sqrt hz0,
    GaussianZ.V11.independentSum_isotropicGaussian _ _ (mul_nonneg hz0 hK)
      (sub_nonneg.mpr hz1)]
  simp only [add_zero]

lemma halfSmoothing_isotropicGaussian (n : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    halfSmoothing (isotropicGaussian (0 : Block n) K) =
      isotropicGaussian (0 : Block n) ((K + 1) / 2) := by
  rw [GaussianZ.ITAScore.halfSmoothing_eq_ouSmoothing]
  rw [ouSmoothing_isotropicGaussian n K (1 / 2) hK (by norm_num) (by norm_num)]
  congr 1
  ring

lemma isotropicGaussian_KLReal_stdGaussian (n : ℕ) (v : ℝ) (hv : 0 < v) :
    KLReal (isotropicGaussian (0 : Block n) v) (stdGaussian (Block n)) =
      (n : ℝ) * (v - 1 - Real.log v) / 2 := by
  have h := (GaussianZ.V11.OUEndpoints.isotropicGaussian_KL_stdGaussian (0 : Block n) v hv).2
  simpa using h

/-- Twice the heat-flow divergence at `t = 1/2` for `H ~ N(0, K I_d)`. -/
lemma two_mul_heatProfile_half_isotropicGaussian (n : ℕ) (K : ℝ) (hK : 0 < K) :
    2 * heatProfile (isotropicGaussian (0 : Block n) K) (1 / 2) =
      (n : ℝ) * ((K - 1) / 2 - Real.log ((K + 1) / 2)) := by
  rw [heatProfile_half]
  simp only [GaussianZ.ITAFisher.entropyProfile, GaussianZ.V11.ouD]
  rw [ouSmoothing_isotropicGaussian n K (1 / 2) hK.le (by norm_num) (by norm_num)]
  have hv : (0 : ℝ) < (1 / 2) * K + (1 - 1 / 2) := by linarith
  rw [isotropicGaussian_KLReal_stdGaussian n _ hv]
  have hv_eq : (1 / 2) * K + (1 - 1 / 2) = (K + 1) / 2 := by ring
  rw [hv_eq]
  ring

/-- The mutual information `I(H_+; H_-)` for `H ~ N(0, K I_d)`. -/
lemma mutualInformation_isotropicGaussian (n : ℕ) (K : ℝ) (hK : 0 < K) :
    (GaussianZ.ITAKLChain.mutualInformation
      (rotatedPairLaw (isotropicGaussian (0 : Block n) K))).toReal =
      (n : ℝ) * Real.log ((K + 1) / (2 * Real.sqrt K)) := by
  let P := isotropicGaussian (0 : Block n) K
  have hfin : klDiv P (stdGaussian (Block n)) ≠ ⊤ :=
    (GaussianZ.V11.OUEndpoints.isotropicGaussian_KL_stdGaussian (0 : Block n) K hK).1
  have hrot := rotation_kl_identity_real P hfin
  have hD : (klDiv P (stdGaussian (Block n))).toReal =
      (n : ℝ) * (K - 1 - Real.log K) / 2 := by
    simpa [P, GaussianZ.V11.KLReal] using
      (GaussianZ.V11.OUEndpoints.isotropicGaussian_KL_stdGaussian (0 : Block n) K hK).2
  have hDh : (klDiv (halfSmoothing P) (stdGaussian (Block n))).toReal =
      (n : ℝ) * ((K + 1) / 2 - 1 - Real.log ((K + 1) / 2)) / 2 := by
    rw [halfSmoothing_isotropicGaussian n K hK.le]
    simpa [GaussianZ.V11.KLReal] using
      (GaussianZ.V11.OUEndpoints.isotropicGaussian_KL_stdGaussian (0 : Block n)
        ((K + 1) / 2) (by positivity)).2
  have hlogeq : Real.log ((K + 1) / 2) - Real.log K / 2 =
      Real.log ((K + 1) / (2 * Real.sqrt K)) := by
    have hsqrt : (0 : ℝ) < Real.sqrt K := Real.sqrt_pos.mpr hK
    have hmain : Real.log ((K + 1) / (2 * Real.sqrt K)) =
        Real.log ((K + 1) / 2) - Real.log (Real.sqrt K) := by
      rw [show (K + 1) / (2 * Real.sqrt K) = ((K + 1) / 2) / Real.sqrt K by ring]
      exact Real.log_div (by positivity) hsqrt.ne'
    rw [hmain, Real.log_sqrt hK.le]
  rw [hD, hDh] at hrot
  nlinarith [hrot, hlogeq]

/-! ## The Gaussian ratio bound -/

/-- The numerical remark of Section 4.4: for `H ~ N(0, K I_d)` and `K ≥ 1`,
`2 D_h(1/2) ≤ (5363/10000) (K + 1) I(H_+; H_-)`. -/
theorem gaussian_ratio_bound (n : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    2 * heatProfile (isotropicGaussian (0 : Block n) K) (1 / 2) ≤
      (5363 / 10000) * (K + 1) *
        (GaussianZ.ITAKLChain.mutualInformation
          (rotatedPairLaw (isotropicGaussian (0 : Block n) K))).toReal := by
  have hK0 : 0 < K := by linarith
  rw [two_mul_heatProfile_half_isotropicGaussian n K hK0,
    mutualInformation_isotropicGaussian n K hK0]
  have hs := scalar_bound hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h := mul_le_mul_of_nonneg_left hs hn
  calc
    (n : ℝ) * ((K - 1) / 2 - Real.log ((K + 1) / 2))
        ≤ (n : ℝ) * ((5363 / 10000) * (K + 1) *
            Real.log ((K + 1) / (2 * Real.sqrt K))) := h
    _ = (5363 / 10000) * (K + 1) *
          ((n : ℝ) * Real.log ((K + 1) / (2 * Real.sqrt K))) := by ring

/-- The same inequality in ratio form for `K > 1`. -/
theorem gaussian_ratio_le (n : ℕ) {K : ℝ} (hK : 1 < K) :
    2 * heatProfile (isotropicGaussian (0 : Block n) K) (1 / 2) /
        (GaussianZ.ITAKLChain.mutualInformation
          (rotatedPairLaw (isotropicGaussian (0 : Block n) K))).toReal
      ≤ (5363 / 10000) * (K + 1) := by
  have hK1 : 1 ≤ K := hK.le
  have hK0 : 0 < K := by linarith
  by_cases hn : n = 0
  · subst hn
    rw [two_mul_heatProfile_half_isotropicGaussian 0 K hK0,
      mutualInformation_isotropicGaussian 0 K hK0]
    simp
    positivity
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hIpos : 0 < (GaussianZ.ITAKLChain.mutualInformation
        (rotatedPairLaw (isotropicGaussian (0 : Block n) K))).toReal := by
      rw [mutualInformation_isotropicGaussian n K hK0]
      apply mul_pos hnpos
      apply Real.log_pos
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt K)]
      have hsq := Real.sq_sqrt hK0.le
      have hspos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK0
      nlinarith [sq_nonneg (Real.sqrt K - 1)]
    rw [div_le_iff₀ hIpos]
    have h := gaussian_ratio_bound n hK1
    calc
      2 * heatProfile (isotropicGaussian (0 : Block n) K) (1 / 2)
          ≤ (5363 / 10000) * (K + 1) *
              (GaussianZ.ITAKLChain.mutualInformation
                (rotatedPairLaw (isotropicGaussian (0 : Block n) K))).toReal := h
      _ = ((5363 / 10000) * (K + 1)) *
              (GaussianZ.ITAKLChain.mutualInformation
                (rotatedPairLaw (isotropicGaussian (0 : Block n) K))).toReal := by ring

/-- At `K = 7/3` the Gaussian ratio `2 D_h(1/2) / ((K+1) I(H_+;H_-))` exceeds `0.5362`. -/
theorem gaussian_ratio_witness_seven_thirds (n : ℕ) (hn : 0 < n) :
    (5362 / 10000 : ℝ) <
      2 * heatProfile (isotropicGaussian (0 : Block n) (7 / 3)) (1 / 2) /
        ((7 / 3 + 1) *
          (GaussianZ.ITAKLChain.mutualInformation
            (rotatedPairLaw (isotropicGaussian (0 : Block n) (7 / 3)))).toReal) := by
  have hK0 : (0 : ℝ) < 7 / 3 := by norm_num
  rw [two_mul_heatProfile_half_isotropicGaussian n (7 / 3) hK0,
    mutualInformation_isotropicGaussian n (7 / 3) hK0]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hlogpos : 0 < Real.log (((7 / 3 : ℝ) + 1) / (2 * Real.sqrt (7 / 3 : ℝ))) := by
    apply Real.log_pos
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (7 / 3))]
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 7 / 3 by norm_num)
    have hspos : 0 < Real.sqrt (7 / 3) := Real.sqrt_pos.mpr (by norm_num)
    nlinarith [sq_nonneg (Real.sqrt (7 / 3) - 1)]
  have hcancel : ((n : ℝ) * ((7 / 3 - 1) / 2 - Real.log ((7 / 3 + 1) / 2))) /
        ((7 / 3 + 1) * ((n : ℝ) * Real.log ((7 / 3 + 1) / (2 * Real.sqrt (7 / 3))))) =
      ((7 / 3 - 1) / 2 - Real.log ((7 / 3 + 1) / 2)) /
        ((7 / 3 + 1) * Real.log ((7 / 3 + 1) / (2 * Real.sqrt (7 / 3)))) := by
    field_simp [hnR, hlogpos.ne']
  rw [hcancel]
  exact ratio_witness_seven_thirds

end GaussianZ.ITAGaussianRatio
