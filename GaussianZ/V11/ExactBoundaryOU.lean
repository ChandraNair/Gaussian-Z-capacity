import GaussianZ.V11.ExactBoundary
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The OU coefficient at the exact fixed-ell boundary

Section 3 of the Gaussian Z extensions derives the exact intermediate
threshold T(A,N) and shows T(A,N)>60A and T(A,N)>6N. These two bounds alone
imply the needed OU inequality at ell=8A. The proof below uses a finite
geometric sum and an explicit rational endpoint estimate, so no separate
real-power concavity lemma is required.
-/

open scoped BigOperators

namespace GaussianZ.V11.ExactBoundary

/-- On the short interval 0 ≤ x ≤ 1/6, a geometric sum bounds the tenth power
by 1+60x. This is an elementary rational estimate. -/
theorem tenth_power_le_one_add_sixty_mul (x : ℝ) (hx : 0 ≤ x)
    (hx' : x ≤ 1/6) : (1+x)^10 ≤ 1+60*x := by
  have hbase₀ : 0 ≤ 1+x := by linarith
  have hbase : 1+x ≤ 7/6 := by linarith
  have hterm (k : ℕ) (hk : k ∈ Finset.range 10) :
      (1+x)^k ≤ (7/6:ℝ)^9 := by
    have hk' := Finset.mem_range.mp hk
    calc
      _ ≤ (7/6:ℝ)^k := pow_le_pow_left₀ hbase₀ hbase k
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp hk')
  have hsum : (∑ k ∈ Finset.range 10, (1+x)^k) ≤ 60 := by
    calc
      _ ≤ ∑ k ∈ Finset.range 10, (7/6:ℝ)^9 :=
        Finset.sum_le_sum hterm
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        norm_num
  have hgeom : (1+x)^10 = 1+x*(∑ k ∈ Finset.range 10, (1+x)^k) := by
    norm_num [Finset.sum_range_succ]
    ring
  rw [hgeom]
  simpa only [mul_comm x 60, add_comm] using add_le_add_left (mul_le_mul_of_nonneg_left hsum hx) 1

/-- The tenth-power inequality follows from Q≥60A and Q≥6N. -/
theorem rotation_coefficient_pow_of_sixty_and_six (A N Q : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (hSixty : 60*A ≤ Q) (hSix : 6*N ≤ Q) :
    (1+N/Q)^(10:ℕ) ≤ (A+N)/A := by
  have hx₀ : 0 ≤ N/Q := div_nonneg hN.le hQ.le
  have hx₁ : N/Q ≤ 1/6 :=
    (div_le_iff₀ hQ).2 (by linarith)
  have hratio : 60*(N/Q) ≤ N/A := by
    apply (le_div_iff₀ hA).2
    calc
      60*(N/Q)*A = (N/Q)*(60*A) := by ring
      _ ≤ (N/Q)*Q := mul_le_mul_of_nonneg_left hSixty hx₀
      _ = N := div_mul_cancel₀ N hQ.ne'
  calc
    _ ≤ 1+60*(N/Q) := tenth_power_le_one_add_sixty_mul (N/Q) hx₀ hx₁
    _ ≤ 1+N/A := by linarith
    _ = (A+N)/A := by rw [add_div, div_self hA.ne']

/-- The strengthened OU coefficient at ell=8A is at most one under the two
elementary lower bounds on Q. In particular it is at most one for Q≥T(A,N)
once the exact quadratic threshold's two lower bounds are proved. -/
theorem rotation_coefficient_of_sixty_and_six (A N Q β : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (hSixty : 60*A ≤ Q) (hSix : 6*N ≤ Q)
    (hβ : β = ((A+N)/A) * (1+N/Q)) :
    β * (A/(A+N))^((11:ℝ)/10) ≤ 1 := by
  have hS : 0 < A+N := by positivity
  have hx : 0 ≤ 1+N/Q := by positivity
  have hten := rotation_coefficient_pow_of_sixty_and_six A N Q hA hN hQ hSixty hSix
  have hroot : 1+N/Q ≤ ((A+N)/A)^((1:ℝ)/10) := by
    calc
      1+N/Q = (1+N/Q)^(1:ℝ) := by rw [Real.rpow_one]
      _ = (1+N/Q)^((10:ℝ)*(1/10)) := by norm_num
      _ = ((1+N/Q)^(10:ℝ))^((1:ℝ)/10) := Real.rpow_mul hx _ _
      _ = ((1+N/Q)^(10:ℕ))^((1:ℝ)/10) := by
        rw [← Real.rpow_natCast]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hx _) hten (by norm_num)
  have hab : 0 < A/(A+N) := div_pos hA hS
  have hba : 0 < (A+N)/A := div_pos hS hA
  have hcancel : ((A+N)/A) * (A/(A+N)) = 1 := by
    field_simp [hA.ne', hS.ne']
  rw [hβ, show (11:ℝ)/10 = 1+1/10 by norm_num,
    Real.rpow_add hab, Real.rpow_one]
  calc
    (A+N)/A * (1+N/Q) * ((A/(A+N)) * (A/(A+N))^((1:ℝ)/10)) =
        (((A+N)/A) * (A/(A+N))) *
        ((1+N/Q) * (A/(A+N))^((1:ℝ)/10)) := by ring
    _ = (1+N/Q) * (A/(A+N))^((1:ℝ)/10) := by rw [hcancel, one_mul]
    _ ≤ ((A+N)/A)^((1:ℝ)/10) * (A/(A+N))^((1:ℝ)/10) :=
      mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hab.le _)
    _ = (((A+N)/A)*(A/(A+N)))^((1:ℝ)/10) :=
      (Real.mul_rpow hba.le hab.le).symm
    _ = 1 := by rw [hcancel, Real.one_rpow]

/-- The exact geometric-series estimate from Section 3. Pair s^j with
s^(10-j); the product of their two nonnegative excesses above one gives
the required bound without a real-power concavity theorem. -/
theorem geometric_sum_tenth_root_bound (s : ℝ) (hs : 1 ≤ s) :
    (∑ j ∈ Finset.range 10, s^j) ≤ 10+(9/2:ℝ)*(s^10-1) := by
  have hPair (j k : ℕ) (hjk : j+k = 10) : s^j + s^k ≤ 1+s^10 := by
    have hj : 1 ≤ s^j := one_le_pow₀ hs
    have hk : 1 ≤ s^k := one_le_pow₀ hs
    have h := mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hk)
    have hprod : s^j*s^k = s^10 := by rw [← pow_add, hjk]
    have hExpand : (s^j-1)*(s^k-1) = s^10-s^j-s^k+1 := by
      rw [← hprod]
      ring
    rw [hExpand] at h
    linarith
  have h₁ := hPair 1 9 (by norm_num)
  have h₂ := hPair 2 8 (by norm_num)
  have h₃ := hPair 3 7 (by norm_num)
  have h₄ := hPair 4 6 (by norm_num)
  have h₅ := hPair 5 5 (by norm_num)
  norm_num [Finset.sum_range_succ] at h₁ h₂ h₃ h₄ h₅ ⊢
  linarith

/-- The real-power threshold appearing in the note's exact OU condition is
at most 10A+(9/2)N. -/
theorem exact_ou_threshold_le_linear (A N : ℝ) (hA : 0 < A) (hN : 0 < N) :
    N/((1+N/A)^((1:ℝ)/10)-1) ≤ 10*A+(9/2:ℝ)*N := by
  let s := (1+N/A)^((1:ℝ)/10)
  have hBase : 1 < 1+N/A := by linarith [div_pos hN hA]
  have hs : 1 < s := Real.one_lt_rpow hBase (by norm_num)
  have hsPow : s^10 = 1+N/A := by
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hgeom : s^10-1 = (s-1)*(∑ j ∈ Finset.range 10, s^j) := by
    norm_num [Finset.sum_range_succ]
    ring
  have hN' : N = A*(s^10-1) := by
    rw [hsPow]
    field_simp [hA.ne']
    ring
  change N/(s-1) ≤ 10*A+(9/2:ℝ)*N
  calc
    N/(s-1) = (A*(s^10-1))/(s-1) :=
      congrArg (fun t : ℝ => t/(s-1)) hN'
    _ = A*(∑ j ∈ Finset.range 10, s^j) := by
      rw [hgeom, show A*((s-1)*(∑ j ∈ Finset.range 10, s^j)) =
        (A*(∑ j ∈ Finset.range 10,s^j))*(s-1) by ring]
      exact mul_div_cancel_right₀ _ (sub_pos.mpr hs).ne'
    _ ≤ A*(10+(9/2:ℝ)*(s^10-1)) :=
      mul_le_mul_of_nonneg_left (geometric_sum_tenth_root_bound s hs.le) hA.le
    _ = 10*A+(9/2:ℝ)*N := by
      rw [hsPow]
      field_simp [hA.ne']; ring

/-- The OU real-power inequality is exactly the threshold condition stated
in Section 3. -/
theorem rotation_coefficient_iff_ou_threshold (A N Q β : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (hβ : β = ((A+N)/A) * (1+N/Q)) :
    β * (A/(A+N))^((11:ℝ)/10) ≤ 1 ↔
      N/((1+N/A)^((1:ℝ)/10)-1) ≤ Q := by
  let s := ((A+N)/A)^((1:ℝ)/10)
  let r := (A/(A+N))^((1:ℝ)/10)
  have hS : 0 < A+N := by positivity
  have ha : 0 < A/(A+N) := div_pos hA hS
  have hb : 0 < (A+N)/A := div_pos hS hA
  have hsBase : (A+N)/A = 1+N/A := by rw [add_div, div_self hA.ne']
  have hs : 1 < s := by
    dsimp [s]
    rw [hsBase]
    exact Real.one_lt_rpow (by linarith [div_pos hN hA]) (by norm_num)
  have hr : 0 < r := Real.rpow_pos_of_pos ha _
  have hCancel : ((A+N)/A)*(A/(A+N)) = 1 := by
    field_simp [hA.ne',hS.ne']
  have hsr : s*r = 1 := by
    dsimp [s,r]
    rw [← Real.mul_rpow hb.le ha.le, hCancel, Real.one_rpow]
  have hProduct : β*(A/(A+N))^((11:ℝ)/10) = (1+N/Q)*r := by
    rw [hβ, show (11:ℝ)/10 = 1+1/10 by norm_num, Real.rpow_add ha, Real.rpow_one]
    change ((A+N)/A)*(1+N/Q)*((A/(A+N))*r) = _
    rw [show ((A+N)/A)*(1+N/Q)*((A/(A+N))*r) =
        (((A+N)/A)*(A/(A+N)))*((1+N/Q)*r) by ring, hCancel, one_mul]
  have hEquiv : (1+N/Q)*r ≤ 1 ↔ 1+N/Q ≤ s := by
    have h' : (1+N/Q)*r ≤ s*r ↔ 1+N/Q ≤ s := mul_le_mul_iff_left₀ hr
    rwa [hsr] at h' 
  rw [hProduct, hEquiv, ← hsBase]
  change 1+N/Q ≤ s ↔ N/(s-1) ≤ Q
  rw [div_le_iff₀ (sub_pos.mpr hs)]
  constructor
  · intro h
    have h' : N/Q ≤ s-1 := by linarith
    simpa only [mul_comm] using (div_le_iff₀ hQ).1 h'
  · intro h
    have h' : N/Q ≤ s-1 := (div_le_iff₀ hQ).2 (by simpa only [mul_comm] using h)
    linarith

/-- At the exact fixed-ell boundary the OU coefficient condition therefore
holds without any additional inequality on the power Q. -/
theorem rotation_coefficient_of_exact_threshold (A N Q β : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hT : T A N ≤ Q)
    (hβ : β = ((A+N)/A) * (1+N/Q)) :
    β * (A/(A+N))^((11:ℝ)/10) ≤ 1 := by
  exact rotation_coefficient_of_sixty_and_six A N Q β hA hN
    ((T_pos A N hA hN).trans_le hT)
    ((threshold_gt_60A A N hA hN).le.trans hT)
    ((threshold_gt_6N A N hA hN).le.trans hT) hβ

end GaussianZ.V11.ExactBoundary
