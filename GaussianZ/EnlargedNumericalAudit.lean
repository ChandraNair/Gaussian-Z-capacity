import Mathlib

/-! Independent exact checks for the numerical comparison in Section 3.3 and
for the delicate endpoint in the Case-2 proof of (R7). -/
noncomputable section

namespace GaussianZ.Enlarged.NumericalAudit

def theta (A N Q : ℝ) : ℝ := A*Q/((A+N)*(Q+N))
def delta (A N Q : ℝ) : ℝ := 1-theta A N Q
def oldMargin (A N Q : ℝ) : ℝ :=
  A+N+Q-4*N*delta A N Q-8*Real.sqrt (A*Q)
def enlarged (A N Q : ℝ) : Prop := Q ≥ min (28*A+5*N) (54*A+3*N)

/-- At `a²=1/2`, `P₁=1`, the enlarged threshold is exactly `P₂=61/2`. -/
theorem enlarged_example_threshold (P₂ : ℝ) :
    enlarged 2 1 (2*P₂) ↔ 61/2 ≤ P₂ := by
  unfold enlarged
  norm_num
  constructor <;> intro h <;> linarith

/-- The original simple line at the same parameters is exactly `P₂=65`. -/
theorem original_line_example_threshold (P₂ : ℝ) :
    62*(2:ℝ)+6*1 ≤ 2*P₂ ↔ 65 ≤ P₂ := by
  constructor <;> intro h <;> linarith

lemma sqrt_two_mul_62 : Real.sqrt ((2:ℝ)*62) = 2*Real.sqrt 31 := by
  rw [show (2:ℝ)*62 = 4*31 by norm_num, Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ))]
  have h4 : Real.sqrt (4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]

lemma oldMargin_at_31 : oldMargin 2 1 (2*31) = 12025/189-16*Real.sqrt 31 := by
  unfold oldMargin delta theta
  rw [show (2:ℝ)*(2*31) = 2*62 by norm_num, sqrt_two_mul_62]
  norm_num
  ring

/-- The displayed separating example is exact: it satisfies (4′), but its old
margin is negative. -/
theorem example_31_separates :
    enlarged 2 1 (2*31) ∧ ¬(2 ≤ (2*31 : ℝ) ∧ 0 ≤ oldMargin 2 1 (2*31)) := by
  constructor
  · norm_num [enlarged]
  · rintro ⟨_, hm⟩
    rw [oldMargin_at_31] at hm
    have hs : (5:ℝ) ≤ Real.sqrt 31 := by
      calc
        (5:ℝ) = Real.sqrt 25 := by
          rw [show (25:ℝ) = 5^2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt 31 := Real.sqrt_le_sqrt (by norm_num)
    linarith

/-- Exact radical form of the endpoint value in the (R7) proof:
`(3/5)*((8/3)^(5/2)-1) = 128*sqrt 6/45-3/5`.  The inequality proved here is
therefore precisely the endpoint check stated in the manuscript. -/
theorem R7_endpoint_radical :
    128*Real.sqrt 6/45-3/5 < 51/8 := by
  by_contra hn
  have hle : (12555:ℝ) ≤ 5120*Real.sqrt 6 := by linarith
  have hsquare := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 12555) hle
  have hs6 : (Real.sqrt 6)^2 = 6 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma rpow_eight_thirds_five_half :
    (8/3 : ℝ) ^ (5/2 : ℝ) = 128*Real.sqrt 6/27 := by
  have hs6 : (Real.sqrt 6)^2 = 6 := Real.sq_sqrt (by norm_num)
  have hrad : (2*Real.sqrt 6/3)^2 = 8/3 := by nlinarith
  have hs : Real.sqrt (8/3) = 2*Real.sqrt 6/3 := by
    rw [← hrad, Real.sqrt_sq (by positivity)]
  have hs5 : (Real.sqrt 6)^5 = 36*Real.sqrt 6 := by
    calc
      (Real.sqrt 6)^5 = ((Real.sqrt 6)^2)^2*Real.sqrt 6 := by ring
      _ = 36*Real.sqrt 6 := by rw [hs6]; norm_num
  have h5 : (2*Real.sqrt 6/3)^(5:ℝ) = (2*Real.sqrt 6/3)^5 :=
    Real.rpow_natCast _ 5
  rw [Real.rpow_div_two_eq_sqrt 5 (by norm_num : (0:ℝ) ≤ 8/3), hs, h5]
  calc
    (2*Real.sqrt 6/3)^5 = (2^5/3^5)*(Real.sqrt 6)^5 := by ring
    _ = 128*Real.sqrt 6/27 := by rw [hs5]; norm_num; ring

/-- The endpoint inequality exactly as written with a real exponent. -/
theorem R7_endpoint_rpow :
    3/5*((8/3 : ℝ)^(5/2 : ℝ)-1) < 51/8 := by
  rw [rpow_eight_thirds_five_half]
  have h := R7_endpoint_radical
  linarith

/-- The same endpoint check in the manuscript's equivalent positive form. -/
theorem R7_endpoint_positive :
    0 < 279/40-128*Real.sqrt 6/45 := by
  have h := R7_endpoint_radical
  linarith

end GaussianZ.Enlarged.NumericalAudit

#print axioms GaussianZ.Enlarged.NumericalAudit.example_31_separates
#print axioms GaussianZ.Enlarged.NumericalAudit.R7_endpoint_radical
#print axioms GaussianZ.Enlarged.NumericalAudit.R7_endpoint_rpow

namespace GaussianZ.Enlarged.NumericalAudit

/-- The old Sato-endpoint margin at `a²=1/2`, `P₁=1`, with `P₂=p`. -/
def satoMargin (p : ℝ) : ℝ := 2*p-1+16*p/(3*(2*p+1))-16*Real.sqrt p

lemma satoMargin_at_lower_decimal : satoMargin 62.3436928 < 0 := by
  have hs : (7.8958022264 : ℝ) ≤ Real.sqrt 62.3436928 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  unfold satoMargin
  set x := Real.sqrt 62.3436928 with hx
  norm_num
  linarith

lemma satoMargin_at_upper_decimal : 0 < satoMargin 62.3436929 := by
  have hs : Real.sqrt 62.3436929 ≤ (7.8958022329 : ℝ) :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  unfold satoMargin
  set x := Real.sqrt 62.3436929 with hx
  norm_num
  linarith

end GaussianZ.Enlarged.NumericalAudit

#print axioms GaussianZ.Enlarged.NumericalAudit.satoMargin_at_lower_decimal
#print axioms GaussianZ.Enlarged.NumericalAudit.satoMargin_at_upper_decimal

namespace GaussianZ.Enlarged.NumericalAudit

lemma satoMargin_sub_satoMargin (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    satoMargin q-satoMargin p = (q-p) *
      (2+16/(3*(2*p+1)*(2*q+1))-16/(Real.sqrt p+Real.sqrt q)) := by
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hsum : Real.sqrt p+Real.sqrt q ≠ 0 := by positivity
  have hprod : (Real.sqrt q-Real.sqrt p)*(Real.sqrt q+Real.sqrt p) = q-p := by
    nlinarith [Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]
  have hdp : 3*(2*p+1) ≠ 0 := by positivity
  have hdq : 3*(2*q+1) ≠ 0 := by positivity
  unfold satoMargin
  field_simp [hdp, hdq, hsum]
  ring_nf
  rw [Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]
  ring

/-- The old Sato margin is strictly increasing above `P₂=53`, as asserted in
Section 3.3. -/
theorem strictMonoOn_satoMargin : StrictMonoOn satoMargin (Set.Ioi 53) := by
  intro p hp q hq hpq
  have hp0 : 0 < p := by have := hp; norm_num at this; linarith
  have hq0 : 0 < q := by have := hq; norm_num at this; linarith
  have h7p : 7 < Real.sqrt p := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 49)
      (show (49:ℝ) < p by have := hp; norm_num at this; linarith)
    have h49 : Real.sqrt (49:ℝ) = 7 := by
      rw [show (49:ℝ) = 7^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h49] at h
  have h7q : 7 < Real.sqrt q := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 49)
      (show (49:ℝ) < q by have := hq; norm_num at this; linarith)
    have h49 : Real.sqrt (49:ℝ) = 7 := by
      rw [show (49:ℝ) = 7^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h49] at h
  have hspos : 0 < Real.sqrt p+Real.sqrt q := by positivity
  have hratio : 16/(Real.sqrt p+Real.sqrt q) < 2 := by
    apply (div_lt_iff₀ hspos).2
    nlinarith
  have hother : 0 < 16/(3*(2*p+1)*(2*q+1)) := by positivity
  have hdiff : 0 < satoMargin q-satoMargin p := by
    rw [satoMargin_sub_satoMargin p q hp0 hq0]
    exact mul_pos (by linarith) (by linarith)
  linarith

end GaussianZ.Enlarged.NumericalAudit

#print axioms GaussianZ.Enlarged.NumericalAudit.strictMonoOn_satoMargin

namespace GaussianZ.Enlarged.NumericalAudit

lemma continuousOn_satoMargin {a b : ℝ} (ha : 0 < a) :
    ContinuousOn satoMargin (Set.Icc a b) := by
  unfold satoMargin
  apply ContinuousOn.sub
  · apply ContinuousOn.add
    · fun_prop
    · apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro x hx
        have hax : a ≤ x := hx.1
        nlinarith
  · fun_prop

lemma oldMargin_eq_satoMargin (p : ℝ) (hp : 0 < p) :
    oldMargin 2 1 (2*p) = satoMargin p := by
  have h4 : Real.sqrt (4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt : Real.sqrt ((2:ℝ)*(2*p)) = 2*Real.sqrt p := by
    rw [show (2:ℝ)*(2*p) = 4*p by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), h4]
  unfold oldMargin delta theta satoMargin
  rw [hsqrt]
  have hden : (2:ℝ)*p+1 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- The original nonlinear threshold in Section 3.3 is the unique zero in the
displayed decimal bracket. -/
theorem old_threshold_unique_bracket :
    ∃! p : ℝ, p ∈ Set.Ioo 62.3436928 62.3436929 ∧ satoMargin p = 0 := by
  have hc : ContinuousOn satoMargin (Set.Icc 62.3436928 62.3436929) :=
    continuousOn_satoMargin (by norm_num)
  have hmem : (0:ℝ) ∈ Set.Icc (satoMargin 62.3436928) (satoMargin 62.3436929) := by
    constructor
    · linarith [satoMargin_at_lower_decimal]
    · linarith [satoMargin_at_upper_decimal]
  obtain ⟨p, hp, hzero⟩ := intermediate_value_Icc (by norm_num) hc hmem
  have hpl : 62.3436928 < p := by
    rcases hp.1.eq_or_lt with heq | hlt
    · exfalso
      rw [← heq] at hzero
      linarith [satoMargin_at_lower_decimal]
    · exact hlt
  have hpu : p < 62.3436929 := by
    rcases hp.2.eq_or_lt with heq | hlt
    · exfalso
      rw [heq] at hzero
      linarith [satoMargin_at_upper_decimal]
    · exact hlt
  refine ⟨p, ⟨⟨hpl, hpu⟩, hzero⟩, ?_⟩
  intro y hy
  have hy53 : y ∈ Set.Ioi (53:ℝ) := by
    have := hy.1.1
    norm_num at this ⊢
    linarith
  have hp53 : p ∈ Set.Ioi (53:ℝ) := by
    norm_num
    linarith
  apply strictMonoOn_satoMargin.injOn hy53 hp53
  rw [hy.2, hzero]

/-- The same unique root statement for the original `A,N,Q` margin. -/
theorem oldMargin_unique_bracket :
    ∃! p : ℝ, p ∈ Set.Ioo 62.3436928 62.3436929 ∧ oldMargin 2 1 (2*p) = 0 := by
  obtain ⟨p, ⟨hp, hzero⟩, huniq⟩ := old_threshold_unique_bracket
  have hp0 : 0 < p := by norm_num at hp; linarith [hp.1]
  refine ⟨p, ⟨hp, (oldMargin_eq_satoMargin p hp0).trans hzero⟩, ?_⟩
  intro y hy
  have hy0 : 0 < y := by norm_num at hy; linarith [hy.1.1]
  apply huniq y
  refine ⟨hy.1, ?_⟩
  rw [← oldMargin_eq_satoMargin y hy0]
  exact hy.2

end GaussianZ.Enlarged.NumericalAudit

#print axioms GaussianZ.Enlarged.NumericalAudit.old_threshold_unique_bracket
#print axioms GaussianZ.Enlarged.NumericalAudit.oldMargin_unique_bracket
