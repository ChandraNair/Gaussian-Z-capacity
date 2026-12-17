import Mathlib

/-!
# Literature comparisons for the endpoint weights (Section 3 and Appendix B)

This file formalises the scalar comparisons of Section 3 and Appendix B of the manuscript:
the endpoint weights `betaS`, `betaC`, `beta0`, the Nair--Zhao onset, the Costa--Nair
`betaCr`, the Gohari--Nair--Ng `lambda2` and the piecewise Gohari--Nair `lambda1`.
All statements are scalar algebra and elementary monotonicity; the logarithm bounds used
for the strict example are Mathlib's `Real.log_two_gt_d9` and `Real.log_two_lt_d9`.
-/

noncomputable section
open Real Filter Topology

namespace GaussianZ.ITALiterature

/-- `beta(P_V)` of equation `eq:beta-v` in the manuscript. -/
def betaV (a P2 v : ℝ) : ℝ :=
  (1 + a^2 * v) * (P2 + 1 - a^2) / (a^2 * (1 + v) * P2)

/-- The Sato endpoint weight `betaS = beta(P1)`. -/
def betaS (a P1 P2 : ℝ) : ℝ := betaV a P2 P1

/-- The Costa endpoint weight `betaC = beta(0)`. -/
def betaC (a _P1 P2 : ℝ) : ℝ := betaV a P2 0

/-- The classical Sato--Kramer tangent weight `beta0`. -/
def beta0 (a P1 : ℝ) : ℝ := (1 + a^2 * P1) / (a^2 * (1 + P1))

/-- The Nair--Zhao simplified Costa onset `1 + N2 (1 + N2 + P2/a^2)/(P2/a^2)` with
`N2 = (1 - a^2)/a^2`. -/
def nzCostaOnset (a P2 : ℝ) : ℝ :=
  1 + ((1 - a^2) / a^2) * ((1 + (1 - a^2) / a^2 + P2 / a^2) / (P2 / a^2))

/-- The Gohari--Nair--Ng threshold `lambda2`. -/
def lambda2 (a P2 : ℝ) : ℝ :=
  1 + (1 + P2) * (1 - a^2) * (1 + Real.sqrt (1 + P2)) ^ 2 / (a ^ 2 * P2 ^ 2)

/-- The parameter `rho2` attached to `lambda2`. -/
def rho2 (P2 : ℝ) : ℝ := (1 + Real.sqrt (1 + P2)) ^ 2 / P2

/-- The piecewise Gohari--Nair auxiliary-receiver threshold `lambda1`
(the source formula of equation `eq:old-auxiliary-threshold`). -/
def lambda1 (a P2 : ℝ) : ℝ :=
  if a ^ 2 < 1 / 2 then
    1 + (1 + P2) * (1 - a ^ 2) / (a ^ 2 * P2) *
      ((1 + Real.sqrt (1 + 4 * a ^ 2 * (1 - a ^ 2) * P2)) ^ 2 /
        (4 * a ^ 2 * (1 - a ^ 2) * P2))
  else
    1 + (1 + P2) * (1 - a ^ 2) / (a ^ 2 * P2) *
      ((1 + Real.sqrt (1 + P2)) ^ 2 / P2)

/-- The Costa--Nair `betaCr` of equation `eq:old-costa-cr` (Theorem 1 of Costa--Nair,
ITA 2016). -/
def betaCr (a P1 P2 : ℝ) : ℝ :=
  1 + max
    ((-Real.log (a ^ 2) - (1 - a ^ 2) / (1 + a ^ 2 * P1 + P2)) /
      (Real.log (1 + P2) - P2 / (1 + P2)))
    ((1 - a ^ 2) * (1 + P2) / (a ^ 2 * P2))

lemma betaS_eq (a P1 P2 : ℝ) :
    betaS a P1 P2 = (1 + a ^ 2 * P1) * (P2 + 1 - a ^ 2) / (a ^ 2 * (1 + P1) * P2) := rfl

lemma betaC_eq (a P1 P2 : ℝ) :
    betaC a P1 P2 = (P2 + 1 - a ^ 2) / (a ^ 2 * P2) := by
  simp [betaC, betaV]

/-- `betaS = ((1+a^2 P1)/(1+P1)) betaC`. -/
lemma betaS_ratio (ha : a ≠ 0) (hP1 : 1 + P1 ≠ 0) (hP2 : P2 ≠ 0) :
    betaS a P1 P2 = ((1 + a ^ 2 * P1) / (1 + P1)) * betaC a P1 P2 := by
  rw [betaS_eq, betaC_eq]
  field_simp [ha, hP1, hP2]

/-- `betaS >= 1`. -/
lemma one_le_betaS (ha0 : 0 < a) (ha1 : a < 1) (hP1 : 0 < P1) (hP2 : 0 < P2) :
    1 ≤ betaS a P1 P2 := by
  have h : betaS a P1 P2 - 1 =
      (1 - a ^ 2) * (1 + a ^ 2 * P1 + P2) / (a ^ 2 * (1 + P1) * P2) := by
    rw [betaS_eq]
    field_simp
    ring
  have ha2 : 0 < a ^ 2 := by positivity
  have hpos : 0 < (1 - a ^ 2) * (1 + a ^ 2 * P1 + P2) / (a ^ 2 * (1 + P1) * P2) := by
    have h1 : 0 < 1 - a ^ 2 := by nlinarith
    positivity
  linarith

/-- `betaS <= betaC`. -/
lemma betaS_le_betaC (ha0 : 0 < a) (ha1 : a < 1) (hP1 : 0 < P1) (hP2 : 0 < P2) :
    betaS a P1 P2 ≤ betaC a P1 P2 := by
  have h : betaC a P1 P2 - betaS a P1 P2 =
      P1 * (1 - a ^ 2) * (P2 + 1 - a ^ 2) / (a ^ 2 * (1 + P1) * P2) := by
    rw [betaS_eq, betaC_eq]
    field_simp
    ring
  have hpos : 0 < P1 * (1 - a ^ 2) * (P2 + 1 - a ^ 2) / (a ^ 2 * (1 + P1) * P2) := by
    have h1 : 0 < 1 - a ^ 2 := by nlinarith
    have h2 : 0 < P2 + 1 - a ^ 2 := by nlinarith
    positivity
  linarith

/-- `betaS = beta0 (1 + (1-a^2)/P2)`. -/
lemma betaS_eq_beta0 (ha : a ≠ 0) (hP1 : 1 + P1 ≠ 0) (hP2 : P2 ≠ 0) :
    betaS a P1 P2 = beta0 a P1 * (1 + (1 - a ^ 2) / P2) := by
  rw [betaS_eq, beta0]
  field_simp [ha, hP1, hP2]
  ring

/-- `betaC - 1 = (1-a^2)(1+P2)/(a^2 P2)`. -/
lemma betaC_sub_one (ha : a ≠ 0) (hP2 : P2 ≠ 0) :
    betaC a P1 P2 - 1 = (1 - a ^ 2) * (1 + P2) / (a ^ 2 * P2) := by
  rw [betaC_eq]
  field_simp [ha, hP2]
  ring

/-- `betaC = 1/a^2 + (1-a^2)/(a^2 P2)`. -/
lemma betaC_eq_inv_add (ha : a ≠ 0) (hP2 : P2 ≠ 0) :
    betaC a P1 P2 = 1 / a ^ 2 + (1 - a ^ 2) / (a ^ 2 * P2) := by
  rw [betaC_eq]
  field_simp [ha, hP2]
  ring

/-- The Costa--Nair--Ng first term of the Sato-endpoint minimum equals `betaS`. -/
lemma costaNg_first_term_eq_betaS (ha : a ≠ 0) (hP1 : 1 + P1 ≠ 0) (hP2 : P2 ≠ 0) :
    (((1 / a ^ 2 - 1) + P2 / a ^ 2) * (1 + (1 / a ^ 2 - 1) + P1)) /
      ((P2 / a ^ 2) * (1 + P1)) = betaS a P1 P2 := by
  rw [betaS_eq]
  field_simp [ha, hP1, hP2]
  ring

/-- The Nair--Zhao simplified Costa expression equals `betaC`. -/
lemma nzCostaOnset_eq_betaC (ha : a ≠ 0) (hP2 : P2 ≠ 0) :
    nzCostaOnset a P2 = betaC a P1 P2 := by
  rw [nzCostaOnset, betaC_eq]
  field_simp [ha, hP2]
  ring

/-- `rho2 > 1` for `P2 > 0`. -/
lemma one_lt_rho2 (hP2 : 0 < P2) : 1 < rho2 P2 := by
  have hs : (Real.sqrt (1 + P2)) ^ 2 = 1 + P2 := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt (1 + P2) := Real.sqrt_nonneg _
  rw [rho2, one_lt_div hP2]
  nlinarith

/-- `rho2 = 1 + 2/(sqrt(1+P2)-1)`. -/
lemma rho2_eq_add (hP2 : 0 < P2) :
    rho2 P2 = 1 + 2 / (Real.sqrt (1 + P2) - 1) := by
  have hs : (Real.sqrt (1 + P2)) ^ 2 = 1 + P2 := Real.sq_sqrt (by linarith)
  have hs1 : 1 < Real.sqrt (1 + P2) := by
    have h := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num) (by linarith : (1 : ℝ) < 1 + P2)
    simpa using h
  have hne : Real.sqrt (1 + P2) - 1 ≠ 0 := by linarith
  rw [rho2]
  field_simp [hP2.ne', hne]
  nlinarith [hs]

/-- `lambda2 = 1 + (betaC - 1) rho2`. -/
lemma lambda2_eq (ha : a ≠ 0) (hP2 : 0 < P2) :
    lambda2 a P2 = 1 + (betaC a P1 P2 - 1) * rho2 P2 := by
  rw [lambda2, rho2, betaC_sub_one ha hP2.ne']
  field_simp [ha, hP2.ne']

/-- `betaC > 1` for `0 < a < 1`, `P2 > 0`. -/
lemma one_lt_betaC (ha0 : 0 < a) (ha1 : a < 1) (hP2 : 0 < P2) :
    1 < betaC a P1 P2 := by
  have h := betaC_sub_one (a := a) (P1 := P1) (P2 := P2) (by positivity) hP2.ne'
  have hpos : 0 < (1 - a ^ 2) * (1 + P2) / (a ^ 2 * P2) := by
    have h1 : 0 < 1 - a ^ 2 := by nlinarith
    positivity
  linarith

/-- `betaC > 1` implies `lambda2 > betaC`. -/
lemma lambda2_gt_betaC (ha0 : 0 < a) (ha1 : a < 1) (hP2 : 0 < P2) :
    betaC a P1 P2 < lambda2 a P2 := by
  have hbc := one_lt_betaC (P1 := P1) ha0 ha1 hP2
  have hr := one_lt_rho2 hP2
  rw [lambda2_eq (by positivity) hP2]
  nlinarith

/-- On the first branch `a^2 < 1/2`, `lambda1 = 1 + (betaC - 1) rho` with
`rho = (1 + sqrt(1 + c P2))^2/(c P2)`, `c = 4 a^2 (1 - a^2)`. -/
lemma lambda1_eq_first (a P1 P2 : ℝ) (ha : a ≠ 0) (h : a ^ 2 < 1 / 2) (hP2 : P2 ≠ 0) :
    lambda1 a P2 = 1 + (betaC a P1 P2 - 1) *
      ((1 + Real.sqrt (1 + 4 * a ^ 2 * (1 - a ^ 2) * P2)) ^ 2 /
        (4 * a ^ 2 * (1 - a ^ 2) * P2)) := by
  rw [lambda1, ite_eq_left h]
  rw [betaC_sub_one ha hP2]
  field_simp

/-- On the second branch `1/2 ≤ a^2`, `lambda1 = 1 + (betaC - 1) rho2`. -/
lemma lambda1_eq_second (a P1 P2 : ℝ) (ha : a ≠ 0) (h : ¬ a ^ 2 < 1 / 2) (hP2 : P2 ≠ 0) :
    lambda1 a P2 = 1 + (betaC a P1 P2 - 1) * rho2 P2 := by
  rw [lambda1, ite_eq_right h, rho2]
  rw [betaC_sub_one ha hP2]
  field_simp

/-- `lambda1 > betaC` on the first branch. -/
lemma lambda1_gt_betaC_first (a P1 P2 : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hP2 : 0 < P2) (h : a ^ 2 < 1 / 2) :
    betaC a P1 P2 < lambda1 a P2 := by
  have hbc := one_lt_betaC (P1 := P1) ha0 ha1 hP2
  have hc : 0 < 4 * a ^ 2 * (1 - a ^ 2) := by
    have h1 : 0 < 1 - a ^ 2 := by nlinarith
    positivity
  have hs : (Real.sqrt (1 + 4 * a ^ 2 * (1 - a ^ 2) * P2)) ^ 2 =
      1 + 4 * a ^ 2 * (1 - a ^ 2) * P2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ Real.sqrt (1 + 4 * a ^ 2 * (1 - a ^ 2) * P2) := Real.sqrt_nonneg _
  have hcP : 0 < 4 * a ^ 2 * (1 - a ^ 2) * P2 := by positivity
  have hr : 1 < (1 + Real.sqrt (1 + 4 * a ^ 2 * (1 - a ^ 2) * P2)) ^ 2 /
      (4 * a ^ 2 * (1 - a ^ 2) * P2) := by
    rw [lt_div_iff₀ hcP]
    nlinarith [hs, hs0]
  rw [lambda1_eq_first a P1 P2 (by positivity) h hP2.ne']
  have hβ : 0 < betaC a P1 P2 - 1 := by linarith
  have hprod : 0 < (betaC a P1 P2 - 1) *
      ((1 + Real.sqrt (1 + 4 * a ^ 2 * (1 - a ^ 2) * P2)) ^ 2 /
        (4 * a ^ 2 * (1 - a ^ 2) * P2) - 1) := mul_pos hβ (by linarith)
  nlinarith

/-- `lambda1 > betaC` on the second branch. -/
lemma lambda1_gt_betaC_second (a P1 P2 : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hP2 : 0 < P2) (h : ¬ a ^ 2 < 1 / 2) :
    betaC a P1 P2 < lambda1 a P2 := by
  have hbc := one_lt_betaC (P1 := P1) ha0 ha1 hP2
  have hr := one_lt_rho2 hP2
  rw [lambda1_eq_second a P1 P2 (by positivity) h hP2.ne']
  have hprod : 0 < (betaC a P1 P2 - 1) * (rho2 P2 - 1) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- `lambda1 > betaC` on both branches. -/
theorem lambda1_gt_betaC (a P1 P2 : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hP2 : 0 < P2) :
    betaC a P1 P2 < lambda1 a P2 := by
  by_cases h : a ^ 2 < 1 / 2
  · exact lambda1_gt_betaC_first a P1 P2 ha0 ha1 hP2 h
  · exact lambda1_gt_betaC_second a P1 P2 ha0 ha1 hP2 h

/-- The Costa--Nair `betaCr` is at least `betaC` (its second branch is `betaC - 1`). -/
lemma betaC_le_betaCr (a P1 P2 : ℝ) (ha : a ≠ 0) (hP2 : P2 ≠ 0) :
    betaC a P1 P2 ≤ betaCr a P1 P2 := by
  have h2 : (1 - a ^ 2) * (1 + P2) / (a ^ 2 * P2) = betaC a P1 P2 - 1 :=
    (betaC_sub_one ha hP2).symm
  have hmax : (1 - a ^ 2) * (1 + P2) / (a ^ 2 * P2) ≤
      max ((-Real.log (a ^ 2) - (1 - a ^ 2) / (1 + a ^ 2 * P1 + P2)) /
        (Real.log (1 + P2) - P2 / (1 + P2)))
        ((1 - a ^ 2) * (1 + P2) / (a ^ 2 * P2)) := le_max_right _ _
  rw [betaCr]
  linarith

/-- For `0 < a < 1`, `P1, P2 > 0` the first branch of `betaCr` can strictly dominate:
at `a = sqrt(1/2)`, `P1 = 1`, `P2 = 1`, `betaCr > betaC`. -/
lemma betaCr_strict_example :
    betaC (Real.sqrt (1 / 2)) 1 1 < betaCr (Real.sqrt (1 / 2)) 1 1 := by
  let a := Real.sqrt (1 / 2)
  have ha2 : a ^ 2 = 1 / 2 := by
    dsimp [a]; rw [Real.sq_sqrt (by norm_num)]
  have hlog_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hden : 0 < Real.log 2 - 1 / 2 := by linarith
  have hfirst : (2 : ℝ) < (Real.log 2 - 1 / 5) / (Real.log 2 - 1 / 2) := by
    rw [lt_div_iff₀ hden]; linarith
  let A : ℝ := (-Real.log (a ^ 2) - (1 - a ^ 2) / (1 + a ^ 2 * 1 + 1)) /
      (Real.log (1 + 1) - 1 / (1 + 1))
  let B : ℝ := (1 - a ^ 2) * (1 + 1) / (a ^ 2 * 1)
  have hA : A = (Real.log 2 - 1 / 5) / (Real.log 2 - 1 / 2) := by
    dsimp [A]
    have hlog : Real.log ((1 / 2 : ℝ)) = -Real.log 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [ha2, hlog]
    norm_num
  have hB : B = 2 := by dsimp [B]; rw [ha2]; norm_num
  have hmax : (2 : ℝ) < max A B := by
    rw [hA, hB]
    exact lt_of_lt_of_le hfirst (le_max_left _ _)
  have hbc : betaC a 1 1 = 3 := by rw [betaC_eq, ha2]; norm_num
  have hcr : betaCr a 1 1 = 1 + max A B := by
    dsimp [betaCr, A, B]
  rw [hbc, hcr]
  linarith

/-- The two literatures differ: `betaCr` is not identically `betaC`. -/
theorem exists_betaCr_ne_betaC :
    ∃ a P1 P2, betaCr a P1 P2 ≠ betaC a P1 P2 :=
  ⟨Real.sqrt (1 / 2), 1, 1, ne_of_gt betaCr_strict_example⟩

/-- As the second power tends to infinity, `betaC` tends to `1 / a^2`. -/
theorem tendsto_betaC_atTop (a P1 : ℝ) (ha : a ≠ 0) :
    Tendsto (fun P2 : ℝ => betaC a P1 P2) atTop (𝓝 (1 / a ^ 2)) := by
  have heq : (fun P2 : ℝ => betaC a P1 P2) =ᶠ[atTop]
      fun P2 : ℝ => 1 / a ^ 2 + ((1 - a ^ 2) / a ^ 2) * P2⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P2 hP2
    rw [betaC_eq_inv_add ha hP2.ne']
    field_simp [hP2.ne']
  have hlim : Tendsto (fun P2 : ℝ => 1 / a ^ 2 + ((1 - a ^ 2) / a ^ 2) * P2⁻¹)
      atTop (𝓝 (1 / a ^ 2)) := by
    have h := tendsto_const_nhds (x := (1 / a ^ 2 : ℝ)).add
      ((tendsto_const_nhds (x := ((1 - a ^ 2) / a ^ 2 : ℝ))).mul tendsto_inv_atTop_zero)
    simpa using h
  exact hlim.congr' heq.symm

end GaussianZ.ITALiterature
