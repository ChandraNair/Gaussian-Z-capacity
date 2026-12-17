import Mathlib

/-!
# Fresh source and outer-polytope audit

This file proves scalar algebra only. It neither assumes nor concludes an
information-theoretic capacity theorem. The GNN Costa cut and Nair--Zhao
achievability are discussed in the accompanying report, not hidden in Lean
hypotheses.
-/

namespace GaussianZ.SourceAudit

noncomputable section

def critS (b p : ℝ) : ℝ := 1 + b * p
def critBigS (b p q : ℝ) : ℝ := critS b p + q
def critB (b p : ℝ) : ℝ := b * (1 + p)
def critC (b p q : ℝ) : ℝ := critB b p + q

def lambdaC (b p q : ℝ) : ℝ := critS b p * critBigS b p q / (critB b p * critC b p q)
def nuC (b p q : ℝ) : ℝ := critBigS b p q / critC b p q
def beta0 (b p : ℝ) : ℝ := critS b p / critB b p
def betaS (b p q : ℝ) : ℝ := beta0 b p * (1 + (1 - b) / q)
def betaC (b q : ℝ) : ℝ := (1 / b) * (1 + (1 - b) / q)

/-- Nair--Zhao's first denominator `D₁ = 1 + N₂ + P₁`. -/
def nzD1 (P1 N2 : ℝ) : ℝ := 1 + N2 + P1
/-- `D₂ = D₁ + P₂`. -/
def nzD2 (P1 N2 P2 : ℝ) : ℝ := nzD1 P1 N2 + P2

/-- The Costa onset asserted in the attachment: this is the defective formula. -/
def printedCostaOnset (P1 N2 P2 : ℝ) : ℝ := 1 + N2 * nzD2 P1 N2 P2 / P2
/-- The formula actually obtained from Nair--Zhao Theorem 4 and Lemma 3. -/
def sourceCostaOnset (_P1 N2 P2 : ℝ) : ℝ := 1 + N2 * (1 + N2 + P2) / P2
/-- Nair--Zhao's candidate Sato onset. -/
def sourceSatoOnset (P1 N2 P2 : ℝ) : ℝ :=
  (N2 + P2) * nzD1 P1 N2 / (P2 * (1 + P1))

/-- The printed formula has an extra `N₂ P₁ / P₂`. -/
theorem printedCostaOnset_sub_source {P1 N2 P2 : ℝ} (hP2 : P2 ≠ 0) :
    printedCostaOnset P1 N2 P2 - sourceCostaOnset P1 N2 P2 = N2 * P1 / P2 := by
  simp only [printedCostaOnset, sourceCostaOnset, nzD2, nzD1]
  field_simp [hP2]
  ring

/-- The two formulas differ on every positive-power, positive-noise fiber. -/
theorem printedCostaOnset_ne_source {P1 N2 P2 : ℝ}
    (hP1 : 0 < P1) (hN2 : 0 < N2) (hP2 : 0 < P2) :
    printedCostaOnset P1 N2 P2 ≠ sourceCostaOnset P1 N2 P2 := by
  intro h
  have hres := printedCostaOnset_sub_source (P1 := P1) (N2 := N2) (P2 := P2) hP2.ne'
  rw [h, sub_self] at hres
  have : 0 < N2 * P1 / P2 := div_pos (mul_pos hN2 hP1) hP2
  linarith

/-- Correct normalization from Nair--Zhao's degraded coordinates to `beta_C`. -/
theorem sourceCostaOnset_eq_betaC {b p q : ℝ} (hb : b ≠ 0) (hq : q ≠ 0) :
    sourceCostaOnset p ((1 - b) / b) (q / b) = betaC b q := by
  simp only [sourceCostaOnset, betaC]
  field_simp [hb, hq]
  ring

/-- Correct normalization of Nair--Zhao's candidate Sato onset to `beta_S`. -/
theorem sourceSatoOnset_eq_betaS {b p q : ℝ} (hb : b ≠ 0) (hq : q ≠ 0)
    (hp : 1 + p ≠ 0) :
    sourceSatoOnset p ((1 - b) / b) (q / b) = betaS b p q := by
  simp only [sourceSatoOnset, nzD1, betaS, beta0, critS, critB]
  field_simp [hb, hq, hp]
  ring

/-- The attachment's left side at line 3005 evaluates to `2369/1280`. -/
theorem test_printedCostaOnset :
    printedCostaOnset 1 (9 / 16) 5 = 2369 / 1280 := by
  norm_num [printedCostaOnset, nzD2, nzD1]

/-- The actual Nair--Zhao formula gives the attachment's stated `445/256`. -/
theorem test_sourceCostaOnset :
    sourceCostaOnset 1 (9 / 16) 5 = 445 / 256 := by
  norm_num [sourceCostaOnset]

/-- Hence the equality printed at attachment line 3005 is false as written. -/
theorem test_printed_formula_is_not_betaC :
    printedCostaOnset 1 (9 / 16) 5 ≠ 445 / 256 := by
  rw [test_printedCostaOnset]
  norm_num

/-- GNN Proposition 1's onset in unit-noise channel coordinates. -/
def gnnLambda2 (b q : ℝ) : ℝ :=
  1 + (1 - b) * (1 + q) * (1 + Real.sqrt (1 + q)) ^ 2 / (b * q ^ 2)

lemma test_sqrt_21_5 : Real.sqrt (21 / 5 : ℝ) = Real.sqrt 105 / 5 := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have hs := Real.sq_sqrt (show 0 ≤ (105 : ℝ) by norm_num)
  nlinarith

theorem test_gnnLambda2 :
    gnnLambda2 (16 / 25) (16 / 5) = (4505 + 189 * Real.sqrt 105) / 2048 := by
  have hs := Real.sq_sqrt (show 0 ≤ (105 : ℝ) by norm_num)
  rw [gnnLambda2, show 1 + (16 / 5 : ℝ) = 21 / 5 by norm_num, test_sqrt_21_5]
  field_simp
  nlinarith

theorem test_critical_constants :
    critS (16 / 25) 1 = 41 / 25 ∧
    critBigS (16 / 25) 1 (16 / 5) = 121 / 25 ∧
    critB (16 / 25) 1 = 32 / 25 ∧
    critC (16 / 25) 1 (16 / 5) = 112 / 25 := by
  norm_num [critS, critBigS, critB, critC]

theorem test_lambdaC : lambdaC (16 / 25) 1 (16 / 5) = 4961 / 3584 := by
  norm_num [lambdaC, critS, critBigS, critB, critC]

theorem test_nuC : nuC (16 / 25) 1 (16 / 5) = 121 / 112 := by
  norm_num [nuC, critBigS, critS, critC, critB]

theorem test_beta0 : beta0 (16 / 25) 1 = 41 / 32 := by
  norm_num [beta0, critS, critB]

theorem test_betaS : betaS (16 / 25) 1 (16 / 5) = 3649 / 2560 := by
  norm_num [betaS, beta0, critS, critB]

theorem test_betaC : betaC (16 / 25) (16 / 5) = 445 / 256 := by
  norm_num [betaC]

/-- All three inner/contact weights are distinct from each other and from GNN. -/
theorem test_slope_separation :
    beta0 (16 / 25) 1 < lambdaC (16 / 25) 1 (16 / 5) ∧
    lambdaC (16 / 25) 1 (16 / 5) < betaS (16 / 25) 1 (16 / 5) ∧
    betaS (16 / 25) 1 (16 / 5) < betaC (16 / 25) (16 / 5) ∧
    betaC (16 / 25) (16 / 5) < 3 ∧
    3 < gnnLambda2 (16 / 25) (16 / 5) := by
  have hroot : (10 : ℝ) < Real.sqrt 105 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rw [test_beta0, test_lambdaC, test_betaS, test_betaC, test_gnnLambda2]
  norm_num
  linarith

/-- Second coordinate of the intersection of the two oblique cuts. -/
def secantM (lc l2 VSC VC2 : ℝ) : ℝ := (VC2 - VSC) / (l2 - lc)
/-- First coordinate of that intersection; no achievability is implied. -/
def secantQ1 (lc l2 VSC VC2 : ℝ) : ℝ :=
  VSC - lc * secantM lc l2 VSC VC2

lemma secant_saturates_critical (lc l2 VSC VC2 : ℝ) :
    secantQ1 lc l2 VSC VC2 + lc * secantM lc l2 VSC VC2 = VSC := by
  simp only [secantQ1]
  ring

lemma secant_saturates_costa {lc l2 VSC VC2 : ℝ} (horder : lc < l2) :
    secantQ1 lc l2 VSC VC2 + l2 * secantM lc l2 VSC VC2 = VC2 := by
  have hd : l2 - lc ≠ 0 := sub_ne_zero.mpr horder.ne'
  simp only [secantQ1, secantM]
  field_simp [hd]
  ring

/-- The middle branch is only an upper bound for the explicitly defined outer
polytope. It is attained by the virtual cut intersection, not asserted to be
attained by any capacity points. -/
theorem secant_upper_bound {R1 R2 lambda lc l2 VSC VC2 : ℝ}
    (horder : lc < l2) (hlc : lc ≤ lambda) (hl2 : lambda ≤ l2)
    (hcritical : R1 + lc * R2 ≤ VSC) (hcosta : R1 + l2 * R2 ≤ VC2) :
    R1 + lambda * R2 ≤ secantQ1 lc l2 VSC VC2 + lambda * secantM lc l2 VSC VC2 := by
  have hd : 0 < l2 - lc := sub_pos.mpr horder
  let ω : ℝ := (lambda - lc) / (l2 - lc)
  have hω0 : 0 ≤ ω := div_nonneg (sub_nonneg.mpr hlc) hd.le
  have hω1 : ω ≤ 1 := (div_le_one hd).2 (by simpa using sub_le_sub_right hl2 lc)
  have hlam : lambda = (1 - ω) * lc + ω * l2 := by
    dsimp [ω]
    field_simp [hd.ne']
    ring
  have hsum := add_le_add
    (mul_le_mul_of_nonneg_left hcritical (sub_nonneg.mpr hω1))
    (mul_le_mul_of_nonneg_left hcosta hω0)
  calc
    R1 + lambda * R2 = (1 - ω) * (R1 + lc * R2) + ω * (R1 + l2 * R2) := by
      rw [hlam]
      ring
    _ ≤ (1 - ω) * VSC + ω * VC2 := hsum
    _ = secantQ1 lc l2 VSC VC2 + lambda * secantM lc l2 VSC VC2 := by
      simp only [secantQ1, secantM]
      dsimp [ω]
      field_simp [hd.ne']
      ring

#print axioms GaussianZ.SourceAudit.printedCostaOnset_sub_source
#print axioms GaussianZ.SourceAudit.printedCostaOnset_ne_source
#print axioms GaussianZ.SourceAudit.sourceCostaOnset_eq_betaC
#print axioms GaussianZ.SourceAudit.sourceSatoOnset_eq_betaS
#print axioms GaussianZ.SourceAudit.test_printed_formula_is_not_betaC
#print axioms GaussianZ.SourceAudit.test_gnnLambda2
#print axioms GaussianZ.SourceAudit.test_slope_separation
#print axioms GaussianZ.SourceAudit.secant_upper_bound

end
end GaussianZ.SourceAudit
