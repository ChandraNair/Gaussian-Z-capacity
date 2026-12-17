import Mathlib

/-!
# Critical-slope scalar geometry and source-defect audits

The outer-polytope results are conditional geometry: endpoint membership and
capacity cuts remain hypotheses, and the middle secant point is virtual. The
weight comparison is real algebra with explicit positive-denominator premises.
The covariance section proves both the `y + a*d` repair and a counterexample to
the attachment's displayed `d + y` identity. No arbitrary-law Fano theorem,
conditional-Gaussian attainment theorem or critical capacity evaluation is
imported or asserted. The attachment's nominal-rate/Fano defect therefore
remains an upstream source limitation, not something hidden by this module.

Sources: frozen `gnz_critical_slope_standalone(1).tex` and
`reproductions/gaussian-z-extensions/CRITICAL_SLOPE_COMPARISON.md`.
-/

namespace GaussianZ.CriticalSlope.Polytope

noncomputable section

abbrev RatePair := ℝ × ℝ

/-- The support functional `R₁ + λ R₂`. -/
def weighted (lambda : ℝ) (r : RatePair) : ℝ := r.1 + lambda * r.2

/-- Exact weighted support: an upper bound together with attainment. -/
def ExactWeightedSupport (D : Set RatePair) (lambda value : ℝ) : Prop :=
  IsGreatest (weighted lambda '' D) value

/-- The six half-spaces defining the manuscript's outer polytope. -/
def outerPolytope (C₁ C₂ lambdaC lambda2 VSC VC2 : ℝ) : Set RatePair :=
  {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 ≤ C₁ ∧ r.2 ≤ C₂ ∧
    weighted lambdaC r ≤ VSC ∧ weighted lambda2 r ≤ VC2}

/-- The second coordinate of the intersection of the two oblique cuts. -/
def secantSecond (lambdaC lambda2 VSC VC2 : ℝ) : ℝ :=
  (VC2 - VSC) / (lambda2 - lambdaC)

/-- The first coordinate of the intersection of the two oblique cuts. -/
def secantFirst (lambdaC lambda2 VSC VC2 : ℝ) : ℝ :=
  VSC - lambdaC * secantSecond lambdaC lambda2 VSC VC2

/-- The virtual intersection `Q`; no achievability is asserted. -/
def secantPoint (lambdaC lambda2 VSC VC2 : ℝ) : RatePair :=
  (secantFirst lambdaC lambda2 VSC VC2,
    secantSecond lambdaC lambda2 VSC VC2)

lemma weighted_lambdaC_secantPoint (lambdaC lambda2 VSC VC2 : ℝ) :
    weighted lambdaC (secantPoint lambdaC lambda2 VSC VC2) = VSC := by
  simp only [weighted, secantPoint, secantFirst]
  ring

lemma weighted_lambda2_secantPoint {lambdaC lambda2 VSC VC2 : ℝ}
    (horder : lambdaC < lambda2) :
    weighted lambda2 (secantPoint lambdaC lambda2 VSC VC2) = VC2 := by
  have hden : lambda2 - lambdaC ≠ 0 := sub_ne_zero.mpr horder.ne'
  simp only [weighted, secantPoint, secantFirst, secantSecond]
  field_simp [hden]
  ring

/-- The strict box conditions really do put the virtual cut intersection in
all six half-spaces. -/
lemma secantPoint_mem_outerPolytope {C₁ C₂ lambdaC lambda2 VSC VC2 : ℝ}
    (horder : lambdaC < lambda2)
    (hfirst0 : 0 < secantFirst lambdaC lambda2 VSC VC2)
    (hfirstC : secantFirst lambdaC lambda2 VSC VC2 < C₁)
    (hsecond0 : 0 < secantSecond lambdaC lambda2 VSC VC2)
    (hsecondC : secantSecond lambdaC lambda2 VSC VC2 < C₂) :
    secantPoint lambdaC lambda2 VSC VC2 ∈
      outerPolytope C₁ C₂ lambdaC lambda2 VSC VC2 := by
  refine ⟨hfirst0.le, hsecond0.le, hfirstC.le, hsecondC.le, ?_, ?_⟩
  · rw [weighted_lambdaC_secantPoint]
  · rw [weighted_lambda2_secantPoint horder]

/-- The critical cut and the individual first-rate bound give the exact Sato
branch.  The endpoint is assumed to be in the polytope; in the manuscript this
comes from achievability and the capacity-to-outer-polytope inclusion. -/
theorem sato_support_outerPolytope {C₁ C₂ lambdaC lambda2 VSC VC2 r₂ lambda : ℝ}
    (hlambdaC : 0 < lambdaC)
    (hVSC : VSC = C₁ + lambdaC * r₂)
    (hendpoint : (C₁, r₂) ∈ outerPolytope C₁ C₂ lambdaC lambda2 VSC VC2)
    (hlambda0 : 0 ≤ lambda) (hlambdaC' : lambda ≤ lambdaC) :
    ExactWeightedSupport (outerPolytope C₁ C₂ lambdaC lambda2 VSC VC2)
      lambda (C₁ + lambda * r₂) := by
  constructor
  · exact ⟨(C₁, r₂), hendpoint, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    rcases hr with ⟨hr10, hr20, hr1, hr2, hcontact, hcosta⟩
    rw [hVSC] at hcontact
    have hcontact' := mul_le_mul_of_nonneg_left hcontact hlambda0
    have hfirst' := mul_le_mul_of_nonneg_left hr1 (sub_nonneg.mpr hlambdaC')
    have hmain : lambdaC * weighted lambda r ≤ lambdaC * (C₁ + lambda * r₂) := by
      simp only [weighted] at hcontact' ⊢
      nlinarith
    exact le_of_mul_le_mul_left hmain hlambdaC

/-- The middle support branch is attained at the virtual intersection `Q`.
This theorem says nothing about `Q` belonging to the capacity region. -/
theorem secant_support_outerPolytope {C₁ C₂ lambdaC lambda2 VSC VC2 lambda : ℝ}
    (horder : lambdaC < lambda2)
    (hfirst0 : 0 < secantFirst lambdaC lambda2 VSC VC2)
    (hfirstC : secantFirst lambdaC lambda2 VSC VC2 < C₁)
    (hsecond0 : 0 < secantSecond lambdaC lambda2 VSC VC2)
    (hsecondC : secantSecond lambdaC lambda2 VSC VC2 < C₂)
    (hlambdaC : lambdaC ≤ lambda) (hlambda2 : lambda ≤ lambda2) :
    ExactWeightedSupport (outerPolytope C₁ C₂ lambdaC lambda2 VSC VC2) lambda
      (weighted lambda (secantPoint lambdaC lambda2 VSC VC2)) := by
  have hQ := secantPoint_mem_outerPolytope horder hfirst0 hfirstC hsecond0 hsecondC
  constructor
  · exact ⟨secantPoint lambdaC lambda2 VSC VC2, hQ, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    rcases hr with ⟨hr10, hr20, hr1, hr2, hsato, hcosta⟩
    have hsatoQ := weighted_lambdaC_secantPoint lambdaC lambda2 VSC VC2
    have hcostaQ := weighted_lambda2_secantPoint
      (lambdaC := lambdaC) (lambda2 := lambda2) (VSC := VSC) (VC2 := VC2) horder
    have hsato' := mul_le_mul_of_nonneg_left hsato (sub_nonneg.mpr hlambda2)
    have hcosta' := mul_le_mul_of_nonneg_left hcosta (sub_nonneg.mpr hlambdaC)
    have hmain :
        (lambda2 - lambdaC) * weighted lambda r ≤
          (lambda2 - lambdaC) * weighted lambda
            (secantPoint lambdaC lambda2 VSC VC2) := by
      simp only [weighted] at hsatoQ hcostaQ hsato' hcosta' ⊢
      nlinarith
    exact le_of_mul_le_mul_left hmain (sub_pos.mpr horder)

/-- The Costa cut and the individual second-rate bound give the exact Costa
branch.  Again, endpoint membership is an explicit achievability hypothesis. -/
theorem costa_support_outerPolytope {C₁ C₂ lambdaC lambda2 VSC VC2 r₁star lambda : ℝ}
    (hVC2 : VC2 = r₁star + lambda2 * C₂)
    (hendpoint : (r₁star, C₂) ∈ outerPolytope C₁ C₂ lambdaC lambda2 VSC VC2)
    (hlambda2 : lambda2 ≤ lambda) :
    ExactWeightedSupport (outerPolytope C₁ C₂ lambdaC lambda2 VSC VC2)
      lambda (r₁star + lambda * C₂) := by
  constructor
  · exact ⟨(r₁star, C₂), hendpoint, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    rcases hr with ⟨hr10, hr20, hr1, hr2, hsato, hcontact⟩
    rw [hVC2] at hcontact
    have hprod : 0 ≤ (lambda - lambda2) * (C₂ - r.2) :=
      mul_nonneg (sub_nonneg.mpr hlambda2) (sub_nonneg.mpr hr2)
    simp only [weighted] at hcontact ⊢
    nlinarith

/-- Feasibility of the two genuine contact endpoints forces the critical and
Costa contact weights into the expected (non-strict) order. -/
lemma lambdaC_le_lambda2_of_endpoints
    {C₁ C₂ lambdaC lambda2 VSC VC2 r₁star r₂ : ℝ}
    (hgap : 0 < C₂ - r₂)
    (hVSC : VSC = C₁ + lambdaC * r₂)
    (hVC2 : VC2 = r₁star + lambda2 * C₂)
    (hsato : (C₁, r₂) ∈ outerPolytope C₁ C₂ lambdaC lambda2 VSC VC2)
    (hcosta : (r₁star, C₂) ∈ outerPolytope C₁ C₂ lambdaC lambda2 VSC VC2) :
    lambdaC ≤ lambda2 := by
  have hsatoCosta : C₁ + lambda2 * r₂ ≤ VC2 := hsato.2.2.2.2.2
  have hcostaSato : r₁star + lambdaC * C₂ ≤ VSC := hcosta.2.2.2.2.1
  rw [hVC2] at hsatoCosta
  rw [hVSC] at hcostaSato
  have hmul : lambdaC * (C₂ - r₂) ≤ lambda2 * (C₂ - r₂) := by
    nlinarith
  exact le_of_mul_le_mul_right hmul hgap

/-- With a positive, well-defined secant slope, endpoint feasibility upgrades
the preceding order to strictness.  This makes the otherwise implicit
denominator condition in the manuscript explicit. -/
lemma lambdaC_lt_lambda2_of_secantSecond_pos
    {C₁ C₂ lambdaC lambda2 VSC VC2 r₁star r₂ : ℝ}
    (hgap : 0 < C₂ - r₂)
    (hVSC : VSC = C₁ + lambdaC * r₂)
    (hVC2 : VC2 = r₁star + lambda2 * C₂)
    (hsato : (C₁, r₂) ∈ outerPolytope C₁ C₂ lambdaC lambda2 VSC VC2)
    (hcosta : (r₁star, C₂) ∈ outerPolytope C₁ C₂ lambdaC lambda2 VSC VC2)
    (hsecond0 : 0 < secantSecond lambdaC lambda2 VSC VC2) :
    lambdaC < lambda2 := by
  have hle := lambdaC_le_lambda2_of_endpoints hgap hVSC hVC2 hsato hcosta
  have hne : lambdaC ≠ lambda2 := by
    intro heq
    have hzero : secantSecond lambdaC lambda2 VSC VC2 = 0 := by
      simp [secantSecond, heq]
    linarith
  exact lt_of_le_of_ne hle hne

/-- Combining hypotheses that would be imported from the coding converse gives
capacity inclusion.  This theorem itself is only logical/geometric assembly. -/
theorem subset_outerPolytope_of_constraints {D : Set RatePair}
    {C₁ C₂ lambdaC lambda2 VSC VC2 : ℝ}
    (hnonnegative : ∀ r ∈ D, 0 ≤ r.1 ∧ 0 ≤ r.2)
    (hfirst : ∀ r ∈ D, r.1 ≤ C₁) (hsecond : ∀ r ∈ D, r.2 ≤ C₂)
    (hsato : ∀ r ∈ D, weighted lambdaC r ≤ VSC)
    (hcosta : ∀ r ∈ D, weighted lambda2 r ≤ VC2) :
    D ⊆ outerPolytope C₁ C₂ lambdaC lambda2 VSC VC2 := by
  intro r hr
  rcases hnonnegative r hr with ⟨hr10, hr20⟩
  exact ⟨hr10, hr20, hfirst r hr, hsecond r hr, hsato r hr, hcosta r hr⟩

end

end GaussianZ.CriticalSlope.Polytope
#print axioms GaussianZ.CriticalSlope.Polytope.secantPoint_mem_outerPolytope
#print axioms GaussianZ.CriticalSlope.Polytope.sato_support_outerPolytope
#print axioms GaussianZ.CriticalSlope.Polytope.secant_support_outerPolytope
#print axioms GaussianZ.CriticalSlope.Polytope.costa_support_outerPolytope
#print axioms GaussianZ.CriticalSlope.Polytope.lambdaC_lt_lambda2_of_secantSecond_pos
#print axioms GaussianZ.CriticalSlope.Polytope.subset_outerPolytope_of_constraints

/-! ## Accepted direction `m5`, source `.ultramath/smxfzbp4w/m5/gnz_critical_slope.lean` -/

/-!
# Exact audit of the covariance Schur-complement step

This is a standalone check of the proof of Lemma `entropyeval` in
`gnz_critical_slope_standalone(1).tex`, lines 1678--1699.  With
`Y₁ = X₁ + Z₁`, `Y₂ = a X₁ + X₂ + Z₂`, `b = a²`, and conditional covariance
matrix `((x,d),(d,y))`, the manuscript writes
`Cov(X₂,Y₂) = d+y`.  The correct value is `y+a*d`.  We prove the corrected
conditional-variance formula, compute the exact residual in the displayed
manuscript formula, and give a rational positive-definite counterexample.

These are algebraic facts only.  No capacity statement or information-theoretic
input is asserted here.
-/

namespace GaussianZ.CriticalSlope.CovarianceAudit

/-- The covariance relevant to the second output has coefficient `a` on `d`. -/
def outputTwoCrossCovariance (a d y : ℝ) : ℝ := y + a * d

/-- The Schur-complement conditional variance of `Y₁`. -/
lemma outputOneConditionalVariance (x d y : ℝ) :
    (1 + x) - d ^ 2 / y = 1 + (x - d ^ 2 / y) := by
  ring

/-- Corrected `Y₂` Schur-complement identity.  This is the identity needed for
the manuscript's final formula for `K`. -/
lemma outputTwoConditionalVariance_corrected
    (a b x d y : ℝ) (hb : b = a ^ 2) (hy : y ≠ 0) :
    1 + b*x + y + 2*a*d - (outputTwoCrossCovariance a d y) ^ 2 / y =
      1 + b * (x - d ^ 2 / y) := by
  rcases hb with rfl
  unfold outputTwoCrossCovariance
  field_simp [hy]
  ring

/-- Exact residual in the manuscript's displayed step, which uses `d+y`
instead of `y+a*d`.  Nonzero residual examples are therefore not rounding
errors. -/
lemma manuscript_outputTwoStep_residual
    (a b x d y : ℝ) (hb : b = a ^ 2) (hy : y ≠ 0) :
    (1 + b*x + y + 2*a*d - (d+y) ^ 2 / y) -
        (1 + b * (x - d ^ 2 / y)) =
      (a-1) * d * ((a+1)*d + 2*y) / y := by
  rcases hb with rfl
  field_simp [hy]
  ring

/-- The reduced covariance domain in Lemma `covdomain`, with
`S = 1+b*p+q`.  `PsiW` is the last parameter. -/
def ReducedCovarianceDomain
    (a b p q A x d y PsiW : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ A ∧ A ≤ p ∧
    0 ≤ y ∧ y ≤ q ∧
    d ^ 2 ≤ x*y ∧ d ^ 2 ≤ (A-x)*(q-y) ∧
    1 + b*x + y + 2*a*d ≤ PsiW ∧ PsiW ≤ 1 + b*p + q

/-- The counterexample parameters
`(a,b,p,q,A,x,d,y,PsiW) = (1/2,1/4,2,2,2,1,1/2,1,3)`
belong to the complete reduced covariance domain.  Thus the erroneous displayed
step is reached even after all domain restrictions are imposed. -/
theorem counterexample_in_reducedCovarianceDomain :
    ReducedCovarianceDomain (1/2) (1/4) 2 2 2 1 (1/2) 1 3 := by
  unfold ReducedCovarianceDomain
  norm_num

/-- At `a=1/2`, `b=1/4`, `x=y=1`, `d=1/2`, the manuscript's displayed
calculation evaluates to `1/2`, whereas the Schur complement is `19/16`. -/
theorem manuscript_outputTwoStep_counterexample :
    (1 + (1/4 : ℝ)*1 + 1 + 2*(1/2)*(1/2) - ((1/2)+1)^2/1) = 1/2 ∧
      1 + (1/4 : ℝ) * (1 - (1/2)^2/1) = 19/16 ∧
      (1/2 : ℝ) ≠ 19/16 := by
  norm_num

/-- The same counterexample satisfies the corrected identity. -/
theorem counterexample_corrected_value :
    1 + (1/4 : ℝ)*1 + 1 + 2*(1/2)*(1/2) -
        (outputTwoCrossCovariance (1/2) (1/2) 1)^2/1 =
      1 + (1/4 : ℝ) * (1 - (1/2)^2/1) := by
  apply outputTwoConditionalVariance_corrected <;> norm_num

#print axioms outputTwoConditionalVariance_corrected
#print axioms manuscript_outputTwoStep_residual
#print axioms counterexample_in_reducedCovarianceDomain
#print axioms manuscript_outputTwoStep_counterexample
#print axioms counterexample_corrected_value

end GaussianZ.CriticalSlope.CovarianceAudit
/-! ## Accepted direction `m7`, source `.ultramath/smxfzbp4w/m7/gnz_critical_slope.lean` -/

/-!
# Exact critical-slope comparisons for the Gaussian Z channel

This file checks the scalar arithmetic relating the critical-slope manuscript
to the Sato--Costa contact weights. Here `b = a^2`; the physical domain is
`0 < b < 1`, `0 < p`, and `0 < q`. Nothing in this file is a coding-theorem
or capacity assertion. The only logarithmic result is the independently
rederived Kramer--Sato test-point arithmetic.
-/

namespace GaussianZ.CriticalSlope.Comparison

noncomputable section

/-- `s = 1 + b p`. -/
def s (b p : ℝ) : ℝ := 1 + b * p

/-- `S = s + q`. -/
def S (b p q : ℝ) : ℝ := s b p + q

/-- `B = b (1 + p)`. -/
def B (b p : ℝ) : ℝ := b * (1 + p)

/-- `C = B + q`. -/
def C (b p q : ℝ) : ℝ := B b p + q

/-- The critical multiplier `lambda_c = s S / (B C)`. -/
def lambdaC (b p q : ℝ) : ℝ := s b p * S b p q / (B b p * C b p q)

/-- The equality multiplier `nu_c = S / C`. -/
def nuC (b p q : ℝ) : ℝ := S b p q / C b p q

/-- The superseded weight `2 b S / (B C)` discussed in the manuscript. -/
def nuOld (b p q : ℝ) : ℝ := 2 * b * S b p q / (B b p * C b p q)

/-- Classical Sato--Kramer weight `beta_0 = s / B`. -/
def beta0 (b p : ℝ) : ℝ := s b p / B b p

/-- Gaussian-superposition Sato contact weight. -/
def betaS (b p q : ℝ) : ℝ := beta0 b p * (1 + (1 - b) / q)

/-- Gaussian-superposition Costa contact weight. -/
def betaC (b _p q : ℝ) : ℝ := (1 / b) * (1 + (1 - b) / q)

section PositiveDomain

variable {b p q : ℝ}

lemma s_pos (hb : 0 < b) (hp : 0 < p) : 0 < s b p := by
  dsimp [s]
  positivity

lemma S_pos (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) : 0 < S b p q := by
  exact add_pos (s_pos hb hp) hq

lemma B_pos (hb : 0 < b) (hp : 0 < p) : 0 < B b p := by
  dsimp [B]
  positivity

lemma C_pos (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) : 0 < C b p q := by
  exact add_pos (B_pos hb hp) hq

lemma s_sub_B : s b p - B b p = 1 - b := by
  simp only [s, B]
  ring

lemma S_sub_C : S b p q - C b p q = 1 - b := by
  simp only [S, C, s, B]
  ring

lemma C_sub_B : C b p q - B b p = q := by
  simp only [C]
  ring

lemma one_lt_beta0 (hb : 0 < b) (hb1 : b < 1) (hp : 0 < p) : 1 < beta0 b p := by
  rw [beta0, lt_div_iff₀ (B_pos hb hp)]
  have h := s_sub_B (b := b) (p := p)
  nlinarith

lemma one_lt_nuC (hb : 0 < b) (hb1 : b < 1) (hp : 0 < p)
    (hq : 0 < q) : 1 < nuC b p q := by
  rw [nuC, lt_div_iff₀ (C_pos hb hp hq)]
  have h := S_sub_C (b := b) (p := p) (q := q)
  nlinarith

lemma lambdaC_eq_beta0_mul_nuC (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    lambdaC b p q = beta0 b p * nuC b p q := by
  have hB : B b p ≠ 0 := (B_pos hb hp).ne'
  have hC : C b p q ≠ 0 := (C_pos hb hp hq).ne'
  simp only [lambdaC, beta0, nuC]
  field_simp

lemma nuC_sub_one (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) : nuC b p q - 1 = (1 - b) / C b p q := by
  have hC : C b p q ≠ 0 := (C_pos hb hp hq).ne'
  simp only [nuC]
  field_simp
  exact S_sub_C (b := b) (p := p) (q := q)

lemma lambdaC_sub_beta0 (hb : 0 < b) (hp : 0 < p)
    (hq : 0 < q) :
    lambdaC b p q - beta0 b p = (1 - b) * s b p / (B b p * C b p q) := by
  have hB : B b p ≠ 0 := (B_pos hb hp).ne'
  have hC : C b p q ≠ 0 := (C_pos hb hp hq).ne'
  simp only [lambdaC, beta0]
  field_simp
  simp only [s, S, B, C]
  ring

lemma lambdaC_sub_one (hb : 0 < b) (hp : 0 < p)
    (hq : 0 < q) :
    lambdaC b p q - 1 = (1 - b) * (s b p + C b p q) / (B b p * C b p q) := by
  have hB : B b p ≠ 0 := (B_pos hb hp).ne'
  have hC : C b p q ≠ 0 := (C_pos hb hp hq).ne'
  simp only [lambdaC]
  field_simp
  simp only [s, S, B, C]
  ring

lemma lambdaC_sub_nuC (hb : 0 < b) (hb1 : b < 1) (hp : 0 < p)
    (hq : 0 < q) :
    lambdaC b p q - nuC b p q = (1 - b) * S b p q / (B b p * C b p q) := by
  have hB : B b p ≠ 0 := (B_pos hb hp).ne'
  have hC : C b p q ≠ 0 := (C_pos hb hp hq).ne'
  simp only [lambdaC, nuC]
  field_simp
  have h := s_sub_B (b := b) (p := p)
  nlinarith [mul_pos (S_pos hb hp hq) (sub_pos.mpr hb1)]

lemma betaS_sub_lambdaC (hb : 0 < b) (hp : 0 < p)
    (hq : 0 < q) :
    betaS b p q - lambdaC b p q = (1 - b) * s b p / (q * C b p q) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hp0 : p + 1 ≠ 0 := by positivity
  have hq0 : q ≠ 0 := hq.ne'
  have hB : B b p ≠ 0 := (B_pos hb hp).ne'
  have hC : C b p q ≠ 0 := (C_pos hb hp hq).ne'
  simp only [betaS, beta0, lambdaC]
  field_simp
  simp only [s, S, B, C]
  ring

lemma betaC_sub_betaS (hb : 0 < b) (hp : 0 < p)
    (hq : 0 < q) :
    betaC b p q - betaS b p q =
      p * (1 - b) * (q + 1 - b) / (B b p * q) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hq0 : q ≠ 0 := hq.ne'
  have hB : B b p ≠ 0 := (B_pos hb hp).ne'
  simp only [betaC, betaS, beta0]
  field_simp
  simp only [s, B]
  ring

lemma one_lt_lambdaC (hb : 0 < b) (hb1 : b < 1) (hp : 0 < p)
    (hq : 0 < q) : 1 < lambdaC b p q := by
  have hgap : 0 < (1 - b) * (s b p + C b p q) / (B b p * C b p q) :=
    div_pos (mul_pos (sub_pos.mpr hb1) (add_pos (s_pos hb hp) (C_pos hb hp hq)))
      (mul_pos (B_pos hb hp) (C_pos hb hp hq))
  have h := lambdaC_sub_one hb hp hq
  linarith

lemma beta0_lt_lambdaC (hb : 0 < b) (hb1 : b < 1) (hp : 0 < p)
    (hq : 0 < q) : beta0 b p < lambdaC b p q := by
  have hgap : 0 < (1 - b) * s b p / (B b p * C b p q) :=
    div_pos (mul_pos (sub_pos.mpr hb1) (s_pos hb hp))
      (mul_pos (B_pos hb hp) (C_pos hb hp hq))
  have h := lambdaC_sub_beta0 hb hp hq
  linarith

lemma lambdaC_lt_betaS (hb : 0 < b) (hb1 : b < 1) (hp : 0 < p)
    (hq : 0 < q) : lambdaC b p q < betaS b p q := by
  have hgap : 0 < (1 - b) * s b p / (q * C b p q) :=
    div_pos (mul_pos (sub_pos.mpr hb1) (s_pos hb hp))
      (mul_pos hq (C_pos hb hp hq))
  have h := betaS_sub_lambdaC hb hp hq
  linarith

lemma betaS_lt_betaC (hb : 0 < b) (hb1 : b < 1) (hp : 0 < p)
    (hq : 0 < q) : betaS b p q < betaC b p q := by
  have hgap : 0 < p * (1 - b) * (q + 1 - b) / (B b p * q) :=
    div_pos (mul_pos (mul_pos hp (sub_pos.mpr hb1))
      (show 0 < q + 1 - b by linarith)) (mul_pos (B_pos hb hp) hq)
  have h := betaC_sub_betaS hb hp hq
  linarith

/-- The four weights are distinct and strictly ordered on the full domain. -/
theorem weight_order (hb : 0 < b) (hb1 : b < 1) (hp : 0 < p)
    (hq : 0 < q) :
    1 < beta0 b p ∧ beta0 b p < lambdaC b p q ∧
      lambdaC b p q < betaS b p q ∧ betaS b p q < betaC b p q := by
  exact ⟨one_lt_beta0 hb hb1 hp, beta0_lt_lambdaC hb hb1 hp hq,
    lambdaC_lt_betaS hb hb1 hp hq, betaS_lt_betaC hb hb1 hp hq⟩

/-- The old and new equality weights genuinely differ unless `p = 1`. -/
lemma nuOld_div_nuC (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) : nuOld b p q / nuC b p q = 2 / (1 + p) := by
  have hS : S b p q ≠ 0 := (S_pos hb hp hq).ne'
  have hC : C b p q ≠ 0 := (C_pos hb hp hq).ne'
  have hB : B b p ≠ 0 := (B_pos hb hp).ne'
  have hp1 : 1 + p ≠ 0 := by positivity
  simp only [nuOld, nuC]
  field_simp
  simp only [B]

end PositiveDomain

/-! ## Exact arithmetic at `a = 4/5`, `p = 1`, `q = 16/5` -/

lemma test_gain_square : (4 / 5 : ℝ) ^ 2 = 16 / 25 := by norm_num

lemma test_lambdaC : lambdaC (16 / 25) 1 (16 / 5) = 4961 / 3584 := by
  norm_num [lambdaC, s, S, B, C]

lemma test_nuC : nuC (16 / 25) 1 (16 / 5) = 121 / 112 := by
  norm_num [nuC, S, C, s, B]

lemma test_beta0 : beta0 (16 / 25) 1 = 41 / 32 := by
  norm_num [beta0, s, B]

lemma test_betaS : betaS (16 / 25) 1 (16 / 5) = 3649 / 2560 := by
  norm_num [betaS, beta0, s, B]

lemma test_betaC : betaC (16 / 25) 1 (16 / 5) = 445 / 256 := by
  norm_num [betaC]

lemma test_weight_order :
    (41 / 32 : ℝ) < 4961 / 3584 ∧ (4961 / 3584 : ℝ) < 3649 / 2560 ∧
      (3649 / 2560 : ℝ) < 445 / 256 := by
  norm_num

/-- The scalar stationarity point in the clipped Kramer--Sato calculation. -/
def satoKStar (b lambda : ℝ) : ℝ := (1 - lambda * b) / (b * (lambda - 1))

/-- Numerator of the scalar Sato--Kramer derivative, up to its positive factor. -/
def satoResidual (b lambda xi : ℝ) : ℝ := 1 - lambda * b - b * (lambda - 1) * xi

lemma satoResidual_kstar {b lambda : ℝ} (hb : b ≠ 0) (hlambda : lambda ≠ 1) :
    satoResidual b lambda (satoKStar b lambda) = 0 := by
  have hden : b * (lambda - 1) ≠ 0 := mul_ne_zero hb (sub_ne_zero.mpr hlambda)
  simp only [satoResidual, satoKStar]
  field_simp
  ring

lemma test_satoKStar :
    satoKStar (16 / 25) (4961 / 3584) = 71 / 153 := by
  norm_num [satoKStar]

lemma test_satoKStar_mem : (71 / 153 : ℝ) ∈ Set.Ioo 0 1 := by
  constructor <;> norm_num

lemma test_satoResidual : satoResidual (16 / 25) (4961 / 3584) (71 / 153) = 0 := by
  norm_num [satoResidual]

/-- The affine Sato value at a slope `lambda`. -/
def vsat (b p q lambda : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + p) +
    (lambda / 2) * Real.log (S b p q / s b p)

/-- The Kramer--Sato scalar value at a candidate maximizer `xi`. -/
def ksScalarValue (b p q lambda xi : ℝ) : ℝ :=
  (lambda / 2) * Real.log (S b p q) +
    ((1 / 2 : ℝ) * Real.log (1 + xi) -
      (lambda / 2) * Real.log (1 + b * xi))

/-- Kramer--Sato minus the attained Sato value at the same slope. -/
def ksGap (b p q lambda xi : ℝ) : ℝ :=
  ksScalarValue b p q lambda xi - vsat b p q lambda

/-- Exact test-point arithmetic behind the displayed Kramer--Sato gap. -/
lemma test_ksGap :
    ksGap (16 / 25) 1 (16 / 5) (4961 / 3584) (71 / 153) =
      (1 / 2 : ℝ) * Real.log (112 / 153) +
        (4961 / 7168) * Real.log (153 / 121) := by
  have h₁ : Real.log (224 / 153 : ℝ) - Real.log 2 = Real.log (112 / 153) := by
    rw [show (224 / 153 : ℝ) = 2 * (112 / 153) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have h₂ : Real.log (121 / 25 : ℝ) - Real.log (4961 / 3825) -
      Real.log (121 / 41) = Real.log (153 / 121) := by
    rw [show (4961 / 3825 : ℝ) = (41 * 121) / (25 * 153) by norm_num]
    rw [Real.log_div (show (41 * 121 : ℝ) ≠ 0 by norm_num)
      (show (25 * 153 : ℝ) ≠ 0 by norm_num)]
    rw [Real.log_mul (show (41 : ℝ) ≠ 0 by norm_num)
      (show (121 : ℝ) ≠ 0 by norm_num)]
    rw [Real.log_mul (show (25 : ℝ) ≠ 0 by norm_num)
      (show (153 : ℝ) ≠ 0 by norm_num)]
    rw [Real.log_div (show (121 : ℝ) ≠ 0 by norm_num)
      (show (25 : ℝ) ≠ 0 by norm_num)]
    rw [Real.log_div (show (121 : ℝ) ≠ 0 by norm_num)
      (show (41 : ℝ) ≠ 0 by norm_num)]
    rw [Real.log_div (show (153 : ℝ) ≠ 0 by norm_num)
      (show (121 : ℝ) ≠ 0 by norm_num)]
    ring
  norm_num [ksGap, ksScalarValue, vsat, S, s]
  linear_combination (1 / 2 : ℝ) * h₁ + (4961 / 7168 : ℝ) * h₂

/-- First-order atanh-series lower bound used in the test-point certificate. -/
lemma log_153_121_lower : (32 / 137 : ℝ) ≤ Real.log (153 / 121) := by
  have h := Real.sum_range_le_log_div (x := (16 / 137 : ℝ))
    (by norm_num) (by norm_num) 1
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- Zeroth-order atanh-series upper bound with its explicit tail. -/
lemma log_153_112_upper : Real.log (153 / 112 : ℝ) ≤ 10865 / 34272 := by
  have h := Real.log_div_le_sum_range_add (x := (41 / 265 : ℝ))
    (by norm_num) (by norm_num) 0
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- Independent proof that the Kramer--Sato improvement is strictly positive. -/
lemma test_ksGap_pos :
    0 < ksGap (16 / 25) 1 (16 / 5) (4961 / 3584) (71 / 153) := by
  rw [test_ksGap]
  have hneg : Real.log (112 / 153 : ℝ) = -Real.log (153 / 112) := by
    calc
      Real.log (112 / 153 : ℝ) = Real.log ((153 / 112 : ℝ)⁻¹) := by
        congr 1
        norm_num
      _ = -Real.log (153 / 112) := Real.log_inv _
  have hcert : 0 < (1 / 2 : ℝ) * (-(10865 / 34272)) +
      (4961 / 7168) * (32 / 137) := by
    norm_num
  rw [hneg]
  linarith [log_153_121_lower, log_153_112_upper]

/-! ## Older contact certificates and the published Costa onset -/

/-- Degraded-channel contact weight used by the extension project. -/
def degradedBeta (A N Q : ℝ) : ℝ := (A + N) / A * (1 + N / Q)

/-- Linear coefficient in the older generalized-intermediate quadratic. -/
def companionQuadCoeff (A N Q : ℝ) : ℝ :=
  4 * N * (1 - (degradedBeta A N Q)⁻¹) - (A + N + Q)

/-- Its discriminant, after removing the positive factor `4`. -/
def companionDiscriminant (A N Q : ℝ) : ℝ :=
  (companionQuadCoeff A N Q) ^ 2 - 64 * A * Q

lemma companionQuadratic_pos_of_disc_neg {A N Q ell : ℝ}
    (hdisc : companionDiscriminant A N Q < 0) :
    0 < 4 * ell ^ 2 + companionQuadCoeff A N Q * ell + 4 * A * Q := by
  have hs := sq_nonneg (8 * ell + companionQuadCoeff A N Q)
  dsimp [companionDiscriminant] at hdisc
  nlinarith

lemma test_companion_sato_discriminant :
    companionDiscriminant 2 (9 / 16) 5 =
      -(2019697126215 / 3408691456 : ℝ) := by
  norm_num [companionDiscriminant, companionQuadCoeff, degradedBeta]

lemma test_companion_costa_discriminant :
    companionDiscriminant 1 (9 / 16) 5 =
      -(14628521759 / 50694400 : ℝ) := by
  norm_num [companionDiscriminant, companionQuadCoeff, degradedBeta]

lemma test_companion_sato_infeasible (ell : ℝ) :
    0 < 4 * ell ^ 2 + companionQuadCoeff 2 (9 / 16) 5 * ell + 4 * (2 : ℝ) * 5 := by
  apply companionQuadratic_pos_of_disc_neg
  rw [test_companion_sato_discriminant]
  norm_num

lemma test_companion_costa_infeasible (ell : ℝ) :
    0 < 4 * ell ^ 2 + companionQuadCoeff 1 (9 / 16) 5 * ell + 4 * (1 : ℝ) * 5 := by
  apply companionQuadratic_pos_of_disc_neg
  rw [test_companion_costa_discriminant]
  norm_num

/-- Published GNN Costa-onset slope, in the same coordinates as the manuscript. -/
def gnnLambda2 (b q : ℝ) : ℝ :=
  1 + (1 - b) * (1 + q) * (1 + Real.sqrt (1 + q)) ^ 2 / (b * q ^ 2)

lemma test_sqrt_21_5 : Real.sqrt (21 / 5 : ℝ) = Real.sqrt 105 / 5 := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have hs := Real.sq_sqrt (show 0 ≤ (105 : ℝ) by norm_num)
  nlinarith

lemma test_gnnLambda2 :
    gnnLambda2 (16 / 25) (16 / 5) = (4505 + 189 * Real.sqrt 105) / 2048 := by
  have hs := Real.sq_sqrt (show 0 ≤ (105 : ℝ) by norm_num)
  rw [gnnLambda2, show 1 + (16 / 5 : ℝ) = 21 / 5 by norm_num, test_sqrt_21_5]
  field_simp
  nlinarith

lemma test_costa_weight_before_gnn_onset :
    betaC (16 / 25) 1 (16 / 5) < 3 ∧ 3 < gnnLambda2 (16 / 25) (16 / 5) := by
  have hroot : (10 : ℝ) < Real.sqrt 105 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rw [test_betaC, test_gnnLambda2]
  constructor
  · norm_num
  · linarith

/-- The new simple full-region threshold is far above the test power. -/
lemma test_below_simple_full_region_threshold :
    (16 / 5 : ℝ) < 6 + 56 * (16 / 25) + 62 * (16 / 25) * 1 := by
  norm_num

/-- The lower bound `T(A,N) > 60 A` already rules out the fixed-`8A` root
threshold at the test Sato contact: `q = b Q < b (60 A) = 384/5`. -/
lemma test_below_fixed_root_coarse_threshold : (16 / 5 : ℝ) < 384 / 5 := by
  norm_num

#print axioms GaussianZ.CriticalSlope.Comparison.weight_order
#print axioms GaussianZ.CriticalSlope.Comparison.nuOld_div_nuC
#print axioms GaussianZ.CriticalSlope.Comparison.test_ksGap_pos
#print axioms GaussianZ.CriticalSlope.Comparison.test_companion_sato_infeasible
#print axioms GaussianZ.CriticalSlope.Comparison.test_gnnLambda2

end

end GaussianZ.CriticalSlope.Comparison
