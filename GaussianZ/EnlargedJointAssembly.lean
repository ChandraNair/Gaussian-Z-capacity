import Mathlib
import GaussianZ.V11.Algebra

/-!
# Independent scalar audit of the enlarged joint-bracket argument

This file proves the algebraic part of Proposition 16′ without assuming any
information-theoretic inequality.  The analytic inputs are explicit hypotheses.
No capacity statement is inferred from the scalar test.
-/

noncomputable section

namespace GaussianZ.Enlarged.JointAudit

/-- The refined replica quadratic in display (27′). -/
def Bs (N ell θ δ s t : ℝ) (A w : ℝ) : ℝ :=
  (1-s)*t^2/N + (δ-s)*(1/2-t)^2/ell - 2*θ*t/ell +
    s/(4*(A+N)) - δ/w

/-- Leading coefficient of `Bs`, after expanding the square. -/
def quadA (N ell δ s : ℝ) : ℝ := (1-s)/N + (δ-s)/ell

/-- Linear coefficient of `Bs`, after expanding the square. -/
def quadB (ell θ δ s : ℝ) : ℝ := -(δ-s)/ell - 2*θ/ell

/-- Constant coefficient of `Bs`, after expanding the square. -/
def quadC (N ell δ s : ℝ) (A w : ℝ) : ℝ :=
  (δ-s)/(4*ell) + s/(4*(A+N)) - δ/w

/-- The displayed scalar test (R6). -/
def R6 (N ell θ δ s : ℝ) (A w : ℝ) : ℝ :=
  (1-s)/(N*ell) * (δ-s-4*N*θ/ell) +
    ((1-s)/N + (δ-s)/ell) * (s/(A+N) - 4*δ/w)

lemma Bs_eq_quadratic (N ell θ δ s t A w : ℝ) :
    Bs N ell θ δ s t A w = quadA N ell δ s*t^2 + quadB ell θ δ s*t +
      quadC N ell δ s A w := by
  unfold Bs quadA quadB quadC
  ring

/-- (R6) is literally the negative discriminant of (27′), not a discriminant
up to an unrecorded positive factor. -/
theorem R6_eq_neg_discriminant (N ell θ δ s A w : ℝ)
    (hN : N ≠ 0) (hell : ell ≠ 0) (hAN : A+N ≠ 0) (hw : w ≠ 0)
    (hsum : θ+δ = 1) :
    R6 N ell θ δ s A w =
      -(quadB ell θ δ s^2 - 4*quadA N ell δ s*quadC N ell δ s A w) := by
  have hδ : δ = 1-θ := by linarith
  rw [hδ]
  unfold R6 quadA quadB quadC
  field_simp [hN, hell, hAN, hw]
  ring

/-- Nonnegativity of (R6), with a positive leading coefficient, gives the
uniform quadratic sign required by Proposition 16′. -/
theorem Bs_nonneg_of_R6_nonneg (N ell θ δ s A w : ℝ)
    (hN : 0 < N) (hell : 0 < ell) (hAN : 0 < A+N) (hw : 0 < w)
    (hsδ : s ≤ δ) (hs1 : s < 1) (hsum : θ+δ = 1) (hR6 : 0 ≤ R6 N ell θ δ s A w) :
    ∀ t : ℝ, 0 ≤ Bs N ell θ δ s t A w := by
  let a := quadA N ell δ s
  let b := quadB ell θ δ s
  let c := quadC N ell δ s A w
  have ha : 0 < a := by
    dsimp [a, quadA]
    positivity
  have hdisc : b^2-4*a*c ≤ 0 := by
    have h := R6_eq_neg_discriminant N ell θ δ s A w hN.ne' hell.ne' hAN.ne' hw.ne' hsum
    change 0 ≤ R6 N ell θ δ s A w at hR6
    rw [h] at hR6
    exact neg_nonneg.mp hR6
  intro t
  have hid : 4*a*Bs N ell θ δ s t A w = (2*a*t+b)^2-(b^2-4*a*c) := by
    rw [Bs_eq_quadratic]
    dsimp [a, b, c]
    ring
  have hnonneg : 0 ≤ 4*a*Bs N ell θ δ s t A w := by
    rw [hid]
    nlinarith [sq_nonneg (2*a*t+b)]
  exact nonneg_of_mul_nonneg_right hnonneg (by positivity : 0 < 4*a)

/-- The normalized residual on the right side of (R4), after multiplying by
`θ`.  `DL` occurs with the sign in the degraded-output divergence. -/
def normalizedResidual (θ δ DY DT DL IY IT IL : ℝ) : ℝ :=
  θ*DY + δ*DL - DT + IT - θ*IY - δ*IL

/-- The two brackets displayed in (R5). -/
def divergenceBracket (θ s DY DT : ℝ) : ℝ := θ*DY-(1+s)*DT

def informationBracket (θ δ s DT DL IY IT IL : ℝ) : ℝ :=
  s*DT + IT - θ*IY - δ*(IL-DL)

/-- Exact joint-bracket split: no term from either bracket is discarded. -/
theorem normalizedResidual_eq_add_brackets
    (θ δ s DY DT DL IY IT IL : ℝ) :
    normalizedResidual θ δ DY DT DL IY IT IL =
      divergenceBracket θ s DY DT + informationBracket θ δ s DT DL IY IT IL := by
  unfold normalizedResidual divergenceBracket informationBracket
  ring

/-- The unnormalised component residual in (R4). -/
def R4Residual (β DY DT DL IY IT IL : ℝ) : ℝ :=
  DY - β*DT + β*IT - IY - (β-1)*(IL-DL)

lemma R4Residual_mul_theta (β θ δ DY DT DL IY IT IL : ℝ)
    (hβθ : β*θ = 1) (hβδ : β*δ = β-1) :
    θ*R4Residual β DY DT DL IY IT IL =
      normalizedResidual θ δ DY DT DL IY IT IL := by
  have hδ : δ = 1-θ := by
    have h₁ : θ*(β*δ) = θ*(β-1) := by rw [hβδ]
    have h₂ : θ*(β*δ) = δ := by
      calc θ*(β*δ) = (β*θ)*δ := by ring
           _ = δ := by rw [hβθ]; ring
    rw [h₂] at h₁
    linarith
  rw [hδ]
  unfold R4Residual normalizedResidual
  have hβδ' : β*(1-θ) = β-1 := by simpa [hδ] using hβδ
  have hθβ : θ*β = 1 := by simpa [mul_comm] using hβθ
  have hθβ1 : θ*(β-1) = 1-θ := by
    calc θ*(β-1) = θ*(β*(1-θ)) := by rw [hβδ']
         _ = (θ*β)*(1-θ) := by ring
         _ = 1-θ := by rw [hθβ]; ring
  linear_combination (IT-DT)*hθβ + (DL-IL)*hθβ1

/-- The joint-bracket half of Proposition 16′.  The hypotheses are precisely
the averaged conclusions of Lemma 15′/(H) and Lemma 13′. -/
theorem R4Residual_nonneg_of_joint_brackets
    (β θ δ s DY DT DL IY IT IL : ℝ)
    (hθ : 0 < θ) (hβθ : β*θ = 1) (hβδ : β*δ = β-1)
    (hrotation : (1+s)*DT ≤ θ*DY)
    (hinformation : 0 ≤ informationBracket θ δ s DT DL IY IT IL) :
    0 ≤ R4Residual β DY DT DL IY IT IL := by
  have hdiv : 0 ≤ divergenceBracket θ s DY DT := by
    unfold divergenceBracket
    linarith
  have hnorm : 0 ≤ normalizedResidual θ δ DY DT DL IY IT IL := by
    rw [normalizedResidual_eq_add_brackets]
    exact add_nonneg hdiv hinformation
  have hmul : 0 ≤ θ*R4Residual β DY DT DL IY IT IL := by
    rw [R4Residual_mul_theta β θ δ DY DT DL IY IT IL hβθ hβδ]
    exact hnorm
  exact nonneg_of_mul_nonneg_right hmul hθ

/-- Combine the exact reassembly identity with the two enlarged brackets to
obtain the original statewise divergence comparison. -/
theorem localComparison_of_joint_brackets
    (β θ δ s D₁ DT D₂ DY DTQ DL IY IT IL : ℝ)
    (hθ : 0 < θ) (hβθ : β*θ = 1) (hβδ : β*δ = β-1)
    (hR4 : D₁ + (β-1)*D₂ - β*DT = R4Residual β DY DTQ DL IY IT IL)
    (hrotation : (1+s)*DTQ ≤ θ*DY)
    (hinformation : 0 ≤ informationBracket θ δ s DTQ DL IY IT IL) :
    β*DT ≤ D₁ + (β-1)*D₂ := by
  have h := R4Residual_nonneg_of_joint_brackets β θ δ s DY DTQ DL IY IT IL
    hθ hβθ hβδ hrotation hinformation
  linarith

/-- Full scalar assembly from the three component disintegrations (R1)--(R3).
No old width polynomial or old receiver certificate occurs in the hypotheses. -/
theorem localComparison_of_disintegrations
    (β θ δ s a b C vQ D₁ DT D₂ DY DTQ DL IY IT IL : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) (hθ : 0 < θ)
    (hcontact : β/b = 1/a + (β-1)/C)
    (hβθ : β*θ = 1) (hβδ : β*δ = β-1)
    (hD₁ : D₁ = DY + vQ/(2*a) - IY)
    (hDT : DT = DTQ + vQ/(2*b) - IT)
    (hD₂ : D₂ = DL + vQ/(2*C) - IL)
    (hrotation : (1+s)*DTQ ≤ θ*DY)
    (hinformation : 0 ≤ informationBracket θ δ s DTQ DL IY IT IL) :
    β*DT ≤ D₁ + (β-1)*D₂ := by
  have hr := GaussianZ.V11.Algebra.reassembly_identity
    β a b C vQ D₁ DT D₂ DY DTQ DL IY IT IL ha hb hC hcontact hD₁ hDT hD₂
  have hR4 : D₁ + (β-1)*D₂ - β*DT =
      R4Residual β DY DTQ DL IY IT IL := by
    unfold R4Residual
    linarith
  exact localComparison_of_joint_brackets β θ δ s D₁ DT D₂ DY DTQ DL IY IT IL
    hθ hβθ hβδ hR4 hrotation hinformation

end GaussianZ.Enlarged.JointAudit

#print axioms GaussianZ.Enlarged.JointAudit.R6_eq_neg_discriminant
#print axioms GaussianZ.Enlarged.JointAudit.Bs_nonneg_of_R6_nonneg
#print axioms GaussianZ.Enlarged.JointAudit.localComparison_of_joint_brackets
#print axioms GaussianZ.Enlarged.JointAudit.localComparison_of_disintegrations
