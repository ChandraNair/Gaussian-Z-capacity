import Mathlib

/-!
# Exact equivalence of the local divergence and entropy forms (9) and (9′)

The analytic Gaussian cross-entropy identities are hypotheses.  Everything
after those identities, including cancellation of the arbitrary private second
moment, is proved here.  This is not an unconditional capacity assertion.
-/

noncomputable section

namespace GaussianZ.Enlarged.JointAudit

open Real

lemma gaussian_log_combination (β A N w d : ℝ)
    (hA : 0 < A) (hAN : 0 < A+N) (hw : 0 < w) :
    d/2 * (Real.log (2*Real.pi*A) + (β-1)*Real.log (2*Real.pi*w) -
      β*Real.log (2*Real.pi*(A+N))) =
    d/2 * (Real.log (A/(A+N)) + (β-1)*Real.log (w/(A+N))) := by
  have hπ : 0 < 2*Real.pi := by positivity
  rw [Real.log_mul hπ.ne' hA.ne', Real.log_mul hπ.ne' hw.ne',
    Real.log_mul hπ.ne' hAN.ne', Real.log_div hA.ne' hAN.ne',
    Real.log_div hw.ne' hAN.ne']
  ring

/-- Under the three exact Gaussian cross-entropy expansions, (9) and (9′)
are equivalent.  Here `r` is the uncentred private second moment and `p₂` is
`E‖X₂'‖²`; neither is restricted beyond occurring in the expansions. -/
theorem local_divergence_iff_entropy
    (β A N Q w d PV r p₂ DY DT DL hY hT hL : ℝ)
    (hA : 0 < A) (hAN : 0 < A+N) (hw : 0 < w)
    (hcontact : β/(A+N) = 1/A + (β-1)/w)
    (hDY : DY = -hY + d/2*Real.log (2*Real.pi*A) + d/2 +
      (r-d*PV)/(2*A))
    (hDT : DT = -hT + d/2*Real.log (2*Real.pi*(A+N)) + d/2 +
      (r-d*PV)/(2*(A+N)))
    (hDL : DL = -hL + d/2*Real.log (2*Real.pi*w) + d/2 +
      (r-d*PV+p₂-d*Q)/(2*w)) :
    (β*DT ≤ DY + (β-1)*DL) ↔
      (hY - β*hT + (β-1)*hL ≤
        d/2 * (Real.log (A/(A+N)) + (β-1)*Real.log (w/(A+N))) +
          (β-1)/(2*w) * (p₂-d*Q)) := by
  have hc : 1/(2*A) + (β-1)/(2*w) - β/(2*(A+N)) = 0 := by
    calc
      1/(2*A) + (β-1)/(2*w) - β/(2*(A+N)) =
          (1/A + (β-1)/w - β/(A+N))/2 := by
            field_simp [hA.ne', hAN.ne', hw.ne']
      _ = 0 := by rw [← hcontact]; ring
  have hlog := gaussian_log_combination β A N w d hA hAN hw
  have hid : DY + (β-1)*DL - β*DT =
      -(hY-β*hT+(β-1)*hL) +
        d/2 * (Real.log (A/(A+N)) + (β-1)*Real.log (w/(A+N))) +
        (β-1)/(2*w)*(p₂-d*Q) +
        (r-d*PV)*(1/(2*A)+(β-1)/(2*w)-β/(2*(A+N))) := by
    rw [hDY, hDT, hDL]
    linear_combination hlog
  rw [hc] at hid
  simp only [mul_zero, add_zero] at hid
  constructor <;> intro h <;> linarith

end GaussianZ.Enlarged.JointAudit

#print axioms GaussianZ.Enlarged.JointAudit.local_divergence_iff_entropy
