import GaussianZ.EnlargedPropagation
import GaussianZ.GeneralReferencePhysical
import GaussianZ.GeneralReferenceOptimality

namespace GaussianZ.RawV11Bridge

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open GaussianZ GaussianZ.V11 GaussianZ.FiniteCode
open GaussianZ.OperationalGeometry
open GaussianZ.V11.ExactBoundaryPhysical

/-- The original propagation theorem's contact margin is exactly the public
optimized margin. -/
lemma enlarged_margin_of_normalized (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    GaussianZ.ScopeAudit.contactMargin A N Q = V11.OptimizedComparison.margin A N Q := by
  unfold GaussianZ.ScopeAudit.contactMargin V11.OptimizedComparison.margin
    V11.OptimizedComparison.delta
  rw [V11.ExactBoundary.theta_eq A N Q hA hN hQ]

/-- Optimized feasibility at Sato implies it at every private-power contact. -/
theorem enlargedContact_of_sato_feasible (p : GaussianZ.Region.Params)
    {v : ℝ} (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hSato : EnlargedContact p p.P₁) : EnlargedContact p v := by
  have hN : 0 < N p.a := N_pos p.a p.ha p.ha_one
  have hQ : 0 < Q p.a p.P₂ := Q_pos p.a p.P₂ p.ha p.hP₂
  have hA : 0 < 1 + v := by linarith [hv.1]
  have hAA : 1 + v ≤ 1 + p.P₁ := by linarith [hv.2]
  have hSato' : 1 + p.P₁ ≤ Q p.a p.P₂ ∧
      0 ≤ GaussianZ.ScopeAudit.contactMargin (1 + p.P₁) (N p.a) (Q p.a p.P₂) := by
    rw [enlarged_margin_of_normalized (1 + p.P₁) (N p.a) (Q p.a p.P₂)
      (by linarith [p.hP₁]) hN hQ]
    exact hSato
  have h := GaussianZ.ScopeAudit.feasible_of_sato_feasible (1 + v) (1 + p.P₁)
    (N p.a) (Q p.a p.P₂) hA hAA hN hQ hSato'
  rw [enlarged_margin_of_normalized (1 + v) (N p.a) (Q p.a p.P₂) hA hN hQ] at h
  exact h

/-- The complete priced finite-code dual from the Sato enlarged contact alone. -/
theorem rawPricedContactDual_of_sato_enlarged
    (p : GaussianZ.Region.Params) (hSato : EnlargedContact p p.P₁) :
    GaussianZ.OperationalGeometry.RawPricedContactDual p := by
  intro v hv n C P _hn
  let hContact := enlargedContact_of_sato_feasible p hv hSato
  let G := contactGeneralReference p hv hContact
  exact rawPriced_general_contact_le_of_trialUpper p hv hContact C P
    (G.trialUpper (codeTrial p.a C))

end GaussianZ.RawV11Bridge

#print axioms GaussianZ.RawV11Bridge.enlargedContact_of_sato_feasible
#print axioms GaussianZ.RawV11Bridge.rawPricedContactDual_of_sato_enlarged
