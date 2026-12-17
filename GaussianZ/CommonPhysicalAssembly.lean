import GaussianZ.ExpectedResidualAssembly
import GaussianZ.SemanticInterfaceAudit

/-!
# Common physical residual-code assembly

This module is an assembly and interface audit, not a coding theorem.  Its
input is one common triple of finite books and one four-tuple of decoders for
all four physical residual channels.  The input also supplies the three exact
rate limits and the empirical expected-block power bounds.  No Gaussian law is
imposed on a selected book and no scalar rate-slack condition is substituted
for the four error limits.

The assembly empirically centers both sender-one books.  Crucially, it uses the
four translated decoders from `SemanticInterfaceAudit`: centering the books
while keeping arbitrary decoders fixed would not preserve their errors.
Centering does not increase either sender-one empirical energy.  Consequently
the public expected-power constructor applies exactly, with no cross term left
unaccounted for.  The final theorem keeps the all-strict-interior coding input
explicit and does not assert it.
-/

namespace GaussianZ.LayeredAchievability.CommonPhysicalAssembly

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ FiniteCode FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.OperationalGeometry GaussianZ.PositiveRateBase
open GaussianZ.LayeredAchievability
open GaussianZ.LayeredAchievability.ReceiverOneAWGN
open GaussianZ.LayeredAchievability.ReceiverTwoResidual
open GaussianZ.LayeredAchievability.ExpectedResidualAssembly
open GaussianZ.GaussianEnsemble.PowerSelection
open GaussianZ.SemanticInterfaceAudit

/-- All remaining finite-code obligations at one private power `v`.

The three books occur together in every residual-error expression.  In
particular these are not separately selected existential witnesses.  The
`NeZero` fields are cardinality nondegeneracy proofs, not probabilistic
assumptions.  The four error hypotheses use the actual independent uniform
messages and standard Gaussian noises of `codingLaw`. -/
structure CommonPhysicalResidualSequences (p : GaussianZ.Region.Params) (v : ℝ) where
  Mc : ℕ → ℕ
  Mp : ℕ → ℕ
  M₂ : ℕ → ℕ
  [mc_neZero : ∀ n, NeZero (Mc n)]
  [mp_neZero : ∀ n, NeZero (Mp n)]
  [m₂_neZero : ∀ n, NeZero (M₂ n)]
  u : ∀ n, Fin (Mc n) → Block n
  vp : ∀ n, Fin (Mp n) → Block n
  c₂ : ∀ n, Fin (M₂ n) → Block n
  D : ∀ n, LayeredDecoders (Mc n) (Mp n) (M₂ n) n
  energy₁ : ∀ n, bookEnergy (u n) + bookEnergy (vp n) ≤ (n : ℝ) * p.P₁
  energy₂ : ∀ n, bookEnergy (c₂ n) ≤ (n : ℝ) * p.P₂
  rateCloud : Tendsto (fun n ↦ Real.log (Mc n) / (n : ℝ)) atTop
    (nhds (gaussianCloudRate p v))
  ratePrivate : Tendsto (fun n ↦ Real.log (Mp n) / (n : ℝ)) atTop
    (nhds (gaussianPrivateRate v))
  rateTwo : Tendsto (fun n ↦ Real.log (M₂ n) / (n : ℝ)) atTop
    (nhds (GaussianZ.Region.gaussianR₂ p v))
  cloudOne : Tendsto (fun n ↦
    (codingLaw (Mc n * Mp n) (M₂ n) n).real
      (receiverOneCloudError (D n) (u n) (vp n))) atTop (nhds 0)
  privateOne : Tendsto (fun n ↦
    (codingLaw (Mc n * Mp n) (M₂ n) n).real
      (receiverOnePrivateResidualError (D n) (vp n))) atTop (nhds 0)
  cloudTwo : Tendsto (fun n ↦
    (codingLaw (Mc n * Mp n) (M₂ n) n).real
      (receiverTwoCloudError p.a (D n) (u n) (vp n) (c₂ n))) atTop (nhds 0)
  messageTwo : Tendsto (fun n ↦
    (codingLaw (Mc n * Mp n) (M₂ n) n).real
      (receiverTwoMessageResidualError p.a (D n) (vp n) (c₂ n))) atTop (nhds 0)

/-- The centered books and their four covariantly translated decoders. -/
noncomputable def centeredDecoders {p : GaussianZ.Region.Params} {v : ℝ}
    (h : CommonPhysicalResidualSequences p v) :
    ∀ n, LayeredDecoders (h.Mc n) (h.Mp n) (h.M₂ n) n :=
  fun n ↦ centeredLayeredDecoders p.a (h.u n) (h.vp n) (h.D n)

/-- Assemble one genuine public achievable sequence from the common finite-code
input.  This theorem adds no centering hypothesis: the translated decoders
preserve all four error probabilities exactly, and empirical centering only
decreases energy. -/
noncomputable def achievableSequence_of_commonPhysicalResidualSequences
    (p : GaussianZ.Region.Params) {v : ℝ} (hv : 0 ≤ v)
    (h : CommonPhysicalResidualSequences p v) :
    AchievableGaussianZSequence (toFiniteParams p)
      (GaussianZ.Region.gaussianPoint p v) := by
  letI : ∀ n, NeZero (h.Mc n) := h.mc_neZero
  letI : ∀ n, NeZero (h.Mp n) := h.mp_neZero
  letI : ∀ n, NeZero (h.M₂ n) := h.m₂_neZero
  have hmeanU : ∀ n, bookMean (centeredBook (h.u n)) = 0 :=
    fun n ↦ bookMean_centeredBook (h.u n)
  have hmeanV : ∀ n, bookMean (centeredBook (h.vp n)) = 0 :=
    fun n ↦ bookMean_centeredBook (h.vp n)
  have henergy₁ : ∀ n, bookEnergy (centeredBook (h.u n)) +
      bookEnergy (centeredBook (h.vp n)) ≤ (n : ℝ) * p.P₁ := by
    intro n
    exact (add_le_add (bookEnergy_centeredBook_le (h.u n))
      (bookEnergy_centeredBook_le (h.vp n))).trans (h.energy₁ n)
  have hcloudOne : Tendsto (fun n ↦
      (codingLaw (h.Mc n * h.Mp n) (h.M₂ n) n).real
        (receiverOneCloudError (centeredDecoders h n)
          (centeredBook (h.u n)) (centeredBook (h.vp n)))) atTop (nhds 0) := by
    have heq : (fun n ↦
        (codingLaw (h.Mc n * h.Mp n) (h.M₂ n) n).real
          (receiverOneCloudError (centeredDecoders h n)
            (centeredBook (h.u n)) (centeredBook (h.vp n)))) =
        (fun n ↦ (codingLaw (h.Mc n * h.Mp n) (h.M₂ n) n).real
          (receiverOneCloudError (h.D n) (h.u n) (h.vp n))) := by
      funext n
      exact (centered_residual_errors_eq p.a (h.D n) (h.u n) (h.vp n)
        (h.c₂ n)).1
    rw [heq]
    exact h.cloudOne
  have hprivateOne : Tendsto (fun n ↦
      (codingLaw (h.Mc n * h.Mp n) (h.M₂ n) n).real
        (receiverOnePrivateResidualError (centeredDecoders h n)
          (centeredBook (h.vp n)))) atTop (nhds 0) := by
    have heq : (fun n ↦
        (codingLaw (h.Mc n * h.Mp n) (h.M₂ n) n).real
          (receiverOnePrivateResidualError (centeredDecoders h n)
            (centeredBook (h.vp n)))) =
        (fun n ↦ (codingLaw (h.Mc n * h.Mp n) (h.M₂ n) n).real
          (receiverOnePrivateResidualError (h.D n) (h.vp n))) := by
      funext n
      exact (centered_residual_errors_eq p.a (h.D n) (h.u n) (h.vp n)
        (h.c₂ n)).2.1
    rw [heq]
    exact h.privateOne
  have hcloudTwo : Tendsto (fun n ↦
      (codingLaw (h.Mc n * h.Mp n) (h.M₂ n) n).real
        (receiverTwoCloudError p.a (centeredDecoders h n)
          (centeredBook (h.u n)) (centeredBook (h.vp n)) (h.c₂ n)))
      atTop (nhds 0) := by
    have heq : (fun n ↦
        (codingLaw (h.Mc n * h.Mp n) (h.M₂ n) n).real
          (receiverTwoCloudError p.a (centeredDecoders h n)
            (centeredBook (h.u n)) (centeredBook (h.vp n)) (h.c₂ n))) =
        (fun n ↦ (codingLaw (h.Mc n * h.Mp n) (h.M₂ n) n).real
          (receiverTwoCloudError p.a (h.D n) (h.u n) (h.vp n) (h.c₂ n))) := by
      funext n
      exact (centered_residual_errors_eq p.a (h.D n) (h.u n) (h.vp n)
        (h.c₂ n)).2.2.1
    rw [heq]
    exact h.cloudTwo
  have hmessageTwo : Tendsto (fun n ↦
      (codingLaw (h.Mc n * h.Mp n) (h.M₂ n) n).real
        (receiverTwoMessageResidualError p.a (centeredDecoders h n)
          (centeredBook (h.vp n)) (h.c₂ n))) atTop (nhds 0) := by
    have heq : (fun n ↦
        (codingLaw (h.Mc n * h.Mp n) (h.M₂ n) n).real
          (receiverTwoMessageResidualError p.a (centeredDecoders h n)
            (centeredBook (h.vp n)) (h.c₂ n))) =
        (fun n ↦ (codingLaw (h.Mc n * h.Mp n) (h.M₂ n) n).real
          (receiverTwoMessageResidualError p.a (h.D n) (h.vp n) (h.c₂ n))) := by
      funext n
      exact (centered_residual_errors_eq p.a (h.D n) (h.u n) (h.vp n)
        (h.c₂ n)).2.2.2
    rw [heq]
    exact h.messageTwo
  exact gaussianSupportSequence_of_centered_expected_residual_errors p hv
    h.Mc h.Mp h.M₂ (fun n ↦ centeredBook (h.u n))
    (fun n ↦ centeredBook (h.vp n)) h.c₂ (centeredDecoders h)
    hmeanU hmeanV henergy₁ h.energy₂ h.rateCloud h.ratePrivate h.rateTwo
    hcloudOne hprivateOne hcloudTwo hmessageTwo

/-- Strict-interior common physical code inputs suffice for every Gaussian
support point, including both endpoints by the previously proved operational
closedness argument.  The universal finite-code premise remains explicit;
this is not a capacity theorem. -/
theorem gaussianSupportAchievable_of_commonPhysicalResidualSequences
    (p : GaussianZ.Region.Params)
    (h : ∀ v ∈ Set.Ioo 0 p.P₁, CommonPhysicalResidualSequences p v) :
    GaussianZ.Region.GaussianSupportAchievable operationalModel p := by
  apply gaussianSupportAchievable_of_strict_interior p
  intro v hv
  exact ⟨achievableSequence_of_commonPhysicalResidualSequences p hv.1.le (h v hv)⟩

end

end GaussianZ.LayeredAchievability.CommonPhysicalAssembly

#print axioms GaussianZ.LayeredAchievability.CommonPhysicalAssembly.achievableSequence_of_commonPhysicalResidualSequences
#print axioms GaussianZ.LayeredAchievability.CommonPhysicalAssembly.gaussianSupportAchievable_of_commonPhysicalResidualSequences
