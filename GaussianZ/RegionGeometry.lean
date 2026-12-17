import GaussianZ.V11.ExactBoundaryEnvelope
import GaussianZ.Extensions.Region

/-!
# Exact contact geometry for the public Gaussian-superposition region

This module compares the frozen V11 Gaussian hypograph with the public
closed-convex/downward-closed presentation.  The only analytic input is the
already-proved V11 `trialUpper_exact`, evaluated at genuine one-block Gaussian
superposition trials.  No operational coding premise is used.
-/

noncomputable section

namespace GaussianZ.RegionGeometry

open Set Filter Topology
open GaussianZ.V11
open GaussianZ.V11.ExactBoundaryEnvelope
open GaussianZ.Region

/-- At an exact contact, every other Gaussian private-power choice has no
larger weighted rate.  This is the scalar support fact needed by the convex
geometry, obtained from an actual V11 Gaussian trial rather than asserted as
concavity. -/
theorem gs_support_le_of_exact_contact
    (P₁ N Q v k : ℝ) (hP₁ : 0 < P₁) (hN : 0 < N) (hQ : 0 < Q)
    (hv₀ : 0 ≤ v) (hvP : v ≤ P₁) (hk₀ : 0 ≤ k) (hkP : k ≤ P₁)
    (hExact : ExactBoundary.T (1 + v) N ≤ Q) :
    GS_support P₁ N Q k (Parameters.betaOfPrivatePower N Q v) ≤
      GS_support P₁ N Q v (Parameters.betaOfPrivatePower N Q v) := by
  let R : Reference := ⟨P₁, Q, N, v, hP₁, hQ, hN, hv₀, hvP, hExact⟩
  let t := gaussianTrial 1 P₁ Q k
  have hk : GaussianFeasible P₁ Q k := ⟨hP₁.le, hQ.le, hk₀, hkP⟩
  have hUp : trialF R t ≤ R.FG 1 := trialUpper_exact R t
  have hEval : trialF R t =
      F_G 1 R.β R.N₂ R.lambda₁ R.lambda₂ P₁ Q k := by
    change F R.β R.N₂ R.lambda₁ R.lambda₂ t = _
    exact gaussianTrial_F_of_entropyFormula (gaussianEntropyFormula 1)
      R.β R.N₂ R.lambda₁ R.lambda₂ P₁ Q k hk hN
  rw [hEval] at hUp
  unfold Reference.FG at hUp
  have hcand := gaussian_obj_eq_support 1 P₁ N Q k R.β R.lambda₁ R.lambda₂
    hP₁.le hN.le hQ.le hk₀
  have href := gaussian_obj_eq_support 1 P₁ N Q v R.β R.lambda₁ R.lambda₂
    hP₁.le hN.le hQ.le hv₀
  norm_num only [Nat.cast_one, one_mul] at hcand href
  change GS_support P₁ N Q k R.β ≤ GS_support P₁ N Q v R.β
  linarith

end GaussianZ.RegionGeometry

namespace GaussianZ.RegionGeometry

open Set Filter Topology
open GaussianZ.V11
open GaussianZ.V11.ExactBoundaryEnvelope
open GaussianZ.Region

/-- The frozen normalized Gaussian point is definitionally the public point
after Costa's physical variance rescaling. -/
theorem gs_point_eq_gaussianPoint (p : Params) {k : ℝ} (hk : 0 ≤ k) :
    GS_point p.P₁ (ExactBoundaryPhysical.N p.a) (ExactBoundaryPhysical.Q p.a p.P₂) k =
      gaussianPoint p k := by
  apply Prod.ext
  · change GS_R1 p.P₁ (ExactBoundaryPhysical.N p.a)
      (ExactBoundaryPhysical.Q p.a p.P₂) k = gaussianR₁ p k
    rw [GS_R1_eq_physical p.a p.P₁ p.P₂ k p.ha p.hP₂.le hk]
    unfold physicalGS_R1 gaussianR₁
    ring
  · change GS_R2 (ExactBoundaryPhysical.N p.a)
      (ExactBoundaryPhysical.Q p.a p.P₂) k = gaussianR₂ p k
    rw [GS_R2_eq_physical p.a p.P₂ k p.ha hk]
    unfold physicalGS_R2 gaussianR₂
    ring

/-- The normalized and public physical contact weights agree exactly. -/
theorem normalized_beta_eq_contactBeta (p : Params) {v : ℝ} (hv : 0 ≤ v) :
    Parameters.betaOfPrivatePower (ExactBoundaryPhysical.N p.a)
      (ExactBoundaryPhysical.Q p.a p.P₂) v = contactBeta p v := by
  rw [ExactBoundaryPhysical.betaOfPrivatePower_eq_note p.a p.P₂ v p.ha p.hP₂ hv]
  rfl

lemma gaussianR₁_le_C₁ (p : Params) {v : ℝ} (hv₀ : 0 ≤ v) (hvP : v ≤ p.P₁) :
    gaussianR₁ p v ≤ C₁ p := by
  have ha2 : 0 < p.a ^ 2 := sq_pos_of_pos p.ha
  have ha2lt : p.a ^ 2 < 1 := by
    nlinarith [mul_pos p.ha (sub_pos.mpr p.ha_one)]
  have hW : 0 < 1 + p.P₂ + p.a ^ 2 * v := by
    have := mul_nonneg ha2.le hv₀
    linarith [p.hP₂]
  have hfrac : ((1 + v) * (1 + p.P₂ + p.a ^ 2 * p.P₁)) /
      (1 + p.P₂ + p.a ^ 2 * v) ≤ 1 + p.P₁ := by
    apply (div_le_iff₀ hW).2
    have hfactor : 0 < 1 + p.P₂ - p.a ^ 2 := by linarith [p.hP₂]
    have hprod : 0 ≤ (p.P₁ - v) * (1 + p.P₂ - p.a ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hvP) hfactor.le
    nlinarith
  have hnum : 0 < ((1 + v) * (1 + p.P₂ + p.a ^ 2 * p.P₁)) /
      (1 + p.P₂ + p.a ^ 2 * v) := by
    apply div_pos _ hW
    apply mul_pos (by linarith)
    have := mul_pos ha2 p.hP₁
    linarith [p.hP₂]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hnum hfrac) (by norm_num)

lemma gaussianR₂_le_C₂ (p : Params) {v : ℝ} (hv₀ : 0 ≤ v) :
    gaussianR₂ p v ≤ C₂ p := by
  have ha2 : 0 ≤ p.a ^ 2 := sq_nonneg p.a
  have hD : 0 < 1 + p.a ^ 2 * v := by
    have := mul_nonneg ha2 hv₀
    linarith
  have hfrac : (1 + p.P₂ + p.a ^ 2 * v) / (1 + p.a ^ 2 * v) ≤ 1 + p.P₂ := by
    apply (div_le_iff₀ hD).2
    have hprod : 0 ≤ p.P₂ * (p.a ^ 2 * v) :=
      mul_nonneg p.hP₂.le (mul_nonneg ha2 hv₀)
    nlinarith
  have hnum : 0 < (1 + p.P₂ + p.a ^ 2 * v) / (1 + p.a ^ 2 * v) := by
    apply div_pos _ hD
    have := mul_nonneg ha2 hv₀
    linarith [p.hP₂]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hnum hfrac) (by norm_num)

/-- A closed convex set containing the origin and the Gaussian curve contains
the whole public Gaussian core. -/
theorem gaussianCore_subset (p : Params) {S : Set Region.RatePair}
    (hconvex : Convex ℝ S) (hclosed : IsClosed S)
    (hzero : (0 : Region.RatePair) ∈ S) (hcurve : gaussianCurve p ⊆ S) :
    gaussianCore p ⊆ S := by
  apply closure_minimal _ hclosed
  apply convexHull_min _ hconvex
  intro r hr
  rcases hr with rfl | hr
  · exact hzero
  · exact hcurve hr

/-- Every point of the public core satisfies both point-to-point capacity
bounds, without any coding hypothesis. -/
theorem gaussianCore_bounds (p : Params) {q : Region.RatePair} (hq : q ∈ gaussianCore p) :
    q.1 ≤ C₁ p ∧ q.2 ≤ C₂ p := by
  constructor
  · let S : Set Region.RatePair := {r | r.1 ≤ C₁ p}
    have hconv : Convex ℝ S := by
      intro x hx y hy c d hc hd hcd
      change c * x.1 + d * y.1 ≤ C₁ p
      calc
        c * x.1 + d * y.1 ≤ c * C₁ p + d * C₁ p :=
          add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hd)
        _ = C₁ p := by rw [← add_mul, hcd, one_mul]
    have hclosed : IsClosed S := isClosed_le continuous_fst continuous_const
    apply gaussianCore_subset p hconv hclosed (by
      change 0 ≤ C₁ p
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [p.hP₁]))) _ hq
    rintro r ⟨v, hv, rfl⟩
    exact gaussianR₁_le_C₁ p hv.1 hv.2
  · let S : Set Region.RatePair := {r | r.2 ≤ C₂ p}
    have hconv : Convex ℝ S := by
      intro x hx y hy c d hc hd hcd
      change c * x.2 + d * y.2 ≤ C₂ p
      calc
        c * x.2 + d * y.2 ≤ c * C₂ p + d * C₂ p :=
          add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hd)
        _ = C₂ p := by rw [← add_mul, hcd, one_mul]
    have hclosed : IsClosed S := isClosed_le continuous_snd continuous_const
    apply gaussianCore_subset p hconv hclosed (by
      change 0 ≤ C₂ p
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [p.hP₂]))) _ hq
    rintro r ⟨v, hv, rfl⟩
    exact gaussianR₂_le_C₂ p hv.1

/-- Public convex-hull/closure/downward-closure presentation also obeys the
individual capacity bounds. -/
theorem gaussianSuperpositionRegion_bounds (p : Params) {r : Region.RatePair}
    (hr : r ∈ gaussianSuperpositionRegion p) : r.1 ≤ C₁ p ∧ r.2 ≤ C₂ p := by
  obtain ⟨hr₁, hr₂, q, hq, hrq₁, hrq₂⟩ := hr
  have hb := gaussianCore_bounds p hq
  exact ⟨hrq₁.trans hb.1, hrq₂.trans hb.2⟩

end GaussianZ.RegionGeometry

namespace GaussianZ.RegionGeometry

open Set Filter Topology
open GaussianZ.V11
open GaussianZ.V11.ExactBoundaryEnvelope
open GaussianZ.Region

/-- Scalar support comparison on the public physical curve at the exact
endpoint threshold (which dominates every intermediate contact threshold). -/
theorem gaussianPoint_weighted_le_of_exact_threshold (p : Params)
    (hExact : ExactBoundary.T (1 + p.P₁) (ExactBoundaryPhysical.N p.a) ≤
      ExactBoundaryPhysical.Q p.a p.P₂)
    {v k : ℝ} (hv : v ∈ Icc (0 : ℝ) p.P₁) (hk : k ∈ Icc (0 : ℝ) p.P₁) :
    weightedValue (contactBeta p v) (gaussianPoint p k) ≤
      weightedValue (contactBeta p v) (gaussianPoint p v) := by
  have hN : 0 < ExactBoundaryPhysical.N p.a :=
    ExactBoundaryPhysical.N_pos p.a p.ha p.ha_one
  have hQ : 0 < ExactBoundaryPhysical.Q p.a p.P₂ :=
    ExactBoundaryPhysical.Q_pos p.a p.P₂ p.ha p.hP₂
  have hContact : ExactBoundary.T (1 + v) (ExactBoundaryPhysical.N p.a) ≤
      ExactBoundaryPhysical.Q p.a p.P₂ :=
    ExactBoundary.threshold_le_of_contact p.P₁ v _ _ hv.1 hv.2 hN hExact
  have h := gs_support_le_of_exact_contact p.P₁
    (ExactBoundaryPhysical.N p.a) (ExactBoundaryPhysical.Q p.a p.P₂) v k
    p.hP₁ hN hQ hv.1 hv.2 hk.1 hk.2 hContact
  change weightedRate
    (Parameters.betaOfPrivatePower (ExactBoundaryPhysical.N p.a)
      (ExactBoundaryPhysical.Q p.a p.P₂) v)
    (GS_point p.P₁ (ExactBoundaryPhysical.N p.a)
      (ExactBoundaryPhysical.Q p.a p.P₂) k) ≤
    weightedRate
    (Parameters.betaOfPrivatePower (ExactBoundaryPhysical.N p.a)
      (ExactBoundaryPhysical.Q p.a p.P₂) v)
    (GS_point p.P₁ (ExactBoundaryPhysical.N p.a)
      (ExactBoundaryPhysical.Q p.a p.P₂) v) at h
  rw [normalized_beta_eq_contactBeta p hv.1,
    gs_point_eq_gaussianPoint p hk.1, gs_point_eq_gaussianPoint p hv.1] at h
  exact h

/-- Contact half-spaces pass from the Gaussian curve and the origin through
convex hull, topological closure, and nonnegative downward closure. -/
theorem gaussianSuperpositionRegion_weighted_le_of_exact_threshold (p : Params)
    (hExact : ExactBoundary.T (1 + p.P₁) (ExactBoundaryPhysical.N p.a) ≤
      ExactBoundaryPhysical.Q p.a p.P₂)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) p.P₁) {r : Region.RatePair}
    (hr : r ∈ gaussianSuperpositionRegion p) :
    weightedValue (contactBeta p v) r ≤
      weightedValue (contactBeta p v) (gaussianPoint p v) := by
  let β := contactBeta p v
  let W := weightedValue β (gaussianPoint p v)
  let S : Set Region.RatePair := {q | weightedValue β q ≤ W}
  have hβ : 0 ≤ β := (contactBeta_pos p hv.1).le
  have hW : 0 ≤ W := by
    exact add_nonneg (gaussianR₁_nonneg p hv.1 hv.2)
      (mul_nonneg hβ (gaussianR₂_nonneg p hv.1))
  have hconv : Convex ℝ S := by
    intro x hx y hy c d hc hd hcd
    change weightedValue β (c • x + d • y) ≤ W
    change c * x.1 + d * y.1 + β * (c * x.2 + d * y.2) ≤ W
    calc
      c * x.1 + d * y.1 + β * (c * x.2 + d * y.2) =
          c * weightedValue β x + d * weightedValue β y := by
        simp only [weightedValue]
        ring
      _ ≤ c * W + d * W :=
        add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hd)
      _ = W := by rw [← add_mul, hcd, one_mul]
  have hclosed : IsClosed S := by
    change IsClosed {q : Region.RatePair | q.1 + β * q.2 ≤ W}
    exact isClosed_le
      (continuous_fst.add (continuous_const.mul continuous_snd)) continuous_const
  have hzero : (0 : Region.RatePair) ∈ S := by
    change weightedValue β (0 : Region.RatePair) ≤ W
    simpa [weightedValue] using hW
  have hcurve : gaussianCurve p ⊆ S := by
    rintro q ⟨k, hk, rfl⟩
    exact gaussianPoint_weighted_le_of_exact_threshold p hExact hv hk
  have hcore : gaussianCore p ⊆ S := gaussianCore_subset p hconv hclosed hzero hcurve
  obtain ⟨hr₁, hr₂, q, hq, hrq₁, hrq₂⟩ := hr
  have hqS := hcore hq
  change weightedValue β r ≤ W
  calc
    weightedValue β r ≤ weightedValue β q := by
      exact add_le_add hrq₁ (mul_le_mul_of_nonneg_left hrq₂ hβ)
    _ ≤ W := hqS

end GaussianZ.RegionGeometry

namespace GaussianZ.RegionGeometry

open Set Filter Topology
open GaussianZ.V11
open GaussianZ.V11.ExactBoundaryEnvelope
open GaussianZ.Region

/-- First individual capacity in normalized and public physical units. -/
theorem normalized_C₁_eq (p : Params) :
    GaussianZ.V11.ExactBoundaryEnvelope.C₁ p.P₁ = GaussianZ.Region.C₁ p := by
  calc
    GaussianZ.V11.ExactBoundaryEnvelope.C₁ p.P₁ =
        GS_R1 p.P₁ (ExactBoundaryPhysical.N p.a)
          (ExactBoundaryPhysical.Q p.a p.P₂) p.P₁ :=
      (GS_R1_sato p.P₁ (ExactBoundaryPhysical.N p.a)
        (ExactBoundaryPhysical.Q p.a p.P₂) p.hP₁.le
        (ExactBoundaryPhysical.N_pos p.a p.ha p.ha_one).le
        (ExactBoundaryPhysical.Q_pos p.a p.P₂ p.ha p.hP₂).le).symm
    _ = physicalGS_R1 p.a p.P₁ p.P₂ p.P₁ :=
      GS_R1_eq_physical p.a p.P₁ p.P₂ p.P₁ p.ha p.hP₂.le p.hP₁.le
    _ = gaussianR₁ p p.P₁ := by
      unfold physicalGS_R1 gaussianR₁
      ring
    _ = GaussianZ.Region.C₁ p := congrArg Prod.fst (gaussianPoint_privatePower p)

/-- Second individual capacity in normalized and public physical units. -/
theorem normalized_C₂_eq (p : Params) :
    GaussianZ.V11.ExactBoundaryEnvelope.C₂ (ExactBoundaryPhysical.N p.a)
      (ExactBoundaryPhysical.Q p.a p.P₂) = GaussianZ.Region.C₂ p := by
  calc
    GaussianZ.V11.ExactBoundaryEnvelope.C₂ (ExactBoundaryPhysical.N p.a)
        (ExactBoundaryPhysical.Q p.a p.P₂) = physicalGS_R2 p.a p.P₂ 0 := by
      rw [← GS_R2_costa]
      exact GS_R2_eq_physical p.a p.P₂ 0 p.ha le_rfl
    _ = gaussianR₂ p 0 := by
      unfold physicalGS_R2 gaussianR₂
      norm_num
      ring
    _ = GaussianZ.Region.C₂ p := congrArg Prod.snd (gaussianPoint_zero p)

/-- The public closed-convex/downward-closed region is exactly the frozen
normalized Gaussian hypograph at the exact endpoint threshold. -/
theorem gaussianSuperpositionRegion_eq_GSRegion_of_exact_threshold (p : Params)
    (hExact : ExactBoundary.T (1 + p.P₁) (ExactBoundaryPhysical.N p.a) ≤
      ExactBoundaryPhysical.Q p.a p.P₂) :
    gaussianSuperpositionRegion p =
      GSRegion p.P₁ (ExactBoundaryPhysical.N p.a) (ExactBoundaryPhysical.Q p.a p.P₂) := by
  have hN : 0 < ExactBoundaryPhysical.N p.a :=
    ExactBoundaryPhysical.N_pos p.a p.ha p.ha_one
  have hQ : 0 < ExactBoundaryPhysical.Q p.a p.P₂ :=
    ExactBoundaryPhysical.Q_pos p.a p.P₂ p.ha p.hP₂
  have hAch : ∀ k ∈ Icc (0 : ℝ) p.P₁,
      GS_point p.P₁ (ExactBoundaryPhysical.N p.a)
        (ExactBoundaryPhysical.Q p.a p.P₂) k ∈ gaussianSuperpositionRegion p := by
    intro k hk
    rw [gs_point_eq_gaussianPoint p hk.1]
    apply gaussianCurve_subset_gaussianSuperpositionRegion p
    exact ⟨k, hk, rfl⟩
  apply capacity_eq_GSRegion_of_contacts
    (gaussianSuperpositionRegion p) p.P₁
    (ExactBoundaryPhysical.N p.a) (ExactBoundaryPhysical.Q p.a p.P₂)
    p.hP₁.le hN.le hQ
  · intro r hr
    exact ⟨hr.1, hr.2.1⟩
  · intro r hr
    rw [normalized_C₁_eq p, normalized_C₂_eq p]
    exact gaussianSuperpositionRegion_bounds p hr
  · intro r s hs hr₁ hr₂ hrs₁ hrs₂
    exact downwardClosed_gaussianSuperpositionRegion p s hs r hr₁ hr₂ hrs₁ hrs₂
  · exact hAch
  · intro k hk
    apply exactSupport_of_point _ _
      (GS_point p.P₁ (ExactBoundaryPhysical.N p.a)
        (ExactBoundaryPhysical.Q p.a p.P₂) k) (hAch k hk)
    intro q hq
    rw [normalized_beta_eq_contactBeta p hk.1, gs_point_eq_gaussianPoint p hk.1]
    exact gaussianSuperpositionRegion_weighted_le_of_exact_threshold p hExact hk hq

/-- Public/frozen physical-set equality at the normalized exact threshold. -/
theorem gaussianSuperpositionRegion_eq_physicalGSRegion_of_exact_threshold
    (p : Params)
    (hExact : ExactBoundary.T (1 + p.P₁) (ExactBoundaryPhysical.N p.a) ≤
      ExactBoundaryPhysical.Q p.a p.P₂) :
    gaussianSuperpositionRegion p = PhysicalGSRegion p.a p.P₁ p.P₂ :=
  (gaussianSuperpositionRegion_eq_GSRegion_of_exact_threshold p hExact).trans
    (GSRegion_eq_physical p.a p.P₁ p.P₂ p.ha p.hP₂.le)

/-- The same equality with the physical exact threshold from
`ExactBoundaryPhysical`. -/
theorem gaussianSuperpositionRegion_eq_physicalGSRegion_of_physical_exact_threshold
    (p : Params) (hExact : ExactBoundaryPhysical.physicalThreshold p.a p.P₁ ≤ p.P₂) :
    gaussianSuperpositionRegion p = PhysicalGSRegion p.a p.P₁ p.P₂ :=
  gaussianSuperpositionRegion_eq_physicalGSRegion_of_exact_threshold p
    ((ExactBoundaryPhysical.exact_threshold_iff_normalized p.a p.P₁ p.P₂ p.ha).mp hExact)

/-- Public/frozen physical-set equality on the simple sufficient power line. -/
theorem gaussianSuperpositionRegion_eq_physicalGSRegion_of_simple_threshold
    (p : Params) (hSimple : 6 + 56 * p.a ^ 2 + 62 * p.a ^ 2 * p.P₁ ≤ p.P₂) :
    gaussianSuperpositionRegion p = PhysicalGSRegion p.a p.P₁ p.P₂ := by
  apply gaussianSuperpositionRegion_eq_physicalGSRegion_of_physical_exact_threshold p
  exact ExactBoundaryPhysical.exact_threshold_of_simple p.a p.P₁ p.P₂
    p.ha p.ha_one p.hP₁.le hSimple

end GaussianZ.RegionGeometry

#print axioms GaussianZ.RegionGeometry.gs_support_le_of_exact_contact
#print axioms GaussianZ.RegionGeometry.gs_point_eq_gaussianPoint
#print axioms GaussianZ.RegionGeometry.normalized_beta_eq_contactBeta
#print axioms GaussianZ.RegionGeometry.gaussianR₁_le_C₁
#print axioms GaussianZ.RegionGeometry.gaussianR₂_le_C₂
#print axioms GaussianZ.RegionGeometry.gaussianCore_subset
#print axioms GaussianZ.RegionGeometry.gaussianCore_bounds
#print axioms GaussianZ.RegionGeometry.gaussianSuperpositionRegion_bounds
#print axioms GaussianZ.RegionGeometry.gaussianPoint_weighted_le_of_exact_threshold
#print axioms GaussianZ.RegionGeometry.gaussianSuperpositionRegion_weighted_le_of_exact_threshold
#print axioms GaussianZ.RegionGeometry.normalized_C₁_eq
#print axioms GaussianZ.RegionGeometry.normalized_C₂_eq
#print axioms GaussianZ.RegionGeometry.gaussianSuperpositionRegion_eq_GSRegion_of_exact_threshold
#print axioms GaussianZ.RegionGeometry.gaussianSuperpositionRegion_eq_physicalGSRegion_of_exact_threshold
#print axioms GaussianZ.RegionGeometry.gaussianSuperpositionRegion_eq_physicalGSRegion_of_physical_exact_threshold
#print axioms GaussianZ.RegionGeometry.gaussianSuperpositionRegion_eq_physicalGSRegion_of_simple_threshold
