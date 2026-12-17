import GaussianZ.V11.Theorem
import GaussianZ.V11.ExactBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Physical units for the exact Gaussian Z power threshold

The note's physical cross-channel gain is \`a\`, with \`0 < a < 1\`.
It is distinct from the normalized conditional variance \`A = 1 + P_V\`.
The normalized channel parameters in the note are \`N = a⁻² - 1\` and
\`Q = P₂/a²\`. This module converts the exact Section 3 threshold and both
simple normalized power lines to physical units.

These are equivalences and sufficiency assertions for the fixed-ℓ residual
comparison, not claims of necessity for the full capacity region.
-/

noncomputable section

namespace GaussianZ.V11.ExactBoundaryPhysical

open ExactBoundary

/-- Normalized extra noise, N = a⁻² - 1. -/
def N (a : ℝ) : ℝ := (a^2)⁻¹ - 1

/-- Normalized user-2 power, Q = P₂′ = P₂/a². -/
def Q (a P₂ : ℝ) : ℝ := P₂ / a^2

/-- Exact sufficient threshold in physical power units. -/
def physicalThreshold (a P₁ : ℝ) : ℝ := a^2 * T (1+P₁) (N a)

/-- The simpler sufficient line in physical power units. -/
def simpleThreshold (a P₁ : ℝ) : ℝ := 6 + 56*a^2 + 62*a^2*P₁

/-- The previous sufficient line in physical power units. -/
def oldThreshold (a P₁ : ℝ) : ℝ := 7 + 56*a^2 + 63*a^2*P₁

/-- This definition of N agrees exactly with the negative integer power
notation in the note. -/
theorem N_eq_zpow (a : ℝ) : N a = a^(-2 : ℤ) - 1 := by
  unfold N
  norm_num [zpow_neg]

theorem N_eq_ratio (a : ℝ) (ha : 0 < a) : N a = (1-a^2)/a^2 := by
  unfold N
  field_simp [ha.ne']

theorem N_pos (a : ℝ) (ha : 0 < a) (ha1 : a < 1) : 0 < N a := by
  rw [N_eq_ratio a ha]
  have hs : a^2 < 1 := by nlinarith [mul_pos ha (sub_pos.mpr ha1)]
  exact div_pos (sub_pos.mpr hs) (by positivity)

theorem Q_pos (a P₂ : ℝ) (ha : 0 < a) (hP₂ : 0 < P₂) : 0 < Q a P₂ := by
  unfold Q
  positivity

/-- The contact weight in the note's physical parameters is exactly the
weight of our normalized dual; in particular it is not rescaled by a². -/
theorem betaOfPrivatePower_eq_note (a P₂ P_V : ℝ) (ha : 0 < a)
    (hP₂ : 0 < P₂) (hPV : 0 ≤ P_V) :
    Parameters.betaOfPrivatePower (N a) (Q a P₂) P_V =
      (1+a^2*P_V)*(P₂+1-a^2)/(a^2*(1+P_V)*P₂) := by
  have hA : 0 < 1+P_V := by linarith
  rw [N_eq_ratio a ha]
  unfold Q Parameters.betaOfPrivatePower
  field_simp [ha.ne', hP₂.ne', hA.ne']
  ring

/-- The physical threshold is strictly positive throughout the nontrivial
channel range. -/
theorem physicalThreshold_pos (a P₁ : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hP₁ : 0 ≤ P₁) :
    0 < physicalThreshold a P₁ := by
  unfold physicalThreshold
  exact mul_pos (by positivity) (T_pos _ _ (by linarith) (N_pos a ha ha1))

/-- Eq. (exactfull): threshold conversion from normalized Q to physical P₂. -/
theorem exact_threshold_iff_normalized (a P₁ P₂ : ℝ) (ha : 0 < a) :
    physicalThreshold a P₁ ≤ P₂ ↔ T (1+P₁) (N a) ≤ Q a P₂ := by
  unfold physicalThreshold Q
  rw [le_div_iff₀ (show 0 < a^2 by positivity), mul_comm]

/-- Exact threshold conversion in the notation printed in Section 3. -/
theorem exact_threshold_iff_note (a P₁ P₂ : ℝ) (ha : 0 < a) :
    a^2*T (1+P₁) (a^(-2 : ℤ)-1) ≤ P₂ ↔
      T (1+P₁) (a^(-2 : ℤ)-1) ≤ P₂/a^2 := by
  simpa only [physicalThreshold, Q, N_eq_zpow] using
    exact_threshold_iff_normalized a P₁ P₂ ha

/-- The physical threshold for the largest contact dominates the normalized
threshold at every smaller admissible private power. -/
theorem exact_threshold_at_every_contact (a P₁ P₂ P_V : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hPV : 0 ≤ P_V) (hPV₁ : P_V ≤ P₁)
    (h : physicalThreshold a P₁ ≤ P₂) :
    T (1+P_V) (N a) ≤ Q a P₂ :=
  threshold_le_of_contact P₁ P_V (N a) (Q a P₂) hPV hPV₁ (N_pos a ha ha1)
    ((exact_threshold_iff_normalized a P₁ P₂ ha).mp h)

/-- The physical threshold is equivalent to the normalized exact-threshold
test at all admissible private-power contacts, including the largest. -/
theorem exact_threshold_iff_all_contacts (a P₁ P₂ : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hP₁ : 0 ≤ P₁) :
    physicalThreshold a P₁ ≤ P₂ ↔
      ∀ P_V : ℝ, 0 ≤ P_V → P_V ≤ P₁ → T (1+P_V) (N a) ≤ Q a P₂ := by
  constructor
  · intro h P_V hPV hPV₁
    exact exact_threshold_at_every_contact a P₁ P₂ P_V ha ha1 hPV hPV₁ h
  · intro h
    exact (exact_threshold_iff_normalized a P₁ P₂ ha).mpr (h P₁ hP₁ le_rfl)

/-- The exact intermediate inequality at a single contact in physical
channel notation. The definitions of A, W and θ coincide with the note. -/
theorem physical_intermediate_iff (a P₂ P_V : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hP₂ : 0 < P₂) (hPV : 0 ≤ P_V) :
    let A := 1+P_V
    let W := A + N a + Q a P₂
    let θ := theta A (N a) (Q a P₂)
    (4*(N a/(8*A))*((8*A)*(1-θ)^2+W*θ) ≤ (1-θ)*(W-32*A)) ↔
      physicalThreshold a P_V ≤ P₂ := by
  dsimp only
  exact (intermediate_iff (1+P_V) (N a) (Q a P₂) (by linarith)
    (N_pos a ha ha1) (Q_pos a P₂ ha hP₂)).trans
      (exact_threshold_iff_normalized a P_V P₂ ha).symm

/-- The normalized simple line is exactly the new physical simple line. -/
theorem normalized_simple_eq (a P₁ : ℝ) (ha : 0 < a) :
    a^2*(62*(1+P₁)+6*N a) = simpleThreshold a P₁ := by
  rw [N_eq_ratio a ha]
  unfold simpleThreshold
  field_simp [ha.ne']
  ring

theorem normalized_old_eq (a P₁ : ℝ) (ha : 0 < a) :
    a^2*(63*(1+P₁)+7*N a) = oldThreshold a P₁ := by
  rw [N_eq_ratio a ha]
  unfold oldThreshold
  field_simp [ha.ne']
  ring

/-- Equivalence of the simple sufficient line and its normalized form. -/
theorem simple_threshold_iff_normalized (a P₁ P₂ : ℝ) (ha : 0 < a) :
    simpleThreshold a P₁ ≤ P₂ ↔ 62*(1+P₁)+6*N a ≤ Q a P₂ := by
  simpa only [simpleThreshold, Q, N, one_div] using physical_simple_line_iff a P₁ P₂ ha

theorem old_threshold_iff_normalized (a P₁ P₂ : ℝ) (ha : 0 < a) :
    oldThreshold a P₁ ≤ P₂ ↔ 63*(1+P₁)+7*N a ≤ Q a P₂ := by
  unfold Q
  rw [le_div_iff₀ (show 0 < a^2 by positivity), mul_comm (63*(1+P₁)+7*N a),
    normalized_old_eq a P₁ ha]

/-- The radical exact threshold is strictly below the new simple line. -/
theorem physicalThreshold_lt_simple (a P₁ : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hP₁ : 0 ≤ P₁) :
    physicalThreshold a P₁ < simpleThreshold a P₁ := by
  rw [← normalized_simple_eq a P₁ ha]
  unfold physicalThreshold
  exact mul_lt_mul_of_pos_left
    (threshold_lt_simple (1+P₁) (N a) (by linarith) (N_pos a ha ha1))
    (by positivity)

/-- The difference between the previous and new simple physical thresholds
is exactly 1+a²P₁. -/
theorem old_sub_simple (a P₁ : ℝ) :
    oldThreshold a P₁ - simpleThreshold a P₁ = 1+a^2*P₁ := by
  unfold oldThreshold simpleThreshold
  ring

theorem simpleThreshold_lt_old (a P₁ : ℝ) (hP₁ : 0 ≤ P₁) :
    simpleThreshold a P₁ < oldThreshold a P₁ :=
  physical_simple_line_lt_old a P₁ hP₁

/-- Corollary (simplefull): the new simple line implies the exact radical
threshold. -/
theorem exact_threshold_of_simple (a P₁ P₂ : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hP₁ : 0 ≤ P₁)
    (h : 6+56*a^2+62*a^2*P₁ ≤ P₂) :
    a^2*T (1+P₁) (a^(-2 : ℤ)-1) ≤ P₂ := by
  rw [← N_eq_zpow a]
  exact (physicalThreshold_lt_simple a P₁ ha ha1 hP₁).le.trans h

/-- The old line is strictly stronger than the new line. -/
theorem simple_threshold_of_old (a P₁ P₂ : ℝ) (hP₁ : 0 ≤ P₁)
    (h : 7+56*a^2+63*a^2*P₁ ≤ P₂) :
    6+56*a^2+62*a^2*P₁ ≤ P₂ :=
  (simpleThreshold_lt_old a P₁ hP₁).le.trans h

end GaussianZ.V11.ExactBoundaryPhysical

namespace GaussianZ.V11

open ExactBoundaryPhysical

/-- Section 3 exact-boundary theorem in physical channel parameters.
For the normalized channel with N = a⁻²−1 and Q = P₂/a², at every weight
in the closed Sato–Costa interval and every blocklength, the actual priced
dual is attained by Gaussian superposition under the exact radical bound. -/
theorem gaussianOptimality_physical_exact_interval
    (n : ℕ) (a P₁ P₂ β : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hExact : a^2*ExactBoundary.T (1+P₁) (a^(-2 : ℤ)-1) ≤ P₂)
    (hβlo : Parameters.betaOfPrivatePower (N a) (Q a P₂) P₁ ≤ β)
    (hβhi : β ≤ Parameters.betaOfPrivatePower (N a) (Q a P₂) 0) :
    ∃ P₁P_star : ℝ, 0 ≤ P₁P_star ∧ P₁P_star ≤ P₁ ∧
      β = Parameters.betaOfPrivatePower (N a) (Q a P₂) P₁P_star ∧
      let N₂ := N a
      let P₂' := Q a P₂
      let V := P₁+1+N₂+P₂'
      let C := 1+P₁P_star+N₂+P₂'
      let lambda₁ := 1/(2*V)
      let lambda₂ := (1/V+(β-1)/C)/2
      D n β N₂ lambda₁ lambda₂ = F_G n β N₂ lambda₁ lambda₂ P₁ P₂' P₁P_star ∧
      D_G n β N₂ lambda₁ lambda₂ = F_G n β N₂ lambda₁ lambda₂ P₁ P₂' P₁P_star := by
  have h' : physicalThreshold a P₁ ≤ P₂ := by
    simpa only [physicalThreshold, N_eq_zpow] using hExact
  exact gaussianOptimality_exact_interval n P₁ (Q a P₂) (N a) β
    hP₁ (Q_pos a P₂ ha hP₂) (N_pos a ha ha1)
    ((exact_threshold_iff_normalized a P₁ P₂ ha).mp h') hβlo hβhi

/-- Simpler physical line in Section 3, as a sufficient condition for the
same arbitrary-blocklength optimality conclusion. -/
theorem gaussianOptimality_physical_simple_interval
    (n : ℕ) (a P₁ P₂ β : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hSimple : 6+56*a^2+62*a^2*P₁ ≤ P₂)
    (hβlo : Parameters.betaOfPrivatePower (N a) (Q a P₂) P₁ ≤ β)
    (hβhi : β ≤ Parameters.betaOfPrivatePower (N a) (Q a P₂) 0) :
    ∃ P₁P_star : ℝ, 0 ≤ P₁P_star ∧ P₁P_star ≤ P₁ ∧
      β = Parameters.betaOfPrivatePower (N a) (Q a P₂) P₁P_star ∧
      let N₂ := N a
      let P₂' := Q a P₂
      let V := P₁+1+N₂+P₂'
      let C := 1+P₁P_star+N₂+P₂'
      let lambda₁ := 1/(2*V)
      let lambda₂ := (1/V+(β-1)/C)/2
      D n β N₂ lambda₁ lambda₂ = F_G n β N₂ lambda₁ lambda₂ P₁ P₂' P₁P_star ∧
      D_G n β N₂ lambda₁ lambda₂ = F_G n β N₂ lambda₁ lambda₂ P₁ P₂' P₁P_star :=
  gaussianOptimality_physical_exact_interval n a P₁ P₂ β ha ha1 hP₁ hP₂
    (ExactBoundaryPhysical.exact_threshold_of_simple a P₁ P₂ ha ha1 hP₁.le hSimple)
    hβlo hβhi

end GaussianZ.V11
