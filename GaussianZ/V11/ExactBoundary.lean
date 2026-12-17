import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Exact fixed-ℓ threshold in Section 3 of the extension note

All variables here are normalized channel variables: A = 1 + P_V, N = N₂,
Q = P₂', and ℓ = 8A. The threshold is the positive root of the stated
quadratic. The proof of strict monotonicity uses an algebraic difference
of the normalized coefficients, rather than differentiating the radical.
-/

noncomputable section

namespace GaussianZ.V11.ExactBoundary

/-- The linear coefficient appearing in the Section 3 boundary polynomial. -/
def B (A N : ℝ) : ℝ := 62*A^2 + 59*A*N + 5*N^2

/-- The quadratic boundary polynomial displayed in Section 3. -/
def F (A N Q : ℝ) : ℝ :=
  (A+N)*Q^2 - B A N*Q - 2*(A+N)*N*(3*N+31*A)

/-- The exact positive-root threshold (Tboundary). -/
def T (A N : ℝ) : ℝ :=
  (B A N + Real.sqrt ((B A N)^2 + 8*(A+N)^2*N*(3*N+31*A))) / (2*(A+N))

lemma B_pos (A N : ℝ) (hA : 0 < A) (hN : 0 < N) : 0 < B A N := by
  unfold B
  positivity

theorem T_pos (A N : ℝ) (hA : 0 < A) (hN : 0 < N) : 0 < T A N := by
  have hB := B_pos A N hA hN
  unfold T
  positivity

/-- Generic quadratic factorization, proved without a quadratic-formula
axiom. The two displayed factors are the two distinct roots when h>0. -/
private theorem quadratic_factorization (S b h q : ℝ)
    (hS : 0 < S) (hD : 0 ≤ b^2 + 4*S*h) :
    S*q^2-b*q-h =
      S*(q-(b+Real.sqrt (b^2+4*S*h))/(2*S))*
        (q-(b-Real.sqrt (b^2+4*S*h))/(2*S)) := by
  let r := Real.sqrt (b^2+4*S*h)
  have hr : r^2 = b^2+4*S*h := Real.sq_sqrt hD
  change S*q^2-b*q-h = S*(q-(b+r)/(2*S))*(q-(b-r)/(2*S))
  calc
    _ = S*q^2-b*q+(b^2-r^2)/(4*S) := by
      rw [hr]
      field_simp [hS.ne']
      ring
    _ = _ := by
      field_simp [hS.ne']
      ring

private theorem quadratic_negative_root_neg (S b h : ℝ)
    (hS : 0 < S) (hb : 0 < b) (hh : 0 < h) :
    (b-Real.sqrt (b^2+4*S*h))/(2*S) < 0 := by
  have hD : 0 ≤ b^2+4*S*h := by positivity
  have hr : b < Real.sqrt (b^2+4*S*h) := by
    apply (sq_lt_sq₀ hb.le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hD]
    have hh' : 0 < 4*S*h := by positivity
    linarith
  exact div_neg_of_neg_of_pos (sub_neg.mpr hr) (by positivity)

/-- The generic positive-root criterion on the nonnegative half-line. -/
private theorem quadratic_nonneg_iff (S b h q : ℝ)
    (hS : 0 < S) (hb : 0 < b) (hh : 0 < h) (hq : 0 ≤ q) :
    (b+Real.sqrt (b^2+4*S*h))/(2*S) ≤ q ↔ 0 ≤ S*q^2-b*q-h := by
  let r := (b+Real.sqrt (b^2+4*S*h))/(2*S)
  let L := (b-Real.sqrt (b^2+4*S*h))/(2*S)
  have hD : 0 ≤ b^2+4*S*h := by positivity
  have hL : L < 0 := quadratic_negative_root_neg S b h hS hb hh
  have hqL : 0 < q-L := by linarith
  rw [quadratic_factorization S b h q hS hD]
  change r ≤ q ↔ 0 ≤ S*(q-r)*(q-L)
  constructor
  · intro hle
    exact mul_nonneg (mul_nonneg hS.le (sub_nonneg.mpr hle)) hqL.le
  · intro hn
    by_contra hle
    have hqr : q-r < 0 := sub_neg.mpr (lt_of_not_ge hle)
    have hneg : S*(q-r)*(q-L) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hS hqr) hqL
    exact (not_lt_of_ge hn) hneg

private theorem quadratic_pos_iff (S b h q : ℝ)
    (hS : 0 < S) (hb : 0 < b) (hh : 0 < h) (hq : 0 ≤ q) :
    (b+Real.sqrt (b^2+4*S*h))/(2*S) < q ↔ 0 < S*q^2-b*q-h := by
  let r := (b+Real.sqrt (b^2+4*S*h))/(2*S)
  let L := (b-Real.sqrt (b^2+4*S*h))/(2*S)
  have hD : 0 ≤ b^2+4*S*h := by positivity
  have hL : L < 0 := quadratic_negative_root_neg S b h hS hb hh
  have hqL : 0 < q-L := by linarith
  rw [quadratic_factorization S b h q hS hD]
  change r < q ↔ 0 < S*(q-r)*(q-L)
  constructor
  · intro hlt
    exact mul_pos (mul_pos hS (sub_pos.mpr hlt)) hqL
  · intro hn
    by_contra hlt
    have hqr : q-r ≤ 0 := sub_nonpos.mpr (le_of_not_gt hlt)
    have hnonpos : S*(q-r)*(q-L) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hS.le hqr) hqL.le
    exact (not_le_of_gt hn) hnonpos

private theorem discriminant_eq (A N : ℝ) :
    (B A N)^2+4*(A+N)*(2*(A+N)*N*(3*N+31*A)) =
      (B A N)^2+8*(A+N)^2*N*(3*N+31*A) := by ring

/-- Exact nonnegative region of the boundary polynomial on Q ≥ 0. -/
theorem threshold_le_iff_F_nonneg (A N Q : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 ≤ Q) :
    T A N ≤ Q ↔ 0 ≤ F A N Q := by
  have h := quadratic_nonneg_iff (A+N) (B A N) (2*(A+N)*N*(3*N+31*A)) Q
    (by positivity) (B_pos A N hA hN) (by positivity) hQ
  rw [discriminant_eq] at h
  exact h

theorem threshold_lt_iff_F_pos (A N Q : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 ≤ Q) :
    T A N < Q ↔ 0 < F A N Q := by
  have h := quadratic_pos_iff (A+N) (B A N) (2*(A+N)*N*(3*N+31*A)) Q
    (by positivity) (B_pos A N hA hN) (by positivity) hQ
  rw [discriminant_eq] at h
  exact h

/-- The stated threshold is precisely the positive root. -/
theorem F_T_zero (A N : ℝ) (hA : 0 < A) (hN : 0 < N) :
    F A N (T A N) = 0 := by
  have h1 := (threshold_le_iff_F_nonneg A N (T A N) hA hN (T_pos A N hA hN).le).mp le_rfl
  have h2 : ¬ 0 < F A N (T A N) :=
    fun h => (lt_irrefl (T A N)) ((threshold_lt_iff_F_pos A N (T A N) hA hN
      (T_pos A N hA hN).le).mpr h)
  exact le_antisymm (le_of_not_gt h2) h1

/-- The contact weight and its reciprocal (the manuscript's β and θ). -/
def beta (A N Q : ℝ) : ℝ := (A+N)/A * (1+N/Q)
def theta (A N Q : ℝ) : ℝ := 1/(beta A N Q)

theorem theta_eq (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    theta A N Q = A*Q/((A+N)*(Q+N)) := by
  have hS : 0 < A+N := by positivity
  have hQN : 0 < Q+N := by positivity
  unfold theta beta
  rw [show 1+N/Q = (Q+N)/Q by rw [add_div, div_self hQ.ne']]
  field_simp [hA.ne', hQ.ne', hS.ne', hQN.ne']

/-- The complementary contact factor is positive and has the exact
rational expression used in the substitution. -/
theorem one_sub_theta_eq (A N Q : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    1-theta A N Q = N*(A+N+Q)/((A+N)*(Q+N)) := by
  have hS : 0 < A+N := by positivity
  have hQN : 0 < Q+N := by positivity
  rw [theta_eq A N Q hA hN hQ]
  field_simp [hS.ne', hQN.ne']
  ring

theorem theta_pos (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    0 < theta A N Q := by
  rw [theta_eq A N Q hA hN hQ]
  positivity

theorem theta_lt_one (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    theta A N Q < 1 := by
  apply sub_pos.mp
  rw [one_sub_theta_eq A N Q hA hN hQ]
  positivity

theorem theta_div_one_sub (A N Q : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    theta A N Q/(1-theta A N Q) = A*Q/(N*(A+N+Q)) := by
  have hS : 0 < A+N := by positivity
  have hQN : 0 < Q+N := by positivity
  have hW : 0 < A+N+Q := by positivity
  rw [one_sub_theta_eq A N Q hA hN hQ, theta_eq A N Q hA hN hQ]
  field_simp [hS.ne', hQN.ne', hN.ne', hW.ne']

/-- The exact substitution into the generalized intermediate comparison,
with W=A+N+Q and ℓ=8A. -/
theorem intermediate_slack_eq (A N Q : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    (1-theta A N Q)*(A+N+Q-32*A) -
      4*(N/(8*A))*((8*A)*(1-theta A N Q)^2+(A+N+Q)*theta A N Q) =
      N*(A+N+Q)/(2*(A+N)^2*(Q+N)^2)*F A N Q := by
  have hS : 0 < A+N := by positivity
  have hQN : 0 < Q+N := by positivity
  rw [theta_eq A N Q hA hN hQ]
  unfold F B
  field_simp [hA.ne', hS.ne', hQN.ne']
  ring

/-- Section 3's exact fixed-ℓ criterion, with no approximation of θ or W. -/
theorem intermediate_iff (A N Q : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    4*(N/(8*A))*((8*A)*(1-theta A N Q)^2+(A+N+Q)*theta A N Q) ≤
      (1-theta A N Q)*(A+N+Q-32*A) ↔ T A N ≤ Q := by
  have hPref : 0 < N*(A+N+Q)/(2*(A+N)^2*(Q+N)^2) := by positivity
  rw [← sub_nonneg, intermediate_slack_eq A N Q hA hN hQ]
  constructor
  · intro h
    apply (threshold_le_iff_F_nonneg A N Q hA hN hQ.le).mpr
    by_contra hn
    exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg hPref (lt_of_not_ge hn))
  · intro h
    exact mul_nonneg hPref.le ((threshold_le_iff_F_nonneg A N Q hA hN hQ.le).mp h)

/-- Normalization of the boundary polynomial by its positive leading
coefficient. -/
theorem F_div (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) :
    F A N Q / (A+N) = Q^2-(B A N/(A+N))*Q-2*N*(3*N+31*A) := by
  have hS : 0 < A+N := by positivity
  unfold F
  field_simp [hS.ne']

/-- A useful exact algebraic identity behind monotonicity of B/(A+N). -/
theorem normalized_B_difference (A₁ A₂ N : ℝ)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hN : 0 < N) :
    B A₂ N/(A₂+N)-B A₁ N/(A₁+N) =
      (A₂-A₁)*(62-8*N^2/((A₁+N)*(A₂+N))) := by
  have hS₁ : 0 < A₁+N := by positivity
  have hS₂ : 0 < A₂+N := by positivity
  unfold B
  field_simp [hS₁.ne', hS₂.ne']
  ring

/-- The normalized linear coefficient is strictly increasing in A for N>0. -/
theorem normalized_B_strictMono (A₁ A₂ N : ℝ)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hN : 0 < N) (hA : A₁ < A₂) :
    B A₁ N/(A₁+N) < B A₂ N/(A₂+N) := by
  have hS₁ : 0 < A₁+N := by positivity
  have hS₂ : 0 < A₂+N := by positivity
  have h₁ : N < A₁+N := by linarith
  have h₂ : N < A₂+N := by linarith
  have hprod : N^2 < (A₁+N)*(A₂+N) := by
    calc
      _ = N*N := by ring
      _ < (A₁+N)*N := mul_lt_mul_of_pos_right h₁ hN
      _ < _ := mul_lt_mul_of_pos_left h₂ hS₁
  have hrat : N^2/((A₁+N)*(A₂+N)) < 1 := by
    apply (div_lt_iff₀ (mul_pos hS₁ hS₂)).2
    simpa only [one_mul] using hprod
  have hcoef : 0 < 62-8*N^2/((A₁+N)*(A₂+N)) := by
    rw [show 8*N^2/((A₁+N)*(A₂+N)) = 8*(N^2/((A₁+N)*(A₂+N))) by ring]
    linarith
  apply sub_pos.mp
  rw [normalized_B_difference A₁ A₂ N hA₁ hA₂ hN]
  exact mul_pos (sub_pos.mpr hA) hcoef

/-- Strict monotonicity of the threshold in the first coordinate, for
every fixed positive N. This uses the signs of the normalized quadratics
at the root of the smaller one. -/
theorem threshold_strictMono (A₁ A₂ N : ℝ)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hN : 0 < N) (hA : A₁ < A₂) :
    T A₁ N < T A₂ N := by
  have hT : 0 < T A₁ N := T_pos A₁ N hA₁ hN
  have hb := normalized_B_strictMono A₁ A₂ N hA₁ hA₂ hN hA
  have hbT := mul_lt_mul_of_pos_right hb hT
  have hh : 2*N*(3*N+31*A₁) < 2*N*(3*N+31*A₂) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hroot :
      (T A₁ N)^2-(B A₁ N/(A₁+N))*T A₁ N-2*N*(3*N+31*A₁) = 0 := by
    rw [← F_div A₁ N (T A₁ N) hA₁ hN, F_T_zero A₁ N hA₁ hN, zero_div]
  have hneg : F A₂ N (T A₁ N)/(A₂+N) < 0 := by
    rw [F_div A₂ N (T A₁ N) hA₂ hN]
    linarith
  by_contra hle
  have hTle : T A₂ N ≤ T A₁ N := le_of_not_gt hle
  have hn := (threshold_le_iff_F_nonneg A₂ N (T A₁ N) hA₂ hN hT.le).mp hTle
  exact (not_lt_of_ge (div_nonneg hn (by positivity : 0 ≤ A₂+N))) hneg

theorem threshold_strictMonoOn (N : ℝ) (hN : 0 < N) :
    StrictMonoOn (fun A => T A N) (Set.Ioi 0) := by
  intro A₁ hA₁ A₂ hA₂ hlt
  exact threshold_strictMono A₁ A₂ N hA₁ hA₂ hN hlt

/-- Three exact polynomial evaluations from the note. -/
theorem F_60A (A N : ℝ) :
    F A N (60*A) = -2*(60*A^3+A^2*N+184*A*N^2+3*N^3) := by
  unfold F B
  ring

theorem F_6N (A N : ℝ) :
    F A N (6*N) = -2*A*N*(217*A+193*N) := by
  unfold F B
  ring

theorem F_simple (A N : ℝ) :
    F A N (62*A+6*N) = 16*A*N*(31*A+3*N) := by
  unfold F B
  ring

theorem threshold_gt_60A (A N : ℝ) (hA : 0 < A) (hN : 0 < N) :
    60*A < T A N := by
  have hn : F A N (60*A) < 0 := by
    rw [F_60A]
    exact mul_neg_of_neg_of_pos (by norm_num) (by positivity)
  by_contra h
  have hp := (threshold_le_iff_F_nonneg A N (60*A) hA hN (by positivity)).mp (le_of_not_gt h)
  exact (not_lt_of_ge hp) hn

theorem threshold_gt_6N (A N : ℝ) (hA : 0 < A) (hN : 0 < N) :
    6*N < T A N := by
  have hn : F A N (6*N) < 0 := by
    rw [F_6N]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (by norm_num) hA) hN) (by positivity)
  by_contra h
  have hp := (threshold_le_iff_F_nonneg A N (6*N) hA hN (by positivity)).mp (le_of_not_gt h)
  exact (not_lt_of_ge hp) hn

theorem threshold_lt_simple (A N : ℝ) (hA : 0 < A) (hN : 0 < N) :
    T A N < 62*A+6*N := by
  apply (threshold_lt_iff_F_pos A N (62*A+6*N) hA hN (by positivity)).mpr
  rw [F_simple]
  positivity

/-- Uniform sufficiency at every private-power contact follows from the
strict monotonicity and the endpoint condition. -/
theorem threshold_le_of_contact (P₁ P_V N Q : ℝ)
    (hPV : 0 ≤ P_V) (hP : P_V ≤ P₁) (hN : 0 < N)
    (hQ : T (1+P₁) N ≤ Q) :
    T (1+P_V) N ≤ Q := by
  have hA : 0 < 1+P_V := by linarith
  have hA' : 0 < 1+P₁ := by linarith
  exact ((threshold_strictMonoOn N hN).monotoneOn hA hA' (by linarith)).trans hQ

/-- The simple sufficient normalized line strictly exceeds the exact
threshold. -/
theorem sufficient_simple (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N)
    (hQ : 62*A+6*N ≤ Q) : T A N ≤ Q :=
  (threshold_lt_simple A N hA hN).le.trans hQ

/-- Conversion of the simple normalized threshold back to physical power. -/
theorem physical_simple_line_iff (a P₁ P₂ : ℝ) (ha : 0 < a) :
    6+56*a^2+62*a^2*P₁ ≤ P₂ ↔
      62*(1+P₁)+6*(1/a^2-1) ≤ P₂/a^2 := by
  have hsq : 0 < a^2 := by positivity
  rw [le_div_iff₀ hsq]
  have heq : (62*(1+P₁)+6*(1/a^2-1))*a^2 = 6+56*a^2+62*a^2*P₁ := by
    field_simp [ha.ne']
    ring
  rw [heq]

/-- The simple new line is strictly below the old full-region line
on the physical parameter range. -/
theorem physical_simple_line_lt_old (a P₁ : ℝ) (hP₁ : 0 ≤ P₁) :
    6+56*a^2+62*a^2*P₁ < 7+56*a^2+63*a^2*P₁ := by
  nlinarith [mul_nonneg (sq_nonneg a) hP₁]

/-- Equivalent names for the numerical bounds, used by the improved
contact theorem. -/
theorem sixty_lt_T (A N : ℝ) (hA : 0 < A) (hN : 0 < N) : 60*A < T A N :=
  threshold_gt_60A A N hA hN

theorem six_lt_T (A N : ℝ) (hA : 0 < A) (hN : 0 < N) : 6*N < T A N :=
  threshold_gt_6N A N hA hN

theorem T_lt_line (A N : ℝ) (hA : 0 < A) (hN : 0 < N) : T A N < 62*A+6*N :=
  threshold_lt_simple A N hA hN

theorem T_strictMono_A (A₁ A₂ N : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hN : 0 < N) (hA : A₁ < A₂) : T A₁ N < T A₂ N :=
  threshold_strictMono A₁ A₂ N hA₁ hA₂ hN hA

theorem T_mono_A (A₁ A₂ N : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hN : 0 < N) (hA : A₁ ≤ A₂) : T A₁ N ≤ T A₂ N :=
  (threshold_strictMonoOn N hN).monotoneOn hA₁ hA₂ hA

end GaussianZ.V11.ExactBoundary
