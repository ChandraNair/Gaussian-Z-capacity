import GaussianZ.FiniteDMCPacking

/-!
# Common finite books for mixture superposition channels

This file proves the finite random-coding step for two layers sharing a pair of
books. The decoder uses the effective channel obtained by averaging the other
layer, while the operational error uses the actually selected pair of
codewords. No selected codeword is assigned the drawing distribution.
-/

namespace GaussianZ.FiniteDMC

open scoped BigOperators ENNReal NNReal
open MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

universe u s w

/-- Channel obtained by averaging an independent context input. -/
noncomputable def mixtureChannel {A : Type u} {S : Type s} {B : Type w}
    [Fintype A] [Fintype S] [Fintype B]
    (Q : PMF S) (K : A → S → PMF B) : A → PMF B :=
  fun a ↦ Q.bind (K a)

lemma mixtureChannel_apply {A : Type u} {S : Type s} {B : Type w}
    [Fintype A] [Fintype S] [Fintype B]
    (Q : PMF S) (K : A → S → PMF B) (a : A) (y : B) :
    mixtureChannel Q K a y = ∑ t, Q t * K a t y := by
  simp only [mixtureChannel, PMF.bind_apply, tsum_fintype]

/-- Error for fixed target/context messages of two deterministic books. -/
noncomputable def mixedMessageThresholdError {A : Type u} {S : Type s} {B : Type w}
    {M N : ℕ} [NeZero M] [Fintype A] [Fintype S] [Fintype B]
    (P : PMF A) (Q : PMF S) (K : A → S → PMF B) (r : ℝ≥0)
    (c : Fin M → A) (d : Fin N → S) (m : Fin M) (k : Fin N) : ℝ≥0∞ :=
  ∑ y, K (c m) (d k) y *
    if thresholdDecoder c (mixtureChannel Q K)
        (outputPMF P (mixtureChannel Q K)) r y ≠ m then 1 else 0

/-- Uniform target/context message error of one pair of deterministic books. -/
noncomputable def mixedAverageThresholdError {A : Type u} {S : Type s} {B : Type w}
    {M N : ℕ} [NeZero M] [NeZero N] [Fintype A] [Fintype S] [Fintype B]
    (P : PMF A) (Q : PMF S) (K : A → S → PMF B) (r : ℝ≥0)
    (c : Fin M → A) (d : Fin N → S) : ℝ≥0∞ :=
  (M : ℝ≥0∞)⁻¹ * ∑ m, (N : ℝ≥0∞)⁻¹ * ∑ k,
    mixedMessageThresholdError P Q K r c d m k

/-- Average error over the actual independent finite book product law. -/
noncomputable def mixedEnsembleThresholdError {A : Type u} {S : Type s} {B : Type w}
    {M N : ℕ} [NeZero M] [NeZero N] [Fintype A] [Fintype S] [Fintype B]
    (P : PMF A) (Q : PMF S) (K : A → S → PMF B) (r : ℝ≥0) : ℝ≥0∞ :=
  ∑ c, piPMF (fun _ : Fin M ↦ P) c *
    ∑ d, piPMF (fun _ : Fin N ↦ Q) d * mixedAverageThresholdError P Q K r c d

/-- Summing a context channel against its drawing law gives the effective
channel, with no change to the function of the target input and output. -/
lemma sum_mixtureChannel {A : Type u} {S : Type s} {B : Type w}
    [Fintype A] [Fintype S] [Fintype B]
    (Q : PMF S) (K : A → S → PMF B) (a : A) (g : B → ℝ≥0∞) :
    (∑ t, Q t * ∑ y, K a t y * g y) =
      ∑ y, mixtureChannel Q K a y * g y := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [mixtureChannel_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  ac_rfl

/-- Average the independently drawn context book and retain an arbitrary
function of target input and output. -/
lemma sum_contextBook_mixtureChannel {A : Type u} {S : Type s} {B : Type w}
    {N : ℕ} [Fintype A] [Fintype S] [Fintype B]
    (Q : PMF S) (K : A → S → PMF B) (k : Fin N)
    (a : A) (g : A → B → ℝ≥0∞) :
    (∑ d, piPMF (fun _ : Fin N ↦ Q) d * ∑ y, K a (d k) y * g a y) =
      ∑ y, mixtureChannel Q K a y * g a y := by
  classical
  rw [piPMF_sum_eval (fun _ : Fin N ↦ Q) k
    (fun t ↦ ∑ y, K a t y * g a y)]
  exact sum_mixtureChannel Q K a (g a)

/-- The true sent-pair threshold probability in the two-book ensemble is the
true threshold probability for the effective DMC. -/
lemma mixed_trueThresholdMass {A : Type u} {S : Type s} {B : Type w}
    {M N : ℕ} [NeZero M] [Fintype A] [Fintype S] [Fintype B]
    (P : PMF A) (Q : PMF S) (K : A → S → PMF B) (r : ℝ≥0)
    (m : Fin M) (k : Fin N) :
    (∑ c, piPMF (fun _ : Fin M ↦ P) c *
      ∑ d, piPMF (fun _ : Fin N ↦ Q) d * ∑ y, K (c m) (d k) y *
        if ¬ (r : ℝ≥0∞) * outputPMF P (mixtureChannel Q K) y ≤
          mixtureChannel Q K (c m) y then 1 else 0) =
      trueThresholdMass P (mixtureChannel Q K) r := by
  classical
  calc
    _ = ∑ c, piPMF (fun _ : Fin M ↦ P) c * ∑ y, mixtureChannel Q K (c m) y *
        if ¬ (r : ℝ≥0∞) * outputPMF P (mixtureChannel Q K) y ≤
          mixtureChannel Q K (c m) y then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      exact congrArg (fun z ↦ piPMF (fun _ : Fin M ↦ P) c * z)
        (sum_contextBook_mixtureChannel Q K k (c m) (fun a y ↦
          if ¬ (r : ℝ≥0∞) * outputPMF P (mixtureChannel Q K) y ≤
            mixtureChannel Q K a y then 1 else 0))
    _ = _ := ensemble_trueThresholdMass P (mixtureChannel Q K) r m

/-- A wrong target codeword remains independent of the sent pair after the
context book has been averaged. -/
lemma mixed_wrongThresholdMass {A : Type u} {S : Type s} {B : Type w}
    {M N : ℕ} [NeZero M] [Fintype A] [Fintype S] [Fintype B]
    (P : PMF A) (Q : PMF S) (K : A → S → PMF B) (r : ℝ≥0)
    (m j : Fin M) (hmj : m ≠ j) (k : Fin N) :
    (∑ c, piPMF (fun _ : Fin M ↦ P) c *
      ∑ d, piPMF (fun _ : Fin N ↦ Q) d * ∑ y, K (c m) (d k) y *
        if (r : ℝ≥0∞) * outputPMF P (mixtureChannel Q K) y ≤
          mixtureChannel Q K (c j) y then 1 else 0) =
      wrongThresholdMass P (mixtureChannel Q K) r := by
  classical
  calc
    _ = ∑ c, piPMF (fun _ : Fin M ↦ P) c * ∑ y, mixtureChannel Q K (c m) y *
        if (r : ℝ≥0∞) * outputPMF P (mixtureChannel Q K) y ≤
          mixtureChannel Q K (c j) y then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      exact congrArg (fun z ↦ piPMF (fun _ : Fin M ↦ P) c * z)
        (sum_contextBook_mixtureChannel Q K k (c m) (fun _ y ↦
          if (r : ℝ≥0∞) * outputPMF P (mixtureChannel Q K) y ≤
            mixtureChannel Q K (c j) y then 1 else 0))
    _ = _ := ensemble_wrongThresholdMass P (mixtureChannel Q K) r m j hmj

/-- Fixed target/context messages: the actual mixed-channel error has the
ordinary information-density packing bound for the effective DMC. -/
lemma ensemble_mixedMessageThresholdError_le {A : Type u} {S : Type s} {B : Type w}
    {M N : ℕ} [NeZero M] [Fintype A] [Fintype S] [Fintype B]
    (P : PMF A) (Q : PMF S) (K : A → S → PMF B) (r : ℝ≥0)
    (m : Fin M) (k : Fin N) :
    (∑ c, piPMF (fun _ : Fin M ↦ P) c *
      ∑ d, piPMF (fun _ : Fin N ↦ Q) d *
        mixedMessageThresholdError P Q K r c d m k) ≤
      trueThresholdMass P (mixtureChannel Q K) r +
        ∑ _j ∈ Finset.univ.erase m, wrongThresholdMass P (mixtureChannel Q K) r := by
  classical
  unfold mixedMessageThresholdError
  calc
    _ ≤ ∑ c, piPMF (fun _ : Fin M ↦ P) c *
        ∑ d, piPMF (fun _ : Fin N ↦ Q) d * ∑ y,
          (K (c m) (d k) y *
            (if ¬ (r : ℝ≥0∞) * outputPMF P (mixtureChannel Q K) y ≤
              mixtureChannel Q K (c m) y then 1 else 0) +
            ∑ j ∈ Finset.univ.erase m, K (c m) (d k) y *
              if (r : ℝ≥0∞) * outputPMF P (mixtureChannel Q K) y ≤
                mixtureChannel Q K (c j) y then 1 else 0) := by
      apply Finset.sum_le_sum
      intro c _
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro d _
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro y _
      calc
        K (c m) (d k) y *
            (if thresholdDecoder c (mixtureChannel Q K)
              (outputPMF P (mixtureChannel Q K)) r y ≠ m then 1 else 0) ≤
            K (c m) (d k) y *
            ((if ¬ (r : ℝ≥0∞) * outputPMF P (mixtureChannel Q K) y ≤
              mixtureChannel Q K (c m) y then 1 else 0) +
              ∑ j ∈ Finset.univ.erase m,
                if (r : ℝ≥0∞) * outputPMF P (mixtureChannel Q K) y ≤
                  mixtureChannel Q K (c j) y then 1 else 0) :=
          mul_le_mul_right
            (threshold_failure_indicator_le c (mixtureChannel Q K)
              (outputPMF P (mixtureChannel Q K)) r y m) _
        _ = _ := by rw [mul_add, Finset.mul_sum]
    _ = (∑ c, piPMF (fun _ : Fin M ↦ P) c *
          ∑ d, piPMF (fun _ : Fin N ↦ Q) d * ∑ y, K (c m) (d k) y *
            if ¬ (r : ℝ≥0∞) * outputPMF P (mixtureChannel Q K) y ≤
              mixtureChannel Q K (c m) y then 1 else 0) +
        ∑ c, piPMF (fun _ : Fin M ↦ P) c *
          ∑ d, piPMF (fun _ : Fin N ↦ Q) d * ∑ y, ∑ j ∈ Finset.univ.erase m,
            K (c m) (d k) y *
              if (r : ℝ≥0∞) * outputPMF P (mixtureChannel Q K) y ≤
                mixtureChannel Q K (c j) y then 1 else 0 := by
      simp only [Finset.sum_add_distrib, mul_add]
    _ = (∑ c, piPMF (fun _ : Fin M ↦ P) c *
          ∑ d, piPMF (fun _ : Fin N ↦ Q) d * ∑ y, K (c m) (d k) y *
            if ¬ (r : ℝ≥0∞) * outputPMF P (mixtureChannel Q K) y ≤
              mixtureChannel Q K (c m) y then 1 else 0) +
        ∑ c, piPMF (fun _ : Fin M ↦ P) c *
          ∑ d, piPMF (fun _ : Fin N ↦ Q) d * ∑ j ∈ Finset.univ.erase m, ∑ y,
            K (c m) (d k) y *
              if (r : ℝ≥0∞) * outputPMF P (mixtureChannel Q K) y ≤
                mixtureChannel Q K (c j) y then 1 else 0 := by
      apply congrArg₂ (· + ·) rfl
      apply Finset.sum_congr rfl
      intro c _
      apply congrArg (fun z ↦ piPMF (fun _ : Fin M ↦ P) c * z)
      apply Finset.sum_congr rfl
      intro d _
      apply congrArg (fun z ↦ piPMF (fun _ : Fin N ↦ Q) d * z)
      exact Finset.sum_comm
    _ = (∑ c, piPMF (fun _ : Fin M ↦ P) c *
          ∑ d, piPMF (fun _ : Fin N ↦ Q) d * ∑ y, K (c m) (d k) y *
            if ¬ (r : ℝ≥0∞) * outputPMF P (mixtureChannel Q K) y ≤
              mixtureChannel Q K (c m) y then 1 else 0) +
        ∑ j ∈ Finset.univ.erase m, ∑ c, piPMF (fun _ : Fin M ↦ P) c *
          ∑ d, piPMF (fun _ : Fin N ↦ Q) d * ∑ y, K (c m) (d k) y *
            if (r : ℝ≥0∞) * outputPMF P (mixtureChannel Q K) y ≤
              mixtureChannel Q K (c j) y then 1 else 0 := by
      apply congrArg (fun z ↦
        (∑ c, piPMF (fun _ : Fin M ↦ P) c *
          ∑ d, piPMF (fun _ : Fin N ↦ Q) d * ∑ y, K (c m) (d k) y *
            if ¬ (r : ℝ≥0∞) * outputPMF P (mixtureChannel Q K) y ≤
              mixtureChannel Q K (c m) y then 1 else 0) + z)
      calc
        _ = ∑ c, ∑ j ∈ Finset.univ.erase m, piPMF (fun _ : Fin M ↦ P) c *
            ∑ d, piPMF (fun _ : Fin N ↦ Q) d * ∑ y, K (c m) (d k) y *
              if (r : ℝ≥0∞) * outputPMF P (mixtureChannel Q K) y ≤
                mixtureChannel Q K (c j) y then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro c _
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = trueThresholdMass P (mixtureChannel Q K) r +
        ∑ _j ∈ Finset.univ.erase m, wrongThresholdMass P (mixtureChannel Q K) r := by
      apply congrArg₂ (· + ·) (mixed_trueThresholdMass P Q K r m k)
      apply Finset.sum_congr rfl
      intro j hj
      exact mixed_wrongThresholdMass P Q K r m j
        (Ne.symm (Finset.mem_erase.mp hj).1) k

/-- A mechanical finite-sum exchange used to put the two uniform message
averages outside the two independent book averages. -/
lemma finite_sum_comm_four {ι κ μ ν α : Type*}
    [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [AddCommMonoid α]
    (f : ι → κ → μ → ν → α) :
    (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) =
      ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  classical
  calc
    _ = ∑ i, ∑ a, ∑ j, ∑ b, f i j a b := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, ∑ j, f i j a b := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, f i j a b := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm

/-- The full finite average over two independent books and two independent
uniform messages has the effective-DMC packing bound. -/
lemma mixedEnsembleThresholdError_le {A : Type u} {S : Type s} {B : Type w}
    {M N : ℕ} [NeZero M] [NeZero N] [Fintype A] [Fintype S] [Fintype B]
    (P : PMF A) (Q : PMF S) (K : A → S → PMF B) (r : ℝ≥0) :
    mixedEnsembleThresholdError (M := M) (N := N) P Q K r ≤
      trueThresholdMass P (mixtureChannel Q K) r +
        ((M - 1 : ℕ) : ℝ≥0∞) * wrongThresholdMass P (mixtureChannel Q K) r := by
  classical
  have hcomp (m : Fin M) :
      (∑ _j ∈ Finset.univ.erase m, wrongThresholdMass P (mixtureChannel Q K) r) =
        ((M - 1 : ℕ) : ℝ≥0∞) * wrongThresholdMass P (mixtureChannel Q K) r := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hMt : (M : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top M
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNt : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
  let T := trueThresholdMass P (mixtureChannel Q K) r +
    ((M - 1 : ℕ) : ℝ≥0∞) * wrongThresholdMass P (mixtureChannel Q K) r
  calc
    mixedEnsembleThresholdError (M := M) (N := N) P Q K r =
        (M : ℝ≥0∞)⁻¹ * ∑ m, (N : ℝ≥0∞)⁻¹ * ∑ k,
          ∑ c, piPMF (fun _ : Fin M ↦ P) c *
            ∑ d, piPMF (fun _ : Fin N ↦ Q) d *
              mixedMessageThresholdError P Q K r c d m k := by
      unfold mixedEnsembleThresholdError mixedAverageThresholdError
      simp_rw [Finset.mul_sum]
      calc
        _ = ∑ m, ∑ k, ∑ c, ∑ d,
            piPMF (fun _ : Fin M ↦ P) c *
              (piPMF (fun _ : Fin N ↦ Q) d *
                ((M : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞)⁻¹ *
                  mixedMessageThresholdError P Q K r c d m k))) :=
          finite_sum_comm_four _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro m _
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro c _
          apply Finset.sum_congr rfl
          intro d _
          ac_rfl
    _ ≤ (M : ℝ≥0∞)⁻¹ * ∑ m, (N : ℝ≥0∞)⁻¹ * ∑ _k : Fin N, T := by
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro m _
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro k _
      exact (ensemble_mixedMessageThresholdError_le P Q K r m k).trans_eq
        (congrArg (fun z ↦ trueThresholdMass P (mixtureChannel Q K) r + z) (hcomp m))
    _ = T := by
      have hN : (N : ℝ≥0∞)⁻¹ * ∑ _k : Fin N, T = T := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, ENNReal.inv_mul_cancel hN0 hNt, one_mul]
      simp_rw [hN]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, ENNReal.inv_mul_cancel hM0 hMt, one_mul]

/-- Finite product-PMF summation in the two coordinates. -/
lemma sum_pairPMF_prod {C D : Type*} [Fintype C] [Fintype D]
    (p : PMF C) (q : PMF D) (f : C → D → ℝ≥0∞) :
    (∑ z : C × D, pairPMF p q z * f z.1 z.2) =
      ∑ c, p c * ∑ d, q d * f c d := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [pairPMF_apply, mul_assoc]

/-- The same product-PMF sum after swapping the coordinates. -/
lemma sum_pairPMF_prod_swap {C D : Type*} [Fintype C] [Fintype D]
    (p : PMF C) (q : PMF D) (f : D → C → ℝ≥0∞) :
    (∑ z : C × D, pairPMF p q z * f z.2 z.1) =
      ∑ d, q d * ∑ c, p c * f d c := by
  classical
  calc
    _ = ∑ c, p c * ∑ d, q d * f d c :=
      sum_pairPMF_prod p q (fun c d ↦ f d c)
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro c _
      ac_rfl

/-- Positive-threshold form of the two-book finite packing bound. -/
lemma mixedEnsembleThresholdError_le_inv {A : Type u} {S : Type s} {B : Type w}
    {M N : ℕ} [NeZero M] [NeZero N] [Fintype A] [Fintype S] [Fintype B]
    (P : PMF A) (Q : PMF S) (K : A → S → PMF B) {r : ℝ≥0} (hr : 0 < r) :
    mixedEnsembleThresholdError (M := M) (N := N) P Q K r ≤
      trueThresholdMass P (mixtureChannel Q K) r +
        ((M - 1 : ℕ) : ℝ≥0∞) * (r : ℝ≥0∞)⁻¹ := by
  refine (mixedEnsembleThresholdError_le P Q K r).trans ?_
  gcongr
  exact wrongThresholdMass_le P (mixtureChannel Q K) hr

/-- **Common-book selection for two superposition stages.** The first stage
uses the `c` book as its target and `d` as its context; the second stage uses
the same two books in the opposite roles. The selected messages remain finite,
and the bound concerns their actual mixed channel, not a continuous drawing
experiment substituted for a code. -/
lemma exists_common_codebooks_mixedAverageThresholdError_add_le
    {A : Type u} {S : Type s} {B₁ B₂ : Type w}
    {M N : ℕ} [NeZero M] [NeZero N]
    [Fintype A] [Fintype S] [Fintype B₁] [Fintype B₂] [Nonempty A] [Nonempty S]
    (P : PMF A) (Q : PMF S)
    (K₁ : A → S → PMF B₁) {r₁ : ℝ≥0} (hr₁ : 0 < r₁)
    (K₂ : S → A → PMF B₂) {r₂ : ℝ≥0} (hr₂ : 0 < r₂) :
    ∃ (c : Fin M → A) (d : Fin N → S),
      mixedAverageThresholdError P Q K₁ r₁ c d +
        mixedAverageThresholdError Q P K₂ r₂ d c ≤
      (trueThresholdMass P (mixtureChannel Q K₁) r₁ +
        ((M - 1 : ℕ) : ℝ≥0∞) * (r₁ : ℝ≥0∞)⁻¹) +
      (trueThresholdMass Q (mixtureChannel P K₂) r₂ +
        ((N - 1 : ℕ) : ℝ≥0∞) * (r₂ : ℝ≥0∞)⁻¹) := by
  classical
  let PC := piPMF (fun _ : Fin M ↦ P)
  let QD := piPMF (fun _ : Fin N ↦ Q)
  let E₁ : (Fin M → A) → (Fin N → S) → ℝ≥0∞ :=
    fun c d ↦ mixedAverageThresholdError P Q K₁ r₁ c d
  let E₂ : (Fin N → S) → (Fin M → A) → ℝ≥0∞ :=
    fun d c ↦ mixedAverageThresholdError Q P K₂ r₂ d c
  obtain ⟨⟨c, d⟩, hcd⟩ := exists_le_pmf_weighted_sum (pairPMF PC QD)
    (fun z ↦ E₁ z.1 z.2 + E₂ z.2 z.1)
  refine ⟨c, d, hcd.trans ?_⟩
  calc
    (∑ z, pairPMF PC QD z * (E₁ z.1 z.2 + E₂ z.2 z.1)) =
        mixedEnsembleThresholdError (M := M) (N := N) P Q K₁ r₁ +
          mixedEnsembleThresholdError (M := N) (N := M) Q P K₂ r₂ := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [sum_pairPMF_prod]
      have h₂ := sum_pairPMF_prod_swap PC QD E₂
      dsimp only [E₁, E₂, PC, QD] at h₂ ⊢
      rw [h₂]
      rfl
    _ ≤ _ := add_le_add (mixedEnsembleThresholdError_le_inv P Q K₁ hr₁)
      (mixedEnsembleThresholdError_le_inv Q P K₂ hr₂)

/-- Memoryless channel on a pair of separate target/context codewords. -/
noncomputable def pairChannelPMF {X : Type u} {S : Type s} {Y : Type w}
    [Fintype X] [Fintype S] [Fintype Y]
    (n : ℕ) (W : X × S → PMF Y) :
    (Fin n → X) → (Fin n → S) → PMF (Fin n → Y) :=
  fun x t ↦ channelPMF n W (fun i ↦ (x i, t i))

/-- Averaging a product context codeword law commutes with the memoryless
product channel. The effective block channel is therefore exactly the block
extension of the one-letter mixture channel. -/
lemma mixtureChannel_pairChannelPMF {X : Type u} {S : Type s} {Y : Type w}
    [Fintype X] [Fintype S] [Fintype Y]
    (n : ℕ) (q : PMF S) (W : X × S → PMF Y)
    (x : Fin n → X) (y : Fin n → Y) :
    mixtureChannel (codewordPMF n q) (pairChannelPMF n W) x y =
      channelPMF n (fun a ↦ q.bind (fun t ↦ W (a, t))) x y := by
  classical
  simp only [mixtureChannel_apply, pairChannelPMF, codewordPMF, channelPMF,
    piPMF_apply, PMF.bind_apply, tsum_fintype]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i t ↦ q t * W (x i, t) (y i))).symm

/-- Function-level form of the memoryless mixture identity. -/
lemma mixtureChannel_pairChannelPMF_eq {X : Type u} {S : Type s} {Y : Type w}
    [Fintype X] [Fintype S] [Fintype Y]
    (n : ℕ) (q : PMF S) (W : X × S → PMF Y) :
    mixtureChannel (codewordPMF n q) (pairChannelPMF n W) =
      channelPMF n (fun a ↦ q.bind (fun t ↦ W (a, t))) := by
  funext x
  ext y
  exact mixtureChannel_pairChannelPMF n q W x y

/-- Explicit finite-block superposition bound with an ordinary likelihood
threshold `r^n`. Its right side is exactly the finite-DMC interface used by
an information-density LLN proof. -/
lemma mixedEnsembleThresholdError_pairChannel_le_inv
    {X : Type u} {S : Type s} {Y : Type w}
    [Fintype X] [Fintype S] [Fintype Y]
    {M N : ℕ} [NeZero M] [NeZero N]
    (n : ℕ) (p : PMF X) (q : PMF S) (W : X × S → PMF Y)
    {r : ℝ≥0} (hr : 0 < r) :
    mixedEnsembleThresholdError (M := M) (N := N)
      (codewordPMF n p) (codewordPMF n q) (pairChannelPMF n W) (r ^ n) ≤
      trueThresholdMass (codewordPMF n p)
        (channelPMF n (fun a ↦ q.bind (fun t ↦ W (a, t)))) (r ^ n) +
      ((M - 1 : ℕ) : ℝ≥0∞) * ((r : ℝ≥0∞) ^ n)⁻¹ := by
  simpa only [mixtureChannel_pairChannelPMF_eq, ENNReal.coe_pow] using
    (mixedEnsembleThresholdError_le_inv (M := M) (N := N)
      (codewordPMF n p) (codewordPMF n q) (pairChannelPMF n W)
      (pow_pos hr n))

end
end GaussianZ.FiniteDMC

#print axioms GaussianZ.FiniteDMC.mixed_trueThresholdMass
#print axioms GaussianZ.FiniteDMC.mixed_wrongThresholdMass
#print axioms GaussianZ.FiniteDMC.ensemble_mixedMessageThresholdError_le
#print axioms GaussianZ.FiniteDMC.mixedEnsembleThresholdError_le
#print axioms GaussianZ.FiniteDMC.exists_common_codebooks_mixedAverageThresholdError_add_le
#print axioms GaussianZ.FiniteDMC.mixtureChannel_pairChannelPMF
#print axioms GaussianZ.FiniteDMC.mixtureChannel_pairChannelPMF_eq
#print axioms GaussianZ.FiniteDMC.mixedEnsembleThresholdError_pairChannel_le_inv
