import GaussianZ.CommonSuperposition

/-!
# One joint selection for the four superposition residual stages

The receiver-two cloud stage has two independent context books. This file
keeps both context indices in its finite error average and then minimizes the
sum of all four errors over one triple of books. It is a finite selection
component, not a capacity claim.
-/

namespace GaussianZ.FiniteDMC

open scoped BigOperators ENNReal NNReal
open MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

universe u s t w

/-- A channel with two independent context inputs. -/
noncomputable def pairContextChannel {A : Type u} {S : Type s} {U : Type t}
    {B : Type w} [Fintype A] [Fintype S] [Fintype U] [Fintype B]
    (K : A → S → U → PMF B) : A → S × U → PMF B :=
  fun a z ↦ K a z.1 z.2

/-- Fixed-message threshold error with both actual context codewords. The
likelihood comparisons use the exact independent product context law. -/
noncomputable def pairMixedMessageThresholdError
    {A : Type u} {S : Type s} {U : Type t} {B : Type w}
    {M N L : ℕ} [NeZero M]
    [Fintype A] [Fintype S] [Fintype U] [Fintype B]
    (P : PMF A) (Q : PMF S) (T : PMF U) (K : A → S → U → PMF B) (r : ℝ≥0)
    (c : Fin M → A) (d : Fin N → S) (e : Fin L → U)
    (m : Fin M) (k : Fin N) (l : Fin L) : ℝ≥0∞ :=
  ∑ y, K (c m) (d k) (e l) y *
    if thresholdDecoder c (mixtureChannel (pairPMF Q T) (pairContextChannel K))
        (outputPMF P (mixtureChannel (pairPMF Q T) (pairContextChannel K))) r y ≠ m
      then 1 else 0

/-- Uniform target message and independent uniform context messages. -/
noncomputable def pairMixedAverageThresholdError
    {A : Type u} {S : Type s} {U : Type t} {B : Type w}
    {M N L : ℕ} [NeZero M] [NeZero N] [NeZero L]
    [Fintype A] [Fintype S] [Fintype U] [Fintype B]
    (P : PMF A) (Q : PMF S) (T : PMF U) (K : A → S → U → PMF B) (r : ℝ≥0)
    (c : Fin M → A) (d : Fin N → S) (e : Fin L → U) : ℝ≥0∞ :=
  (M : ℝ≥0∞)⁻¹ * ∑ m, (N : ℝ≥0∞)⁻¹ * ∑ k, (L : ℝ≥0∞)⁻¹ * ∑ l,
    pairMixedMessageThresholdError P Q T K r c d e m k l

/-- The actual joint drawing law of all three independent finite books. -/
noncomputable def pairMixedEnsembleThresholdError
    {A : Type u} {S : Type s} {U : Type t} {B : Type w}
    {M N L : ℕ} [NeZero M] [NeZero N] [NeZero L]
    [Fintype A] [Fintype S] [Fintype U] [Fintype B]
    (P : PMF A) (Q : PMF S) (T : PMF U) (K : A → S → U → PMF B) (r : ℝ≥0) : ℝ≥0∞ :=
  ∑ c, piPMF (fun _ : Fin M ↦ P) c *
    ∑ d, piPMF (fun _ : Fin N ↦ Q) d *
      ∑ e, piPMF (fun _ : Fin L ↦ T) e *
        pairMixedAverageThresholdError P Q T K r c d e

/-- Marginalizing the two independent context books gives exactly the product
context channel used by the likelihood-threshold decoder. -/
lemma sum_twoContextBooks_mixtureChannel
    {A : Type u} {S : Type s} {U : Type t} {B : Type w}
    {N L : ℕ} [Fintype A] [Fintype S] [Fintype U] [Fintype B]
    (Q : PMF S) (T : PMF U) (K : A → S → U → PMF B) (k : Fin N) (l : Fin L)
    (a : A) (g : A → B → ℝ≥0∞) :
    (∑ d, piPMF (fun _ : Fin N ↦ Q) d *
      ∑ e, piPMF (fun _ : Fin L ↦ T) e * ∑ y, K a (d k) (e l) y * g a y) =
      ∑ y, mixtureChannel (pairPMF Q T) (pairContextChannel K) a y * g a y := by
  classical
  calc
    _ = ∑ x, Q x * ∑ z, T z * ∑ y, K a x z y * g a y := by
      rw [piPMF_sum_eval (fun _ : Fin N ↦ Q) k
        (fun x ↦ ∑ e, piPMF (fun _ : Fin L ↦ T) e * ∑ y, K a x (e l) y * g a y)]
      apply Finset.sum_congr rfl
      intro x _
      exact congrArg (fun z ↦ Q x * z) (piPMF_sum_eval (fun _ : Fin L ↦ T) l
        (fun z ↦ ∑ y, K a x z y * g a y))
    _ = ∑ xz, pairPMF Q T xz * ∑ y, K a xz.1 xz.2 y * g a y :=
      (sum_pairPMF_prod Q T (fun x z ↦ ∑ y, K a x z y * g a y)).symm
    _ = _ := sum_mixtureChannel (pairPMF Q T) (pairContextChannel K) a (g a)

/-- The true sent-pair threshold probability after averaging both contexts. -/
lemma pairMixed_trueThresholdMass
    {A : Type u} {S : Type s} {U : Type t} {B : Type w}
    {M N L : ℕ} [NeZero M] [Fintype A] [Fintype S] [Fintype U] [Fintype B]
    (P : PMF A) (Q : PMF S) (T : PMF U) (K : A → S → U → PMF B) (r : ℝ≥0)
    (m : Fin M) (k : Fin N) (l : Fin L) :
    (∑ c, piPMF (fun _ : Fin M ↦ P) c *
      ∑ d, piPMF (fun _ : Fin N ↦ Q) d *
        ∑ e, piPMF (fun _ : Fin L ↦ T) e * ∑ y, K (c m) (d k) (e l) y *
          if ¬ (r : ℝ≥0∞) * outputPMF P
              (mixtureChannel (pairPMF Q T) (pairContextChannel K)) y ≤
            mixtureChannel (pairPMF Q T) (pairContextChannel K) (c m) y
          then 1 else 0) =
      trueThresholdMass P (mixtureChannel (pairPMF Q T) (pairContextChannel K)) r := by
  classical
  calc
    _ = ∑ c, piPMF (fun _ : Fin M ↦ P) c *
        ∑ y, mixtureChannel (pairPMF Q T) (pairContextChannel K) (c m) y *
          if ¬ (r : ℝ≥0∞) * outputPMF P
              (mixtureChannel (pairPMF Q T) (pairContextChannel K)) y ≤
            mixtureChannel (pairPMF Q T) (pairContextChannel K) (c m) y
          then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      exact congrArg (fun z ↦ piPMF (fun _ : Fin M ↦ P) c * z)
        (sum_twoContextBooks_mixtureChannel Q T K k l (c m) (fun a y ↦
          if ¬ (r : ℝ≥0∞) * outputPMF P
              (mixtureChannel (pairPMF Q T) (pairContextChannel K)) y ≤
            mixtureChannel (pairPMF Q T) (pairContextChannel K) a y
          then 1 else 0))
    _ = _ := ensemble_trueThresholdMass P
      (mixtureChannel (pairPMF Q T) (pairContextChannel K)) r m

/-- A wrong target codeword remains independent after both contexts are
marginalized. -/
lemma pairMixed_wrongThresholdMass
    {A : Type u} {S : Type s} {U : Type t} {B : Type w}
    {M N L : ℕ} [NeZero M] [Fintype A] [Fintype S] [Fintype U] [Fintype B]
    (P : PMF A) (Q : PMF S) (T : PMF U) (K : A → S → U → PMF B) (r : ℝ≥0)
    (m j : Fin M) (hmj : m ≠ j) (k : Fin N) (l : Fin L) :
    (∑ c, piPMF (fun _ : Fin M ↦ P) c *
      ∑ d, piPMF (fun _ : Fin N ↦ Q) d *
        ∑ e, piPMF (fun _ : Fin L ↦ T) e * ∑ y, K (c m) (d k) (e l) y *
          if (r : ℝ≥0∞) * outputPMF P
              (mixtureChannel (pairPMF Q T) (pairContextChannel K)) y ≤
            mixtureChannel (pairPMF Q T) (pairContextChannel K) (c j) y
          then 1 else 0) =
      wrongThresholdMass P (mixtureChannel (pairPMF Q T) (pairContextChannel K)) r := by
  classical
  calc
    _ = ∑ c, piPMF (fun _ : Fin M ↦ P) c *
        ∑ y, mixtureChannel (pairPMF Q T) (pairContextChannel K) (c m) y *
          if (r : ℝ≥0∞) * outputPMF P
              (mixtureChannel (pairPMF Q T) (pairContextChannel K)) y ≤
            mixtureChannel (pairPMF Q T) (pairContextChannel K) (c j) y
          then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      exact congrArg (fun z ↦ piPMF (fun _ : Fin M ↦ P) c * z)
        (sum_twoContextBooks_mixtureChannel Q T K k l (c m) (fun _ y ↦
          if (r : ℝ≥0∞) * outputPMF P
              (mixtureChannel (pairPMF Q T) (pairContextChannel K)) y ≤
            mixtureChannel (pairPMF Q T) (pairContextChannel K) (c j) y
          then 1 else 0))
    _ = _ := ensemble_wrongThresholdMass P
      (mixtureChannel (pairPMF Q T) (pairContextChannel K)) r m j hmj

/-- Move the third of four finite sums to the outside. -/
lemma finite_sum_comm_third_first {ι κ μ ν α : Type*}
    [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [AddCommMonoid α]
    (f : ι → κ → μ → ν → α) :
    (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) =
      ∑ a, ∑ i, ∑ j, ∑ b, f i j a b := by
  classical
  calc
    _ = ∑ i, ∑ a, ∑ j, ∑ b, f i j a b := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Move a restricted third finite sum to the outside. -/
lemma finite_sum_comm_third_first_mem {ι κ μ ν α : Type*}
    [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [AddCommMonoid α]
    (s : Finset μ) (f : ι → κ → μ → ν → α) :
    (∑ i, ∑ j, ∑ a ∈ s, ∑ b, f i j a b) =
      ∑ a ∈ s, ∑ i, ∑ j, ∑ b, f i j a b := by
  classical
  calc
    _ = ∑ i, ∑ a ∈ s, ∑ j, ∑ b, f i j a b := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Fixed target and two context messages: the ordinary threshold packing bound
for the exact product-context effective channel. -/
lemma ensemble_pairMixedMessageThresholdError_le
    {A : Type u} {S : Type s} {U : Type t} {B : Type w}
    {M N L : ℕ} [NeZero M] [Fintype A] [Fintype S] [Fintype U] [Fintype B]
    (P : PMF A) (Q : PMF S) (T : PMF U) (K : A → S → U → PMF B) (r : ℝ≥0)
    (m : Fin M) (k : Fin N) (l : Fin L) :
    (∑ c, piPMF (fun _ : Fin M ↦ P) c *
      ∑ d, piPMF (fun _ : Fin N ↦ Q) d *
        ∑ e, piPMF (fun _ : Fin L ↦ T) e *
          pairMixedMessageThresholdError P Q T K r c d e m k l) ≤
      trueThresholdMass P (mixtureChannel (pairPMF Q T) (pairContextChannel K)) r +
        ∑ _j ∈ Finset.univ.erase m, wrongThresholdMass P
          (mixtureChannel (pairPMF Q T) (pairContextChannel K)) r := by
  classical
  unfold pairMixedMessageThresholdError
  calc
    _ ≤ ∑ c, piPMF (fun _ : Fin M ↦ P) c *
        ∑ d, piPMF (fun _ : Fin N ↦ Q) d *
          ∑ e, piPMF (fun _ : Fin L ↦ T) e * ∑ y,
            (K (c m) (d k) (e l) y *
              (if ¬ (r : ℝ≥0∞) * outputPMF P
                  (mixtureChannel (pairPMF Q T) (pairContextChannel K)) y ≤
                mixtureChannel (pairPMF Q T) (pairContextChannel K) (c m) y
                then 1 else 0) +
              ∑ j ∈ Finset.univ.erase m, K (c m) (d k) (e l) y *
                if (r : ℝ≥0∞) * outputPMF P
                    (mixtureChannel (pairPMF Q T) (pairContextChannel K)) y ≤
                  mixtureChannel (pairPMF Q T) (pairContextChannel K) (c j) y
                then 1 else 0) := by
      apply Finset.sum_le_sum
      intro c _
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro d _
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro e _
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro y _
      calc
        K (c m) (d k) (e l) y *
            (if thresholdDecoder c (mixtureChannel (pairPMF Q T) (pairContextChannel K))
              (outputPMF P (mixtureChannel (pairPMF Q T) (pairContextChannel K))) r y ≠ m
              then 1 else 0) ≤
            K (c m) (d k) (e l) y *
            ((if ¬ (r : ℝ≥0∞) * outputPMF P
                (mixtureChannel (pairPMF Q T) (pairContextChannel K)) y ≤
              mixtureChannel (pairPMF Q T) (pairContextChannel K) (c m) y
              then 1 else 0) +
              ∑ j ∈ Finset.univ.erase m,
                if (r : ℝ≥0∞) * outputPMF P
                    (mixtureChannel (pairPMF Q T) (pairContextChannel K)) y ≤
                  mixtureChannel (pairPMF Q T) (pairContextChannel K) (c j) y
                then 1 else 0) :=
          mul_le_mul_right
            (threshold_failure_indicator_le c
              (mixtureChannel (pairPMF Q T) (pairContextChannel K))
              (outputPMF P (mixtureChannel (pairPMF Q T) (pairContextChannel K))) r y m) _
        _ = _ := by rw [mul_add, Finset.mul_sum]
    _ = (∑ c, piPMF (fun _ : Fin M ↦ P) c *
          ∑ d, piPMF (fun _ : Fin N ↦ Q) d *
            ∑ e, piPMF (fun _ : Fin L ↦ T) e * ∑ y, K (c m) (d k) (e l) y *
              if ¬ (r : ℝ≥0∞) * outputPMF P
                  (mixtureChannel (pairPMF Q T) (pairContextChannel K)) y ≤
                mixtureChannel (pairPMF Q T) (pairContextChannel K) (c m) y
              then 1 else 0) +
        ∑ c, piPMF (fun _ : Fin M ↦ P) c *
          ∑ d, piPMF (fun _ : Fin N ↦ Q) d *
            ∑ e, piPMF (fun _ : Fin L ↦ T) e * ∑ y, ∑ j ∈ Finset.univ.erase m,
              K (c m) (d k) (e l) y *
                if (r : ℝ≥0∞) * outputPMF P
                    (mixtureChannel (pairPMF Q T) (pairContextChannel K)) y ≤
                  mixtureChannel (pairPMF Q T) (pairContextChannel K) (c j) y
                then 1 else 0 := by
      simp only [Finset.sum_add_distrib, mul_add]
    _ = (∑ c, piPMF (fun _ : Fin M ↦ P) c *
          ∑ d, piPMF (fun _ : Fin N ↦ Q) d *
            ∑ e, piPMF (fun _ : Fin L ↦ T) e * ∑ y, K (c m) (d k) (e l) y *
              if ¬ (r : ℝ≥0∞) * outputPMF P
                  (mixtureChannel (pairPMF Q T) (pairContextChannel K)) y ≤
                mixtureChannel (pairPMF Q T) (pairContextChannel K) (c m) y
              then 1 else 0) +
        ∑ c, piPMF (fun _ : Fin M ↦ P) c *
          ∑ d, piPMF (fun _ : Fin N ↦ Q) d *
            ∑ e, piPMF (fun _ : Fin L ↦ T) e * ∑ j ∈ Finset.univ.erase m, ∑ y,
              K (c m) (d k) (e l) y *
                if (r : ℝ≥0∞) * outputPMF P
                    (mixtureChannel (pairPMF Q T) (pairContextChannel K)) y ≤
                  mixtureChannel (pairPMF Q T) (pairContextChannel K) (c j) y
                then 1 else 0 := by
      apply congrArg₂ (· + ·) rfl
      apply Finset.sum_congr rfl
      intro c _
      apply congrArg (fun z ↦ piPMF (fun _ : Fin M ↦ P) c * z)
      apply Finset.sum_congr rfl
      intro d _
      apply congrArg (fun z ↦ piPMF (fun _ : Fin N ↦ Q) d * z)
      apply Finset.sum_congr rfl
      intro e _
      apply congrArg (fun z ↦ piPMF (fun _ : Fin L ↦ T) e * z)
      exact Finset.sum_comm
    _ = (∑ c, piPMF (fun _ : Fin M ↦ P) c *
          ∑ d, piPMF (fun _ : Fin N ↦ Q) d *
            ∑ e, piPMF (fun _ : Fin L ↦ T) e * ∑ y, K (c m) (d k) (e l) y *
              if ¬ (r : ℝ≥0∞) * outputPMF P
                  (mixtureChannel (pairPMF Q T) (pairContextChannel K)) y ≤
                mixtureChannel (pairPMF Q T) (pairContextChannel K) (c m) y
              then 1 else 0) +
        ∑ j ∈ Finset.univ.erase m, ∑ c, piPMF (fun _ : Fin M ↦ P) c *
          ∑ d, piPMF (fun _ : Fin N ↦ Q) d *
            ∑ e, piPMF (fun _ : Fin L ↦ T) e * ∑ y, K (c m) (d k) (e l) y *
              if (r : ℝ≥0∞) * outputPMF P
                  (mixtureChannel (pairPMF Q T) (pairContextChannel K)) y ≤
                mixtureChannel (pairPMF Q T) (pairContextChannel K) (c j) y
              then 1 else 0 := by
      apply congrArg (fun z ↦
        (∑ c, piPMF (fun _ : Fin M ↦ P) c *
          ∑ d, piPMF (fun _ : Fin N ↦ Q) d *
            ∑ e, piPMF (fun _ : Fin L ↦ T) e * ∑ y, K (c m) (d k) (e l) y *
              if ¬ (r : ℝ≥0∞) * outputPMF P
                  (mixtureChannel (pairPMF Q T) (pairContextChannel K)) y ≤
                mixtureChannel (pairPMF Q T) (pairContextChannel K) (c m) y
              then 1 else 0) + z)
      calc
        _ = ∑ c, ∑ j ∈ Finset.univ.erase m, piPMF (fun _ : Fin M ↦ P) c *
            ∑ d, piPMF (fun _ : Fin N ↦ Q) d *
              ∑ e, piPMF (fun _ : Fin L ↦ T) e * ∑ y, K (c m) (d k) (e l) y *
                if (r : ℝ≥0∞) * outputPMF P
                    (mixtureChannel (pairPMF Q T) (pairContextChannel K)) y ≤
                  mixtureChannel (pairPMF Q T) (pairContextChannel K) (c j) y
                then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro c _
          simp_rw [Finset.mul_sum]
          apply finite_sum_comm_third_first_mem (Finset.univ.erase m)
        _ = _ := Finset.sum_comm
    _ = trueThresholdMass P (mixtureChannel (pairPMF Q T) (pairContextChannel K)) r +
        ∑ _j ∈ Finset.univ.erase m, wrongThresholdMass P
          (mixtureChannel (pairPMF Q T) (pairContextChannel K)) r := by
      apply congrArg₂ (· + ·) (pairMixed_trueThresholdMass P Q T K r m k l)
      apply Finset.sum_congr rfl
      intro j hj
      exact pairMixed_wrongThresholdMass P Q T K r m j
        (Ne.symm (Finset.mem_erase.mp hj).1) k l

/-- Rotate the fourth of four unrestricted finite sums to the front. -/
lemma finite_sum_comm_four_last_first {ι κ μ ν α : Type*}
    [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [AddCommMonoid α]
    (f : ι → κ → μ → ν → α) :
    (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) =
      ∑ b, ∑ i, ∑ j, ∑ a, f i j a b := by
  classical
  calc
    _ = ∑ i, ∑ j, ∑ b, ∑ a, f i j a b := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ i, ∑ b, ∑ j, ∑ a, f i j a b := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Put the message sums before the three book sums. -/
lemma finite_sum_comm_six {ι κ μ ν ξ η α : Type*}
    [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype ξ] [Fintype η]
    [AddCommMonoid α] (f : ι → κ → μ → ν → ξ → η → α) :
    (∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ d, f i j a b c d) =
      ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, ∑ a, f i j a b c d := by
  classical
  calc
    _ = ∑ b, ∑ i, ∑ j, ∑ a, ∑ c, ∑ d, f i j a b c d :=
      finite_sum_comm_four_last_first (fun i j a b ↦ ∑ c, ∑ d, f i j a b c d)
    _ = ∑ b, ∑ c, ∑ i, ∑ j, ∑ a, ∑ d, f i j a b c d := by
      apply Finset.sum_congr rfl
      intro b _
      exact finite_sum_comm_four_last_first (fun i j a c ↦ ∑ d, f i j a b c d)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      exact finite_sum_comm_four_last_first (fun i j a d ↦ f i j a b c d)

/-- Full independent three-book/two-context packing bound. -/
lemma pairMixedEnsembleThresholdError_le
    {A : Type u} {S : Type s} {U : Type t} {B : Type w}
    {M N L : ℕ} [NeZero M] [NeZero N] [NeZero L]
    [Fintype A] [Fintype S] [Fintype U] [Fintype B]
    (P : PMF A) (Q : PMF S) (T : PMF U) (K : A → S → U → PMF B) (r : ℝ≥0) :
    pairMixedEnsembleThresholdError (M := M) (N := N) (L := L) P Q T K r ≤
      trueThresholdMass P (mixtureChannel (pairPMF Q T) (pairContextChannel K)) r +
        ((M - 1 : ℕ) : ℝ≥0∞) * wrongThresholdMass P
          (mixtureChannel (pairPMF Q T) (pairContextChannel K)) r := by
  classical
  have hcomp (m : Fin M) :
      (∑ _j ∈ Finset.univ.erase m, wrongThresholdMass P
        (mixtureChannel (pairPMF Q T) (pairContextChannel K)) r) =
        ((M - 1 : ℕ) : ℝ≥0∞) * wrongThresholdMass P
          (mixtureChannel (pairPMF Q T) (pairContextChannel K)) r := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hMt : (M : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top M
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNt : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
  have hL0 : (L : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hLt : (L : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top L
  let Bd := trueThresholdMass P (mixtureChannel (pairPMF Q T) (pairContextChannel K)) r +
    ((M - 1 : ℕ) : ℝ≥0∞) * wrongThresholdMass P
      (mixtureChannel (pairPMF Q T) (pairContextChannel K)) r
  calc
    pairMixedEnsembleThresholdError (M := M) (N := N) (L := L) P Q T K r =
        (M : ℝ≥0∞)⁻¹ * ∑ m, (N : ℝ≥0∞)⁻¹ * ∑ k, (L : ℝ≥0∞)⁻¹ * ∑ l,
          ∑ c, piPMF (fun _ : Fin M ↦ P) c *
            ∑ d, piPMF (fun _ : Fin N ↦ Q) d *
              ∑ e, piPMF (fun _ : Fin L ↦ T) e *
                pairMixedMessageThresholdError P Q T K r c d e m k l := by
      unfold pairMixedEnsembleThresholdError pairMixedAverageThresholdError
      simp_rw [Finset.mul_sum]
      let F : (Fin M → A) → (Fin N → S) → (Fin L → U) →
          Fin M → Fin N → Fin L → ℝ≥0∞ := fun c d e m k l ↦
        piPMF (fun _ : Fin M ↦ P) c * (piPMF (fun _ : Fin N ↦ Q) d *
          (piPMF (fun _ : Fin L ↦ T) e * ((M : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞)⁻¹ *
            ((L : ℝ≥0∞)⁻¹ * pairMixedMessageThresholdError P Q T K r c d e m k l)))))
      calc
        _ = ∑ c, ∑ d, ∑ e, ∑ m, ∑ k, ∑ l, F c d e m k l := by
          dsimp only [F]
        _ = ∑ m, ∑ k, ∑ l, ∑ c, ∑ d, ∑ e, F c d e m k l :=
          finite_sum_comm_six F
        _ = _ := by
          dsimp only [F]
          ac_rfl
    _ ≤ (M : ℝ≥0∞)⁻¹ * ∑ m, (N : ℝ≥0∞)⁻¹ * ∑ k, (L : ℝ≥0∞)⁻¹ * ∑ _l : Fin L, Bd := by
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro m _
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro l _
      exact (ensemble_pairMixedMessageThresholdError_le P Q T K r m k l).trans_eq
        (congrArg (fun z ↦ trueThresholdMass P
          (mixtureChannel (pairPMF Q T) (pairContextChannel K)) r + z) (hcomp m))
    _ = Bd := by
      have hL : (L : ℝ≥0∞)⁻¹ * ∑ _l : Fin L, Bd = Bd := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, ENNReal.inv_mul_cancel hL0 hLt, one_mul]
      simp_rw [hL]
      have hN : (N : ℝ≥0∞)⁻¹ * ∑ _k : Fin N, Bd = Bd := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, ENNReal.inv_mul_cancel hN0 hNt, one_mul]
      simp_rw [hN]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, ENNReal.inv_mul_cancel hM0 hMt, one_mul]

/-- Positive-threshold form with the usual inverse-threshold wrong-pair bound. -/
lemma pairMixedEnsembleThresholdError_le_inv
    {A : Type u} {S : Type s} {U : Type t} {B : Type w}
    {M N L : ℕ} [NeZero M] [NeZero N] [NeZero L]
    [Fintype A] [Fintype S] [Fintype U] [Fintype B]
    (P : PMF A) (Q : PMF S) (T : PMF U) (K : A → S → U → PMF B)
    {r : ℝ≥0} (hr : 0 < r) :
    pairMixedEnsembleThresholdError (M := M) (N := N) (L := L) P Q T K r ≤
      trueThresholdMass P (mixtureChannel (pairPMF Q T) (pairContextChannel K)) r +
        ((M - 1 : ℕ) : ℝ≥0∞) * (r : ℝ≥0∞)⁻¹ := by
  refine (pairMixedEnsembleThresholdError_le P Q T K r).trans ?_
  gcongr
  exact wrongThresholdMass_le P (mixtureChannel (pairPMF Q T) (pairContextChannel K)) hr

/-- Memoryless block channel with two separate context codewords. -/
noncomputable def tripleChannelPMF {A : Type u} {S : Type s} {U : Type t}
    {B : Type w} [Fintype A] [Fintype S] [Fintype U] [Fintype B]
    (n : ℕ) (W : A × S × U → PMF B) :
    (Fin n → A) → (Fin n → S) → (Fin n → U) → PMF (Fin n → B) :=
  fun x d e ↦ channelPMF n W (fun i ↦ (x i, d i, e i))

/-- The joint two-context average commutes with the memoryless block channel.
It is therefore exactly the block extension of the one-letter product-context
mixture, not an informal approximation. -/
lemma mixtureChannel_pairContextTripleChannelPMF
    {A : Type u} {S : Type s} {U : Type t} {B : Type w}
    [Fintype A] [Fintype S] [Fintype U] [Fintype B]
    (n : ℕ) (q : PMF S) (t : PMF U) (W : A × S × U → PMF B)
    (x : Fin n → A) (y : Fin n → B) :
    mixtureChannel (pairPMF (codewordPMF n q) (codewordPMF n t))
      (pairContextChannel (tripleChannelPMF n W)) x y =
      channelPMF n (fun a ↦ (pairPMF q t).bind (fun z ↦ W (a, z.1, z.2))) x y := by
  classical
  simp only [mixtureChannel_apply, pairContextChannel, tripleChannelPMF,
    codewordPMF, channelPMF, piPMF_apply, PMF.bind_apply, tsum_fintype]
  simp_rw [Fintype.sum_prod_type, pairPMF_apply, piPMF_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [Fintype.prod_sum]

/-- Function-level product-channel identity for the two-context mixture. -/
lemma mixtureChannel_pairContextTripleChannelPMF_eq
    {A : Type u} {S : Type s} {U : Type t} {B : Type w}
    [Fintype A] [Fintype S] [Fintype U] [Fintype B]
    (n : ℕ) (q : PMF S) (t : PMF U) (W : A × S × U → PMF B) :
    mixtureChannel (pairPMF (codewordPMF n q) (codewordPMF n t))
      (pairContextChannel (tripleChannelPMF n W)) =
      channelPMF n (fun a ↦ (pairPMF q t).bind (fun z ↦ W (a, z.1, z.2))) := by
  funext x
  ext y
  exact mixtureChannel_pairContextTripleChannelPMF n q t W x y

/-- Finite summation against a product of three PMFs. -/
lemma sum_pairPMF_three {C D E : Type*} [Fintype C] [Fintype D] [Fintype E]
    (p : PMF C) (q : PMF D) (t : PMF E) (f : C → D → E → ℝ≥0∞) :
    (∑ z : (C × D) × E, pairPMF (pairPMF p q) t z * f z.1.1 z.1.2 z.2) =
      ∑ c, p c * ∑ d, q d * ∑ e, t e * f c d e := by
  classical
  calc
    _ = ∑ cd, pairPMF p q cd * ∑ e, t e * f cd.1 cd.2 e :=
      sum_pairPMF_prod (pairPMF p q) t (fun cd e ↦ f cd.1 cd.2 e)
    _ = _ := sum_pairPMF_prod p q (fun c d ↦ ∑ e, t e * f c d e)

/-- Swap two finite PMF-weighted sums. -/
lemma sum_pmf_swap {C D : Type*} [Fintype C] [Fintype D]
    (p : PMF C) (q : PMF D) (f : C → D → ℝ≥0∞) :
    (∑ c, p c * ∑ d, q d * f c d) = ∑ d, q d * ∑ c, p c * f c d := by
  classical
  calc
    _ = ∑ z, pairPMF p q z * f z.1 z.2 := (sum_pairPMF_prod p q f).symm
    _ = _ := sum_pairPMF_prod_swap p q (fun d c ↦ f c d)

/-- Discard an unused finite PMF average. -/
lemma sum_pmf_mul_const {C : Type*} [Fintype C] (p : PMF C) (a : ℝ≥0∞) :
    (∑ c, p c * a) = a := by
  rw [← Finset.sum_mul]
  have hp : (∑ c, p c) = 1 := by
    simpa only [tsum_fintype] using PMF.tsum_coe p
  rw [hp, one_mul]

/-- A minimizer for any finite real-valued error functional of three books. -/
lemma exists_common_triple_sum_le {C D E : Type*} [Fintype C] [Fintype D] [Fintype E]
    [Nonempty C] [Nonempty D] [Nonempty E]
    (p : PMF C) (q : PMF D) (t : PMF E) (f : C → D → E → ℝ≥0∞) :
    ∃ c d e, f c d e ≤ ∑ c, p c * ∑ d, q d * ∑ e, t e * f c d e := by
  classical
  obtain ⟨⟨⟨c, d⟩, e⟩, h⟩ := exists_le_pmf_weighted_sum
    (pairPMF (pairPMF p q) t) (fun z ↦ f z.1.1 z.1.2 z.2)
  refine ⟨c, d, e, h.trans_eq ?_⟩
  exact sum_pairPMF_three p q t f

/-- **One common triple for all four residual stages.**  The first two errors
are receiver one's cloud/private stages, the third is receiver two's cloud
stage with two actual independent context messages, and the fourth is receiver
two's sender-two residual with the same private book as context.  The bound is
a property of one selected `(c,d,e)`, not four independently selected books. -/
lemma exists_common_triple_four_mixedAverageThresholdError_le_inv
    {A : Type u} {S : Type s} {U : Type t}
    {B₁ B₂ B₃ B₄ : Type w} {Mc Mp M₂ : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    [Fintype A] [Fintype S] [Fintype U]
    [Fintype B₁] [Fintype B₂] [Fintype B₃] [Fintype B₄]
    [Nonempty A] [Nonempty S] [Nonempty U]
    (P : PMF A) (Q : PMF S) (T : PMF U)
    (K₁ : A → S → PMF B₁) {r₁ : ℝ≥0} (hr₁ : 0 < r₁)
    (K₂ : S → A → PMF B₂) {r₂ : ℝ≥0} (hr₂ : 0 < r₂)
    (K₃ : A → S → U → PMF B₃) {r₃ : ℝ≥0} (hr₃ : 0 < r₃)
    (K₄ : U → S → PMF B₄) {r₄ : ℝ≥0} (hr₄ : 0 < r₄) :
    ∃ (c : Fin Mc → A) (d : Fin Mp → S) (e : Fin M₂ → U),
      mixedAverageThresholdError P Q K₁ r₁ c d +
        mixedAverageThresholdError Q P K₂ r₂ d c +
        pairMixedAverageThresholdError P Q T K₃ r₃ c d e +
        mixedAverageThresholdError T Q K₄ r₄ e d ≤
      (trueThresholdMass P (mixtureChannel Q K₁) r₁ +
        ((Mc - 1 : ℕ) : ℝ≥0∞) * (r₁ : ℝ≥0∞)⁻¹) +
      (trueThresholdMass Q (mixtureChannel P K₂) r₂ +
        ((Mp - 1 : ℕ) : ℝ≥0∞) * (r₂ : ℝ≥0∞)⁻¹) +
      (trueThresholdMass P (mixtureChannel (pairPMF Q T) (pairContextChannel K₃)) r₃ +
        ((Mc - 1 : ℕ) : ℝ≥0∞) * (r₃ : ℝ≥0∞)⁻¹) +
      (trueThresholdMass T (mixtureChannel Q K₄) r₄ +
        ((M₂ - 1 : ℕ) : ℝ≥0∞) * (r₄ : ℝ≥0∞)⁻¹) := by
  classical
  let PC := piPMF (fun _ : Fin Mc ↦ P)
  let QD := piPMF (fun _ : Fin Mp ↦ Q)
  let TE := piPMF (fun _ : Fin M₂ ↦ T)
  obtain ⟨c, d, e, h⟩ := exists_common_triple_sum_le PC QD TE (fun c d e ↦
    mixedAverageThresholdError P Q K₁ r₁ c d +
      mixedAverageThresholdError Q P K₂ r₂ d c +
      pairMixedAverageThresholdError P Q T K₃ r₃ c d e +
      mixedAverageThresholdError T Q K₄ r₄ e d)
  refine ⟨c, d, e, h.trans ?_⟩
  calc
    (∑ c, PC c * ∑ d, QD d * ∑ e, TE e *
      (mixedAverageThresholdError P Q K₁ r₁ c d +
        mixedAverageThresholdError Q P K₂ r₂ d c +
        pairMixedAverageThresholdError P Q T K₃ r₃ c d e +
        mixedAverageThresholdError T Q K₄ r₄ e d)) =
        mixedEnsembleThresholdError (M := Mc) (N := Mp) P Q K₁ r₁ +
        mixedEnsembleThresholdError (M := Mp) (N := Mc) Q P K₂ r₂ +
        pairMixedEnsembleThresholdError (M := Mc) (N := Mp) (L := M₂) P Q T K₃ r₃ +
        mixedEnsembleThresholdError (M := M₂) (N := Mp) T Q K₄ r₄ := by
      simp only [mul_add, Finset.sum_add_distrib]
      unfold mixedEnsembleThresholdError pairMixedEnsembleThresholdError
      simp_rw [sum_pmf_mul_const]
      dsimp only [PC, QD, TE]
      rw [sum_pmf_swap (piPMF fun _ : Fin Mc ↦ P) (piPMF fun _ : Fin Mp ↦ Q)
        (fun c d ↦ mixedAverageThresholdError Q P K₂ r₂ d c)]
      rw [sum_pmf_swap (piPMF fun _ : Fin Mp ↦ Q) (piPMF fun _ : Fin M₂ ↦ T)
        (fun d e ↦ mixedAverageThresholdError T Q K₄ r₄ e d)]
    _ ≤ _ := add_le_add
      (add_le_add
        (add_le_add (mixedEnsembleThresholdError_le_inv P Q K₁ hr₁)
          (mixedEnsembleThresholdError_le_inv Q P K₂ hr₂))
        (pairMixedEnsembleThresholdError_le_inv P Q T K₃ hr₃))
      (mixedEnsembleThresholdError_le_inv T Q K₄ hr₄)

/-- Memoryless finite-block form of the common four-stage selection theorem.
The selected books have exactly the displayed finite cardinalities; the four
positive scalar thresholds are arbitrary and no extra cloud/private rate sum
constraint is present. -/
lemma exists_common_triple_four_pairChannelThresholdError_le_inv
    {A : Type u} {S : Type s} {U : Type t}
    {B₁ B₂ B₃ B₄ : Type w} {Mc Mp M₂ : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    [Fintype A] [Fintype S] [Fintype U]
    [Fintype B₁] [Fintype B₂] [Fintype B₃] [Fintype B₄]
    [Nonempty A] [Nonempty S] [Nonempty U]
    (n : ℕ) (p : PMF A) (q : PMF S) (t : PMF U)
    (W₁ : A × S → PMF B₁) {r₁ : ℝ≥0} (hr₁ : 0 < r₁)
    (W₂ : S × A → PMF B₂) {r₂ : ℝ≥0} (hr₂ : 0 < r₂)
    (W₃ : A × S × U → PMF B₃) {r₃ : ℝ≥0} (hr₃ : 0 < r₃)
    (W₄ : U × S → PMF B₄) {r₄ : ℝ≥0} (hr₄ : 0 < r₄) :
    ∃ (c : Fin Mc → Fin n → A) (d : Fin Mp → Fin n → S)
      (e : Fin M₂ → Fin n → U),
      mixedAverageThresholdError (codewordPMF n p) (codewordPMF n q)
        (pairChannelPMF n W₁) (r₁ ^ n) c d +
      mixedAverageThresholdError (codewordPMF n q) (codewordPMF n p)
        (pairChannelPMF n W₂) (r₂ ^ n) d c +
      pairMixedAverageThresholdError (codewordPMF n p) (codewordPMF n q)
        (codewordPMF n t) (tripleChannelPMF n W₃) (r₃ ^ n) c d e +
      mixedAverageThresholdError (codewordPMF n t) (codewordPMF n q)
        (pairChannelPMF n W₄) (r₄ ^ n) e d ≤
      (trueThresholdMass (codewordPMF n p)
        (channelPMF n (fun a ↦ q.bind (fun s ↦ W₁ (a, s)))) (r₁ ^ n) +
        ((Mc - 1 : ℕ) : ℝ≥0∞) * ((r₁ : ℝ≥0∞) ^ n)⁻¹) +
      (trueThresholdMass (codewordPMF n q)
        (channelPMF n (fun s ↦ p.bind (fun a ↦ W₂ (s, a)))) (r₂ ^ n) +
        ((Mp - 1 : ℕ) : ℝ≥0∞) * ((r₂ : ℝ≥0∞) ^ n)⁻¹) +
      (trueThresholdMass (codewordPMF n p)
        (channelPMF n (fun a ↦ (pairPMF q t).bind (fun z ↦ W₃ (a, z.1, z.2))))
        (r₃ ^ n) + ((Mc - 1 : ℕ) : ℝ≥0∞) * ((r₃ : ℝ≥0∞) ^ n)⁻¹) +
      (trueThresholdMass (codewordPMF n t)
        (channelPMF n (fun u ↦ q.bind (fun s ↦ W₄ (u, s)))) (r₄ ^ n) +
        ((M₂ - 1 : ℕ) : ℝ≥0∞) * ((r₄ : ℝ≥0∞) ^ n)⁻¹) := by
  simpa only [mixtureChannel_pairChannelPMF_eq,
    mixtureChannel_pairContextTripleChannelPMF_eq, ENNReal.coe_pow] using
    (exists_common_triple_four_mixedAverageThresholdError_le_inv
      (codewordPMF n p) (codewordPMF n q) (codewordPMF n t)
      (pairChannelPMF n W₁) (pow_pos hr₁ n)
      (pairChannelPMF n W₂) (pow_pos hr₂ n)
      (tripleChannelPMF n W₃) (pow_pos hr₃ n)
      (pairChannelPMF n W₄) (pow_pos hr₄ n))

end
end GaussianZ.FiniteDMC

#print axioms GaussianZ.FiniteDMC.mixtureChannel_pairContextTripleChannelPMF_eq
#print axioms GaussianZ.FiniteDMC.exists_common_triple_four_pairChannelThresholdError_le_inv
#print axioms GaussianZ.FiniteDMC.exists_common_triple_four_mixedAverageThresholdError_le_inv
#print axioms GaussianZ.FiniteDMC.exists_common_triple_sum_le
#print axioms GaussianZ.FiniteDMC.ensemble_pairMixedMessageThresholdError_le
#print axioms GaussianZ.FiniteDMC.pairMixedEnsembleThresholdError_le
#print axioms GaussianZ.FiniteDMC.pairMixedEnsembleThresholdError_le_inv
#print axioms GaussianZ.FiniteDMC.sum_twoContextBooks_mixtureChannel
#print axioms GaussianZ.FiniteDMC.pairMixed_trueThresholdMass
#print axioms GaussianZ.FiniteDMC.pairMixed_wrongThresholdMass
