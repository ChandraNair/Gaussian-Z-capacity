import GaussianZ.CommonFourResidualSelection
import GaussianZ.FiniteDMCInformation
import GaussianZ.PhysicalRealQuantization
import GaussianZ.SelectedPower
import GaussianZ.CommonFourResidualPhysical

/-!
# Power-controlled common four-residual selection

Finite codebooks are selected jointly on a prescribed good-cost event.  The
selection law is used only before selection; each output is one deterministic
triple of finite books.
-/

namespace GaussianZ.FiniteDMC

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Set Topology

noncomputable section

set_option maxHeartbeats 1000000

universe u

/-- Select on a good set while retaining a weighted ensemble upper bound.
The factor is exactly the reciprocal good-set mass. -/
lemma exists_mem_good_of_pmf_weighted_sum_le
    {Ω : Type u} [Fintype Ω]
    (p : PMF Ω) (G : Set Ω) (f : Ω → ℝ≥0∞) (B : ℝ≥0∞)
    (hG : ∃ ω ∈ G, p ω ≠ 0) (hB : B ≠ ∞)
    (hf : (∑ ω, p ω * f ω) ≤ B) :
    ∃ ω ∈ G, f ω ≤ (∑' ω, G.indicator p ω)⁻¹ * B := by
  classical
  letI : Nonempty Ω := ⟨hG.choose⟩
  have hG' : ∃ ω ∈ G, ω ∈ p.support := by
    simpa only [PMF.mem_support_iff] using hG
  let Z : ℝ≥0∞ := ∑' ω, G.indicator p ω
  let q : PMF Ω := p.filter G hG'
  let F : Ω → ℝ≥0∞ := fun ω ↦ if ω ∈ G then f ω else ∞
  have hZ0 : Z ≠ 0 := by
    intro hZ
    obtain ⟨ω, hω, hpω⟩ := hG
    have hle : G.indicator p ω ≤ Z := ENNReal.le_tsum ω
    rw [hZ] at hle
    have : G.indicator p ω = 0 := le_antisymm hle bot_le
    simp [Set.indicator_of_mem hω, hpω] at this
  have hZtop : Z ≠ ∞ := p.tsum_coe_indicator_ne_top G
  obtain ⟨ω, hω⟩ := exists_le_pmf_weighted_sum q F
  have hsum : (∑ ξ, q ξ * F ξ) ≤ Z⁻¹ * B := by
    calc
      (∑ ξ, q ξ * F ξ) = Z⁻¹ * ∑ ξ, G.indicator (fun ξ ↦ p ξ * f ξ) ξ := by
        simp_rw [q, PMF.filter_apply, F]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ξ _
        by_cases hξ : ξ ∈ G <;> simp [Z, Set.indicator_of_mem, hξ,
          Set.indicator_of_notMem, mul_assoc, mul_comm, mul_left_comm]
      _ ≤ Z⁻¹ * ∑ ξ, p ξ * f ξ := by
        apply mul_le_mul_right
        apply Finset.sum_le_sum
        intro ξ _
        exact Set.indicator_apply_le fun _ ↦ le_rfl
      _ ≤ Z⁻¹ * B := mul_le_mul_right hf _
  have hωbound : F ω ≤ Z⁻¹ * B := hω.trans hsum
  have hFtop : Z⁻¹ * B ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hZ0) hB
  have hωG : ω ∈ G := by
    by_contra hωG
    simp [F, hωG, hFtop] at hωbound
  refine ⟨ω, hωG, ?_⟩
  simpa only [F, if_pos hωG, Z] using hωbound


/-- One-letter additive empirical cost of a finite codeword. -/
noncomputable def codewordCost {A : Type*} (cost : A → ℝ) {n : ℕ}
    (x : Fin n → A) : ℝ := ∑ i, cost (x i)

/-- Empirical cost of a finite book, with uniform messages. -/
noncomputable def finiteBookCost {A : Type*} {M n : ℕ} [NeZero M]
    (cost : A → ℝ) (c : Fin M → Fin n → A) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m, codewordCost cost (c m)

lemma codewordCost_nonneg {A : Type*} {cost : A → ℝ}
    (hcost : ∀ a, 0 ≤ cost a) {n : ℕ} (x : Fin n → A) :
    0 ≤ codewordCost cost x := by
  unfold codewordCost
  exact Finset.sum_nonneg fun i _ ↦ hcost (x i)

lemma codewordCost_le {A : Type*} {cost : A → ℝ} {B : ℝ}
    (hcost : ∀ a, 0 ≤ cost a) (hB : ∀ a, cost a ≤ B) {n : ℕ}
    (x : Fin n → A) :
    codewordCost cost x ≤ (n : ℝ) * B := by
  unfold codewordCost
  calc
    (∑ i, cost (x i)) ≤ ∑ _i : Fin n, B :=
      Finset.sum_le_sum fun i _ ↦ hB (x i)
    _ = (n : ℝ) * B := by simp

lemma finiteBookCost_nonneg {A : Type*} {cost : A → ℝ} {M n : ℕ} [NeZero M]
    (hcost : ∀ a, 0 ≤ cost a) (c : Fin M → Fin n → A) :
    0 ≤ finiteBookCost cost c := by
  unfold finiteBookCost
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
  exact Finset.sum_nonneg fun m _ ↦ codewordCost_nonneg hcost (c m)

/-- The drawing-law mean of a memoryless codeword cost is `n` times its
one-letter mean. -/
lemma integral_codewordCost {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : PMF A) (cost : A → ℝ) (n : ℕ) :
    (∫ x, codewordCost cost x ∂(codewordPMF n p).toMeasure) =
      (n : ℝ) * ∫ a, cost a ∂p.toMeasure := by
  classical
  let μ : Measure (Fin n → A) := (codewordPMF n p).toMeasure
  have hμ : μ = Measure.pi (fun _ : Fin n ↦ p.toMeasure) := piPMF_toMeasure _
  change (∫ x, (∑ i, cost (x i)) ∂μ) = _
  rw [integral_finsetSum]
  · have heach (i : Fin n) :
        (∫ x : Fin n → A, cost (x i) ∂μ) = ∫ a, cost a ∂p.toMeasure := by
      rw [hμ]
      have hm := measurePreserving_eval (fun _ : Fin n ↦ p.toMeasure) i
      calc
        (∫ x : Fin n → A, cost (x i) ∂Measure.pi (fun _ : Fin n ↦ p.toMeasure)) =
            ∫ a, cost a ∂Measure.map (Function.eval i)
              (Measure.pi (fun _ : Fin n ↦ p.toMeasure)) :=
          (integral_map hm.measurable.aemeasurable
            (measurable_of_finite cost).aestronglyMeasurable).symm
        _ = ∫ a, cost a ∂p.toMeasure := by rw [hm.map_eq]
    simp_rw [heach]
    simp
  · intro i _
    exact Integrable.of_finite

/-- A crude but grid-independent-in-`n` second-moment bound for a bounded
nonnegative one-letter cost. -/
lemma variance_codewordCost_le {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : PMF A) {cost : A → ℝ} {B : ℝ}
    (hcost : ∀ a, 0 ≤ cost a) (hB : ∀ a, cost a ≤ B) (n : ℕ) :
    variance (codewordCost cost (n := n)) (codewordPMF n p).toMeasure ≤
      ((n : ℝ) * B) ^ 2 := by
  classical
  let μ := (codewordPMF n p).toMeasure
  have hm : AEStronglyMeasurable (codewordCost cost (n := n)) μ :=
    (measurable_of_finite _).aestronglyMeasurable
  calc
    variance (codewordCost cost (n := n)) μ ≤
        ∫ x, (codewordCost cost x) ^ 2 ∂μ := variance_le_expectation_sq hm
    _ ≤ ∫ _x : Fin n → A, ((n : ℝ) * B) ^ 2 ∂μ := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro x
      have h0 := codewordCost_nonneg hcost x
      have h1 := codewordCost_le hcost hB x
      nlinarith
    _ = ((n : ℝ) * B) ^ 2 := by simp

/-- Explicit upper-tail probability for the empirical cost of an iid finite
book.  Here `μ₀` is the one-letter drawing-law mean and `P > μ₀`. -/
lemma bookCost_tail_le {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {M n : ℕ} [NeZero M]
    (p : PMF A) {cost : A → ℝ} {B P : ℝ}
    (hcost : ∀ a, 0 ≤ cost a) (hB : ∀ a, cost a ≤ B)
    (hn : 0 < n) (hgap : 0 < P - ∫ a, cost a ∂p.toMeasure) :
    (piPMF (fun _ : Fin M ↦ codewordPMF n p)).toMeasure
      {c | (n : ℝ) * P < finiteBookCost cost c} ≤
      ENNReal.ofReal (B ^ 2 / ((M : ℝ) * (P - ∫ a, cost a ∂p.toMeasure) ^ 2)) := by
  classical
  let μ₀ : ℝ := ∫ a, cost a ∂p.toMeasure
  let μ := (piPMF (fun _ : Fin M ↦ codewordPMF n p)).toMeasure
  let F : (Fin n → A) → ℝ := codewordCost cost
  let κ : ℝ := (M : ℝ) * (n : ℝ) * (P - μ₀)
  have hM : (0 : ℝ) < M := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne M))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hmean : (∫ x, F x ∂(codewordPMF n p).toMeasure) = (n : ℝ) * μ₀ :=
    integral_codewordCost p cost n
  have hsubset : {c : Fin M → Fin n → A | (n : ℝ) * P < finiteBookCost cost c} ⊆
      {c : Fin M → Fin n → A | κ ≤ |∑ m, F (c m) - (M : ℝ) * ∫ x, F x ∂(codewordPMF n p).toMeasure|} := by
    intro c hc
    change (n : ℝ) * P < finiteBookCost cost c at hc
    have hsum : (M : ℝ) * ((n : ℝ) * P) < ∑ m : Fin M, F (c m) := by
      have hc' : (n : ℝ) * P < (∑ m, F (c m)) / (M : ℝ) := by
        simpa only [finiteBookCost, F, codewordCost, div_eq_inv_mul] using hc
      simpa only [mul_comm] using (lt_div_iff₀ hM).mp hc'
    rw [hmean]
    change κ ≤ |∑ m : Fin M, F (c m) - (M : ℝ) * ((n : ℝ) * μ₀)|
    apply le_trans _ (le_abs_self _)
    dsimp only [κ, μ₀]
    nlinarith
  calc
    μ {c | (n : ℝ) * P < finiteBookCost cost c} ≤
        μ {c | κ ≤ |∑ m, F (c m) - (M : ℝ) * ∫ x, F x ∂(codewordPMF n p).toMeasure|} := by
      apply measure_mono hsubset
    _ ≤ ENNReal.ofReal ((M : ℝ) *
        variance F (codewordPMF n p).toMeasure / κ ^ 2) :=
      piPMF_measure_abs_deviation_le (codewordPMF n p) F M hκ
    _ ≤ ENNReal.ofReal (B ^ 2 / ((M : ℝ) * (P - μ₀) ^ 2)) := by
      apply ENNReal.ofReal_le_ofReal
      have hv := variance_codewordCost_le p hcost hB n
      calc
        (M : ℝ) * variance F (codewordPMF n p).toMeasure / κ ^ 2 ≤
            (M : ℝ) * ((n : ℝ) * B) ^ 2 / κ ^ 2 := by
          gcongr
        _ = B ^ 2 / ((M : ℝ) * (P - μ₀) ^ 2) := by
          have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
          have hM0 : (M : ℝ) ≠ 0 := hM.ne'
          have hg0 : P - μ₀ ≠ 0 := hgap.ne'
          dsimp only [κ]
          field_simp


/-- Positive good mass supplies a point of positive drawing-law weight. -/
lemma exists_mem_good_of_indicator_tsum_pos {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) (G : Set Ω)
    (h : 0 < ∑' ω, G.indicator p ω) :
    ∃ ω ∈ G, p ω ≠ 0 := by
  classical
  by_contra hn
  push_neg at hn
  have hz : (∑' ω, G.indicator p ω) = 0 := by
    rw [tsum_fintype]
    apply Finset.sum_eq_zero
    intro ω _
    by_cases hω : ω ∈ G
    · simp [Set.indicator_of_mem hω, hn ω hω]
    · simp [Set.indicator_of_notMem hω]
  rw [hz] at h
  exact lt_irrefl _ h

/-- The independent drawing law of the three whole books. -/
noncomputable def tripleBookPMF {A : Type u} {S : Type*} {U : Type*}
    {Mc Mp M₂ : ℕ} [Fintype A] [Fintype S] [Fintype U]
    (P : PMF A) (Q : PMF S) (T : PMF U) :
    PMF (((Fin Mc → A) × (Fin Mp → S)) × (Fin M₂ → U)) :=
  pairPMF (pairPMF (piPMF (fun _ : Fin Mc ↦ P)) (piPMF (fun _ : Fin Mp ↦ Q)))
    (piPMF (fun _ : Fin M₂ ↦ T))

/-- **Common four-stage selection on a good book event.**  In particular, the
three cost predicates used later are not three independent random-code
experiments after selection: they all hold for this one returned triple. -/
lemma exists_common_triple_on_good_four_mixedAverageThresholdError_le_inv
    {A : Type u} {S : Type*} {U : Type*}
    {B₁ B₂ B₃ B₄ : Type*} {Mc Mp M₂ : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    [Fintype A] [Fintype S] [Fintype U]
    [Fintype B₁] [Fintype B₂] [Fintype B₃] [Fintype B₄]
    [Nonempty A] [Nonempty S] [Nonempty U]
    (P : PMF A) (Q : PMF S) (T : PMF U)
    (K₁ : A → S → PMF B₁) {r₁ : ℝ≥0} (hr₁ : 0 < r₁)
    (K₂ : S → A → PMF B₂) {r₂ : ℝ≥0} (hr₂ : 0 < r₂)
    (K₃ : A → S → U → PMF B₃) {r₃ : ℝ≥0} (hr₃ : 0 < r₃)
    (K₄ : U → S → PMF B₄) {r₄ : ℝ≥0} (hr₄ : 0 < r₄)
    (g : (Fin Mc → A) → (Fin Mp → S) → (Fin M₂ → U) → Prop)
    (hg : ∃ z ∈ {z | g z.1.1 z.1.2 z.2}, tripleBookPMF P Q T z ≠ 0) :
    ∃ (c : Fin Mc → A) (d : Fin Mp → S) (e : Fin M₂ → U),
      g c d e ∧
      mixedAverageThresholdError P Q K₁ r₁ c d +
        mixedAverageThresholdError Q P K₂ r₂ d c +
        pairMixedAverageThresholdError P Q T K₃ r₃ c d e +
        mixedAverageThresholdError T Q K₄ r₄ e d ≤
      (∑' z, {z | g z.1.1 z.1.2 z.2}.indicator (tripleBookPMF P Q T) z)⁻¹ *
      ((trueThresholdMass P (mixtureChannel Q K₁) r₁ +
        ((Mc - 1 : ℕ) : ℝ≥0∞) * (r₁ : ℝ≥0∞)⁻¹) +
      (trueThresholdMass Q (mixtureChannel P K₂) r₂ +
        ((Mp - 1 : ℕ) : ℝ≥0∞) * (r₂ : ℝ≥0∞)⁻¹) +
      (trueThresholdMass P (mixtureChannel (pairPMF Q T) (pairContextChannel K₃)) r₃ +
        ((Mc - 1 : ℕ) : ℝ≥0∞) * (r₃ : ℝ≥0∞)⁻¹) +
      (trueThresholdMass T (mixtureChannel Q K₄) r₄ +
        ((M₂ - 1 : ℕ) : ℝ≥0∞) * (r₄ : ℝ≥0∞)⁻¹)) := by
  classical
  let C := Fin Mc → A
  let D := Fin Mp → S
  let E := Fin M₂ → U
  let PC := piPMF (fun _ : Fin Mc ↦ P)
  let QD := piPMF (fun _ : Fin Mp ↦ Q)
  let TE := piPMF (fun _ : Fin M₂ ↦ T)
  let G : Set ((C × D) × E) := {z | g z.1.1 z.1.2 z.2}
  let F : C → D → E → ℝ≥0∞ := fun c d e ↦
    mixedAverageThresholdError P Q K₁ r₁ c d +
      mixedAverageThresholdError Q P K₂ r₂ d c +
      pairMixedAverageThresholdError P Q T K₃ r₃ c d e +
      mixedAverageThresholdError T Q K₄ r₄ e d
  let Bd : ℝ≥0∞ :=
    (trueThresholdMass P (mixtureChannel Q K₁) r₁ +
      ((Mc - 1 : ℕ) : ℝ≥0∞) * (r₁ : ℝ≥0∞)⁻¹) +
    (trueThresholdMass Q (mixtureChannel P K₂) r₂ +
      ((Mp - 1 : ℕ) : ℝ≥0∞) * (r₂ : ℝ≥0∞)⁻¹) +
    (trueThresholdMass P (mixtureChannel (pairPMF Q T) (pairContextChannel K₃)) r₃ +
      ((Mc - 1 : ℕ) : ℝ≥0∞) * (r₃ : ℝ≥0∞)⁻¹) +
    (trueThresholdMass T (mixtureChannel Q K₄) r₄ +
      ((M₂ - 1 : ℕ) : ℝ≥0∞) * (r₄ : ℝ≥0∞)⁻¹)
  have hf : (∑ c, PC c * ∑ d, QD d * ∑ e, TE e * F c d e) ≤ Bd := by
    calc
      _ = mixedEnsembleThresholdError (M := Mc) (N := Mp) P Q K₁ r₁ +
          mixedEnsembleThresholdError (M := Mp) (N := Mc) Q P K₂ r₂ +
          pairMixedEnsembleThresholdError (M := Mc) (N := Mp) (L := M₂) P Q T K₃ r₃ +
          mixedEnsembleThresholdError (M := M₂) (N := Mp) T Q K₄ r₄ := by
        simp only [F, mul_add, Finset.sum_add_distrib]
        unfold mixedEnsembleThresholdError pairMixedEnsembleThresholdError
        simp_rw [sum_pmf_mul_const]
        dsimp only [PC, QD, TE]
        rw [sum_pmf_swap (piPMF fun _ : Fin Mc ↦ P) (piPMF fun _ : Fin Mp ↦ Q)
          (fun c d ↦ mixedAverageThresholdError Q P K₂ r₂ d c)]
        rw [sum_pmf_swap (piPMF fun _ : Fin Mp ↦ Q) (piPMF fun _ : Fin M₂ ↦ T)
          (fun d e ↦ mixedAverageThresholdError T Q K₄ r₄ e d)]
      _ ≤ Bd := add_le_add
        (add_le_add
          (add_le_add (mixedEnsembleThresholdError_le_inv P Q K₁ hr₁)
            (mixedEnsembleThresholdError_le_inv Q P K₂ hr₂))
          (pairMixedEnsembleThresholdError_le_inv P Q T K₃ hr₃))
        (mixedEnsembleThresholdError_le_inv T Q K₄ hr₄)
  have hB : Bd ≠ ∞ := by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨
      thresholdPackingBound_ne_top P (mixtureChannel Q K₁) hr₁,
      thresholdPackingBound_ne_top Q (mixtureChannel P K₂) hr₂⟩,
      thresholdPackingBound_ne_top P
        (mixtureChannel (pairPMF Q T) (pairContextChannel K₃)) hr₃⟩,
      thresholdPackingBound_ne_top T (mixtureChannel Q K₄) hr₄⟩
  have hprod : (∑ z, tripleBookPMF P Q T z * F z.1.1 z.1.2 z.2) ≤ Bd := by
    rw [tripleBookPMF, sum_pairPMF_three]
    exact hf
  obtain ⟨⟨⟨c, d⟩, e⟩, hgood, herror⟩ :=
    exists_mem_good_of_pmf_weighted_sum_le (tripleBookPMF P Q T) G
      (fun z ↦ F z.1.1 z.1.2 z.2) Bd hg hB hprod
  exact ⟨c, d, e, hgood, herror⟩


lemma pairPMF_map_fst' {C D : Type*} [Fintype C] [Fintype D]
    [MeasurableSpace C] [MeasurableSpace D]
    [MeasurableSingletonClass C] [MeasurableSingletonClass D]
    (p : PMF C) (q : PMF D) :
    (pairPMF p q).map Prod.fst = p := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map Prod.fst (pairPMF p q) (measurable_of_finite _),
    pairPMF_toMeasure]
  exact Measure.fst_prod

lemma pairPMF_map_snd' {C D : Type*} [Fintype C] [Fintype D]
    [MeasurableSpace C] [MeasurableSpace D]
    [MeasurableSingletonClass C] [MeasurableSingletonClass D]
    (p : PMF C) (q : PMF D) :
    (pairPMF p q).map Prod.snd = q := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map Prod.snd (pairPMF p q) (measurable_of_finite _),
    pairPMF_toMeasure]
  exact Measure.snd_prod

lemma nestedTriplePMF_map_fst_fst {C D E : Type*} [Fintype C] [Fintype D] [Fintype E]
    [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableSingletonClass C] [MeasurableSingletonClass D]
    [MeasurableSingletonClass E] (p : PMF C) (q : PMF D) (t : PMF E) :
    (pairPMF (pairPMF p q) t).map (fun z ↦ z.1.1) = p := by
  calc
    (pairPMF (pairPMF p q) t).map (fun z ↦ z.1.1) =
        ((pairPMF (pairPMF p q) t).map Prod.fst).map Prod.fst := by
      rw [PMF.map_comp]
      rfl
    _ = (pairPMF p q).map Prod.fst := by rw [pairPMF_map_fst']
    _ = p := pairPMF_map_fst' p q

lemma nestedTriplePMF_map_snd_fst {C D E : Type*} [Fintype C] [Fintype D] [Fintype E]
    [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableSingletonClass C] [MeasurableSingletonClass D]
    [MeasurableSingletonClass E] (p : PMF C) (q : PMF D) (t : PMF E) :
    (pairPMF (pairPMF p q) t).map (fun z ↦ z.1.2) = q := by
  calc
    (pairPMF (pairPMF p q) t).map (fun z ↦ z.1.2) =
        ((pairPMF (pairPMF p q) t).map Prod.fst).map Prod.snd := by
      rw [PMF.map_comp]
      rfl
    _ = (pairPMF p q).map Prod.snd := by rw [pairPMF_map_fst']
    _ = q := pairPMF_map_snd' p q

lemma nestedTriplePMF_map_snd {C D E : Type*} [Fintype C] [Fintype D] [Fintype E]
    [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableSingletonClass C] [MeasurableSingletonClass D]
    [MeasurableSingletonClass E] (p : PMF C) (q : PMF D) (t : PMF E) :
    (pairPMF (pairPMF p q) t).map Prod.snd = t := pairPMF_map_snd' _ _

/-- A union bound for the good mass of three independent finite books. -/
lemma half_le_nestedTripleGoodMass {C D E : Type*}
    [Fintype C] [Fintype D] [Fintype E]
    [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableSingletonClass C] [MeasurableSingletonClass D]
    [MeasurableSingletonClass E]
    (p : PMF C) (q : PMF D) (t : PMF E)
    (bc : Set C) (bd : Set D) (be : Set E) {βc βd βe : ℝ≥0∞}
    (hc : p.toMeasure bc ≤ βc) (hd : q.toMeasure bd ≤ βd)
    (he : t.toMeasure be ≤ βe) (hsum : βc + βd + βe ≤ 1 / 2) :
    (1 / 2 : ℝ≥0∞) ≤ ∑' z,
      {z : (C × D) × E | z.1.1 ∉ bc ∧ z.1.2 ∉ bd ∧ z.2 ∉ be}.indicator
        (pairPMF (pairPMF p q) t) z := by
  classical
  let law := pairPMF (pairPMF p q) t
  let BC : Set ((C × D) × E) := {z | z.1.1 ∈ bc}
  let BD : Set ((C × D) × E) := {z | z.1.2 ∈ bd}
  let BE : Set ((C × D) × E) := {z | z.2 ∈ be}
  let G : Set ((C × D) × E) := {z | z.1.1 ∉ bc ∧ z.1.2 ∉ bd ∧ z.2 ∉ be}
  have hBC : law.toMeasure BC = p.toMeasure bc := by
    calc
      law.toMeasure BC = Measure.map (fun z ↦ z.1.1) law.toMeasure bc :=
        (Measure.map_apply (measurable_fst.comp measurable_fst) MeasurableSet.of_discrete).symm
      _ = (law.map (fun z ↦ z.1.1)).toMeasure bc := by rw [PMF.toMeasure_map (fun z : (C × D) × E ↦ z.1.1) law (measurable_fst.comp measurable_fst)]
      _ = p.toMeasure bc := by rw [nestedTriplePMF_map_fst_fst]
  have hBD : law.toMeasure BD = q.toMeasure bd := by
    calc
      law.toMeasure BD = Measure.map (fun z ↦ z.1.2) law.toMeasure bd :=
        (Measure.map_apply (measurable_snd.comp measurable_fst) MeasurableSet.of_discrete).symm
      _ = (law.map (fun z ↦ z.1.2)).toMeasure bd := by rw [PMF.toMeasure_map (fun z : (C × D) × E ↦ z.1.2) law (measurable_snd.comp measurable_fst)]
      _ = q.toMeasure bd := by rw [nestedTriplePMF_map_snd_fst]
  have hBE : law.toMeasure BE = t.toMeasure be := by
    calc
      law.toMeasure BE = Measure.map Prod.snd law.toMeasure be :=
        (Measure.map_apply measurable_snd MeasurableSet.of_discrete).symm
      _ = (law.map Prod.snd).toMeasure be := by rw [PMF.toMeasure_map Prod.snd law measurable_snd]
      _ = t.toMeasure be := by rw [nestedTriplePMF_map_snd]
  have hcompl : Gᶜ = BC ∪ BD ∪ BE := by
    ext z
    simp only [G, BC, BD, BE, Set.mem_compl_iff, Set.mem_setOf_eq,
      Set.mem_union]
    tauto
  have hbad : law.toMeasure Gᶜ ≤ βc + βd + βe := by
    rw [hcompl]
    calc
      law.toMeasure (BC ∪ BD ∪ BE) ≤ law.toMeasure BC + law.toMeasure BD + law.toMeasure BE := by
        exact (measure_union_le (BC ∪ BD) BE).trans
          (add_le_add (measure_union_le BC BD) le_rfl)
      _ ≤ βc + βd + βe := by rw [hBC, hBD, hBE]; gcongr
  have hgood : law.toMeasure G = 1 - law.toMeasure Gᶜ :=
    ENNReal.eq_sub_of_add_eq (measure_ne_top _ _)
      (prob_add_prob_compl (μ := law.toMeasure) MeasurableSet.of_discrete)
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ 1 - (βc + βd + βe) := by
    apply ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top (by norm_num) hsum)
    calc
      (βc + βd + βe) + 1 / 2 ≤ 1 / 2 + 1 / 2 := add_le_add hsum le_rfl
      _ = 1 := by
        rw [← two_mul]
        simpa [div_eq_mul_inv] using
          (ENNReal.mul_inv_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num))
  rw [← PMF.toMeasure_apply_eq_tsum]
  rw [hgood]
  exact hhalf.trans (tsub_le_tsub_left hbad 1)


/-- **Common finite memoryless books with three empirical energy budgets.**
The cost functions are the actual one-letter costs of the three selected
finite alphabets.  No Gaussian law is imposed on a selected book. -/
lemma exists_common_triple_three_energyBudgets_four_pairChannelThresholdError_le_inv
    {A : Type u} {S : Type*} {U : Type*}
    {Y₁ Y₂ Y₃ Y₄ : Type*} {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    [Fintype A] [Fintype S] [Fintype U]
    [Fintype Y₁] [Fintype Y₂] [Fintype Y₃] [Fintype Y₄]
    [Nonempty A] [Nonempty S] [Nonempty U]
    [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace U]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [MeasurableSpace Y₃] [MeasurableSpace Y₄]
    [MeasurableSingletonClass A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass U] [MeasurableSingletonClass Y₁]
    [MeasurableSingletonClass Y₂] [MeasurableSingletonClass Y₃]
    [MeasurableSingletonClass Y₄]
    (p : PMF A) (q : PMF S) (t : PMF U)
    (W₁ : A × S → PMF Y₁) {r₁ : ℝ≥0} (hr₁ : 0 < r₁)
    (W₂ : S × A → PMF Y₂) {r₂ : ℝ≥0} (hr₂ : 0 < r₂)
    (W₃ : A × S × U → PMF Y₃) {r₃ : ℝ≥0} (hr₃ : 0 < r₃)
    (W₄ : U × S → PMF Y₄) {r₄ : ℝ≥0} (hr₄ : 0 < r₄)
    (costC : A → ℝ) (costP : S → ℝ) (cost₂ : U → ℝ)
    {BC BP B₂ Qc Qp Q₂ : ℝ}
    (hcostC : ∀ a, 0 ≤ costC a) (hBC : ∀ a, costC a ≤ BC)
    (hcostP : ∀ s, 0 ≤ costP s) (hBP : ∀ s, costP s ≤ BP)
    (hcost₂ : ∀ u, 0 ≤ cost₂ u) (hB₂ : ∀ u, cost₂ u ≤ B₂)
    (hn : 0 < n)
    (hgapC : 0 < Qc - ∫ a, costC a ∂p.toMeasure)
    (hgapP : 0 < Qp - ∫ s, costP s ∂q.toMeasure)
    (hgap₂ : 0 < Q₂ - ∫ u, cost₂ u ∂t.toMeasure)
    (hmass : ENNReal.ofReal (BC ^ 2 /
        ((Mc : ℝ) * (Qc - ∫ a, costC a ∂p.toMeasure) ^ 2)) +
      ENNReal.ofReal (BP ^ 2 /
        ((Mp : ℝ) * (Qp - ∫ s, costP s ∂q.toMeasure) ^ 2)) +
      ENNReal.ofReal (B₂ ^ 2 /
        ((M₂ : ℝ) * (Q₂ - ∫ u, cost₂ u ∂t.toMeasure) ^ 2)) ≤ 1 / 2) :
    ∃ (c : Fin Mc → Fin n → A) (d : Fin Mp → Fin n → S)
      (e : Fin M₂ → Fin n → U),
      (finiteBookCost costC c ≤ (n : ℝ) * Qc ∧
        finiteBookCost costP d ≤ (n : ℝ) * Qp ∧
        finiteBookCost cost₂ e ≤ (n : ℝ) * Q₂) ∧
      mixedAverageThresholdError (codewordPMF n p) (codewordPMF n q)
        (pairChannelPMF n W₁) (r₁ ^ n) c d +
      mixedAverageThresholdError (codewordPMF n q) (codewordPMF n p)
        (pairChannelPMF n W₂) (r₂ ^ n) d c +
      pairMixedAverageThresholdError (codewordPMF n p) (codewordPMF n q)
        (codewordPMF n t) (tripleChannelPMF n W₃) (r₃ ^ n) c d e +
      mixedAverageThresholdError (codewordPMF n t) (codewordPMF n q)
        (pairChannelPMF n W₄) (r₄ ^ n) e d ≤
      2 * ((trueThresholdMass (codewordPMF n p)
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
        ((M₂ - 1 : ℕ) : ℝ≥0∞) * ((r₄ : ℝ≥0∞) ^ n)⁻¹)) := by
  classical
  let PC := codewordPMF n p
  let QD := codewordPMF n q
  let TE := codewordPMF n t
  let bc : Set (Fin Mc → Fin n → A) := {c | (n : ℝ) * Qc < finiteBookCost costC c}
  let bd : Set (Fin Mp → Fin n → S) := {d | (n : ℝ) * Qp < finiteBookCost costP d}
  let be : Set (Fin M₂ → Fin n → U) := {e | (n : ℝ) * Q₂ < finiteBookCost cost₂ e}
  let G : Set (((Fin Mc → Fin n → A) × (Fin Mp → Fin n → S)) ×
    (Fin M₂ → Fin n → U)) := {z | z.1.1 ∉ bc ∧ z.1.2 ∉ bd ∧ z.2 ∉ be}
  have hcTail : (piPMF (fun _ : Fin Mc ↦ PC)).toMeasure bc ≤
      ENNReal.ofReal (BC ^ 2 /
        ((Mc : ℝ) * (Qc - ∫ a, costC a ∂p.toMeasure) ^ 2)) :=
    bookCost_tail_le p hcostC hBC hn hgapC
  have hdTail : (piPMF (fun _ : Fin Mp ↦ QD)).toMeasure bd ≤
      ENNReal.ofReal (BP ^ 2 /
        ((Mp : ℝ) * (Qp - ∫ s, costP s ∂q.toMeasure) ^ 2)) :=
    bookCost_tail_le q hcostP hBP hn hgapP
  have heTail : (piPMF (fun _ : Fin M₂ ↦ TE)).toMeasure be ≤
      ENNReal.ofReal (B₂ ^ 2 /
        ((M₂ : ℝ) * (Q₂ - ∫ u, cost₂ u ∂t.toMeasure) ^ 2)) :=
    bookCost_tail_le t hcost₂ hB₂ hn hgap₂
  have hZ : (1 / 2 : ℝ≥0∞) ≤ ∑' z, G.indicator
      (tripleBookPMF PC QD TE) z := by
    exact half_le_nestedTripleGoodMass
      (piPMF (fun _ : Fin Mc ↦ PC)) (piPMF (fun _ : Fin Mp ↦ QD))
      (piPMF (fun _ : Fin M₂ ↦ TE)) bc bd be hcTail hdTail heTail hmass
  have hg : ∃ z ∈ G, tripleBookPMF PC QD TE z ≠ 0 :=
    exists_mem_good_of_indicator_tsum_pos _ _ (lt_of_lt_of_le (by norm_num) hZ)
  obtain ⟨c, d, e, hgood, herr⟩ :=
    exists_common_triple_on_good_four_mixedAverageThresholdError_le_inv
      PC QD TE (pairChannelPMF n W₁) (pow_pos hr₁ n)
      (pairChannelPMF n W₂) (pow_pos hr₂ n)
      (tripleChannelPMF n W₃) (pow_pos hr₃ n)
      (pairChannelPMF n W₄) (pow_pos hr₄ n) (fun c d e ↦ c ∉ bc ∧ d ∉ bd ∧ e ∉ be) hg
  have hscale : (∑' z, G.indicator (tripleBookPMF PC QD TE) z)⁻¹ *
      ((trueThresholdMass PC (mixtureChannel QD (pairChannelPMF n W₁)) (r₁ ^ n) +
        ((Mc - 1 : ℕ) : ℝ≥0∞) * (((r₁ ^ n : ℝ≥0) : ℝ≥0∞))⁻¹) +
      (trueThresholdMass QD (mixtureChannel PC (pairChannelPMF n W₂)) (r₂ ^ n) +
        ((Mp - 1 : ℕ) : ℝ≥0∞) * (((r₂ ^ n : ℝ≥0) : ℝ≥0∞))⁻¹) +
      (trueThresholdMass PC (mixtureChannel (pairPMF QD TE)
        (pairContextChannel (tripleChannelPMF n W₃))) (r₃ ^ n) +
        ((Mc - 1 : ℕ) : ℝ≥0∞) * (((r₃ ^ n : ℝ≥0) : ℝ≥0∞))⁻¹) +
      (trueThresholdMass TE (mixtureChannel QD (pairChannelPMF n W₄)) (r₄ ^ n) +
        ((M₂ - 1 : ℕ) : ℝ≥0∞) * (((r₄ ^ n : ℝ≥0) : ℝ≥0∞))⁻¹)) ≤
      2 * ((trueThresholdMass PC (mixtureChannel QD (pairChannelPMF n W₁)) (r₁ ^ n) +
        ((Mc - 1 : ℕ) : ℝ≥0∞) * (((r₁ ^ n : ℝ≥0) : ℝ≥0∞))⁻¹) +
      (trueThresholdMass QD (mixtureChannel PC (pairChannelPMF n W₂)) (r₂ ^ n) +
        ((Mp - 1 : ℕ) : ℝ≥0∞) * (((r₂ ^ n : ℝ≥0) : ℝ≥0∞))⁻¹) +
      (trueThresholdMass PC (mixtureChannel (pairPMF QD TE)
        (pairContextChannel (tripleChannelPMF n W₃))) (r₃ ^ n) +
        ((Mc - 1 : ℕ) : ℝ≥0∞) * (((r₃ ^ n : ℝ≥0) : ℝ≥0∞))⁻¹) +
      (trueThresholdMass TE (mixtureChannel QD (pairChannelPMF n W₄)) (r₄ ^ n) +
        ((M₂ - 1 : ℕ) : ℝ≥0∞) * (((r₄ ^ n : ℝ≥0) : ℝ≥0∞))⁻¹)) := by
    apply mul_le_mul_left _ _
    have hi := ENNReal.inv_le_inv.mpr hZ
    simpa [div_eq_mul_inv] using hi
  refine ⟨c, d, e, ?_, herr.trans hscale |>.trans_eq ?_⟩
  · change finiteBookCost costC c ≤ (n : ℝ) * Qc ∧
      finiteBookCost costP d ≤ (n : ℝ) * Qp ∧
      finiteBookCost cost₂ e ≤ (n : ℝ) * Q₂
    simpa only [G, bc, bd, be, Set.mem_setOf_eq, not_lt] using hgood
  · simp only [PC, QD, TE, mixtureChannel_pairChannelPMF_eq,
      mixtureChannel_pairContextTripleChannelPMF_eq, ENNReal.coe_pow]


namespace PhysicalPower

open GaussianZ.InformationApproximation GaussianZ.GaussianEnsemble.PowerSelection
open GaussianZ.FiniteCode

/-- The actual finite real alphabet generated by the saturated dyadic
quantizer, with its Gaussian pre-selection law. -/
noncomputable def quantizedGaussianPMF (v : ℝ≥0) (k : ℕ) :
    PMF (PhysicalQuantizerAlphabet k) :=
  ((gaussianReal 0 v).map (physicalQuantizerSymbol k)).toPMF

/-- Squared physical magnitude on a finite real input symbol. -/
noncomputable def physicalCost {k : ℕ} (x : PhysicalQuantizerAlphabet k) : ℝ :=
  ‖(x : ℝ)‖ ^ 2

lemma norm_physicalQuantizer_le_nat (k : ℕ) (x : ℝ) :
    ‖physicalQuantizer k x‖ ≤ (k : ℝ) := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  simp only [Real.norm_eq_abs, physicalQuantizer, abs_div, abs_of_pos hp]
  calc
    |(physicalQuantizerIndex k x : ℝ)| / (2 : ℝ) ^ k ≤
        (physicalQuantizerBound k : ℝ) / (2 : ℝ) ^ k := by
      exact div_le_div_of_nonneg_right (physicalQuantizerIndex_cast_abs_le k x) hp.le
    _ = (k : ℝ) := by
      simp only [physicalQuantizerBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp

lemma physicalCost_nonneg {k : ℕ} (x : PhysicalQuantizerAlphabet k) :
    0 ≤ physicalCost x := sq_nonneg _

lemma physicalCost_le {k : ℕ} (x : PhysicalQuantizerAlphabet k) :
    physicalCost x ≤ (k : ℝ) ^ 2 := by
  rcases x with ⟨x, ⟨y, rfl⟩⟩
  change ‖physicalQuantizer k y‖ ^ 2 ≤ (k : ℝ) ^ 2
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_physicalQuantizer_le_nat k y) 2

/-- Expected quantized squared magnitude is bounded by the original Gaussian
variance, uniformly in the finite grid. -/
lemma integral_physicalCost_quantizedGaussianPMF_le (v : ℝ≥0) (k : ℕ) :
    (∫ x, physicalCost x ∂(quantizedGaussianPMF v k).toMeasure) ≤ (v : ℝ) := by
  rw [quantizedGaussianPMF, Measure.toPMF_toMeasure,
    integral_map (measurable_physicalQuantizerSymbol k).aemeasurable
      (measurable_of_finite physicalCost).aestronglyMeasurable]
  change (∫ x, ‖physicalQuantizer k x‖ ^ 2 ∂gaussianReal 0 v) ≤ (v : ℝ)
  calc
    (∫ x, ‖physicalQuantizer k x‖ ^ 2 ∂gaussianReal 0 v) ≤
        ∫ x, ‖x‖ ^ 2 ∂gaussianReal 0 v :=
      integral_sq_norm_physicalQuantizer_le _ _
        (by simpa only [Real.norm_eq_abs, sq_abs] using integrable_sq_gaussianReal_zero v)
    _ = (v : ℝ) := by
      simpa only [Real.norm_eq_abs, sq_abs] using integral_sq_gaussianReal_zero v

/-- Preserve only the Gaussian input second moment, not Gaussianity of any
selected codeword. -/
lemma quantizedGaussianPMF_cost_gap {v : ℝ≥0} {Q : ℝ} (h : (v : ℝ) < Q) (k : ℕ) :
    0 < Q - ∫ x, physicalCost x ∂(quantizedGaussianPMF v k).toMeasure := by

  have hle := integral_physicalCost_quantizedGaussianPMF_le v k
  linarith

/-- A power-tail bound using only the nominal Gaussian variance, hence with
no integral left in its numerical denominator. -/
lemma physicalBookCost_tail_le {v : ℝ≥0} {Q : ℝ} {Mc n k : ℕ} [NeZero Mc]
    (hvQ : (v : ℝ) < Q) (hn : 0 < n) :
    (piPMF (fun _ : Fin Mc ↦ codewordPMF n (quantizedGaussianPMF v k))).toMeasure
      {c | (n : ℝ) * Q < finiteBookCost physicalCost c} ≤
      ENNReal.ofReal (((k : ℝ) ^ 2) ^ 2 /
        ((Mc : ℝ) * (Q - (v : ℝ)) ^ 2)) := by
  have hgap := quantizedGaussianPMF_cost_gap hvQ k
  have htail := bookCost_tail_le (M := Mc) (quantizedGaussianPMF v k)
    physicalCost_nonneg physicalCost_le hn hgap
  apply htail.trans
  apply ENNReal.ofReal_le_ofReal
  have hmean : (0 : ℝ) ≤ ∫ x, physicalCost x ∂(quantizedGaussianPMF v k).toMeasure := by
    apply integral_nonneg
    intro x
    exact physicalCost_nonneg x
  have hle := integral_physicalCost_quantizedGaussianPMF_le v k
  have hM : (0 : ℝ) < Mc := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne Mc))
  have hqv : 0 < Q - (v : ℝ) := sub_pos.mpr hvQ
  have hμ : 0 < Q - ∫ x, physicalCost x ∂(quantizedGaussianPMF v k).toMeasure := hgap
  have hμle : Q - (v : ℝ) ≤ Q - ∫ x, physicalCost x ∂(quantizedGaussianPMF v k).toMeasure := by
    linarith
  have hB : (0 : ℝ) ≤ ((k : ℝ) ^ 2) ^ 2 := sq_nonneg _
  apply div_le_div_of_nonneg_left hB (by positivity)
  apply mul_le_mul_of_nonneg_left _ hM.le
  exact (sq_le_sq₀ hqv.le hgap.le).2 hμle

/-- Embed one finite-alphabet block codeword as an actual operational real
block. -/
noncomputable def physicalBlockEmbedding {k n : ℕ}
    (x : Fin n → PhysicalQuantizerAlphabet k) : Block n :=
  WithLp.toLp 2 (fun i ↦ (x i : ℝ))

/-- The selected-book square-cost is exactly public `bookEnergy` after the
real block embedding. -/
lemma bookEnergy_physicalBlockEmbedding {Mc n k : ℕ} [NeZero Mc]
    (c : Fin Mc → Fin n → PhysicalQuantizerAlphabet k) :
    bookEnergy (fun m ↦ physicalBlockEmbedding (c m)) = finiteBookCost physicalCost c := by
  unfold bookEnergy finiteBookCost codewordCost physicalBlockEmbedding physicalCost
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  simpa only [WithLp.ofLp_toLp] using
    (EuclideanSpace.real_norm_sq_eq
      (WithLp.toLp 2 (fun i ↦ (c m i : ℝ)) : Block n))
    |>.trans (by simp only [Real.norm_eq_abs, sq_abs])


/-- The explicit real power-tail majorant vanishes as book cardinality grows. -/
lemma tendsto_physical_power_majorant {v : ℝ≥0} {Q : ℝ}
    (Mc : ℕ → ℕ) (k : ℕ) (hvQ : (v : ℝ) < Q)
    (hMc : Tendsto (fun n ↦ (Mc n : ℝ)) atTop atTop) :
    Tendsto (fun n ↦ ((k : ℝ) ^ 2) ^ 2 /
      ((Mc n : ℝ) * (Q - (v : ℝ)) ^ 2)) atTop (nhds 0) := by
  have hg : 0 < (Q - (v : ℝ)) ^ 2 := sq_pos_of_pos (sub_pos.mpr hvQ)
  have hden : Tendsto (fun n ↦ (Mc n : ℝ) * (Q - (v : ℝ)) ^ 2) atTop atTop :=
    hMc.atTop_mul_const hg
  exact tendsto_const_nhds.div_atTop hden

/-- Quantized-Gaussian selected-book energy is good with probability tending
to one, with the complementary probability shown here to tend to zero. -/
lemma tendsto_physicalBookCost_bad {v : ℝ≥0} {Q : ℝ}
    (Mc : ℕ → ℕ) (k : ℕ) [∀ n, NeZero (Mc n)] (hvQ : (v : ℝ) < Q)
    (hMc : Tendsto (fun n ↦ (Mc n : ℝ)) atTop atTop) :
    Tendsto (fun n ↦
      (piPMF (fun _ : Fin (Mc n) ↦ codewordPMF n (quantizedGaussianPMF v k))).toMeasure
        {c | (n : ℝ) * Q < finiteBookCost physicalCost c}) atTop (nhds 0) := by
  have hreal := tendsto_physical_power_majorant Mc k hvQ hMc
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal hreal)
  · exact Eventually.of_forall fun n ↦ bot_le
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact physicalBookCost_tail_le (Mc := Mc n) hvQ hn

lemma tendsto_dmcMessageCount_atTop {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n ↦ (dmcMessageCount R n : ℝ)) atTop atTop := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) * R) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hR
  have he : Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) * R)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hn
  exact tendsto_atTop_mono (fun n ↦ (exp_lt_dmcMessageCount R n).le) he

/-- Specialization to the exact natural-log finite-cardinality rates used by
the information construction. -/
lemma tendsto_physicalBookCost_bad_dmcMessageCount {v : ℝ≥0} {Q R : ℝ}
    (k : ℕ) (hvQ : (v : ℝ) < Q) (hR : 0 < R) :
    Tendsto (fun n ↦
      (piPMF (fun _ : Fin (dmcMessageCount R n) ↦
        codewordPMF n (quantizedGaussianPMF v k))).toMeasure
        {c | (n : ℝ) * Q < finiteBookCost physicalCost c}) atTop (nhds 0) :=
  tendsto_physicalBookCost_bad (dmcMessageCount R) k hvQ
    (tendsto_dmcMessageCount_atTop hR)

lemma eventually_add_three_le_half {βc βp β₂ : ℕ → ℝ≥0∞}
    (hc : Tendsto βc atTop (nhds 0)) (hp : Tendsto βp atTop (nhds 0))
    (h₂ : Tendsto β₂ atTop (nhds 0)) :
    ∀ᶠ n in atTop, βc n + βp n + β₂ n ≤ 1 / 2 := by
  have h := (hc.add hp).add h₂
  simp only [add_zero] at h
  filter_upwards [h.eventually (Iio_mem_nhds
    (show (0 : ℝ≥0∞) < 1 / 2 by norm_num))] with n hn
  exact hn.le

end PhysicalPower

end
end GaussianZ.FiniteDMC
