import Mathlib

/-!
# Finite-message coding semantics for the Gaussian-Z converse

This module is independent of `gaussian_z_extensions.lean`. Messages have
actual finite cardinalities, equiprobable laws, independent private encoder
sources, deterministic receiver-own-output decoders, and average total block
power. Mutual information is a KL divergence, not an unconstrained scalar.

Uniform-message Fano and Markov data processing are both proved below;
there is no project-specific information-theoretic axiom. The Markov proof
uses standard-Borel regular conditional distributions, with its scope made
explicit. Source references are recorded in the integration audit. Decoder data processing is proved here from
Mathlib's KL data-processing theorem.
-/

namespace GaussianZ.FiniteCode

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Mutual information `KL(P_(X,Y) || P_X ⊗ P_Y)` in nats. -/
noncomputable def mutualInformation
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) (X₀ : Ω → X) (Y₀ : Ω → Y) : ℝ≥0∞ :=
  InformationTheory.klDiv (μ.map fun ω ↦ (X₀ ω, Y₀ ω))
    ((μ.map X₀).prod (μ.map Y₀))

/-- Applying a deterministic function to the second variable cannot increase
mutual information. No Markov or finiteness assumption is needed. -/
theorem mutualInformation_map_right_le
    {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → X) (Y₀ : Ω → Y) (d : Y → Z)
    (hW : Measurable W) (hY : Measurable Y₀) (hd : Measurable d) :
    mutualInformation μ W (d ∘ Y₀) ≤ mutualInformation μ W Y₀ := by
  let T : X × Y → X × Z := fun p ↦ (p.1, d p.2)
  have hT : Measurable T := measurable_fst.prodMk (hd.comp measurable_snd)
  have hj : Measurable (fun ω ↦ (W ω, Y₀ ω)) := hW.prodMk hY
  have hjoint : μ.map (fun ω ↦ (W ω, (d ∘ Y₀) ω)) =
      (μ.map fun ω ↦ (W ω, Y₀ ω)).map T := by
    rw [Measure.map_map hT hj]
    rfl
  have hproduct : (μ.map W).prod (μ.map (d ∘ Y₀)) =
      Measure.map T ((μ.map W).prod (μ.map Y₀)) := by
    rw [show μ.map (d ∘ Y₀) = (μ.map Y₀).map d from
      (Measure.map_map hd hY).symm]
    change (μ.map W).prod ((μ.map Y₀).map d) =
      Measure.map (Prod.map (id : X → X) d) ((μ.map W).prod (μ.map Y₀))
    simpa only [Measure.map_id] using
      (Measure.map_prod_map (μ.map W) (μ.map Y₀) measurable_id hd)
  rw [mutualInformation, mutualInformation, hjoint, hproduct]
  exact InformationTheory.klDiv_map_le _ _ hT

/-- Independence makes the joint law exactly the product reference, hence KL
mutual information vanishes. -/
theorem mutualInformation_eq_zero_of_indepFun
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X₀ : Ω → X) (Y₀ : Ω → Y)
    (hX : Measurable X₀) (hY : Measurable Y₀) (hindep : IndepFun X₀ Y₀ μ) :
    mutualInformation μ X₀ Y₀ = 0 := by
  unfold mutualInformation
  rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hindep]
  exact InformationTheory.klDiv_self _

/-- Constant variables carry zero mutual information. This also makes the
finiteness fields in the singleton code below checkable rather than vacuous. -/
theorem mutualInformation_const
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : X) (y : Y) :
    mutualInformation μ (fun _ ↦ x) (fun _ ↦ y) = 0 := by
  simp [mutualInformation, Measure.map_const, Measure.dirac_prod_dirac]

/-- Equiprobable messages on `Fin M`. Positivity is carried by `NeZero M`. -/
noncomputable def uniformMessageLaw (M : ℕ) [NeZero M] : Measure (Fin M) :=
  Measure.uniformOfFinset Finset.univ

namespace FanoCore

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-- Equiprobable messages on `Fin M`; `NeZero M` excludes the empty alphabet. -/
noncomputable def uniformMessageLaw (M : ℕ) [NeZero M] : Measure (Fin M) :=
  Measure.uniformOfFinset Finset.univ

/-- Mutual information as the KL divergence of a joint law against its product
of marginals. -/
noncomputable def mutualInformation
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) (X₀ : Ω → X) (Y₀ : Ω → Y) : ℝ≥0∞ :=
  InformationTheory.klDiv (μ.map fun ω ↦ (X₀ ω, Y₀ ω))
    ((μ.map X₀).prod (μ.map Y₀))

lemma toReal_rnDeriv_singleton
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν]
    (hμν : μ ≪ ν) (x : α) (hνx : ν.real {x} ≠ 0) :
    (μ.rnDeriv ν x).toReal = μ.real {x} / ν.real {x} := by
  have h := Measure.setIntegral_toReal_rnDeriv hμν ({x} : Set α)
  rw [integral_singleton, smul_eq_mul] at h
  apply (eq_div_iff hνx).2
  simpa [mul_comm] using h

lemma bernoulliMeasure_absolutelyContinuous
    (p q : unitInterval) (hq₀ : 0 < q) (hq₁ : q < 1) :
    Ber(true, false, p) ≪ Ber(true, false, q) := by
  classical
  have hqt : (↑(unitInterval.toNNReal q) : ℝ≥0∞) ≠ 0 := by
    intro h
    have h' := congrArg ENNReal.toReal h
    have hqreal : (0 : ℝ) < q := unitInterval.coe_pos.mpr hq₀
    simp at h'
    exact (ne_of_gt hq₀) h'
  have hqf : (↑(unitInterval.toNNReal (unitInterval.symm q)) : ℝ≥0∞) ≠ 0 := by
    intro h
    have h' := congrArg ENNReal.toReal h
    have hqreal : (0 : ℝ) < 1 - q := sub_pos.mpr (unitInterval.coe_lt_one.mpr hq₁)
    simp at h'
    have h'' : (1 : ℝ) - q = 0 := by simpa using h'
    exact (ne_of_gt hqreal) h''
  refine Measure.AbsolutelyContinuous.mk ?_
  intro s hs hzero
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · simp [bernoulliMeasure_apply_of_mem_of_mem q hs ht hf] at hzero
  · rw [bernoulliMeasure_apply_of_mem_of_notMem q hs ht hf] at hzero
    exact (hqt hzero).elim
  · rw [bernoulliMeasure_apply_of_notMem_of_mem q hs ht hf] at hzero
    exact (hqf hzero).elim
  · simp [bernoulliMeasure_apply_of_notMem_of_notMem p hs ht hf]

lemma llr_bernoulliMeasure_true
    (p q : unitInterval) (hq₀ : 0 < q) (hq₁ : q < 1) :
    llr Ber(true, false, p) Ber(true, false, q) true =
      Real.log ((p : ℝ) / (q : ℝ)) := by
  have hac := bernoulliMeasure_absolutelyContinuous p q hq₀ hq₁
  rw [llr, toReal_rnDeriv_singleton hac true (by simp [ne_of_gt hq₀])]
  simp

lemma llr_bernoulliMeasure_false
    (p q : unitInterval) (hq₀ : 0 < q) (hq₁ : q < 1) :
    llr Ber(true, false, p) Ber(true, false, q) false =
      Real.log ((1 - (p : ℝ)) / (1 - (q : ℝ))) := by
  have hac := bernoulliMeasure_absolutelyContinuous p q hq₀ hq₁
  have hq' : (1 : ℝ) - q ≠ 0 :=
    ne_of_gt (sub_pos.mpr (unitInterval.coe_lt_one.mpr hq₁))
  rw [llr, toReal_rnDeriv_singleton hac false (by simp [hq'])]
  simp

lemma toReal_klDiv_bernoulliMeasure
    (p q : unitInterval) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (InformationTheory.klDiv Ber(true, false, p) Ber(true, false, q)).toReal =
      (p : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) +
        (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - (q : ℝ))) := by
  have hac := bernoulliMeasure_absolutelyContinuous p q hq₀ hq₁
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp),
    integral_bernoulliMeasure, llr_bernoulliMeasure_true p q hq₀ hq₁,
    llr_bernoulliMeasure_false p q hq₀ hq₁]
  rfl

instance uniformMessageLaw_isProbability (M : ℕ) [NeZero M] :
    IsProbabilityMeasure (uniformMessageLaw M) where
  measure_univ := by
    have hM : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne M
    simpa [uniformMessageLaw, Measure.uniformOfFinset_apply] using
      (ENNReal.div_self hM (by simp : (M : ℝ≥0∞) ≠ ∞))

@[simp] lemma uniformMessageLaw_apply_singleton (M : ℕ) [NeZero M] (w : Fin M) :
    uniformMessageLaw M {w} = (M : ℝ≥0∞)⁻¹ := by
  simp [uniformMessageLaw]

lemma uniform_prod_diagonal_real (M : ℕ) [NeZero M]
    (ρ : Measure (Fin M)) [IsProbabilityMeasure ρ] :
    ((uniformMessageLaw M).prod ρ).real {p | p.1 = p.2} = 1 / (M : ℝ) := by
  have hdiag : ((uniformMessageLaw M).prod ρ) {p | p.1 = p.2} =
      (M : ℝ≥0∞)⁻¹ := by
    rw [Measure.prod_apply (by measurability)]
    have hsec (w : Fin M) : Prod.mk w ⁻¹' {p | p.1 = p.2} = {w} := by
      ext v
      simp
    simp_rw [hsec]
    rw [lintegral_fintype]
    simp [uniformMessageLaw, ← Finset.sum_mul]
  rw [measureReal_def, hdiag]
  simp [ENNReal.toReal_inv, one_div]

lemma uniform_prod_mismatch_real (M : ℕ) [NeZero M]
    (ρ : Measure (Fin M)) [IsProbabilityMeasure ρ] :
    ((uniformMessageLaw M).prod ρ).real {p | p.1 ≠ p.2} = 1 - 1 / (M : ℝ) := by
  have hset : {p : Fin M × Fin M | p.1 ≠ p.2} = {p | p.1 = p.2}ᶜ := by
    ext p
    simp
  rw [hset, probReal_compl_eq_one_sub (by measurability), uniform_prod_diagonal_real]

lemma klDiv_ne_top_of_finite_support
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ a, μ {a} ≠ 0 → ν {a} ≠ 0) :
    InformationTheory.klDiv μ ν ≠ ∞ := by
  rw [InformationTheory.klDiv_ne_top_iff]
  constructor
  · rw [← μ.sum_smul_dirac]
    apply Measure.absolutelyContinuous_sum_left
    intro a
    by_cases ha : μ {a} = 0
    · simp [ha]
    · have hda : Measure.dirac a ≪ ν := by
        refine Measure.AbsolutelyContinuous.mk ?_
        intro s hs hνs
        have haS : a ∉ s := by
          intro haS
          have hle : ν {a} ≤ ν s := measure_mono (Set.singleton_subset_iff.mpr haS)
          rw [hνs] at hle
          exact h a ha (nonpos_iff_eq_zero.mp hle)
        simp [Measure.dirac_apply' _ hs, haS]
      exact hda.smul_left (μ {a})
  · exact Integrable.of_finite

lemma klDiv_joint_prod_ne_top_of_uniform_fst (M : ℕ) [NeZero M]
    (P : Measure (Fin M × Fin M)) [IsProbabilityMeasure P]
    (hfst : P.map Prod.fst = uniformMessageLaw M) :
    InformationTheory.klDiv P ((P.map Prod.fst).prod (P.map Prod.snd)) ≠ ∞ := by
  rw [hfst]
  apply klDiv_ne_top_of_finite_support
  rintro ⟨w, z⟩ hPwz
  have hz : (P.map Prod.snd) {z} ≠ 0 := by
    intro hz
    apply hPwz
    have hle : P {(w, z)} ≤ P (Prod.snd ⁻¹' {z}) := measure_mono (by simp)
    rw [← Measure.map_apply measurable_snd (measurableSet_singleton z), hz] at hle
    exact nonpos_iff_eq_zero.mp hle
  have hset : ({(w, z)} : Set (Fin M × Fin M)) = {w} ×ˢ {z} := by
    ext p
    simp [Prod.ext_iff]
  rw [hset, Measure.prod_prod, uniformMessageLaw_apply_singleton]
  exact mul_ne_zero (by simp) hz

/-- Boolean reconstruction mismatch; `true` represents an error. -/
def mismatch (M : ℕ) (p : Fin M × Fin M) : Bool := decide (p.1 ≠ p.2)

lemma hasLaw_mismatch (M : ℕ)
    (P : Measure (Fin M × Fin M)) [IsProbabilityMeasure P] :
    HasLaw (mismatch M) Ber(true, false,
      ⟨P.real {p : Fin M × Fin M | p.1 ≠ p.2}, by simp⟩) P := by
  have h := hasLaw_indicator_one_bernoulliMeasure (P := P) (M := Bool)
    (s := {p : Fin M × Fin M | p.1 ≠ p.2}) (by measurability)
  refine ⟨(measurable_of_finite _).aemeasurable, ?_⟩
  have hfun : mismatch M =
      {p : Fin M × Fin M | p.1 ≠ p.2}.indicator (1 : Fin M × Fin M → Bool) := by
    funext p
    by_cases hp : p.1 ≠ p.2 <;>
      simp [mismatch, hp, Bool.one_eq_true, Bool.zero_eq_false]
  rw [hfun]
  simpa only [Bool.one_eq_true, Bool.zero_eq_false] using h.map_eq

/-- The binary-KL calculation behind Fano, in natural logarithms.  Here
`q = 1 - 1/M` is the mismatch probability of a guess independent of a
uniform message. -/
lemma binary_fano_algebra (M : ℕ) (hM : 1 < M) (e q : ℝ)
    (he₀ : 0 ≤ e) (he₁ : e ≤ 1) (hq : q = 1 - 1 / (M : ℝ)) :
    e * Real.log (e / q) + (1 - e) * Real.log ((1 - e) / (1 - q)) =
      Real.log M - Real.binEntropy e - e * Real.log ((M : ℝ) - 1) := by
  have hm₀ : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_lt_of_lt hM)
  have hm₁ : (1 : ℝ) < M := by exact_mod_cast hM
  have hmne : (M : ℝ) ≠ 0 := ne_of_gt hm₀
  have hm₁ne : (M : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hm₁)
  have hq' : q = ((M : ℝ) - 1) / M := by rw [hq]; field_simp
  have hqc : 1 - q = 1 / (M : ℝ) := by rw [hq]; ring
  have hq₀ : q ≠ 0 := by rw [hq']; exact div_ne_zero hm₁ne hmne
  have hqc₀ : 1 - q ≠ 0 := by rw [hqc]; exact one_div_ne_zero hmne
  by_cases he₀' : e = 0
  · subst e
    rw [hqc, hq']
    simp [Real.binEntropy, Real.log_div, hmne, hm₁ne]
  by_cases he₁' : e = 1
  · subst e
    rw [hqc, hq']
    simp [Real.binEntropy, Real.log_div, hmne, hm₁ne]
  have he₀pos : 0 < e := lt_of_le_of_ne he₀ (Ne.symm he₀')
  have he₁lt : e < 1 := lt_of_le_of_ne he₁ he₁'
  have hec : 1 - e ≠ 0 := ne_of_gt (sub_pos.mpr he₁lt)
  rw [Real.log_div he₀' hq₀, Real.log_div hec hqc₀, hqc, hq',
    Real.log_div hm₁ne hmne, one_div, Real.log_inv]
  simp only [Real.binEntropy, Real.log_inv]
  ring

/-- Sharp finite Fano inequality for a pair whose first marginal is uniform.
The right-hand side is actual KL mutual information; no entropy placeholder or
separate finiteness assumption is used. -/
theorem fano_uniform_pair (M : ℕ) [NeZero M]
    (P : Measure (Fin M × Fin M)) [IsProbabilityMeasure P]
    (hfst : P.map Prod.fst = uniformMessageLaw M) :
    Real.log M ≤
      (InformationTheory.klDiv P ((P.map Prod.fst).prod (P.map Prod.snd))).toReal +
        Real.binEntropy (P.real {p | p.1 ≠ p.2}) +
          P.real {p | p.1 ≠ p.2} * Real.log M := by
  by_cases hMone : M = 1
  · subst M
    have herr : {p : Fin 1 × Fin 1 | p.1 ≠ p.2} = ∅ := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact Subsingleton.elim _ _
    have he : P.real {p : Fin 1 × Fin 1 | p.1 ≠ p.2} = 0 := by
      rw [herr]
      exact measureReal_empty
    simp [he]
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hM : 1 < M := by omega
  let Q : Measure (Fin M × Fin M) := (P.map Prod.fst).prod (P.map Prod.snd)
  let e : unitInterval := ⟨P.real {p | p.1 ≠ p.2}, by simp⟩
  let q : unitInterval := ⟨Q.real {p | p.1 ≠ p.2}, by simp⟩
  have hQerr : Q.real {p | p.1 ≠ p.2} = 1 - 1 / (M : ℝ) := by
    dsimp [Q]
    rw [hfst]
    exact uniform_prod_mismatch_real M (P.map Prod.snd)
  have hqreal : (q : ℝ) = 1 - 1 / (M : ℝ) := hQerr
  have hm₀ : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hm₁ : (1 : ℝ) < M := by exact_mod_cast hM
  have hinvpos : (0 : ℝ) < 1 / (M : ℝ) := one_div_pos.mpr hm₀
  have hinvlt : 1 / (M : ℝ) < 1 := (div_lt_one hm₀).mpr hm₁
  have hq₀ : 0 < q := by
    rw [← unitInterval.coe_pos, hqreal]
    linarith
  have hq₁ : q < 1 := by
    rw [← unitInterval.coe_lt_one, hqreal]
    linarith
  have hPmap := (hasLaw_mismatch M P).map_eq
  have hQmap : Q.map (mismatch M) = Ber(true, false, q) := by
    exact (hasLaw_mismatch M Q).map_eq
  have hDP := InformationTheory.klDiv_map_le P Q (measurable_of_finite (mismatch M))
  rw [hPmap, hQmap] at hDP
  have hfinite : InformationTheory.klDiv P Q ≠ ∞ := by
    exact klDiv_joint_prod_ne_top_of_uniform_fst M P hfst
  have hreal := ENNReal.toReal_mono hfinite hDP
  rw [toReal_klDiv_bernoulliMeasure e q hq₀ hq₁,
    binary_fano_algebra M hM (e : ℝ) (q : ℝ) e.2.1 e.2.2 hqreal] at hreal
  have hlog : Real.log ((M : ℝ) - 1) ≤ Real.log M :=
    Real.log_le_log (sub_pos.mpr hm₁) (by linarith)
  change Real.log M - Real.binEntropy (P.real {p | p.1 ≠ p.2}) -
      P.real {p | p.1 ≠ p.2} * Real.log ((M : ℝ) - 1) ≤
    (InformationTheory.klDiv P ((P.map Prod.fst).prod (P.map Prod.snd))).toReal at hreal
  have henonneg : 0 ≤ P.real {p | p.1 ≠ p.2} := measureReal_nonneg
  nlinarith


/-- Fano for a uniform finite message and a measurable reconstruction. -/
theorem fano_uniform_reconstruction
    {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    {M : ℕ} [NeZero M] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Fin M) (Y : Ω → 𝒴) (decoder : 𝒴 → Fin M)
    (hW : Measurable W) (hY : Measurable Y) (hd : Measurable decoder)
    (huniform : μ.map W = uniformMessageLaw M) :
    Real.log M ≤ (mutualInformation μ W (decoder ∘ Y)).toReal +
      Real.binEntropy (μ.real {ω | decoder (Y ω) ≠ W ω}) +
      μ.real {ω | decoder (Y ω) ≠ W ω} * Real.log M := by
  let T : Ω → Fin M := decoder ∘ Y
  let J : Ω → Fin M × Fin M := fun ω ↦ (W ω, T ω)
  let P : Measure (Fin M × Fin M) := μ.map J
  have hT : Measurable T := hd.comp hY
  have hJ : Measurable J := hW.prodMk hT
  have hfst : P.map Prod.fst = μ.map W := by
    dsimp [P]
    rw [Measure.map_map measurable_fst hJ]
    rfl
  have hsnd : P.map Prod.snd = μ.map T := by
    dsimp [P]
    rw [Measure.map_map measurable_snd hJ]
    rfl
  have herr : P.real {p : Fin M × Fin M | p.1 ≠ p.2} =
      μ.real {ω | T ω ≠ W ω} := by
    dsimp [P]
    rw [map_measureReal_apply hJ (by measurability)]
    simp [J, ne_comm]
  have hF := fano_uniform_pair M P (hfst.trans huniform)
  rw [hfst, hsnd, herr] at hF
  simpa [P, J, T, mutualInformation, Function.comp_def] using hF

#print axioms GaussianZ.FiniteCode.FanoCore.toReal_klDiv_bernoulliMeasure
#print axioms GaussianZ.FiniteCode.FanoCore.klDiv_ne_top_of_finite_support
#print axioms GaussianZ.FiniteCode.FanoCore.uniform_prod_diagonal_real
#print axioms GaussianZ.FiniteCode.FanoCore.fano_uniform_pair
#print axioms GaussianZ.FiniteCode.FanoCore.fano_uniform_reconstruction

end
end FanoCore


namespace MarkovDPI

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-- KL mutual information, allowing `∞`. -/
noncomputable def mi
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) (X₀ : Ω → X) (Y₀ : Ω → Y) : ℝ≥0∞ :=
  InformationTheory.klDiv (μ.map fun ω ↦ (X₀ ω, Y₀ ω))
    ((μ.map X₀).prod (μ.map Y₀))

/-- Reassociate and swap a `(W,X),Y` triple to `((X,Y),W)`. -/
def tripleReorder {W X Y : Type*} [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace Y] : (W × X) × Y ≃ᵐ (X × Y) × W where
  toFun p := ((p.1.2, p.2), p.1.1)
  invFun p := ((p.2, p.1.1), p.1.2)
  left_inv p := by rfl
  right_inv p := by rfl
  measurable_toFun := by
    exact (measurable_fst.snd.prodMk measurable_snd).prodMk measurable_fst.fst
  measurable_invFun := by
    exact (measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd

variable {Ω 𝒲 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [MeasurableSpace 𝒲] [StandardBorelSpace 𝒲] [Nonempty 𝒲]
  [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Ω → 𝒲} {X : Ω → 𝒳} {Y : Ω → 𝒴}

lemma reference_transport (hW : Measurable W) (hX : Measurable X) (hY : Measurable Y) :
    (((μ.map fun ω ↦ (W ω, X ω)).prod (μ.map Y)).map (tripleReorder (W := 𝒲))) =
      (μ.map X).prod (μ.map Y) ⊗ₘ (condDistrib W X μ).prodMkRight 𝒴 := by
  let K := condDistrib W X μ
  let J := μ.map (fun ω ↦ (X ω, W ω))
  have hJ : (μ.map X) ⊗ₘ K = J := compProd_map_condDistrib hX.aemeasurable hW.aemeasurable
  have hswap : μ.map (fun ω ↦ (W ω, X ω)) = J.map Prod.swap := by
    dsimp [J]
    rw [Measure.map_map measurable_swap (hX.prodMk hW)]
    rfl
  let f : (𝒳 × 𝒲) × 𝒴 → (𝒳 × 𝒴) × 𝒲 := fun p ↦ ((p.1.1, p.2), p.1.2)
  let s : (𝒳 × 𝒲) × 𝒴 → (𝒲 × 𝒳) × 𝒴 := fun p ↦ ((p.1.2, p.1.1), p.2)
  have hf : Measurable f := by fun_prop
  have hs : Measurable s := by fun_prop
  have hT : ((μ.map fun ω ↦ (W ω, X ω)).prod (μ.map Y)).map (tripleReorder (W := 𝒲)) =
      (J.prod (μ.map Y)).map f := by
    rw [hswap, tripleReorder]
    change Measure.map (fun p : (𝒲 × 𝒳) × 𝒴 ↦ ((p.1.2, p.2), p.1.1))
      ((J.map Prod.swap).prod (μ.map Y)) = _
    have hp := Measure.map_prod_map J (μ.map Y) measurable_swap measurable_id
    simp only [Measure.map_id] at hp
    rw [hp]
    have hps : (Prod.map (Prod.swap : 𝒳 × 𝒲 → 𝒲 × 𝒳) (id : 𝒴 → 𝒴)) = s := by
      funext p
      rfl
    rw [hps]
    have hmap := Measure.map_map (μ := J.prod (μ.map Y))
      (g := tripleReorder (W := 𝒲)) (f := s) (MeasurableEquiv.measurable _) hs
    simpa [Function.comp_def, f, s, tripleReorder, Prod.map] using hmap
  rw [hT, ← hJ]
  apply (Measure.ext_prod₃_iff').2
  intro sx sy sw hsx hsy hsw
  have hpre : f ⁻¹' ((sx ×ˢ sy) ×ˢ sw) = (sx ×ˢ sw) ×ˢ sy := by
    ext p
    simp [f]
    aesop
  rw [Measure.map_apply hf ((hsx.prod hsy).prod hsw), hpre,
    Measure.prod_prod, Measure.compProd_apply_prod hsx hsw,
    Measure.compProd_apply_prod (hsx.prod hsy) hsw]
  rw [setLIntegral_prod]
  change (∫⁻ x in sx, (K x) sw ∂μ.map X) * (μ.map Y) sy =
    ∫⁻ x in sx, ∫⁻ _ in sy, (K x) sw ∂μ.map Y ∂μ.map X
  simp_rw [setLIntegral_const]
  rw [lintegral_mul_const'']
  exact (Kernel.measurable_coe K hsw).aemeasurable
  all_goals exact (Kernel.measurable_coe _ hsw).aemeasurable

/-- Markov data processing from the actual conditional-independence hypothesis.
The ambient standard-Borel assumption on `Ω` is already present in the finite
code model; standard Borel/nonempty hypotheses are imposed only where regular
conditional distributions are used. -/
theorem markov_data_processing
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → 𝒲) (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (hW : Measurable W) (hX : Measurable X) (hY : Measurable Y)
    (hmarkov : W ⟂ᵢ[X, hX; μ] Y) :
    mi μ W Y ≤ mi μ X Y := by
  let A : Measure (𝒳 × 𝒴) := μ.map (fun ω ↦ (X ω, Y ω))
  let B : Measure (𝒳 × 𝒴) := (μ.map X).prod (μ.map Y)
  let κ : Kernel (𝒳 × 𝒴) 𝒲 := condDistrib W (fun ω ↦ (X ω, Y ω)) μ
  let η : Kernel (𝒳 × 𝒴) 𝒲 := (condDistrib W X μ).prodMkRight 𝒴
  let e : (𝒲 × 𝒳) × 𝒴 ≃ᵐ (𝒳 × 𝒴) × 𝒲 := tripleReorder (W := 𝒲)
  let T : Measure ((𝒲 × 𝒳) × 𝒴) := (μ.map fun ω ↦ (W ω, X ω)).prod (μ.map Y)
  let J : Measure ((𝒳 × 𝒴) × 𝒲) := μ.map (fun ω ↦ ((X ω, Y ω), W ω))
  let R : Measure ((𝒳 × 𝒴) × 𝒲) := T.map e
  have hκ : κ =ᵐ[A] η := by
    exact (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hW hY hX).mp hmarkov.symm
  have hchain : InformationTheory.klDiv (A ⊗ₘ κ) (B ⊗ₘ η) =
      InformationTheory.klDiv A B := by
    rw [InformationTheory.klDiv_compProd_eq_add, Measure.compProd_congr hκ,
      InformationTheory.klDiv_self, add_zero]
  have hJ : A ⊗ₘ κ = J := by
    exact compProd_map_condDistrib (hX.prodMk hY).aemeasurable hW.aemeasurable
  have hR : R = B ⊗ₘ η := by
    exact reference_transport hW hX hY
  let g : (𝒳 × 𝒴) × 𝒲 → 𝒲 × 𝒴 := fun p ↦ (p.2, p.1.2)
  have hg : Measurable g := by
    dsimp [g]
    fun_prop
  have hJmap : J.map g = μ.map (fun ω ↦ (W ω, Y ω)) := by
    dsimp [J]
    rw [Measure.map_map hg ((hX.prodMk hY).prodMk hW)]
    simp [g, Function.comp_def]
  have hRmap : R.map g = (μ.map W).prod (μ.map Y) := by
    dsimp [R, T]
    rw [Measure.map_map hg (MeasurableEquiv.measurable _)]
    have hcomp : g ∘ e = Prod.map (Prod.fst : 𝒲 × 𝒳 → 𝒲) (id : 𝒴 → 𝒴) := by
      funext p
      simp [g, e, tripleReorder, Function.comp_def, Prod.map]
    rw [hcomp]
    have hp := Measure.map_prod_map (μ.map (fun ω ↦ (W ω, X ω))) (μ.map Y)
      measurable_fst measurable_id
    rw [← hp]
    have hfst : (μ.map (fun ω ↦ (W ω, X ω))).map Prod.fst = μ.map W := by
      rw [Measure.map_map measurable_fst (hW.prodMk hX)]
      rfl
    rw [hfst, Measure.map_id]
  have hDPI := InformationTheory.klDiv_map_le J R hg
  rw [hJmap, hRmap, ← hJ, hR, hchain] at hDPI
  exact hDPI

#print axioms GaussianZ.FiniteCode.MarkovDPI.reference_transport
#print axioms GaussianZ.FiniteCode.MarkovDPI.markov_data_processing

end
end MarkovDPI


/-- A finite block code. `source₁ = (W₁,R₁)` and `source₂ = (W₂,R₂)` are
independent sender message/private-randomness pairs. The codewords are
measurable deterministic functions of these pairs. The Markov fields say
precisely `Wᵢ → Xᵢ → Yᵢ`; the receiver decoders use only their own outputs. -/
structure FiniteTwoUserBlockCode (n : ℕ) where
  M₁ : ℕ
  M₂ : ℕ
  [M₁_ne : NeZero M₁]
  [M₂_ne : NeZero M₂]
  Ω : Type
  [ms : MeasurableSpace Ω]
  [standard : StandardBorelSpace Ω]
  law : Measure Ω
  [prob : IsProbabilityMeasure law]
  R₁ : Type
  R₂ : Type
  [msR₁ : MeasurableSpace R₁]
  [msR₂ : MeasurableSpace R₂]
  source₁ : Ω → Fin M₁ × R₁
  source₂ : Ω → Fin M₂ × R₂
  source₁_measurable : Measurable source₁
  source₂_measurable : Measurable source₂
  encoder₁ : Fin M₁ × R₁ → Block n
  encoder₂ : Fin M₂ × R₂ → Block n
  encoder₁_measurable : Measurable encoder₁
  encoder₂_measurable : Measurable encoder₂
  Y₁ : Ω → Block n
  Y₂ : Ω → Block n
  Y₁_measurable : Measurable Y₁
  Y₂_measurable : Measurable Y₂
  decoder₁ : Block n → Fin M₁
  decoder₂ : Block n → Fin M₂
  decoder₁_measurable : Measurable decoder₁
  decoder₂_measurable : Measurable decoder₂
  uniform₁ : law.map (fun ω ↦ (source₁ ω).1) = uniformMessageLaw M₁
  uniform₂ : law.map (fun ω ↦ (source₂ ω).1) = uniformMessageLaw M₂
  independent_senders : IndepFun source₁ source₂ law
  integrable_X₁ : Integrable (fun ω ↦ ‖encoder₁ (source₁ ω)‖ ^ 2) law
  integrable_X₂ : Integrable (fun ω ↦ ‖encoder₂ (source₂ ω)‖ ^ 2) law
  markov₁ : (fun ω ↦ (source₁ ω).1) ⟂ᵢ[
    (fun ω ↦ encoder₁ (source₁ ω)),
    encoder₁_measurable.comp source₁_measurable; law] Y₁
  markov₂ : (fun ω ↦ (source₂ ω).1) ⟂ᵢ[
    (fun ω ↦ encoder₂ (source₂ ω)),
    encoder₂_measurable.comp source₂_measurable; law] Y₂
  information₁_finite : mutualInformation law
    (fun ω ↦ encoder₁ (source₁ ω)) Y₁ ≠ ∞
  information₂_finite : mutualInformation law
    (fun ω ↦ encoder₂ (source₂ ω)) Y₂ ≠ ∞

attribute [instance] FiniteTwoUserBlockCode.M₁_ne
  FiniteTwoUserBlockCode.M₂_ne FiniteTwoUserBlockCode.ms
  FiniteTwoUserBlockCode.standard FiniteTwoUserBlockCode.prob
  FiniteTwoUserBlockCode.msR₁ FiniteTwoUserBlockCode.msR₂

namespace FiniteTwoUserBlockCode

variable {n : ℕ} (C : FiniteTwoUserBlockCode n)

def W₁ : C.Ω → Fin C.M₁ := fun ω ↦ (C.source₁ ω).1
def W₂ : C.Ω → Fin C.M₂ := fun ω ↦ (C.source₂ ω).1
def X₁ : C.Ω → Block n := fun ω ↦ C.encoder₁ (C.source₁ ω)
def X₂ : C.Ω → Block n := fun ω ↦ C.encoder₂ (C.source₂ ω)

theorem W₁_measurable : Measurable C.W₁ := measurable_fst.comp C.source₁_measurable
theorem W₂_measurable : Measurable C.W₂ := measurable_fst.comp C.source₂_measurable
theorem X₁_measurable : Measurable C.X₁ := C.encoder₁_measurable.comp C.source₁_measurable
theorem X₂_measurable : Measurable C.X₂ := C.encoder₂_measurable.comp C.source₂_measurable

/-- Independent sender pairs imply message independence, before encoding. -/
theorem independent_messages : IndepFun C.W₁ C.W₂ C.law := by
  exact C.independent_senders.comp measurable_fst measurable_fst

/-- Independent messages and independent private encoder randomness imply the
whole-block input independence required by frozen `eq:admissible`. -/
theorem independent_inputs : IndepFun C.X₁ C.X₂ C.law := by
  exact C.independent_senders.comp C.encoder₁_measurable C.encoder₂_measurable

/-- Average probability of error for receiver 1. -/
noncomputable def error₁ : ℝ :=
  C.law.real {ω | C.decoder₁ (C.Y₁ ω) ≠ C.W₁ ω}

/-- Average probability of error for receiver 2. -/
noncomputable def error₂ : ℝ :=
  C.law.real {ω | C.decoder₂ (C.Y₂ ω) ≠ C.W₂ ω}

/-- Actual expected total block power, not a fiberwise or per-letter budget. -/
noncomputable def power₁ : ℝ := ∫ ω, ‖C.X₁ ω‖ ^ 2 ∂C.law
noncomputable def power₂ : ℝ := ∫ ω, ‖C.X₂ ω‖ ^ 2 ∂C.law

/-- Expected powers are nonnegative, even before a budget is imposed. -/
theorem power₁_nonneg : 0 ≤ C.power₁ := by
  exact integral_nonneg fun ω ↦ sq_nonneg ‖C.X₁ ω‖

theorem power₂_nonneg : 0 ≤ C.power₂ := by
  exact integral_nonneg fun ω ↦ sq_nonneg ‖C.X₂ ω‖

/-- The source's average expected total-block constraints. -/
def PowerConstrained (P₁ P₂ : ℝ) : Prop :=
  C.power₁ ≤ (n : ℝ) * P₁ ∧ C.power₂ ≤ (n : ℝ) * P₂

/-- Actual finite-block rate in nats per channel use. -/
noncomputable def rate₁ : ℝ := Real.log C.M₁ / (n : ℝ)
noncomputable def rate₂ : ℝ := Real.log C.M₂ / (n : ℝ)

/-- Both message alphabets contain at least one message. -/
theorem M₁_pos : 0 < C.M₁ := Nat.pos_of_ne_zero (NeZero.ne C.M₁)
theorem M₂_pos : 0 < C.M₂ := Nat.pos_of_ne_zero (NeZero.ne C.M₂)

theorem rate₁_nonneg : 0 ≤ C.rate₁ :=
  div_nonneg (Real.log_natCast_nonneg C.M₁) (Nat.cast_nonneg n)

theorem rate₂_nonneg : 0 ≤ C.rate₂ :=
  div_nonneg (Real.log_natCast_nonneg C.M₂) (Nat.cast_nonneg n)

theorem log_card_eq_mul_rate₁ (hn : 0 < n) :
    Real.log C.M₁ = (n : ℝ) * C.rate₁ := by
  have hnℝ : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp only [rate₁]
  field_simp

theorem log_card_eq_mul_rate₂ (hn : 0 < n) :
    Real.log C.M₂ = (n : ℝ) * C.rate₂ := by
  have hnℝ : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp only [rate₂]
  field_simp

/-- A one-message user has exactly zero rate, including blocklength zero. -/
theorem rate_of_card_one₁ (h : C.M₁ = 1) : C.rate₁ = 0 := by simp [rate₁, h]
theorem rate_of_card_one₂ (h : C.M₂ = 1) : C.rate₂ = 0 := by simp [rate₂, h]

/-- The mutual informations appearing in frozen `cor:code`. -/
noncomputable def information₁ : ℝ := (mutualInformation C.law C.X₁ C.Y₁).toReal
noncomputable def information₂ : ℝ := (mutualInformation C.law C.X₂ C.Y₂).toReal

/-- Sharp finite reconstruction Fano, proved in `FanoCore` by data
processing to the binary error event.  In particular, `.toReal` is not being
applied to an unproved-infinite mutual information: the uniform finite-message
reference proves finiteness on finite alphabets. -/
theorem fano_uniform_reconstruction
    {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    {M : ℕ} [NeZero M] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Fin M) (Y : Ω → 𝒴) (decoder : 𝒴 → Fin M)
    (hW : Measurable W) (hY : Measurable Y) (hd : Measurable decoder)
    (huniform : μ.map W = uniformMessageLaw M) :
    Real.log M ≤ (mutualInformation μ W (decoder ∘ Y)).toReal +
      Real.binEntropy (μ.real {ω | decoder (Y ω) ≠ W ω}) +
      μ.real {ω | decoder (Y ω) ≠ W ω} * Real.log M := by
  have hu : μ.map W = FanoCore.uniformMessageLaw M := by
    simpa [uniformMessageLaw, FanoCore.uniformMessageLaw] using huniform
  have h := FanoCore.fano_uniform_reconstruction μ W Y decoder hW hY hd hu
  simpa [mutualInformation, FanoCore.mutualInformation] using h

/-- Markov data processing with the regular-conditional-distribution
hypotheses needed by the message/block implementation.  The proof is in
`MarkovDPI`; finite message alphabets and Euclidean blocks satisfy its
standard-Borel/nonempty requirements. -/
theorem markov_data_processing
    {Ω 𝒲 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒲] [StandardBorelSpace 𝒲] [Nonempty 𝒲]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → 𝒲) (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (hW : Measurable W) (hX : Measurable X) (hY : Measurable Y)
    (hmarkov : W ⟂ᵢ[X, hX; μ] Y) :
    mutualInformation μ W Y ≤ mutualInformation μ X Y := by
  have h := MarkovDPI.markov_data_processing μ W X Y hW hX hY hmarkov
  simpa [mutualInformation, MarkovDPI.mi] using h

/-- Finite-block Fano, decoder processing, and channel data processing for the
actual first codeword and output. -/
theorem fano₁ : Real.log C.M₁ ≤ C.information₁ + Real.binEntropy C.error₁ +
    C.error₁ * Real.log C.M₁ := by
  have hF := fano_uniform_reconstruction C.law C.W₁ C.Y₁ C.decoder₁
    C.W₁_measurable C.Y₁_measurable C.decoder₁_measurable C.uniform₁
  have hdec : mutualInformation C.law C.W₁ (C.decoder₁ ∘ C.Y₁) ≤
      mutualInformation C.law C.W₁ C.Y₁ :=
    mutualInformation_map_right_le C.law C.W₁ C.Y₁ C.decoder₁
      C.W₁_measurable C.Y₁_measurable C.decoder₁_measurable
  have hchan : mutualInformation C.law C.W₁ C.Y₁ ≤
      mutualInformation C.law C.X₁ C.Y₁ :=
    markov_data_processing C.law C.W₁ C.X₁ C.Y₁
      C.W₁_measurable C.X₁_measurable C.Y₁_measurable C.markov₁
  have hreal : (mutualInformation C.law C.W₁ (C.decoder₁ ∘ C.Y₁)).toReal ≤
      C.information₁ :=
    ENNReal.toReal_mono C.information₁_finite (hdec.trans hchan)
  change Real.log C.M₁ ≤ (mutualInformation C.law C.W₁
    (C.decoder₁ ∘ C.Y₁)).toReal + Real.binEntropy C.error₁ +
      C.error₁ * Real.log C.M₁ at hF
  exact hF.trans (by gcongr)

/-- The same finite-block inequality for the second user. -/
theorem fano₂ : Real.log C.M₂ ≤ C.information₂ + Real.binEntropy C.error₂ +
    C.error₂ * Real.log C.M₂ := by
  have hF := fano_uniform_reconstruction C.law C.W₂ C.Y₂ C.decoder₂
    C.W₂_measurable C.Y₂_measurable C.decoder₂_measurable C.uniform₂
  have hdec : mutualInformation C.law C.W₂ (C.decoder₂ ∘ C.Y₂) ≤
      mutualInformation C.law C.W₂ C.Y₂ :=
    mutualInformation_map_right_le C.law C.W₂ C.Y₂ C.decoder₂
      C.W₂_measurable C.Y₂_measurable C.decoder₂_measurable
  have hchan : mutualInformation C.law C.W₂ C.Y₂ ≤
      mutualInformation C.law C.X₂ C.Y₂ :=
    markov_data_processing C.law C.W₂ C.X₂ C.Y₂
      C.W₂_measurable C.X₂_measurable C.Y₂_measurable C.markov₂
  have hreal : (mutualInformation C.law C.W₂ (C.decoder₂ ∘ C.Y₂)).toReal ≤
      C.information₂ :=
    ENNReal.toReal_mono C.information₂_finite (hdec.trans hchan)
  change Real.log C.M₂ ≤ (mutualInformation C.law C.W₂
    (C.decoder₂ ∘ C.Y₂)).toReal + Real.binEntropy C.error₂ +
      C.error₂ * Real.log C.M₂ at hF
  exact hF.trans (by gcongr)

/-- The exact real weighted information on the right of frozen `cor:code`. -/
noncomputable def codedInformation (C : FiniteTwoUserBlockCode n) (β : ℝ) : ℝ :=
  C.information₁ + β * C.information₂

/-- Rate pair generated by the actual message cardinalities. -/
noncomputable def ratePair (C : FiniteTwoUserBlockCode n) : ℝ × ℝ :=
  (C.rate₁, C.rate₂)

/-- A nonnegative weight applied to any two real rate pairs. -/
noncomputable def weightedRate (β : ℝ) (r : ℝ × ℝ) : ℝ := r.1 + β * r.2

/-- The sharp Fano remainder in nats, divided by blocklength. -/
noncomputable def fanoRemainder (C : FiniteTwoUserBlockCode n) (β : ℝ) : ℝ :=
  (Real.binEntropy C.error₁ + β * Real.binEntropy C.error₂) / (n : ℝ) +
    C.error₁ * C.rate₁ + β * C.error₂ * C.rate₂

/-- Weighted finite-block Fano. No relationship between the two errors is
needed; in particular their maximum need not be introduced. -/
theorem weighted_fano (C : FiniteTwoUserBlockCode n) {β : ℝ} (hβ : 0 ≤ β)
    (hn : 0 < n) :
    (n : ℝ) * (weightedRate β C.ratePair - C.fanoRemainder β) ≤
      C.codedInformation β := by
  have h₂ := mul_le_mul_of_nonneg_left C.fano₂ hβ
  have hadd := add_le_add C.fano₁ h₂
  have hnℝ : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hL : Real.log C.M₁ + β * Real.log C.M₂ ≤
      C.codedInformation β +
        (Real.binEntropy C.error₁ + β * Real.binEntropy C.error₂) +
        C.error₁ * Real.log C.M₁ + β * C.error₂ * Real.log C.M₂ := by
    dsimp [codedInformation] at *
    linarith
  have hdiv := (div_le_div_iff_of_pos_right hnℝ).2 hL
  have hrate : (Real.log C.M₁ + β * Real.log C.M₂) / (n : ℝ) =
      weightedRate β C.ratePair := by
    simp only [weightedRate, ratePair, rate₁, rate₂]
    ring
  have hrem : (C.codedInformation β +
        (Real.binEntropy C.error₁ + β * Real.binEntropy C.error₂) +
        C.error₁ * Real.log C.M₁ + β * C.error₂ * Real.log C.M₂) / (n : ℝ) =
      C.codedInformation β / (n : ℝ) + C.fanoRemainder β := by
    simp only [fanoRemainder, rate₁, rate₂]
    field_simp
    ring
  rw [hrate, hrem] at hdiv
  have hmul := mul_le_mul_of_nonneg_left hdiv hnℝ.le
  rw [mul_add] at hmul
  have hcancel : (n : ℝ) * (C.codedInformation β / (n : ℝ)) =
      C.codedInformation β := by field_simp
  rw [hcancel] at hmul
  calc
    (n : ℝ) * (weightedRate β C.ratePair - C.fanoRemainder β) =
        (n : ℝ) * weightedRate β C.ratePair - (n : ℝ) * C.fanoRemainder β := by ring
    _ ≤ C.codedInformation β := by linarith

/-- Error probabilities are genuine probabilities, including the degenerate
singleton-message case. -/
theorem error₁_nonneg : 0 ≤ C.error₁ := measureReal_nonneg
theorem error₂_nonneg : 0 ≤ C.error₂ := measureReal_nonneg
theorem error₁_le_one : C.error₁ ≤ 1 := measureReal_le_one
theorem error₂_le_one : C.error₂ ≤ 1 := measureReal_le_one

/-- The interference-free observation supplied by a genie who reveals the first
codeword value `x`. -/
def genieOutput {n : ℕ} (a : ℝ) (x y : Block n) : Block n := y - a • x

/-- Conditional on `X₁ = x`, this is the decoder that reconstructs the original
receiver observation before applying the original own-output decoder. -/
def genieDecoder {n M : ℕ} (a : ℝ) (x : Block n) (d : Block n → Fin M)
    (t : Block n) : Fin M := d (t + a • x)

/-- The genie-aided decoder makes exactly the same decision as the original
decoder. In particular its conditional error event is unchanged. -/
theorem genieDecoder_genieOutput {n M : ℕ} (a : ℝ) (x y : Block n)
    (d : Block n → Fin M) :
    genieDecoder a x d (genieOutput a x y) = d y := by
  simp [genieDecoder, genieOutput]

/-- With `Y₂ = aX₁ + X₂ + Z₂`, conditioning on `X₁ = x` makes the genie output
exactly `X₂ + Z₂`. -/
theorem genieOutput_of_z_channel {n : ℕ} {a : ℝ} {x X₁ X₂ Z₂ Y₂ : Block n}
    (hY : Y₂ = a • X₁ + X₂ + Z₂) (hX : X₁ = x) :
    genieOutput a x Y₂ = X₂ + Z₂ := by
  rw [genieOutput, hY, hX]
  abel

/-- The same statement almost surely under any regular-conditional fiber law. -/
theorem genieDecoder_genieOutput_ae {Ω : Type*} [MeasurableSpace Ω]
    {n M : ℕ} (μ : Measure Ω) (a : ℝ) (x : Block n) (d : Block n → Fin M)
    (X₁ Y₂ : Ω → Block n)
    (hfiber : X₁ =ᵐ[μ] fun _ ↦ x) :
    (fun ω ↦ genieDecoder a x d (genieOutput a (X₁ ω) (Y₂ ω))) =ᵐ[μ]
      fun ω ↦ d (Y₂ ω) := by
  filter_upwards [hfiber] with ω hω
  rw [hω]
  exact genieDecoder_genieOutput a x (Y₂ ω) d

/-- A completely concrete zero-power, one-message code. This witnesses that
`FiniteTwoUserBlockCode` is inhabited at every blocklength and checks all
singleton/zero-rate conventions without an external coding assertion. -/
def singletonCode (n : ℕ) : FiniteTwoUserBlockCode n where
  M₁ := 1
  M₂ := 1
  Ω := Unit
  law := Measure.dirac ()
  R₁ := Unit
  R₂ := Unit
  source₁ := fun _ ↦ (0, ())
  source₂ := fun _ ↦ (0, ())
  source₁_measurable := measurable_const
  source₂_measurable := measurable_const
  encoder₁ := fun _ ↦ 0
  encoder₂ := fun _ ↦ 0
  encoder₁_measurable := measurable_const
  encoder₂_measurable := measurable_const
  Y₁ := fun _ ↦ 0
  Y₂ := fun _ ↦ 0
  Y₁_measurable := measurable_const
  Y₂_measurable := measurable_const
  decoder₁ := fun _ ↦ 0
  decoder₂ := fun _ ↦ 0
  decoder₁_measurable := measurable_const
  decoder₂_measurable := measurable_const
  uniform₁ := by
    simp [uniformMessageLaw, Measure.uniformOfFinset, Measure.map_const]
  uniform₂ := by
    simp [uniformMessageLaw, Measure.uniformOfFinset, Measure.map_const]
  independent_senders := by
    exact indepFun_const_left (0, ()) (fun _ : Unit ↦ (0, ()))
  integrable_X₁ := by simp
  integrable_X₂ := by simp
  markov₁ := by
    exact condIndepFun_const_left (0 : Fin 1) (fun _ : Unit ↦ (0 : Block n))
  markov₂ := by
    exact condIndepFun_const_left (0 : Fin 1) (fun _ : Unit ↦ (0 : Block n))
  information₁_finite := by simp [mutualInformation_const]
  information₂_finite := by simp [mutualInformation_const]

@[simp] theorem singletonCode_error₁ (n : ℕ) : (singletonCode n).error₁ = 0 := by
  have hset : {ω : Unit | (singletonCode n).decoder₁ ((singletonCode n).Y₁ ω) ≠
      (singletonCode n).W₁ ω} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
    change (0 : Fin 1) = 0
    rfl
  unfold error₁
  exact (congrArg (singletonCode n).law.real hset).trans measureReal_empty

@[simp] theorem singletonCode_error₂ (n : ℕ) : (singletonCode n).error₂ = 0 := by
  have hset : {ω : Unit | (singletonCode n).decoder₂ ((singletonCode n).Y₂ ω) ≠
      (singletonCode n).W₂ ω} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
    change (0 : Fin 1) = 0
    rfl
  unfold error₂
  exact (congrArg (singletonCode n).law.real hset).trans measureReal_empty

@[simp] theorem singletonCode_power₁ (n : ℕ) : (singletonCode n).power₁ = 0 := by
  simp [power₁, X₁, singletonCode]
  exact integral_zero Unit ℝ

@[simp] theorem singletonCode_power₂ (n : ℕ) : (singletonCode n).power₂ = 0 := by
  simp [power₂, X₂, singletonCode]
  exact integral_zero Unit ℝ

@[simp] theorem singletonCode_information₁ (n : ℕ) :
    (singletonCode n).information₁ = 0 := by
  change (mutualInformation (Measure.dirac ()) (fun _ : Unit ↦ (0 : Block n))
    (fun _ : Unit ↦ (0 : Block n))).toReal = 0
  rw [mutualInformation_const]
  rfl

@[simp] theorem singletonCode_information₂ (n : ℕ) :
    (singletonCode n).information₂ = 0 := by
  change (mutualInformation (Measure.dirac ()) (fun _ : Unit ↦ (0 : Block n))
    (fun _ : Unit ↦ (0 : Block n))).toReal = 0
  rw [mutualInformation_const]
  rfl

@[simp] theorem singletonCode_rate₁ (n : ℕ) : (singletonCode n).rate₁ = 0 := by
  simp [rate₁, singletonCode]

@[simp] theorem singletonCode_rate₂ (n : ℕ) : (singletonCode n).rate₂ = 0 := by
  simp [rate₂, singletonCode]

theorem singletonCode_powerConstrained (n : ℕ) {P₁ P₂ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) : (singletonCode n).PowerConstrained P₁ P₂ := by
  constructor <;> simp [PowerConstrained, hP₁, hP₂, mul_nonneg]

/-- A singleton code living on two independent genuine standard-Gaussian
blocks. It is a zero-power code for the traditional AWGN equations, not merely
an abstract Dirac probability example. -/
def gaussianSingletonCode (n : ℕ) : FiniteTwoUserBlockCode n where
  M₁ := 1
  M₂ := 1
  Ω := Block n × Block n
  law := (stdGaussian (Block n)).prod (stdGaussian (Block n))
  R₁ := Unit
  R₂ := Unit
  source₁ := fun _ ↦ (0, ())
  source₂ := fun _ ↦ (0, ())
  source₁_measurable := measurable_const
  source₂_measurable := measurable_const
  encoder₁ := fun _ ↦ 0
  encoder₂ := fun _ ↦ 0
  encoder₁_measurable := measurable_const
  encoder₂_measurable := measurable_const
  Y₁ := Prod.fst
  Y₂ := Prod.snd
  Y₁_measurable := measurable_fst
  Y₂_measurable := measurable_snd
  decoder₁ := fun _ ↦ 0
  decoder₂ := fun _ ↦ 0
  decoder₁_measurable := measurable_const
  decoder₂_measurable := measurable_const
  uniform₁ := by
    simp [uniformMessageLaw, Measure.uniformOfFinset, Measure.map_const]
  uniform₂ := by
    simp [uniformMessageLaw, Measure.uniformOfFinset, Measure.map_const]
  independent_senders := by
    exact indepFun_const_left (0, ()) (fun _ : Block n × Block n ↦ (0, ()))
  integrable_X₁ := by simp
  integrable_X₂ := by simp
  markov₁ := by
    exact condIndepFun_const_left (0 : Fin 1) Prod.fst
  markov₂ := by
    exact condIndepFun_const_left (0 : Fin 1) Prod.snd
  information₁_finite := by
    have hzero : mutualInformation ((stdGaussian (Block n)).prod (stdGaussian (Block n)))
        (fun _ : Block n × Block n ↦ (0 : Block n)) Prod.fst = 0 :=
      mutualInformation_eq_zero_of_indepFun _ _ _ measurable_const measurable_fst
        (indepFun_const_left (0 : Block n) Prod.fst)
    change mutualInformation ((stdGaussian (Block n)).prod (stdGaussian (Block n)))
      (fun _ : Block n × Block n ↦ (0 : Block n)) Prod.fst ≠ ∞
    simp [hzero]
  information₂_finite := by
    have hzero : mutualInformation ((stdGaussian (Block n)).prod (stdGaussian (Block n)))
        (fun _ : Block n × Block n ↦ (0 : Block n)) Prod.snd = 0 :=
      mutualInformation_eq_zero_of_indepFun _ _ _ measurable_const measurable_snd
        (indepFun_const_left (0 : Block n) Prod.snd)
    change mutualInformation ((stdGaussian (Block n)).prod (stdGaussian (Block n)))
      (fun _ : Block n × Block n ↦ (0 : Block n)) Prod.snd ≠ ∞
    simp [hzero]

@[simp] theorem gaussianSingletonCode_error₁ (n : ℕ) :
    (gaussianSingletonCode n).error₁ = 0 := by
  have hset : {ω : Block n × Block n | (gaussianSingletonCode n).decoder₁
      ((gaussianSingletonCode n).Y₁ ω) ≠ (gaussianSingletonCode n).W₁ ω} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
    change (0 : Fin 1) = 0
    rfl
  unfold error₁
  exact (congrArg (gaussianSingletonCode n).law.real hset).trans measureReal_empty

@[simp] theorem gaussianSingletonCode_error₂ (n : ℕ) :
    (gaussianSingletonCode n).error₂ = 0 := by
  have hset : {ω : Block n × Block n | (gaussianSingletonCode n).decoder₂
      ((gaussianSingletonCode n).Y₂ ω) ≠ (gaussianSingletonCode n).W₂ ω} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
    change (0 : Fin 1) = 0
    rfl
  unfold error₂
  exact (congrArg (gaussianSingletonCode n).law.real hset).trans measureReal_empty

@[simp] theorem gaussianSingletonCode_power₁ (n : ℕ) :
    (gaussianSingletonCode n).power₁ = 0 := by
  simp [power₁, X₁, gaussianSingletonCode]
  exact integral_zero (Block n × Block n) ℝ

@[simp] theorem gaussianSingletonCode_power₂ (n : ℕ) :
    (gaussianSingletonCode n).power₂ = 0 := by
  simp [power₂, X₂, gaussianSingletonCode]
  exact integral_zero (Block n × Block n) ℝ

@[simp] theorem gaussianSingletonCode_rate₁ (n : ℕ) :
    (gaussianSingletonCode n).rate₁ = 0 :=
  (gaussianSingletonCode n).rate_of_card_one₁ rfl

@[simp] theorem gaussianSingletonCode_rate₂ (n : ℕ) :
    (gaussianSingletonCode n).rate₂ = 0 :=
  (gaussianSingletonCode n).rate_of_card_one₂ rfl

theorem gaussianSingletonCode_powerConstrained (n : ℕ) {P₁ P₂ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    (gaussianSingletonCode n).PowerConstrained P₁ P₂ := by
  constructor <;> simp [PowerConstrained, hP₁, hP₂, mul_nonneg]

end FiniteTwoUserBlockCode

open FiniteTwoUserBlockCode

/-- The traditional physical Gaussian-Z channel attached to one exact finite
code. Sender sources and both noises are jointly independent through the
sender-pair/noise-pair field; the noises are also independent of each other. -/
structure GaussianZPhysicalCode {n : ℕ} (C : FiniteTwoUserBlockCode n) (a : ℝ) where
  Z₁ : C.Ω → Block n
  Z₂ : C.Ω → Block n
  Z₁_measurable : Measurable Z₁
  Z₂_measurable : Measurable Z₂
  noise₁_law : C.law.map Z₁ = stdGaussian (Block n)
  noise₂_law : C.law.map Z₂ = stdGaussian (Block n)
  independent_senders_noises : IndepFun
    (fun ω ↦ (C.source₁ ω, C.source₂ ω)) (fun ω ↦ (Z₁ ω, Z₂ ω)) C.law
  independent_noises : IndepFun Z₁ Z₂ C.law
  channel₁ : (fun ω ↦ C.Y₁ ω) =ᵐ[C.law] fun ω ↦ C.X₁ ω + Z₁ ω
  channel₂ : (fun ω ↦ C.Y₂ ω) =ᵐ[C.law] fun ω ↦ a • C.X₁ ω + C.X₂ ω + Z₂ ω

/-- The zero-power Gaussian singleton code satisfies the exact traditional
channel equations for every `a`. -/
def gaussianSingletonPhysicalCode (n : ℕ) (a : ℝ) :
    GaussianZPhysicalCode (gaussianSingletonCode n) a where
  Z₁ := Prod.fst
  Z₂ := Prod.snd
  Z₁_measurable := measurable_fst
  Z₂_measurable := measurable_snd
  noise₁_law := by
    change Measure.map Prod.fst ((stdGaussian (Block n)).prod (stdGaussian (Block n))) = _
    simpa using (Measure.map_fst_prod
      (μ := stdGaussian (Block n)) (ν := stdGaussian (Block n)))
  noise₂_law := by
    change Measure.map Prod.snd ((stdGaussian (Block n)).prod (stdGaussian (Block n))) = _
    simpa using (Measure.map_snd_prod
      (μ := stdGaussian (Block n)) (ν := stdGaussian (Block n)))
  independent_senders_noises := by
    change IndepFun (fun _ : Block n × Block n ↦ (((0 : Fin 1), ()), ((0 : Fin 1), ())))
      (fun ω : Block n × Block n ↦ (ω.1, ω.2))
      ((stdGaussian (Block n)).prod (stdGaussian (Block n)))
    exact indepFun_const_left ((0, ()), (0, ())) (fun ω : Block n × Block n ↦ (ω.1, ω.2))
  independent_noises := by
    exact indepFun_prod measurable_id measurable_id
  channel₁ := Filter.Eventually.of_forall fun ω ↦ by simp [gaussianSingletonCode, X₁]
  channel₂ := Filter.Eventually.of_forall fun ω ↦ by simp [gaussianSingletonCode, X₁, X₂]

/-- Exact parameter ranges in frozen `sec:main`. -/
structure GaussianZParameters where
  a : ℝ
  P₁ : ℝ
  P₂ : ℝ
  ha : 0 < a
  ha_one : a < 1
  hP₁ : 0 < P₁
  hP₂ : 0 < P₂

/-- An operational achievable-rate witness: one code at every blocklength,
actual rate convergence, separately vanishing receiver errors, and the source's
average expected total-block power constraints at the same fixed budgets. -/
structure AchievableCodeSequence (P₁ P₂ : ℝ) (r : ℝ × ℝ) where
  code : ∀ n : ℕ, FiniteTwoUserBlockCode n
  power : ∀ n, (code n).PowerConstrained P₁ P₂
  rate₁_tendsto : Tendsto (fun n ↦ (code n).rate₁) atTop (nhds r.1)
  rate₂_tendsto : Tendsto (fun n ↦ (code n).rate₂) atTop (nhds r.2)
  error₁_tendsto : Tendsto (fun n ↦ (code n).error₁) atTop (nhds 0)
  error₂_tendsto : Tendsto (fun n ↦ (code n).error₂) atTop (nhds 0)

/-- The zero rate pair is operationally achievable by explicit singleton codes
at all nonnegative power budgets. -/
def singletonSequence {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    AchievableCodeSequence P₁ P₂ (0, 0) where
  code := singletonCode
  power := fun n ↦ singletonCode_powerConstrained n hP₁ hP₂
  rate₁_tendsto := by simpa using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))
  rate₂_tendsto := by simpa using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))
  error₁_tendsto := by simpa using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))
  error₂_tendsto := by simpa using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))

/-- A code sequence together with the traditional physical Gaussian-Z
realization of the *same* codes, powers, messages, decoders and errors. -/
structure AchievableGaussianZSequence (p : GaussianZParameters) (r : ℝ × ℝ) where
  codes : AchievableCodeSequence p.P₁ p.P₂ r
  physical : ∀ n, GaussianZPhysicalCode (codes.code n) p.a

/-- Explicit zero-rate achievability on the actual product Gaussian channel,
retaining the full frozen parameter range. -/
def gaussianSingletonSequence (p : GaussianZParameters) :
    AchievableGaussianZSequence p (0, 0) where
  codes :=
    { code := gaussianSingletonCode
      power := fun n ↦ gaussianSingletonCode_powerConstrained n p.hP₁.le p.hP₂.le
      rate₁_tendsto := by simpa using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))
      rate₂_tendsto := by simpa using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))
      error₁_tendsto := by simpa using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))
      error₂_tendsto := by simpa using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0)) }
  physical := fun n ↦ gaussianSingletonPhysicalCode n p.a

namespace AchievableCodeSequence

variables {P₁ P₂ : ℝ} {r : ℝ × ℝ}

/-- The block rate pair converges to the asserted achievable pair. -/
theorem ratePair_tendsto (S : AchievableCodeSequence P₁ P₂ r) :
    Tendsto (fun n ↦ (S.code n).ratePair) atTop (nhds r) := by
  simpa only [ratePair, Prod.mk.eta] using
    S.rate₁_tendsto.prodMk_nhds S.rate₂_tendsto

/-- Nonnegativity now follows from actual log-message rates, rather than being
imposed on arbitrary real pairs. -/
theorem rate₁_nonneg (S : AchievableCodeSequence P₁ P₂ r) : 0 ≤ r.1 := by
  apply ge_of_tendsto S.rate₁_tendsto
  exact Filter.Eventually.of_forall fun n ↦ (S.code n).rate₁_nonneg

theorem rate₂_nonneg (S : AchievableCodeSequence P₁ P₂ r) : 0 ≤ r.2 := by
  apply ge_of_tendsto S.rate₂_tendsto
  exact Filter.Eventually.of_forall fun n ↦ (S.code n).rate₂_nonneg

/-- The explicit beta-scaled Fano remainder tends to zero. No bounded-rate
assumption beyond convergence of the actual rates is used. -/
theorem fanoRemainder_tendsto (S : AchievableCodeSequence P₁ P₂ r) (β : ℝ) :
    Tendsto (fun n ↦ (S.code n).fanoRemainder β) atTop (nhds 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hconst : Tendsto (fun n : ℕ ↦
      (Real.binEntropy (S.code n).error₁ + β * Real.binEntropy (S.code n).error₂) /
        (n : ℝ)) atTop (nhds 0) := by
    have hb₁ : Tendsto (fun n : ℕ ↦ Real.binEntropy (S.code n).error₁)
        atTop (nhds 0) := by
      change Tendsto (Real.binEntropy ∘ fun n : ℕ ↦ (S.code n).error₁) atTop (nhds 0)
      simpa only [Real.binEntropy_zero] using
        (Real.binEntropy_continuous.tendsto 0).comp S.error₁_tendsto
    have hb₂ : Tendsto (fun n : ℕ ↦ Real.binEntropy (S.code n).error₂)
        atTop (nhds 0) := by
      change Tendsto (Real.binEntropy ∘ fun n : ℕ ↦ (S.code n).error₂) atTop (nhds 0)
      simpa only [Real.binEntropy_zero] using
        (Real.binEntropy_continuous.tendsto 0).comp S.error₂_tendsto
    have hnum : Tendsto (fun n : ℕ ↦ Real.binEntropy (S.code n).error₁ +
        β * Real.binEntropy (S.code n).error₂) atTop (nhds 0) := by
      simpa using hb₁.add (hb₂.const_mul β)
    simpa [div_eq_mul_inv, mul_comm] using hnum.mul hinv
  have hprod₁ : Tendsto (fun n ↦ (S.code n).error₁ * (S.code n).rate₁)
      atTop (nhds 0) := by
    simpa using S.error₁_tendsto.mul S.rate₁_tendsto
  have hprod₂ : Tendsto (fun n ↦ β * (S.code n).error₂ * (S.code n).rate₂)
      atTop (nhds 0) := by
    have h := (S.error₂_tendsto.mul S.rate₂_tendsto).const_mul β
    simpa [mul_assoc] using h
  have hsum := (hconst.add hprod₁).add hprod₂
  simpa only [fanoRemainder, zero_add, add_zero] using hsum

/-- The discrepancy between the limiting target pair and the actual finite-block
rates, followed by Fano's remainder. -/
noncomputable def approximationError (S : AchievableCodeSequence P₁ P₂ r)
    (β : ℝ) (n : ℕ) : ℝ :=
  weightedRate β r - weightedRate β (S.code n).ratePair + (S.code n).fanoRemainder β

theorem weightedRate_tendsto (S : AchievableCodeSequence P₁ P₂ r) (β : ℝ) :
    Tendsto (fun n ↦ weightedRate β (S.code n).ratePair) atTop
      (nhds (weightedRate β r)) := by
  have h := S.rate₁_tendsto.add (S.rate₂_tendsto.const_mul β)
  simpa only [weightedRate, ratePair] using h

theorem approximationError_tendsto (S : AchievableCodeSequence P₁ P₂ r) (β : ℝ) :
    Tendsto (S.approximationError β) atTop (nhds 0) := by
  have hdiff : Tendsto
      (fun n : ℕ ↦ weightedRate β r - weightedRate β (S.code n).ratePair)
      atTop (nhds (weightedRate β r - weightedRate β r)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ weightedRate β r) atTop
      (nhds (weightedRate β r))).sub (S.weightedRate_tendsto β)
  have h := hdiff.add (S.fanoRemainder_tendsto β)
  change Tendsto (fun n : ℕ ↦ weightedRate β r - weightedRate β (S.code n).ratePair +
    (S.code n).fanoRemainder β) atTop (nhds 0)
  simpa only [sub_self, zero_add] using h

/-- The finite-block inequality in precisely the frozen source's limiting form:
one actual coded-information sequence and one common error sequence. -/
theorem weighted_fano_asymptotic (S : AchievableCodeSequence P₁ P₂ r)
    {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (S.approximationError β) atTop (nhds 0) ∧
      ∀ n : ℕ, 0 < n →
        (n : ℝ) * (weightedRate β r - S.approximationError β n) ≤
          (S.code n).codedInformation β := by
  refine ⟨S.approximationError_tendsto β, ?_⟩
  intro n hn
  have h := (S.code n).weighted_fano hβ hn
  convert h using 1 <;> simp only [approximationError] <;> ring

/-- If the analytic dual is supplied for these same KL informations, the
operational achievable pair satisfies its limiting weighted support bound. -/
theorem weightedRate_le_of_blockDual (S : AchievableCodeSequence P₁ P₂ r)
    {β W : ℝ} (hβ : 0 ≤ β)
    (hDual : ∀ n : ℕ, 0 < n → (S.code n).codedInformation β ≤ (n : ℝ) * W) :
    weightedRate β r ≤ W := by
  have hlim : Tendsto (fun n ↦ weightedRate β r - S.approximationError β n)
      atTop (nhds (weightedRate β r)) := by
    simpa using tendsto_const_nhds.sub (S.approximationError_tendsto β)
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnℝ : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  apply (mul_le_mul_iff_of_pos_left hnℝ).1
  exact ((S.weighted_fano_asymptotic hβ).2 n hn).trans (hDual n hn)

/-- Source-range version (`β ≥ 1`) with the analytic dual depending only on
this code's actual average expected powers. This is the coding half of frozen
`cor:code`, not a proof of the analytic dual itself. -/
theorem weightedRate_le_of_averagePowerDual
    (S : AchievableCodeSequence P₁ P₂ r) {β W : ℝ} (hβ : 1 ≤ β)
    (hDual : ∀ (n : ℕ) (C : FiniteTwoUserBlockCode n), 0 < n →
      C.PowerConstrained P₁ P₂ → C.codedInformation β ≤ (n : ℝ) * W) :
    weightedRate β r ≤ W := by
  apply S.weightedRate_le_of_blockDual (le_trans zero_le_one hβ)
  intro n hn
  exact hDual n (S.code n) hn (S.power n)

/-- Generic limit algebra for one actual positive-message sequence. `I_n` is
its genuine block MI; `hCap` is the analytic AWGN/maximum-entropy input, while
`hFano` is the coding input proved above. -/
theorem rate_le_of_fano_information
    {M : ℕ → ℕ} {ρ e I : ℕ → ℝ} {R C : ℝ}
    (hrate_def : ∀ n, 0 < n → Real.log (M n) = (n : ℝ) * ρ n)
    (hrate : Tendsto ρ atTop (nhds R)) (he : Tendsto e atTop (nhds 0))
    (hFano : ∀ n, 0 < n → Real.log (M n) ≤ I n + Real.binEntropy (e n) +
      e n * Real.log (M n))
    (hCap : ∀ n, 0 < n → I n ≤ (n : ℝ) * C) :
    R ≤ C := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hb : Tendsto (fun n : ℕ ↦ Real.binEntropy (e n)) atTop (nhds 0) := by
    change Tendsto (Real.binEntropy ∘ e) atTop (nhds 0)
    simpa only [Real.binEntropy_zero] using
      (Real.binEntropy_continuous.tendsto 0).comp he
  have hrem : Tendsto (fun n : ℕ ↦ Real.binEntropy (e n) / (n : ℝ) + e n * ρ n)
      atTop (nhds 0) := by
    simpa [div_eq_mul_inv, mul_comm] using (hb.mul hinv).add (he.mul hrate)
  have hlim : Tendsto (fun n : ℕ ↦ ρ n - (Real.binEntropy (e n) / (n : ℝ) + e n * ρ n))
      atTop (nhds R) := by
    simpa using hrate.sub hrem
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnℝ : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hbound : Real.log (M n) ≤ (n : ℝ) * C + Real.binEntropy (e n) +
      e n * Real.log (M n) := by
    calc
      Real.log (M n) ≤ I n + Real.binEntropy (e n) + e n * Real.log (M n) := hFano n hn
      _ ≤ (n : ℝ) * C + Real.binEntropy (e n) + e n * Real.log (M n) := by
        gcongr; exact hCap n hn
  rw [hrate_def n hn] at hbound
  have hnorm : (n : ℝ) * C + Real.binEntropy (e n) + e n * ((n : ℝ) * ρ n) =
      (n : ℝ) * (C + (Real.binEntropy (e n) / (n : ℝ) + e n * ρ n)) := by
    field_simp
    ring
  rw [hnorm] at hbound
  have hle := (mul_le_mul_iff_of_pos_left hnℝ).1 hbound
  linarith

/-- Pointwise AWGN capacity in nats per real scalar channel use. -/
noncomputable def awgnCapacity (P : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (1 + P)

/-- First point-to-point bound from its average-power Gaussian information
converse. The latter is deliberately a hypothesis here: the generic finite
code structure alone does not assert a Gaussian maximum-entropy theorem. -/
theorem rate₁_le_awgnCapacity (S : AchievableCodeSequence P₁ P₂ r)
    (hAWGN : ∀ n : ℕ, 0 < n →
      (S.code n).information₁ ≤ (n : ℝ) * awgnCapacity P₁) :
    r.1 ≤ awgnCapacity P₁ := by
  exact rate_le_of_fano_information
    (fun n hn ↦ (S.code n).log_card_eq_mul_rate₁ hn)
    S.rate₁_tendsto S.error₁_tendsto
    (fun n _ ↦ (S.code n).fano₁) hAWGN

/-- Second point-to-point bound. A correct proof of the displayed `hAWGN` uses
revelation of `X₁`, conditional Fano/data processing, and the fiber genie
decoder above; interference-as-noise without that bookkeeping is insufficient
as a proof derivation. -/
theorem rate₂_le_awgnCapacity (S : AchievableCodeSequence P₁ P₂ r)
    (hAWGN : ∀ n : ℕ, 0 < n →
      (S.code n).information₂ ≤ (n : ℝ) * awgnCapacity P₂) :
    r.2 ≤ awgnCapacity P₂ := by
  exact rate_le_of_fano_information
    (fun n hn ↦ (S.code n).log_card_eq_mul_rate₂ hn)
    S.rate₂_tendsto S.error₂_tendsto
    (fun n _ ↦ (S.code n).fano₂) hAWGN

/-- Average-power form of both pointwise bounds, with all unsupplied Gaussian
information implications kept visible in the signature. -/
theorem pointwise_awgn_bounds_of_averagePower
    (S : AchievableCodeSequence P₁ P₂ r)
    (hAWGN₁ : ∀ (n : ℕ) (C : FiniteTwoUserBlockCode n), 0 < n →
      C.PowerConstrained P₁ P₂ →
      C.information₁ ≤ (n : ℝ) * awgnCapacity P₁)
    (hAWGN₂ : ∀ (n : ℕ) (C : FiniteTwoUserBlockCode n), 0 < n →
      C.PowerConstrained P₁ P₂ →
      C.information₂ ≤ (n : ℝ) * awgnCapacity P₂) :
    r.1 ≤ awgnCapacity P₁ ∧ r.2 ≤ awgnCapacity P₂ := by
  constructor
  · apply S.rate₁_le_awgnCapacity
    intro n hn
    exact hAWGN₁ n (S.code n) hn (S.power n)
  · apply S.rate₂_le_awgnCapacity
    intro n hn
    exact hAWGN₂ n (S.code n) hn (S.power n)

end AchievableCodeSequence

/-- Edge check: the zero-dimensional block still supports the receiver-one
Fano inequality.  Division by blocklength is deliberately absent here. -/
theorem gaussianSingletonCode_fano₁_n0 :
    Real.log (gaussianSingletonCode 0).M₁ ≤
      (gaussianSingletonCode 0).information₁ +
        Real.binEntropy (gaussianSingletonCode 0).error₁ +
          (gaussianSingletonCode 0).error₁ * Real.log (gaussianSingletonCode 0).M₁ :=
  (gaussianSingletonCode 0).fano₁

#print axioms GaussianZ.FiniteCode.gaussianSingletonCode_fano₁_n0
#print axioms GaussianZ.FiniteCode.FiniteTwoUserBlockCode.fano₂
#print axioms GaussianZ.FiniteCode.FiniteTwoUserBlockCode.gaussianSingletonCode_error₁
#print axioms GaussianZ.FiniteCode.gaussianSingletonPhysicalCode
#print axioms GaussianZ.FiniteCode.gaussianSingletonSequence
#print axioms GaussianZ.FiniteCode.FiniteTwoUserBlockCode.independent_messages
#print axioms GaussianZ.FiniteCode.FiniteTwoUserBlockCode.genieDecoder_genieOutput
#print axioms GaussianZ.FiniteCode.FiniteTwoUserBlockCode.genieDecoder_genieOutput_ae
#print axioms GaussianZ.FiniteCode.AchievableCodeSequence.pointwise_awgn_bounds_of_averagePower
#print axioms GaussianZ.FiniteCode.mutualInformation_map_right_le
#print axioms GaussianZ.FiniteCode.FiniteTwoUserBlockCode.independent_inputs
#print axioms GaussianZ.FiniteCode.FiniteTwoUserBlockCode.fano_uniform_reconstruction
#print axioms GaussianZ.FiniteCode.FanoCore.fano_uniform_reconstruction
#print axioms GaussianZ.FiniteCode.MarkovDPI.markov_data_processing
#print axioms GaussianZ.FiniteCode.FiniteTwoUserBlockCode.markov_data_processing
#print axioms GaussianZ.FiniteCode.FiniteTwoUserBlockCode.fano₁
#print axioms GaussianZ.FiniteCode.FiniteTwoUserBlockCode.weighted_fano
#print axioms GaussianZ.FiniteCode.AchievableCodeSequence.fanoRemainder_tendsto
#print axioms GaussianZ.FiniteCode.AchievableCodeSequence.rate_le_of_fano_information
#print axioms GaussianZ.FiniteCode.mutualInformation_eq_zero_of_indepFun
#print axioms GaussianZ.FiniteCode.AchievableCodeSequence.approximationError_tendsto
#print axioms GaussianZ.FiniteCode.AchievableCodeSequence.weightedRate_le_of_averagePowerDual

end
end GaussianZ.FiniteCode
