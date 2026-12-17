import GaussianZ.SuperpositionAudit
import GaussianZ.KnownCloudPrivate

/-!
# Receiver two: exact residual channels with arbitrary finite interference

The selected private and sender-two books are finite deterministic inputs.  They
are not assumed Gaussian.  This file expresses the two receiver-two stages as
ordinary finite-message average errors against the *actual* induced noise laws.
-/

namespace GaussianZ.LayeredAchievability.ReceiverTwoResidual

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.FiniteCode.TimeSharing
open GaussianZ.PositiveRateBase
open GaussianZ.LayeredAchievability
open GaussianZ.LayeredAchievability.ReceiverOneAWGN

/-- Average finite-message error for an arbitrary noise law.  Unlike
`GaussianZ.PositiveRateBase.averageError`, the noise need not be Gaussian. -/
noncomputable def noisyAverageError {M : ℕ} [NeZero M]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (ν : Measure E) (c : Fin M → E) (d : E → Fin M) : ℝ :=
  ((uniformMessageLaw M).prod ν).real {p | d (c p.1 + p.2) ≠ p.1}

lemma measurableSet_noisyAverageError {M : ℕ} [NeZero M]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (_ν : Measure E) (c : Fin M → E) (d : E → Fin M) (hd : Measurable d) :
    MeasurableSet {p : Fin M × E | d (c p.1 + p.2) ≠ p.1} := by
  have hc : Measurable c := measurable_of_finite c
  have hxy : Measurable (fun p : Fin M × E ↦ c p.1 + p.2) :=
    (hc.comp measurable_fst).add measurable_snd
  have heq : MeasurableSet {p : Fin M × E | d (c p.1 + p.2) = p.1} :=
    measurableSet_eq_fun (hd.comp hxy) measurable_fst
  exact heq.compl

/-- Conditional-on-message finite-sum formula for arbitrary-noise average error. -/
lemma noisyAverageError_eq_sum {M : ℕ} [NeZero M]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (ν : Measure E) [IsFiniteMeasure ν] (c : Fin M → E) (d : E → Fin M) (hd : Measurable d) :
    noisyAverageError ν c d = ∑ w : Fin M, (M : ℝ)⁻¹ *
      ν.real {z | d (c w + z) ≠ w} := by
  let S : Set (Fin M × E) := {p | d (c p.1 + p.2) ≠ p.1}
  have hS : MeasurableSet S := measurableSet_noisyAverageError ν c d hd
  have hsec (w : Fin M) : Prod.mk w ⁻¹' S = {z | d (c w + z) ≠ w} := rfl
  rw [noisyAverageError, measureReal_def, Measure.prod_apply hS]
  simp_rw [hsec]
  rw [lintegral_fintype]
  have hterm (w : Fin M) :
      ν {z | d (c w + z) ≠ w} * uniformMessageLaw M {w} =
        (M : ℝ≥0∞)⁻¹ * ν {z | d (c w + z) ≠ w} := by
    simp [GaussianZ.FiniteCode.uniformMessageLaw, mul_comm]
  simp_rw [hterm]
  rw [ENNReal.toReal_sum (fun a _ ↦
    ENNReal.mul_ne_top (by simp [NeZero.ne M]) (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    measureReal_def, ← Finset.mul_sum]


/-- Real measure of a finite uniform mixture, as an exact finite sum. -/
lemma map_uniform_prod_real_eq_sum {K : ℕ} [NeZero K]
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (ν : Measure E) [IsFiniteMeasure ν] (h : Fin K × E → F) (hh : Measurable h)
    (S : Set F) (hS : MeasurableSet S) :
    (((uniformMessageLaw K).prod ν).map h).real S =
      ∑ k : Fin K, (K : ℝ)⁻¹ * ν.real {z | h (k, z) ∈ S} := by
  let T : Set (Fin K × E) := h ⁻¹' S
  have hT : MeasurableSet T := hh hS
  have hsec (k : Fin K) : Prod.mk k ⁻¹' T = {z | h (k, z) ∈ S} := rfl
  rw [measureReal_def, Measure.map_apply hh hS, Measure.prod_apply hT]
  simp_rw [hsec]
  rw [lintegral_fintype]
  have hterm (k : Fin K) :
      ν {z | h (k, z) ∈ S} * uniformMessageLaw K {k} =
        (K : ℝ≥0∞)⁻¹ * ν {z | h (k, z) ∈ S} := by
    simp [GaussianZ.FiniteCode.uniformMessageLaw, mul_comm]
  simp_rw [hterm]
  rw [ENNReal.toReal_sum (fun a _ ↦
    ENNReal.mul_ne_top (by simp [NeZero.ne K]) (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    measureReal_def, ← Finset.mul_sum]


/-- Product with a uniform finite factor integrates to an exact finite sum. -/
lemma uniform_prod_real_eq_sum {K : ℕ} [NeZero K]
    {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] (S : Set (Fin K × E)) (hS : MeasurableSet S) :
    ((uniformMessageLaw K).prod ν).real S =
      ∑ k : Fin K, (K : ℝ)⁻¹ * ν.real {z | (k, z) ∈ S} := by
  have h := map_uniform_prod_real_eq_sum ν (id : Fin K × E → Fin K × E)
    measurable_id S hS
  simpa only [Measure.map_id, id_eq] using h

/-- Average error against a finite-mixture noise law is an exact double sum of
conditional noise errors. -/
lemma noisyAverageError_map_uniform_prod_eq_sum {M K : ℕ} [NeZero M] [NeZero K]
    {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSpace F]
    (ν : Measure F) [IsFiniteMeasure ν] (h : Fin K × F → E) (hh : Measurable h)
    (c : Fin M → E) (d : E → Fin M) (hd : Measurable d) :
    noisyAverageError (((uniformMessageLaw K).prod ν).map h) c d =
      ∑ w : Fin M, (M : ℝ)⁻¹ * ∑ k : Fin K, (K : ℝ)⁻¹ *
        ν.real {z | d (c w + h (k, z)) ≠ w} := by
  rw [noisyAverageError_eq_sum _ c d hd]
  apply Finset.sum_congr rfl
  intro w _
  have hS : MeasurableSet {z : E | d (c w + z) ≠ w} := by
    have heq : MeasurableSet {z : E | d (c w + z) = w} := measurableSet_eq_fun
      (hd.comp (measurable_const.add measurable_id)) measurable_const
    exact heq.compl
  rw [map_uniform_prod_real_eq_sum ν h hh _ hS]
  rfl

/-- The independent finite private codeword and Gaussian noise, viewed as one
(possibly non-Gaussian) additive interference law. -/
noncomputable def privateInterferenceLaw {Mp n : ℕ} [NeZero Mp]
    (a : ℝ) (v : Fin Mp → Block n) : Measure (Block n) :=
  ((uniformMessageLaw Mp).prod (stdGaussian (Block n))).map
    (fun q ↦ a • v q.1 + q.2)

lemma measurable_privateInterference {Mp n : ℕ} [NeZero Mp]
    (a : ℝ) (v : Fin Mp → Block n) :
    Measurable (fun q : Fin Mp × Block n ↦ a • v q.1 + q.2) := by
  exact ((measurable_const_smul a).comp
    ((measurable_of_finite v).comp measurable_fst)).add measurable_snd

/-- The joint law of sender two's message and its exact residual interference. -/
lemma map_messageTwo_privateInterference {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂] (a : ℝ) (v : Fin Mp → Block n) :
    (codingLaw (Mc * Mp) M₂ n).map (fun ω ↦
      (message₂ ω, a • v (privateMessage ω) + noise₂ ω)) =
      (uniformMessageLaw M₂).prod (privateInterferenceLaw a v) := by
  let Up := uniformMessageLaw Mp
  let U₂ := uniformMessageLaw M₂
  let G := stdGaussian (Block n)
  let f : (Fin (Mc * Mp) × Fin M₂) → (Fin Mp × Fin M₂) :=
    fun m ↦ (privateIndex m.1, m.2)
  let T₀ : CodingExperiment (Mc * Mp) M₂ n → ((Fin Mp × Fin M₂) × Block n) :=
    Prod.map f Prod.snd
  let R : ((Fin Mp × Fin M₂) × Block n) → (Fin M₂ × (Fin Mp × Block n)) :=
    MeasurableEquiv.prodAssoc ∘ Prod.map Prod.swap id
  have hf : Measurable f := by
    exact ((measurable_of_finite privateIndex).comp measurable_fst).prodMk measurable_snd
  have hprivate : (uniformMessageLaw (Mc * Mp)).map privateIndex = Up := by
    have hcomp : (privateIndex (Mc := Mc) (Mp := Mp)) =
        Prod.snd ∘ finProdFinEquiv.symm := rfl
    rw [hcomp]
    calc
      (uniformMessageLaw (Mc * Mp)).map (Prod.snd ∘ finProdFinEquiv.symm) =
          ((uniformMessageLaw (Mc * Mp)).map finProdFinEquiv.symm).map Prod.snd := by
        exact (Measure.map_map measurable_snd (measurable_of_finite _)).symm
      _ = Up := by
        rw [map_symm_uniformMessageLaw']
        simp only [Measure.map_snd_prod, measure_univ, one_smul, Up]
  have hT₀ : (codingLaw (Mc * Mp) M₂ n).map T₀ = (Up.prod U₂).prod G := by
    unfold T₀ codingLaw
    rw [← Measure.map_prod_map _ _ hf measurable_snd]
    rw [show f = Prod.map privateIndex id by rfl,
      ← Measure.map_prod_map _ _ (measurable_of_finite _) measurable_id]
    simp only [Measure.map_id, Measure.map_snd_prod, measure_univ, one_smul, hprivate,
      Up, U₂, G]
  have hR : ((Up.prod U₂).prod G).map R = U₂.prod (Up.prod G) := by
    calc
      ((Up.prod U₂).prod G).map R =
          (((Up.prod U₂).prod G).map (Prod.map Prod.swap id)).map
            MeasurableEquiv.prodAssoc := by
        exact (Measure.map_map MeasurableEquiv.prodAssoc.measurable
          (measurable_swap.prodMap measurable_id)).symm
      _ = ((U₂.prod Up).prod G).map MeasurableEquiv.prodAssoc := by
        rw [← Measure.map_prod_map _ _ measurable_swap measurable_id]
        simp only [Measure.map_id, Measure.prod_swap]
      _ = U₂.prod (Up.prod G) := Measure.prodAssoc_prod
  let h : Fin Mp × Block n → Block n := fun q ↦ a • v q.1 + q.2
  have hh : Measurable h := measurable_privateInterference a v
  have hRm : Measurable R :=
    MeasurableEquiv.prodAssoc.measurable.comp (measurable_swap.prodMap measurable_id)
  have hTm : Measurable T₀ := hf.prodMap measurable_snd
  have hHm : Measurable (Prod.map (id : Fin M₂ → Fin M₂) h) :=
    (measurable_id : Measurable (id : Fin M₂ → Fin M₂)).prodMap hh
  have hcomp : (fun ω : CodingExperiment (Mc * Mp) M₂ n ↦
      (message₂ ω, a • v (privateMessage ω) + noise₂ ω)) =
      (Prod.map id h ∘ R) ∘ T₀ := rfl
  rw [hcomp]
  calc
    (codingLaw (Mc * Mp) M₂ n).map ((Prod.map id h ∘ R) ∘ T₀) =
        ((codingLaw (Mc * Mp) M₂ n).map T₀).map (Prod.map id h ∘ R) := by
      exact (Measure.map_map (hHm.comp hRm) hTm).symm
    _ = (((codingLaw (Mc * Mp) M₂ n).map T₀).map R).map (Prod.map id h) := by
      exact (Measure.map_map hHm hRm).symm
    _ = (U₂.prod (Up.prod G)).map (Prod.map id h) := by rw [hT₀, hR]
    _ = (uniformMessageLaw M₂).prod (privateInterferenceLaw a v) := by
      rw [← Measure.map_prod_map _ _ measurable_id hh]
      simp only [Measure.map_id, privateInterferenceLaw, Up, U₂, G, h]

/-- Receiver two's second-stage residual probability is exactly sender two's
finite-code average error against the actual mixed interference law. -/
lemma receiverTwoMessageResidualError_eq_noisyAverageError {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (D : LayeredDecoders Mc Mp M₂ n)
    (v : Fin Mp → Block n) (c₂ : Fin M₂ → Block n) :
    (codingLaw (Mc * Mp) M₂ n).real (receiverTwoMessageResidualError a D v c₂) =
      noisyAverageError (privateInterferenceLaw a v) c₂ D.message₂ := by
  let Q : CodingExperiment (Mc * Mp) M₂ n → Fin M₂ × Block n :=
    fun ω ↦ (message₂ ω, a • v (privateMessage ω) + noise₂ ω)
  let S : Set (Fin M₂ × Block n) :=
    {q | D.message₂ (c₂ q.1 + q.2) ≠ q.1}
  have hQ : Measurable Q := by
    exact (measurable_snd.comp measurable_fst).prodMk
      (((measurable_const_smul a).comp
        ((measurable_of_finite v).comp
          ((measurable_of_finite privateIndex).comp
            (measurable_fst.comp measurable_fst)))).add
        (measurable_snd.comp measurable_snd))
  have hS : MeasurableSet S := by
    have heq : MeasurableSet {q : Fin M₂ × Block n |
        D.message₂ (c₂ q.1 + q.2) = q.1} := measurableSet_eq_fun
      (D.message₂_measurable.comp
        (((measurable_of_finite c₂).comp measurable_fst).add measurable_snd)) measurable_fst
    exact heq.compl
  have hset : receiverTwoMessageResidualError a D v c₂ = Q ⁻¹' S := by
    ext ω
    change (D.message₂ (a • v (privateMessage ω) + c₂ (message₂ ω) + noise₂ ω) ≠
      message₂ ω) ↔ D.message₂ (c₂ (message₂ ω) +
        (a • v (privateMessage ω) + noise₂ ω)) ≠ message₂ ω
    rw [show a • v (privateMessage ω) + c₂ (message₂ ω) + noise₂ ω =
      c₂ (message₂ ω) + (a • v (privateMessage ω) + noise₂ ω) by abel]
  rw [hset, noisyAverageError, measureReal_def, measureReal_def,
    ← Measure.map_apply hQ hS, map_messageTwo_privateInterference a v]



/-- Fully explicit conditional Gaussian sum for receiver two's second stage.
The private index ranges over the actual finite selected book. -/
lemma receiverTwoMessageResidualError_eq_double_sum {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (D : LayeredDecoders Mc Mp M₂ n)
    (v : Fin Mp → Block n) (c₂ : Fin M₂ → Block n) :
    (codingLaw (Mc * Mp) M₂ n).real (receiverTwoMessageResidualError a D v c₂) =
      ∑ w : Fin M₂, (M₂ : ℝ)⁻¹ * ∑ k : Fin Mp, (Mp : ℝ)⁻¹ *
        (stdGaussian (Block n)).real
          {z | D.message₂ (c₂ w + (a • v k + z)) ≠ w} := by
  rw [receiverTwoMessageResidualError_eq_noisyAverageError]
  exact noisyAverageError_map_uniform_prod_eq_sum (stdGaussian (Block n))
    (fun q : Fin Mp × Block n ↦ a • v q.1 + q.2)
    (measurable_privateInterference a v) c₂ D.message₂ D.message₂_measurable

/-- Exact receiver-two cloud-stage interference: the arbitrary selected private
and sender-two codewords plus Gaussian noise. -/
noncomputable def cloudInterferenceLaw {Mp M₂ n : ℕ} [NeZero Mp] [NeZero M₂]
    (a : ℝ) (v : Fin Mp → Block n) (c₂ : Fin M₂ → Block n) : Measure (Block n) :=
  ((uniformMessageLaw Mp).prod ((uniformMessageLaw M₂).prod (stdGaussian (Block n)))).map
    (fun q ↦ a • v q.1 + c₂ q.2.1 + q.2.2)

lemma measurable_cloudInterference {Mp M₂ n : ℕ} [NeZero Mp] [NeZero M₂]
    (a : ℝ) (v : Fin Mp → Block n) (c₂ : Fin M₂ → Block n) :
    Measurable (fun q : Fin Mp × (Fin M₂ × Block n) ↦
      a • v q.1 + c₂ q.2.1 + q.2.2) := by
  exact (((measurable_const_smul a).comp
    ((measurable_of_finite v).comp measurable_fst)).add
    ((measurable_of_finite c₂).comp (measurable_fst.comp measurable_snd))).add
      (measurable_snd.comp measurable_snd)

/-- The cloud message is independent of the entire exact receiver-two cloud
interference, with the displayed finite-mixture/Gaussian product law. -/
lemma map_cloudMessage_cloudInterference {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (v : Fin Mp → Block n) (c₂ : Fin M₂ → Block n) :
    (codingLaw (Mc * Mp) M₂ n).map (fun ω ↦
      (cloudMessage ω, a • v (privateMessage ω) + c₂ (message₂ ω) + noise₂ ω)) =
      (uniformMessageLaw Mc).prod (cloudInterferenceLaw a v c₂) := by
  let Uc := uniformMessageLaw Mc
  let Up := uniformMessageLaw Mp
  let U₂ := uniformMessageLaw M₂
  let G := stdGaussian (Block n)
  let f : (Fin (Mc * Mp) × Fin M₂) → ((Fin Mc × Fin Mp) × Fin M₂) :=
    fun m ↦ (finProdFinEquiv.symm m.1, m.2)
  let T₀ : CodingExperiment (Mc * Mp) M₂ n →
      (((Fin Mc × Fin Mp) × Fin M₂) × Block n) := Prod.map f Prod.snd
  let R : (((Fin Mc × Fin Mp) × Fin M₂) × Block n) →
      (Fin Mc × (Fin Mp × (Fin M₂ × Block n))) :=
    MeasurableEquiv.prodAssoc ∘ MeasurableEquiv.prodAssoc
  have hf : Measurable f := by
    exact ((measurable_of_finite finProdFinEquiv.symm).comp measurable_fst).prodMk
      measurable_snd
  have hT₀ : (codingLaw (Mc * Mp) M₂ n).map T₀ = ((Uc.prod Up).prod U₂).prod G := by
    unfold T₀ codingLaw
    rw [← Measure.map_prod_map _ _ hf measurable_snd]
    rw [show f = Prod.map finProdFinEquiv.symm id by rfl,
      ← Measure.map_prod_map _ _ (measurable_of_finite _) measurable_id]
    simp only [Measure.map_id, Measure.map_snd_prod, measure_univ, one_smul,
      map_symm_uniformMessageLaw', Uc, Up, U₂, G]
  have hR : (((Uc.prod Up).prod U₂).prod G).map R =
      Uc.prod (Up.prod (U₂.prod G)) := by
    calc
      (((Uc.prod Up).prod U₂).prod G).map R =
          ((((Uc.prod Up).prod U₂).prod G).map MeasurableEquiv.prodAssoc).map
            MeasurableEquiv.prodAssoc := by
        exact (Measure.map_map MeasurableEquiv.prodAssoc.measurable
          MeasurableEquiv.prodAssoc.measurable).symm
      _ = Uc.prod (Up.prod (U₂.prod G)) := by
        rw [Measure.prodAssoc_prod, Measure.prodAssoc_prod]
  let h : Fin Mp × (Fin M₂ × Block n) → Block n :=
    fun q ↦ a • v q.1 + c₂ q.2.1 + q.2.2
  have hh : Measurable h := measurable_cloudInterference a v c₂
  have hRm : Measurable R :=
    MeasurableEquiv.prodAssoc.measurable.comp MeasurableEquiv.prodAssoc.measurable
  have hTm : Measurable T₀ := hf.prodMap measurable_snd
  have hHm : Measurable (Prod.map (id : Fin Mc → Fin Mc) h) :=
    (measurable_id : Measurable (id : Fin Mc → Fin Mc)).prodMap hh
  have hcomp : (fun ω : CodingExperiment (Mc * Mp) M₂ n ↦
      (cloudMessage ω, a • v (privateMessage ω) + c₂ (message₂ ω) + noise₂ ω)) =
      (Prod.map id h ∘ R) ∘ T₀ := rfl
  rw [hcomp]
  calc
    (codingLaw (Mc * Mp) M₂ n).map ((Prod.map id h ∘ R) ∘ T₀) =
        ((codingLaw (Mc * Mp) M₂ n).map T₀).map (Prod.map id h ∘ R) := by
      exact (Measure.map_map (hHm.comp hRm) hTm).symm
    _ = (((codingLaw (Mc * Mp) M₂ n).map T₀).map R).map (Prod.map id h) := by
      exact (Measure.map_map hHm hRm).symm
    _ = (Uc.prod (Up.prod (U₂.prod G))).map (Prod.map id h) := by rw [hT₀, hR]
    _ = (uniformMessageLaw Mc).prod (cloudInterferenceLaw a v c₂) := by
      rw [← Measure.map_prod_map _ _ measurable_id hh]
      simp only [Measure.map_id, cloudInterferenceLaw, Uc, Up, U₂, G, h]

/-- Cloud recovery at receiver two is finite-code decoding of `a • u` against
its actual non-Gaussian mixed interference. -/
lemma receiverTwoCloudError_eq_noisyAverageError {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (D : LayeredDecoders Mc Mp M₂ n) (u : Fin Mc → Block n)
    (v : Fin Mp → Block n) (c₂ : Fin M₂ → Block n) :
    (codingLaw (Mc * Mp) M₂ n).real (receiverTwoCloudError a D u v c₂) =
      noisyAverageError (cloudInterferenceLaw a v c₂) (fun w ↦ a • u w) D.cloud₂ := by
  let Q : CodingExperiment (Mc * Mp) M₂ n → Fin Mc × Block n :=
    fun ω ↦ (cloudMessage ω, a • v (privateMessage ω) + c₂ (message₂ ω) + noise₂ ω)
  let S : Set (Fin Mc × Block n) :=
    {q | D.cloud₂ (a • u q.1 + q.2) ≠ q.1}
  have hQ : Measurable Q := by
    apply Measurable.prodMk
    · exact (measurable_of_finite cloudIndex).comp (measurable_fst.comp measurable_fst)
    · exact (((measurable_const_smul a).comp
        ((measurable_of_finite v).comp
          ((measurable_of_finite privateIndex).comp
            (measurable_fst.comp measurable_fst)))).add
        ((measurable_of_finite c₂).comp (measurable_snd.comp measurable_fst))).add
          (measurable_snd.comp measurable_snd)
  have hS : MeasurableSet S := by
    have heq : MeasurableSet {q : Fin Mc × Block n |
        D.cloud₂ (a • u q.1 + q.2) = q.1} := measurableSet_eq_fun
      (D.cloud₂_measurable.comp (((measurable_const_smul a).comp
        ((measurable_of_finite u).comp measurable_fst)).add measurable_snd)) measurable_fst
    exact heq.compl
  have hset : receiverTwoCloudError a D u v c₂ = Q ⁻¹' S := by
    ext ω
    change (D.cloud₂ (a • (u (cloudMessage ω) + v (privateMessage ω)) +
      c₂ (message₂ ω) + noise₂ ω) ≠ cloudMessage ω) ↔
      D.cloud₂ (a • u (cloudMessage ω) +
        (a • v (privateMessage ω) + c₂ (message₂ ω) + noise₂ ω)) ≠ cloudMessage ω
    rw [show a • (u (cloudMessage ω) + v (privateMessage ω)) +
      c₂ (message₂ ω) + noise₂ ω = a • u (cloudMessage ω) +
        (a • v (privateMessage ω) + c₂ (message₂ ω) + noise₂ ω) by
      rw [smul_add]; abel]
  rw [hset, noisyAverageError, measureReal_def, measureReal_def,
    ← Measure.map_apply hQ hS, map_cloudMessage_cloudInterference a v c₂]



/-- Cloud interference on a measurable event is a private/sender-two double
sum of ordinary Gaussian real measures. -/
lemma cloudInterferenceLaw_real_eq_double_sum {Mp M₂ n : ℕ} [NeZero Mp] [NeZero M₂]
    (a : ℝ) (v : Fin Mp → Block n) (c₂ : Fin M₂ → Block n)
    (S : Set (Block n)) (hS : MeasurableSet S) :
    (cloudInterferenceLaw a v c₂).real S =
      ∑ k : Fin Mp, (Mp : ℝ)⁻¹ * ∑ j : Fin M₂, (M₂ : ℝ)⁻¹ *
        (stdGaussian (Block n)).real {z | a • v k + c₂ j + z ∈ S} := by
  unfold cloudInterferenceLaw
  rw [map_uniform_prod_real_eq_sum ((uniformMessageLaw M₂).prod (stdGaussian (Block n)))
    (fun q : Fin Mp × (Fin M₂ × Block n) ↦ a • v q.1 + c₂ q.2.1 + q.2.2)
    (measurable_cloudInterference a v c₂) S hS]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  let T : Set (Fin M₂ × Block n) := {q | a • v k + c₂ q.1 + q.2 ∈ S}
  have hT : MeasurableSet T := by
    have hm : Measurable (fun q : Fin M₂ × Block n ↦ a • v k + c₂ q.1 + q.2) :=
      (measurable_const.add ((measurable_of_finite c₂).comp measurable_fst)).add
        measurable_snd
    exact hm hS
  have hprod := uniform_prod_real_eq_sum (stdGaussian (Block n)) T hT
  simpa only [T, Set.mem_ofPred_eq] using hprod

/-- Fully explicit conditional Gaussian sum for receiver-two cloud recovery. -/
lemma receiverTwoCloudError_eq_triple_sum {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (D : LayeredDecoders Mc Mp M₂ n) (u : Fin Mc → Block n)
    (v : Fin Mp → Block n) (c₂ : Fin M₂ → Block n) :
    (codingLaw (Mc * Mp) M₂ n).real (receiverTwoCloudError a D u v c₂) =
      ∑ w : Fin Mc, (Mc : ℝ)⁻¹ * ∑ k : Fin Mp, (Mp : ℝ)⁻¹ *
        ∑ j : Fin M₂, (M₂ : ℝ)⁻¹ * (stdGaussian (Block n)).real
          {z | D.cloud₂ (a • u w + (a • v k + c₂ j + z)) ≠ w} := by
  rw [receiverTwoCloudError_eq_noisyAverageError]
  unfold cloudInterferenceLaw
  rw [noisyAverageError_map_uniform_prod_eq_sum
    ((uniformMessageLaw M₂).prod (stdGaussian (Block n)))
    (fun q : Fin Mp × (Fin M₂ × Block n) ↦ a • v q.1 + c₂ q.2.1 + q.2.2)
    (measurable_cloudInterference a v c₂) (fun w ↦ a • u w) D.cloud₂
    D.cloud₂_measurable]
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  let T : Set (Fin M₂ × Block n) :=
    {q | D.cloud₂ (a • u w + (a • v k + c₂ q.1 + q.2)) ≠ w}
  have hT : MeasurableSet T := by
    have hm : Measurable (fun q : Fin M₂ × Block n ↦
        D.cloud₂ (a • u w + (a • v k + c₂ q.1 + q.2))) :=
      D.cloud₂_measurable.comp (measurable_const.add
        ((measurable_const.add ((measurable_of_finite c₂).comp measurable_fst)).add
          measurable_snd))
    exact measurableSet_eq_fun hm measurable_const |>.compl
  have hprod := uniform_prod_real_eq_sum (stdGaussian (Block n)) T hT
  simpa only [T, Set.mem_ofPred_eq] using hprod

/-- The public receiver-two error is bounded by the two exact finite-code
arbitrary-noise average errors. -/
lemma layeredSuperpositionCode_error₂_le_noisyAverageError {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (c₂ : Fin M₂ → Block n) (D : LayeredDecoders Mc Mp M₂ n) :
    (layeredSuperpositionCode a u v c₂ D).error₂ ≤
      noisyAverageError (cloudInterferenceLaw a v c₂) (fun w ↦ a • u w) D.cloud₂ +
      noisyAverageError (privateInterferenceLaw a v) c₂ D.message₂ := by
  calc
    (layeredSuperpositionCode a u v c₂ D).error₂ ≤
        (codingLaw (Mc * Mp) M₂ n).real (receiverTwoCloudError a D u v c₂) +
        (codingLaw (Mc * Mp) M₂ n).real (receiverTwoMessageResidualError a D v c₂) :=
      layeredSuperpositionCode_error₂_le_residual a u v c₂ D
    _ = noisyAverageError (cloudInterferenceLaw a v c₂) (fun w ↦ a • u w) D.cloud₂ +
        noisyAverageError (privateInterferenceLaw a v) c₂ D.message₂ := by
      rw [receiverTwoCloudError_eq_noisyAverageError,
        receiverTwoMessageResidualError_eq_noisyAverageError]

/-- Vanishing exact arbitrary-noise stage errors imply vanishing public
receiver-two operational error for the same selected books and decoders. -/
lemma layeredSuperpositionCode_error₂_tendsto_of_noisyAverageError
    {Mc Mp M₂ : ℕ → ℕ} [∀ n, NeZero (Mc n)] [∀ n, NeZero (Mp n)]
    [∀ n, NeZero (M₂ n)] (a : ℝ)
    (u : ∀ n, Fin (Mc n) → Block n) (v : ∀ n, Fin (Mp n) → Block n)
    (c₂ : ∀ n, Fin (M₂ n) → Block n)
    (D : ∀ n, LayeredDecoders (Mc n) (Mp n) (M₂ n) n)
    (hcloud : Tendsto (fun n ↦ noisyAverageError
      (cloudInterferenceLaw a (v n) (c₂ n)) (fun w ↦ a • u n w) (D n).cloud₂)
      atTop (nhds 0))
    (hmessage : Tendsto (fun n ↦ noisyAverageError
      (privateInterferenceLaw a (v n)) (c₂ n) (D n).message₂) atTop (nhds 0)) :
    Tendsto (fun n ↦ (layeredSuperpositionCode a (u n) (v n) (c₂ n) (D n)).error₂)
      atTop (nhds 0) := by
  have hsum : Tendsto (fun n ↦ noisyAverageError
      (cloudInterferenceLaw a (v n) (c₂ n)) (fun w ↦ a • u n w) (D n).cloud₂ +
      noisyAverageError (privateInterferenceLaw a (v n)) (c₂ n) (D n).message₂)
      atTop (nhds 0) := by simpa only [zero_add] using hcloud.add hmessage
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · exact Eventually.of_forall fun n ↦
      (layeredSuperpositionCode a (u n) (v n) (c₂ n) (D n)).error₂_nonneg
  · exact Eventually.of_forall fun n ↦
      layeredSuperpositionCode_error₂_le_noisyAverageError a (u n) (v n) (c₂ n) (D n)

end
end GaussianZ.LayeredAchievability.ReceiverTwoResidual

#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.map_messageTwo_privateInterference
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.receiverTwoMessageResidualError_eq_noisyAverageError
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.map_cloudMessage_cloudInterference
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.receiverTwoCloudError_eq_noisyAverageError
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.noisyAverageError_eq_sum
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.layeredSuperpositionCode_error₂_le_noisyAverageError
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.layeredSuperpositionCode_error₂_tendsto_of_noisyAverageError
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.map_uniform_prod_real_eq_sum
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.noisyAverageError_map_uniform_prod_eq_sum
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.receiverTwoMessageResidualError_eq_double_sum
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.uniform_prod_real_eq_sum
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.cloudInterferenceLaw_real_eq_double_sum
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.receiverTwoCloudError_eq_triple_sum
