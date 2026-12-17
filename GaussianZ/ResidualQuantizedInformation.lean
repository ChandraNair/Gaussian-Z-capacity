import GaussianZ.PostInputLowerSemicontinuity
import GaussianZ.CommonSuperpositionPhysical
import GaussianZ.CommonFourResidualPhysical
import GaussianZ.ResidualGaussianEnsembles
import GaussianZ.CommonFourResidualInformation

/-!
# Strict information gaps for quantized physical residual channels
-/

namespace GaussianZ.LayeredAchievability.ResidualQuantizedInformation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal
open GaussianZ.FiniteDMC
open GaussianZ.InformationApproximation

universe u s w

/-- The actual independent context-plus-noise law used by an effective mixed
additive channel. -/
noncomputable def additiveContextNoise {S : Type s}
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (q : PMF S) (t : S → ℝ) (ν : Measure ℝ) : Measure ℝ :=
  (q.toMeasure.prod ν).map (fun z ↦ t z.1 + z.2)

instance {S : Type s} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (q : PMF S) (t : S → ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (additiveContextNoise q t ν) := by
  rw [additiveContextNoise]
  infer_instance

/-- Averaging a physical context and then adding noise is exactly an additive
channel driven by `additiveContextNoise`. -/
lemma contextDMC_mixedAdditiveChannel
    {A : Type u} {S : Type s} {B : Type w}
    [Fintype A] [Fintype S] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass B]
    (q : PMF S) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (s : A → ℝ) (t : S → ℝ) (out : ℝ → B) (hout : Measurable out) (a : A) :
    contextDMC q (Function.uncurry (mixedAdditiveChannel ν s t out)) a =
      ((additiveContextNoise q t ν).map (fun z ↦ out (s a + z))).toPMF := by
  classical
  apply PMF.ext
  intro y
  rw [← PMF.toMeasure_apply_singleton
    (((additiveContextNoise q t ν).map (fun z ↦ out (s a + z))).toPMF) y
    (measurableSet_singleton y), Measure.toPMF_toMeasure]
  have h₁ : Measurable (fun z : ℝ ↦ out (s a + z)) :=
    hout.comp (measurable_const.add measurable_id)
  have h₂ : Measurable (fun z : S × ℝ ↦ t z.1 + z.2) :=
    (measurable_of_finite t).comp measurable_fst |>.add measurable_snd
  rw [Measure.map_apply h₁ (measurableSet_singleton y), additiveContextNoise,
    Measure.map_apply h₂ (h₁ (measurableSet_singleton y)),
    Measure.prod_apply (h₂ (h₁ (measurableSet_singleton y))), lintegral_fintype]
  change (q.bind (mixedAdditiveChannel ν s t out a)) y = _
  simp only [PMF.bind_apply, tsum_fintype]
  apply Finset.sum_congr rfl
  intro b _
  have h₃ : Measurable (fun z : ℝ ↦ out (s a + (t b + z))) :=
    hout.comp (measurable_const.add (measurable_const.add measurable_id))
  rw [← PMF.toMeasure_apply_singleton (mixedAdditiveChannel ν s t out a b) y
    (measurableSet_singleton y), mixedAdditiveChannel_toMeasure,
    Measure.map_apply h₃ (measurableSet_singleton y),
    PMF.toMeasure_apply_singleton q b (measurableSet_singleton b)]
  exact mul_comm _ _

/-- Exact joint law of an effective one-context additive channel. -/
lemma jointPMF_contextDMC_mixedAdditiveChannel
    {A : Type u} {S : Type s} {B : Type w}
    [Fintype A] [Fintype S] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass B]
    (p : PMF A) (q : PMF S) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (sig : A → ℝ) (ctx : S → ℝ) (out : ℝ → B) (hout : Measurable out) :
    (jointPMF p (contextDMC q
      (Function.uncurry (mixedAdditiveChannel ν sig ctx out)))).toMeasure =
      (p.toMeasure.prod (q.toMeasure.prod ν)).map (fun z ↦
        (z.1, out (sig z.1 + (ctx z.2.1 + z.2.2)))) := by
  classical
  let γ := additiveContextNoise q ctx ν
  have hadd : Measurable (fun z : S × ℝ ↦ ctx z.1 + z.2) :=
    (measurable_of_finite ctx).comp measurable_fst |>.add measurable_snd
  have hF : Measurable (fun z : A × ℝ ↦ (z.1, out (sig z.1 + z.2))) :=
    measurable_fst.prodMk (hout.comp
      (((measurable_of_finite sig).comp measurable_fst).add measurable_snd))
  rw [jointPMF_toMeasure_eq_independent_additive_map p _ γ sig out
    (measurable_of_finite sig) hout
    (fun a ↦ contextDMC_mixedAdditiveChannel q ν sig ctx out hout a)]
  have hprod : p.toMeasure.prod γ =
      (p.toMeasure.prod (q.toMeasure.prod ν)).map
        (Prod.map id (fun z : S × ℝ ↦ ctx z.1 + z.2)) := by
    dsimp [γ, additiveContextNoise]
    simpa using Measure.map_prod_map p.toMeasure (q.toMeasure.prod ν)
      measurable_id hadd
  rw [hprod, Measure.map_map hF (measurable_id.prodMap hadd)]
  rfl

/-- The receiver-two two-context channel is a one-context channel whose
context is the independent pair, modulo only reassociation of addition. -/
lemma pairContextDMC_tripleAdditiveChannel
    {A : Type u} {S : Type s} {U : Type*} {B : Type w}
    [Fintype A] [Fintype S] [Fintype U] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace U] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass U] [MeasurableSingletonClass B]
    (q : PMF S) (t : PMF U) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (sig : A → ℝ) (ctx₁ : S → ℝ) (ctx₂ : U → ℝ) (out : ℝ → B) :
    pairContextDMC q t (fun z ↦ tripleAdditiveChannel ν sig ctx₁ ctx₂ out
      z.1 z.2.1 z.2.2) =
      contextDMC (pairPMF q t) (Function.uncurry
        (mixedAdditiveChannel ν sig (fun z : S × U ↦ ctx₁ z.1 + ctx₂ z.2) out)) := by
  funext a
  apply PMF.ext
  intro y
  simp only [pairContextDMC, contextDMC, PMF.bind_apply, tsum_fintype,
    Function.uncurry_apply_pair]
  apply Finset.sum_congr rfl
  intro z hz
  rcases z with ⟨b, j⟩
  congr 2
  apply PMF.toMeasure_injective
  rw [tripleAdditiveChannel_toMeasure, mixedAdditiveChannel_toMeasure]
  congr 1
  funext z
  rw [add_assoc]

/-- Weak convergence of pushforwards under a pointwise-convergent sequence of
measurable maps.  Bounded continuous test functions provide the domination. -/
lemma tendsto_probabilityMeasure_map_of_pointwise
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℕ → Ω → ℝ × ℝ) (F₀ : Ω → ℝ × ℝ)
    (hF : ∀ k, Measurable (F k)) (hF₀ : Measurable F₀)
    (hlim : ∀ x, Tendsto (fun k ↦ F k x) atTop (nhds (F₀ x))) :
    Tendsto (fun k ↦ (μ.map (F k)).toProbabilityMeasure) atTop
      (nhds (μ.map F₀).toProbabilityMeasure) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hleft (k : ℕ) : (∫ p, f p ∂(μ.map (F k))) = ∫ x, f (F k x) ∂μ :=
    integral_map (hF k).aemeasurable f.continuous.aestronglyMeasurable
  have hright : (∫ p, f p ∂(μ.map F₀)) = ∫ x, f (F₀ x) ∂μ :=
    integral_map hF₀.aemeasurable f.continuous.aestronglyMeasurable
  simp only [Measure.coe_toProbabilityMeasure]
  simp_rw [hleft]
  rw [hright]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
  · filter_upwards with k
    exact (f.continuous.measurable.comp (hF k)).aestronglyMeasurable
  · filter_upwards with k
    filter_upwards with x
    exact f.norm_coe_le_norm _
  · exact integrable_const _
  · filter_upwards with x
    exact f.continuous.continuousAt.tendsto.comp (hlim x)

/-- Lower-semicontinuity adapter for varying finite DMCs.  The real joint
representatives need only converge weakly; no refinement compatibility of the
varying quantizers is required. -/
lemma eventually_lt_dmcMutualInformation_of_tendsto_realJoint
    {X Y : ℕ → Type*} [∀ k, Fintype (X k)] [∀ k, Fintype (Y k)]
    [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSpace (Y k)]
    [∀ k, MeasurableSingletonClass (X k)] [∀ k, MeasurableSingletonClass (Y k)]
    (p : ∀ k, PMF (X k)) (W : ∀ k, X k → PMF (Y k))
    (eX : ∀ k, X k → ℝ) (eY : ∀ k, Y k → ℝ)
    (ρ : ℕ → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (ρ k)]
    (ρ₀ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ₀]
    (hρ : Tendsto (fun k ↦ (ρ k).toProbabilityMeasure) atTop
      (nhds ρ₀.toProbabilityMeasure))
    (hcoe : ∀ k, (jointPMF (p k) (W k)).toMeasure.map
      (Prod.map (eX k) (eY k)) = ρ k)
    {R : ℝ} (hR : ENNReal.ofReal R < GaussianZ.jointMutualInformation ρ₀) :
    ∀ᶠ k in atTop, R < dmcMutualInformation (p k) (W k) := by
  have hlsc : GaussianZ.jointMutualInformation ρ₀ ≤
      liminf (fun k ↦ GaussianZ.jointMutualInformation (ρ k)) atTop := by
    have h := GaussianZ.RD.Attainment.mutualInformation_le_liminf_of_tendsto hρ
    simpa only [GaussianZ.RD.Attainment.mutualInformation,
      GaussianZ.RD.Attainment.productReference, GaussianZ.jointMutualInformation,
      ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_map,
      Measure.coe_toProbabilityMeasure] using h
  have hreal (k : ℕ) : GaussianZ.jointMutualInformation (ρ k) ≤
      GaussianZ.jointMutualInformation (jointPMF (p k) (W k)).toMeasure := by
    rw [← hcoe k]
    exact GaussianZ.jointMutualInformation_map_le _ _ _
      (measurable_of_finite _) (measurable_of_finite _)
  have hlsc' : GaussianZ.jointMutualInformation ρ₀ ≤
      liminf (fun k ↦ GaussianZ.jointMutualInformation
        (jointPMF (p k) (W k)).toMeasure) atTop :=
    hlsc.trans (liminf_le_liminf (Eventually.of_forall hreal))
  have hev : ∀ᶠ k in atTop, ENNReal.ofReal R <
      GaussianZ.jointMutualInformation (jointPMF (p k) (W k)).toMeasure :=
    eventually_lt_of_lt_liminf (hR.trans_le hlsc')
  by_cases hR0 : 0 ≤ R
  · filter_upwards [hev] with k hk
    rw [dmcMutualInformation_eq_toReal_jointMutualInformation]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hR0
      (jointMutualInformation_jointPMF_ne_top (p k) (W k))).mp hk
  · have hRneg : R < 0 := lt_of_not_ge hR0
    filter_upwards with k
    rw [dmcMutualInformation_eq_toReal_jointMutualInformation]
    exact hRneg.trans_le ENNReal.toReal_nonneg

/-- A varying argument can be inserted into the saturated dyadic quantizer. -/
lemma tendsto_physicalQuantizer_comp'
    {x : ℕ → ℝ} {a : ℝ} (hx : Tendsto x atTop (nhds a)) :
    Tendsto (fun k ↦ physicalQuantizer k (x k)) atTop (nhds a) := by
  have hev_abs : ∀ᶠ k in atTop, |x k| < |a| + 1 :=
    hx.abs.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))
  have hbound : ∀ᶠ k in atTop,
      ‖physicalQuantizer k (x k) - x k‖ ≤ 1 / ((2 : ℝ) ^ k) := by
    filter_upwards [hev_abs, eventually_ge_atTop ⌈|a| + 1⌉₊] with k hxk hk
    have hceil : |a| + 1 ≤ (k : ℝ) := (Nat.ceil_le).mp hk
    have hxk' : |x k| ≤ (k : ℝ) := (hxk.trans_le hceil).le
    exact (physicalQuantizer_sub_abs_lt k (x k) hxk').le
  have herr : Tendsto (fun k ↦ physicalQuantizer k (x k) - x k) atTop (nhds 0) :=
    squeeze_zero_norm' hbound tendsto_one_div_two_pow
  simpa only [sub_add_cancel, zero_add] using herr.add hx

/-- Real representative with the quantizer index explicit in the signals. -/
noncomputable def quantizedContextRealJoint
    (μ η ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    [IsProbabilityMeasure ν]
    (sig : ∀ k, PhysicalQuantizerAlphabet k → ℝ)
    (ctx : ∀ k, PhysicalQuantizerAlphabet k → ℝ) (k : ℕ) : Measure (ℝ × ℝ) :=
  (μ.prod (η.prod ν)).map (fun z ↦
    (physicalQuantizer k z.1,
      physicalQuantizer k (sig k (physicalQuantizerSymbol k z.1) +
        (ctx k (physicalQuantizerSymbol k z.2.1) + z.2.2))))

instance (μ η ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    [IsProbabilityMeasure ν]
    (sig : ∀ k, PhysicalQuantizerAlphabet k → ℝ)
    (ctx : ∀ k, PhysicalQuantizerAlphabet k → ℝ) (k : ℕ) :
    IsProbabilityMeasure (quantizedContextRealJoint μ η ν sig ctx k) := by
  rw [quantizedContextRealJoint]
  infer_instance

/-- The unquantized experiment to which the preceding real representatives
converge when `sig` and `ctx` converge. -/
noncomputable def limitContextRealJoint
    (μ η ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    [IsProbabilityMeasure ν]
    (sig₀ ctx₀ : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (μ.prod (η.prod ν)).map (fun z ↦
    (z.1, sig₀ z.1 + (ctx₀ z.2.1 + z.2.2)))

instance (μ η ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    [IsProbabilityMeasure ν] (sig₀ ctx₀ : ℝ → ℝ) :
    IsProbabilityMeasure (limitContextRealJoint μ η ν sig₀ ctx₀) := by
  rw [limitContextRealJoint]
  infer_instance

/-- Coercing the actual finite joint into `ℝ × ℝ` gives exactly its physical
quantized representative. -/
lemma jointPMF_quantizedContext_map_coe
    (μ η ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    [IsProbabilityMeasure ν]
    (sig : ∀ k, PhysicalQuantizerAlphabet k → ℝ)
    (ctx : ∀ k, PhysicalQuantizerAlphabet k → ℝ) (k : ℕ) :
    (jointPMF (physicalQuantizedInputPMF μ k)
      (contextDMC (physicalQuantizedInputPMF η k) (Function.uncurry
        (mixedAdditiveChannel ν (sig k) (ctx k)
          (physicalQuantizerSymbol k))))).toMeasure.map
      (Prod.map (fun x : PhysicalQuantizerAlphabet k ↦ (x : ℝ))
        (fun y : PhysicalQuantizerAlphabet k ↦ (y : ℝ))) =
      quantizedContextRealJoint μ η ν sig ctx k := by
  classical
  let Q := physicalQuantizerSymbol k
  let F : PhysicalQuantizerAlphabet k × (PhysicalQuantizerAlphabet k × ℝ) →
      PhysicalQuantizerAlphabet k × PhysicalQuantizerAlphabet k := fun z ↦
    (z.1, Q (sig k z.1 + (ctx k z.2.1 + z.2.2)))
  let E : PhysicalQuantizerAlphabet k × PhysicalQuantizerAlphabet k → ℝ × ℝ :=
    Prod.map (fun x ↦ (x : ℝ)) (fun y ↦ (y : ℝ))
  have hQ : Measurable Q := measurable_physicalQuantizerSymbol k
  have hF : Measurable F :=
    measurable_fst.prodMk (hQ.comp
      (((measurable_of_finite (sig k)).comp measurable_fst).add
        (((measurable_of_finite (ctx k)).comp (measurable_fst.comp measurable_snd)).add
          (measurable_snd.comp measurable_snd))))
  have hE : Measurable E := measurable_subtype_coe.prodMap measurable_subtype_coe
  have hadd : Measurable (Prod.map Q id :
      ℝ × ℝ → PhysicalQuantizerAlphabet k × ℝ) :=
    hQ.prodMap measurable_id
  have hinner : (η.map Q).prod ν = (η.prod ν).map (Prod.map Q id) := by
    simpa using Measure.map_prod_map η ν hQ measurable_id
  have houter : (μ.map Q).prod ((η.map Q).prod ν) =
      (μ.prod (η.prod ν)).map (Prod.map Q (Prod.map Q id)) := by
    rw [hinner]
    exact Measure.map_prod_map μ (η.prod ν) hQ (hQ.prodMap measurable_id)
  rw [jointPMF_contextDMC_mixedAdditiveChannel
    (p := physicalQuantizedInputPMF μ k) (q := physicalQuantizedInputPMF η k)
    (ν := ν) (sig := sig k) (ctx := ctx k)
    (out := physicalQuantizerSymbol k) (hout := measurable_physicalQuantizerSymbol k)]
  change (((physicalQuantizedInputPMF μ k).toMeasure.prod
    ((physicalQuantizedInputPMF η k).toMeasure.prod ν)).map F).map E = _
  rw [Measure.map_map hE hF, physicalQuantizedInputPMF_toMeasure,
    physicalQuantizedInputPMF_toMeasure, houter]
  have hcomp : Measurable (E ∘ F) := hE.comp hF
  rw [Measure.map_map hcomp (hQ.prodMap hadd)]
  rfl

/-- Every rate strictly below the original superposition information is
eventually below the information of the actual finite post-input quantized
channel. -/
lemma eventually_lt_dmcMutualInformation_quantizedContext
    (μ η ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    [IsProbabilityMeasure ν]
    (sig : ∀ k, PhysicalQuantizerAlphabet k → ℝ)
    (ctx : ∀ k, PhysicalQuantizerAlphabet k → ℝ)
    (sig₀ ctx₀ : ℝ → ℝ) (hsig₀ : Measurable sig₀) (hctx₀ : Measurable ctx₀)
    (hsig : ∀ x, Tendsto (fun k ↦ sig k (physicalQuantizerSymbol k x))
      atTop (nhds (sig₀ x)))
    (hctx : ∀ x, Tendsto (fun k ↦ ctx k (physicalQuantizerSymbol k x))
      atTop (nhds (ctx₀ x)))
    {R : ℝ} (hR : ENNReal.ofReal R < GaussianZ.jointMutualInformation
      (limitContextRealJoint μ η ν sig₀ ctx₀)) :
    ∀ᶠ k in atTop, R < dmcMutualInformation (physicalQuantizedInputPMF μ k)
      (contextDMC (physicalQuantizedInputPMF η k) (Function.uncurry
        (mixedAdditiveChannel ν (sig k) (ctx k) (physicalQuantizerSymbol k)))) := by
  let raw := μ.prod (η.prod ν)
  let F : ℕ → (ℝ × (ℝ × ℝ)) → ℝ × ℝ := fun k z ↦
    (physicalQuantizer k z.1,
      physicalQuantizer k (sig k (physicalQuantizerSymbol k z.1) +
        (ctx k (physicalQuantizerSymbol k z.2.1) + z.2.2)))
  let F₀ : (ℝ × (ℝ × ℝ)) → ℝ × ℝ := fun z ↦
    (z.1, sig₀ z.1 + (ctx₀ z.2.1 + z.2.2))
  have hF (k : ℕ) : Measurable (F k) := by
    apply Measurable.prodMk
    · exact (measurable_physicalQuantizer k).comp measurable_fst
    · apply (measurable_physicalQuantizer k).comp
      exact ((measurable_of_finite (sig k)).comp
        ((measurable_physicalQuantizerSymbol k).comp measurable_fst)).add
        (((measurable_of_finite (ctx k)).comp
          ((measurable_physicalQuantizerSymbol k).comp
            (measurable_fst.comp measurable_snd))).add (measurable_snd.comp measurable_snd))
  have hF₀ : Measurable F₀ :=
    measurable_fst.prodMk ((hsig₀.comp measurable_fst).add
      ((hctx₀.comp (measurable_fst.comp measurable_snd)).add
        (measurable_snd.comp measurable_snd)))
  have hpoint (z : ℝ × (ℝ × ℝ)) : Tendsto (fun k ↦ F k z) atTop (nhds (F₀ z)) := by
    apply Tendsto.prodMk_nhds (tendsto_physicalQuantizer z.1)
    apply tendsto_physicalQuantizer_comp'
    exact (hsig z.1).add ((hctx z.2.1).add tendsto_const_nhds)
  have hρ : Tendsto (fun k ↦
      (quantizedContextRealJoint μ η ν sig ctx k).toProbabilityMeasure) atTop
      (nhds (limitContextRealJoint μ η ν sig₀ ctx₀).toProbabilityMeasure) := by
    have h := tendsto_probabilityMeasure_map_of_pointwise raw F F₀ hF hF₀ hpoint
    simpa only [raw, F, F₀, quantizedContextRealJoint, limitContextRealJoint] using h
  exact eventually_lt_dmcMutualInformation_of_tendsto_realJoint
    (fun k ↦ physicalQuantizedInputPMF μ k)
    (fun k ↦ contextDMC (physicalQuantizedInputPMF η k) (Function.uncurry
      (mixedAdditiveChannel ν (sig k) (ctx k) (physicalQuantizerSymbol k))))
    (fun k x ↦ (x : ℝ)) (fun k y ↦ (y : ℝ))
    (quantizedContextRealJoint μ η ν sig ctx)
    (limitContextRealJoint μ η ν sig₀ ctx₀) hρ
    (jointPMF_quantizedContext_map_coe μ η ν sig ctx) hR

/-- Real representative of receiver two's exact two-context experiment. -/
noncomputable def quantizedPairContextRealJoint
    (μ η τ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    [IsProbabilityMeasure τ] [IsProbabilityMeasure ν]
    (sig : ∀ k, PhysicalQuantizerAlphabet k → ℝ)
    (ctx₁ ctx₂ : ∀ k, PhysicalQuantizerAlphabet k → ℝ) (k : ℕ) : Measure (ℝ × ℝ) :=
  (μ.prod ((η.prod τ).prod ν)).map (fun z ↦
    (physicalQuantizer k z.1,
      physicalQuantizer k (sig k (physicalQuantizerSymbol k z.1) +
        ((ctx₁ k (physicalQuantizerSymbol k z.2.1.1) +
          ctx₂ k (physicalQuantizerSymbol k z.2.1.2)) + z.2.2))))

instance (μ η τ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    [IsProbabilityMeasure τ] [IsProbabilityMeasure ν]
    (sig : ∀ k, PhysicalQuantizerAlphabet k → ℝ)
    (ctx₁ ctx₂ : ∀ k, PhysicalQuantizerAlphabet k → ℝ) (k : ℕ) :
    IsProbabilityMeasure (quantizedPairContextRealJoint μ η τ ν sig ctx₁ ctx₂ k) := by
  rw [quantizedPairContextRealJoint]
  infer_instance

/-- Unquantized two-context target law. -/
noncomputable def limitPairContextRealJoint
    (μ η τ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    [IsProbabilityMeasure τ] [IsProbabilityMeasure ν]
    (sig₀ ctx₁₀ ctx₂₀ : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (μ.prod ((η.prod τ).prod ν)).map (fun z ↦
    (z.1, sig₀ z.1 + ((ctx₁₀ z.2.1.1 + ctx₂₀ z.2.1.2) + z.2.2)))

instance (μ η τ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    [IsProbabilityMeasure τ] [IsProbabilityMeasure ν]
    (sig₀ ctx₁₀ ctx₂₀ : ℝ → ℝ) :
    IsProbabilityMeasure (limitPairContextRealJoint μ η τ ν sig₀ ctx₁₀ ctx₂₀) := by
  rw [limitPairContextRealJoint]
  infer_instance

/-- Exact real representative of the finite joint of receiver two's effective
product-context channel. -/
lemma jointPMF_quantizedPairContext_map_coe
    (μ η τ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    [IsProbabilityMeasure τ] [IsProbabilityMeasure ν]
    (sig : ∀ k, PhysicalQuantizerAlphabet k → ℝ)
    (ctx₁ ctx₂ : ∀ k, PhysicalQuantizerAlphabet k → ℝ) (k : ℕ) :
    (jointPMF (physicalQuantizedInputPMF μ k)
      (pairContextDMC (physicalQuantizedInputPMF η k) (physicalQuantizedInputPMF τ k)
        (fun z ↦ tripleAdditiveChannel ν (sig k) (ctx₁ k) (ctx₂ k)
          (physicalQuantizerSymbol k) z.1 z.2.1 z.2.2))).toMeasure.map
      (Prod.map (fun x : PhysicalQuantizerAlphabet k ↦ (x : ℝ))
        (fun y : PhysicalQuantizerAlphabet k ↦ (y : ℝ))) =
      quantizedPairContextRealJoint μ η τ ν sig ctx₁ ctx₂ k := by
  classical
  let Q := physicalQuantizerSymbol k
  let F : PhysicalQuantizerAlphabet k ×
      ((PhysicalQuantizerAlphabet k × PhysicalQuantizerAlphabet k) × ℝ) →
      PhysicalQuantizerAlphabet k × PhysicalQuantizerAlphabet k := fun z ↦
    (z.1, Q (sig k z.1 + ((ctx₁ k z.2.1.1 + ctx₂ k z.2.1.2) + z.2.2)))
  let E : PhysicalQuantizerAlphabet k × PhysicalQuantizerAlphabet k → ℝ × ℝ :=
    Prod.map (fun x ↦ (x : ℝ)) (fun y ↦ (y : ℝ))
  have hQ : Measurable Q := measurable_physicalQuantizerSymbol k
  have hF : Measurable F :=
    measurable_fst.prodMk (hQ.comp
      (((measurable_of_finite (sig k)).comp measurable_fst).add
        ((((measurable_of_finite (ctx₁ k)).comp
          (measurable_fst.comp (measurable_fst.comp measurable_snd))).add
         ((measurable_of_finite (ctx₂ k)).comp
          (measurable_snd.comp (measurable_fst.comp measurable_snd)))).add
          (measurable_snd.comp measurable_snd))))
  have hE : Measurable E := measurable_subtype_coe.prodMap measurable_subtype_coe
  have hpair : (physicalQuantizedInputPMF η k).toMeasure.prod
      (physicalQuantizedInputPMF τ k).toMeasure =
      (η.prod τ).map (Prod.map Q Q) := by
    rw [physicalQuantizedInputPMF_toMeasure, physicalQuantizedInputPMF_toMeasure]
    exact Measure.map_prod_map η τ hQ hQ
  have hinner : ((physicalQuantizedInputPMF η k).toMeasure.prod
      (physicalQuantizedInputPMF τ k).toMeasure).prod ν =
      ((η.prod τ).prod ν).map (Prod.map (Prod.map Q Q) id) := by
    rw [hpair]
    simpa using Measure.map_prod_map (η.prod τ) ν (hQ.prodMap hQ) measurable_id
  have houter : (physicalQuantizedInputPMF μ k).toMeasure.prod
      (((physicalQuantizedInputPMF η k).toMeasure.prod
        (physicalQuantizedInputPMF τ k).toMeasure).prod ν) =
      (μ.prod ((η.prod τ).prod ν)).map (Prod.map Q (Prod.map (Prod.map Q Q) id)) := by
    rw [hinner, physicalQuantizedInputPMF_toMeasure]
    exact Measure.map_prod_map μ ((η.prod τ).prod ν) hQ
      ((hQ.prodMap hQ).prodMap measurable_id)
  rw [pairContextDMC_tripleAdditiveChannel]
  rw [jointPMF_contextDMC_mixedAdditiveChannel
    (p := physicalQuantizedInputPMF μ k)
    (q := pairPMF (physicalQuantizedInputPMF η k) (physicalQuantizedInputPMF τ k))
    (ν := ν) (sig := sig k) (ctx := fun z ↦ (ctx₁ k z.1 + ctx₂ k z.2))
    (out := physicalQuantizerSymbol k) (hout := measurable_physicalQuantizerSymbol k)]
  change (((physicalQuantizedInputPMF μ k).toMeasure.prod
    (((pairPMF (physicalQuantizedInputPMF η k)
      (physicalQuantizedInputPMF τ k)).toMeasure).prod ν)).map F).map E = _
  rw [Measure.map_map hE hF, pairPMF_toMeasure, houter]
  have hcomp : Measurable (E ∘ F) := hE.comp hF
  rw [Measure.map_map hcomp (hQ.prodMap ((hQ.prodMap hQ).prodMap measurable_id))]
  rfl

/-- Strict information gaps for receiver two's genuine finite product-context
channel. -/
lemma eventually_lt_dmcMutualInformation_quantizedPairContext
    (μ η τ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    [IsProbabilityMeasure τ] [IsProbabilityMeasure ν]
    (sig : ∀ k, PhysicalQuantizerAlphabet k → ℝ)
    (ctx₁ ctx₂ : ∀ k, PhysicalQuantizerAlphabet k → ℝ)
    (sig₀ ctx₁₀ ctx₂₀ : ℝ → ℝ)
    (hsig₀ : Measurable sig₀) (hctx₁₀ : Measurable ctx₁₀) (hctx₂₀ : Measurable ctx₂₀)
    (hsig : ∀ x, Tendsto (fun k ↦ sig k (physicalQuantizerSymbol k x))
      atTop (nhds (sig₀ x)))
    (hctx₁ : ∀ x, Tendsto (fun k ↦ ctx₁ k (physicalQuantizerSymbol k x))
      atTop (nhds (ctx₁₀ x)))
    (hctx₂ : ∀ x, Tendsto (fun k ↦ ctx₂ k (physicalQuantizerSymbol k x))
      atTop (nhds (ctx₂₀ x)))
    {R : ℝ} (hR : ENNReal.ofReal R < GaussianZ.jointMutualInformation
      (limitPairContextRealJoint μ η τ ν sig₀ ctx₁₀ ctx₂₀)) :
    ∀ᶠ k in atTop, R < dmcMutualInformation (physicalQuantizedInputPMF μ k)
      (pairContextDMC (physicalQuantizedInputPMF η k) (physicalQuantizedInputPMF τ k)
        (fun z ↦ tripleAdditiveChannel ν (sig k) (ctx₁ k) (ctx₂ k)
          (physicalQuantizerSymbol k) z.1 z.2.1 z.2.2)) := by
  let raw := μ.prod ((η.prod τ).prod ν)
  let F : ℕ → (ℝ × ((ℝ × ℝ) × ℝ)) → ℝ × ℝ := fun k z ↦
    (physicalQuantizer k z.1,
      physicalQuantizer k (sig k (physicalQuantizerSymbol k z.1) +
        ((ctx₁ k (physicalQuantizerSymbol k z.2.1.1) +
          ctx₂ k (physicalQuantizerSymbol k z.2.1.2)) + z.2.2)))
  let F₀ : (ℝ × ((ℝ × ℝ) × ℝ)) → ℝ × ℝ := fun z ↦
    (z.1, sig₀ z.1 + ((ctx₁₀ z.2.1.1 + ctx₂₀ z.2.1.2) + z.2.2))
  have hF (k : ℕ) : Measurable (F k) := by
    apply Measurable.prodMk
    · exact (measurable_physicalQuantizer k).comp measurable_fst
    · apply (measurable_physicalQuantizer k).comp
      exact ((measurable_of_finite (sig k)).comp
        ((measurable_physicalQuantizerSymbol k).comp measurable_fst)).add
        ((((measurable_of_finite (ctx₁ k)).comp
          ((measurable_physicalQuantizerSymbol k).comp
            (measurable_fst.comp (measurable_fst.comp measurable_snd)))).add
         ((measurable_of_finite (ctx₂ k)).comp
          ((measurable_physicalQuantizerSymbol k).comp
            (measurable_snd.comp (measurable_fst.comp measurable_snd))))).add
          (measurable_snd.comp measurable_snd))
  have hF₀ : Measurable F₀ :=
    measurable_fst.prodMk ((hsig₀.comp measurable_fst).add
      (((hctx₁₀.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).add
        (hctx₂₀.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))).add
        (measurable_snd.comp measurable_snd)))
  have hpoint (z : ℝ × ((ℝ × ℝ) × ℝ)) :
      Tendsto (fun k ↦ F k z) atTop (nhds (F₀ z)) := by
    apply Tendsto.prodMk_nhds (tendsto_physicalQuantizer z.1)
    apply tendsto_physicalQuantizer_comp'
    exact (hsig z.1).add (((hctx₁ z.2.1.1).add (hctx₂ z.2.1.2)).add tendsto_const_nhds)
  have hρ : Tendsto (fun k ↦
      (quantizedPairContextRealJoint μ η τ ν sig ctx₁ ctx₂ k).toProbabilityMeasure) atTop
      (nhds (limitPairContextRealJoint μ η τ ν sig₀ ctx₁₀ ctx₂₀).toProbabilityMeasure) := by
    have h := tendsto_probabilityMeasure_map_of_pointwise raw F F₀ hF hF₀ hpoint
    simpa only [raw, F, F₀, quantizedPairContextRealJoint, limitPairContextRealJoint] using h
  exact eventually_lt_dmcMutualInformation_of_tendsto_realJoint
    (fun k ↦ physicalQuantizedInputPMF μ k)
    (fun k ↦ pairContextDMC (physicalQuantizedInputPMF η k)
      (physicalQuantizedInputPMF τ k) (fun z ↦ tripleAdditiveChannel ν (sig k)
        (ctx₁ k) (ctx₂ k) (physicalQuantizerSymbol k) z.1 z.2.1 z.2.2))
    (fun k x ↦ (x : ℝ)) (fun k y ↦ (y : ℝ))
    (quantizedPairContextRealJoint μ η τ ν sig ctx₁ ctx₂)
    (limitPairContextRealJoint μ η τ ν sig₀ ctx₁₀ ctx₂₀) hρ
    (jointPMF_quantizedPairContext_map_coe μ η τ ν sig ctx₁ ctx₂) hR

/-- Exact affine Gaussian identity for the one-context limit.  Scaling only
the first coordinate makes the targeted input explicit. -/
lemma limitContextRealJoint_linear_gaussian_map
    (p s t : ℝ≥0) (b c : ℝ≥0) :
    (limitContextRealJoint (gaussianReal 0 p) (gaussianReal 0 s) (gaussianReal 0 t)
      (fun x ↦ (b : ℝ) * x) (fun x ↦ (c : ℝ) * x)).map
      (Prod.map (fun x ↦ (b : ℝ) * x) id) =
      GaussianZ.awgnJoint (gaussianReal 0 (b ^ 2 * p)) (c ^ 2 * s + t) := by
  let raw := (gaussianReal 0 p).prod ((gaussianReal 0 s).prod (gaussianReal 0 t))
  let G : (ℝ × (ℝ × ℝ)) → (ℝ × (ℝ × ℝ)) :=
    Prod.map (fun x ↦ (b : ℝ) * x) (Prod.map (fun x ↦ (c : ℝ) * x) id)
  let F : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) := fun z ↦
    (z.1, (b : ℝ) * z.1 + ((c : ℝ) * z.2.1 + z.2.2))
  let H : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) := fun z ↦
    (z.1, z.1 + (z.2.1 + z.2.2))
  have hb := GaussianZ.ResidualGaussianEnsembles.map_gaussian_gain b p
  have hc := GaussianZ.ResidualGaussianEnsembles.map_gaussian_gain c s
  have hG : Measurable G :=
    (measurable_const_mul (b : ℝ)).prodMap
      ((measurable_const_mul (c : ℝ)).prodMap measurable_id)
  have hF : Measurable F := by fun_prop
  have hH : Measurable H := by fun_prop
  have hinner : ((gaussianReal 0 s).map (fun x ↦ (c : ℝ) * x)).prod
      (gaussianReal 0 t) =
      ((gaussianReal 0 s).prod (gaussianReal 0 t)).map
        (Prod.map (fun x ↦ (c : ℝ) * x) id) := by
    simpa using Measure.map_prod_map (gaussianReal 0 s) (gaussianReal 0 t)
      (measurable_const_mul (c : ℝ)) measurable_id
  have hprod : ((gaussianReal 0 p).map (fun x ↦ (b : ℝ) * x)).prod
      (((gaussianReal 0 s).map (fun x ↦ (c : ℝ) * x)).prod (gaussianReal 0 t)) =
      raw.map G := by
    rw [hinner]
    exact Measure.map_prod_map (gaussianReal 0 p)
      ((gaussianReal 0 s).prod (gaussianReal 0 t))
      (measurable_const_mul (b : ℝ))
      ((measurable_const_mul (c : ℝ)).prodMap measurable_id)
  calc
    (limitContextRealJoint (gaussianReal 0 p) (gaussianReal 0 s) (gaussianReal 0 t)
      (fun x ↦ (b : ℝ) * x) (fun x ↦ (c : ℝ) * x)).map
      (Prod.map (fun x ↦ (b : ℝ) * x) id) = (raw.map F).map
        (Prod.map (fun x ↦ (b : ℝ) * x) id) := rfl
    _ = raw.map ((Prod.map (fun x ↦ (b : ℝ) * x) id) ∘ F) :=
      Measure.map_map ((measurable_const_mul (b : ℝ)).prodMap measurable_id) hF
    _ = (((gaussianReal 0 p).map (fun x ↦ (b : ℝ) * x)).prod
      (((gaussianReal 0 s).map (fun x ↦ (c : ℝ) * x)).prod
        (gaussianReal 0 t))).map H := by
      rw [hprod, Measure.map_map hH hG]
      rfl
    _ = (GaussianZ.awgnJoint (gaussianReal 0 (b ^ 2 * p)) (c ^ 2 * s + t)) := by
      rw [hb, hc, GaussianZ.SuperpositionInformation.map_superposition_joint,
        GaussianZ.SuperpositionInformation.map_gaussian_sum]
      rfl

/-- Mutual information of the affine Gaussian one-context limit. -/
lemma jointMutualInformation_limitContextRealJoint_linear_gaussian
    (p s t : ℝ≥0) {b : ℝ≥0} (hb : 0 < b) (c : ℝ≥0) :
    GaussianZ.jointMutualInformation
      (limitContextRealJoint (gaussianReal 0 p) (gaussianReal 0 s) (gaussianReal 0 t)
        (fun x ↦ (b : ℝ) * x) (fun x ↦ (c : ℝ) * x)) =
      GaussianZ.jointMutualInformation
        (GaussianZ.awgnJoint (gaussianReal 0 (b ^ 2 * p)) (c ^ 2 * s + t)) := by
  let ρ := limitContextRealJoint (gaussianReal 0 p) (gaussianReal 0 s) (gaussianReal 0 t)
    (fun x ↦ (b : ℝ) * x) (fun x ↦ (c : ℝ) * x)
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hinv := GaussianZ.SuperpositionInformation.jointMutualInformation_map_equiv ρ
    (GaussianZ.SuperpositionInformation.realMulEquiv (b : ℝ) hb0)
    (MeasurableEquiv.refl ℝ)
  have hmap : ρ.map (Prod.map
      (GaussianZ.SuperpositionInformation.realMulEquiv (b : ℝ) hb0)
      (MeasurableEquiv.refl ℝ)) =
      GaussianZ.awgnJoint (gaussianReal 0 (b ^ 2 * p)) (c ^ 2 * s + t) := by
    change ρ.map (Prod.map (fun x ↦ (b : ℝ) * x) id) = _
    exact limitContextRealJoint_linear_gaussian_map p s t b c
  rw [← hmap]
  exact hinv.symm

/-- Exact affine Gaussian identity for receiver two's three interference
factors. -/
lemma limitPairContextRealJoint_linear_gaussian_map
    (p s u t : ℝ≥0) (b c d : ℝ≥0) :
    (limitPairContextRealJoint (gaussianReal 0 p) (gaussianReal 0 s)
      (gaussianReal 0 u) (gaussianReal 0 t)
      (fun x ↦ (b : ℝ) * x) (fun x ↦ (c : ℝ) * x) (fun x ↦ (d : ℝ) * x)).map
      (Prod.map (fun x ↦ (b : ℝ) * x) id) =
      GaussianZ.awgnJoint (gaussianReal 0 (b ^ 2 * p)) (c ^ 2 * s + (d ^ 2 * u + t)) := by
  let μb := (gaussianReal 0 p).map (fun x ↦ (b : ℝ) * x)
  let μs := (gaussianReal 0 s).map (fun x ↦ (c : ℝ) * x)
  let μu := (gaussianReal 0 u).map (fun x ↦ (d : ℝ) * x)
  let ν := gaussianReal 0 t
  let raw := (gaussianReal 0 p).prod
    (((gaussianReal 0 s).prod (gaussianReal 0 u)).prod (gaussianReal 0 t))
  let G : (ℝ × ((ℝ × ℝ) × ℝ)) → (ℝ × ((ℝ × ℝ) × ℝ)) :=
    Prod.map (fun x ↦ (b : ℝ) * x)
      (Prod.map (Prod.map (fun x ↦ (c : ℝ) * x) (fun x ↦ (d : ℝ) * x)) id)
  let F : (ℝ × ((ℝ × ℝ) × ℝ)) → (ℝ × ℝ) := fun z ↦
    (z.1, (b : ℝ) * z.1 + (((c : ℝ) * z.2.1.1 + (d : ℝ) * z.2.1.2) + z.2.2))
  let H : (ℝ × ((ℝ × ℝ) × ℝ)) → (ℝ × ℝ) := fun z ↦
    (z.1, z.1 + ((z.2.1.1 + z.2.1.2) + z.2.2))
  let A : (ℝ × ((ℝ × ℝ) × ℝ)) → (ℝ × (ℝ × (ℝ × ℝ))) :=
    Prod.map id MeasurableEquiv.prodAssoc
  let B : (ℝ × (ℝ × (ℝ × ℝ))) → (ℝ × (ℝ × ℝ)) :=
    Prod.map id (Prod.map id (fun z : ℝ × ℝ ↦ z.1 + z.2))
  let H₃ : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) := fun z ↦
    (z.1, z.1 + (z.2.1 + z.2.2))
  have hb := GaussianZ.ResidualGaussianEnsembles.map_gaussian_gain b p
  have hc := GaussianZ.ResidualGaussianEnsembles.map_gaussian_gain c s
  have hd := GaussianZ.ResidualGaussianEnsembles.map_gaussian_gain d u
  have hG : Measurable G := by fun_prop
  have hF : Measurable F := by fun_prop
  have hH : Measurable H := by fun_prop
  have hA : Measurable A := measurable_id.prodMap MeasurableEquiv.prodAssoc.measurable
  have hB : Measurable B := by fun_prop
  have hH₃ : Measurable H₃ := by fun_prop
  have hctx : (μs.prod μu).prod ν =
      (((gaussianReal 0 s).prod (gaussianReal 0 u)).prod (gaussianReal 0 t)).map
        (Prod.map (Prod.map (fun x ↦ (c : ℝ) * x) (fun x ↦ (d : ℝ) * x)) id) := by
    have hi : μs.prod μu = ((gaussianReal 0 s).prod (gaussianReal 0 u)).map
        (Prod.map (fun x ↦ (c : ℝ) * x) (fun x ↦ (d : ℝ) * x)) :=
      Measure.map_prod_map _ _ (measurable_const_mul _) (measurable_const_mul _)
    dsimp [μs, μu, ν] at hi ⊢
    rw [hi]
    simpa using Measure.map_prod_map
      ((gaussianReal 0 s).prod (gaussianReal 0 u)) (gaussianReal 0 t)
      ((measurable_const_mul (c : ℝ)).prodMap (measurable_const_mul (d : ℝ))) measurable_id
  have hprod : μb.prod ((μs.prod μu).prod ν) = raw.map G := by
    dsimp [μb] at *
    rw [hctx]
    exact Measure.map_prod_map (gaussianReal 0 p)
      (((gaussianReal 0 s).prod (gaussianReal 0 u)).prod (gaussianReal 0 t))
      (measurable_const_mul (b : ℝ))
      (((measurable_const_mul (c : ℝ)).prodMap
        (measurable_const_mul (d : ℝ))).prodMap measurable_id)
  have hreassoc : (μb.prod ((μs.prod μu).prod ν)).map A = μb.prod (μs.prod (μu.prod ν)) := by
    have h := (Measure.map_prod_map μb ((μs.prod μu).prod ν)
      measurable_id MeasurableEquiv.prodAssoc.measurable).symm
    simpa only [A, Measure.map_id, Measure.prodAssoc_prod, id_eq] using h
  have hsumprod : (μb.prod (μs.prod (μu.prod ν))).map B =
      μb.prod (μs.prod ((μu.prod ν).map (fun z : ℝ × ℝ ↦ z.1 + z.2))) := by
    have hi : μs.prod ((μu.prod ν).map (fun z : ℝ × ℝ ↦ z.1 + z.2)) =
        (μs.prod (μu.prod ν)).map (Prod.map id (fun z : ℝ × ℝ ↦ z.1 + z.2)) := by
      simpa using Measure.map_prod_map μs (μu.prod ν) measurable_id measurable_add
    have ho : μb.prod ((μs.prod (μu.prod ν)).map
        (Prod.map id (fun z : ℝ × ℝ ↦ z.1 + z.2))) =
        (μb.prod (μs.prod (μu.prod ν))).map B := by
      simpa only [B, Measure.map_id, id_eq] using Measure.map_prod_map μb (μs.prod (μu.prod ν))
        measurable_id (measurable_id.prodMap measurable_add)
    rw [← ho, ← hi]
  calc
    (limitPairContextRealJoint (gaussianReal 0 p) (gaussianReal 0 s)
      (gaussianReal 0 u) (gaussianReal 0 t)
      (fun x ↦ (b : ℝ) * x) (fun x ↦ (c : ℝ) * x) (fun x ↦ (d : ℝ) * x)).map
      (Prod.map (fun x ↦ (b : ℝ) * x) id) = (raw.map F).map
        (Prod.map (fun x ↦ (b : ℝ) * x) id) := rfl
    _ = raw.map ((Prod.map (fun x ↦ (b : ℝ) * x) id) ∘ F) :=
      Measure.map_map ((measurable_const_mul (b : ℝ)).prodMap measurable_id) hF
    _ = (μb.prod ((μs.prod μu).prod ν)).map H := by
      rw [hprod, Measure.map_map hH hG]
      rfl
    _ = (((μb.prod ((μs.prod μu).prod ν)).map A).map B).map H₃ := by
      rw [Measure.map_map hB hA, Measure.map_map hH₃ (hB.comp hA)]
      congr 1
      funext z
      change (z.1, z.1 + ((z.2.1.1 + z.2.1.2) + z.2.2)) =
        (z.1, z.1 + (z.2.1.1 + (z.2.1.2 + z.2.2)))
      rw [add_assoc]
    _ = ((μb.prod (μs.prod (μu.prod ν))).map B).map H₃ := by rw [hreassoc]
    _ = (μb.prod (μs.prod ((μu.prod ν).map (fun z : ℝ × ℝ ↦ z.1 + z.2)))).map H₃ := by
      rw [hsumprod]
    _ = GaussianZ.awgnJoint (gaussianReal 0 (b ^ 2 * p)) (c ^ 2 * s + (d ^ 2 * u + t)) := by
      dsimp [μb, μs, μu, ν]
      rw [hb, hc, hd, GaussianZ.SuperpositionInformation.map_gaussian_sum,
        GaussianZ.SuperpositionInformation.map_superposition_joint,
        GaussianZ.SuperpositionInformation.map_gaussian_sum]
      rfl

/-- Mutual information of receiver two's affine Gaussian limit. -/
lemma jointMutualInformation_limitPairContextRealJoint_linear_gaussian
    (p s u t : ℝ≥0) {b : ℝ≥0} (hb : 0 < b) (c d : ℝ≥0) :
    GaussianZ.jointMutualInformation
      (limitPairContextRealJoint (gaussianReal 0 p) (gaussianReal 0 s)
        (gaussianReal 0 u) (gaussianReal 0 t)
        (fun x ↦ (b : ℝ) * x) (fun x ↦ (c : ℝ) * x) (fun x ↦ (d : ℝ) * x)) =
      GaussianZ.jointMutualInformation
        (GaussianZ.awgnJoint (gaussianReal 0 (b ^ 2 * p)) (c ^ 2 * s + (d ^ 2 * u + t))) := by
  let ρ := limitPairContextRealJoint (gaussianReal 0 p) (gaussianReal 0 s)
    (gaussianReal 0 u) (gaussianReal 0 t)
    (fun x ↦ (b : ℝ) * x) (fun x ↦ (c : ℝ) * x) (fun x ↦ (d : ℝ) * x)
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hinv := GaussianZ.SuperpositionInformation.jointMutualInformation_map_equiv ρ
    (GaussianZ.SuperpositionInformation.realMulEquiv (b : ℝ) hb0)
    (MeasurableEquiv.refl ℝ)
  have hmap : ρ.map (Prod.map
      (GaussianZ.SuperpositionInformation.realMulEquiv (b : ℝ) hb0)
      (MeasurableEquiv.refl ℝ)) =
      GaussianZ.awgnJoint (gaussianReal 0 (b ^ 2 * p)) (c ^ 2 * s + (d ^ 2 * u + t)) := by
    change ρ.map (Prod.map (fun x ↦ (b : ℝ) * x) id) = _
    exact limitPairContextRealJoint_linear_gaussian_map p s u t b c d
  rw [← hmap]
  exact hinv.symm

/-- Gaussian-input strict information gap for a physical quantized one-context
residual channel. -/
lemma eventually_lt_dmcMutualInformation_quantizedContext_gaussian
    (p s t : ℝ≥0) (ht : t ≠ 0) {b : ℝ≥0} (hb : 0 < b) (c : ℝ≥0)
    {R : ℝ} (hR₀ : 0 ≤ R)
    (hR : R < (1 / 2 : ℝ) * Real.log
      (1 + ((b ^ 2 * p : ℝ≥0) : ℝ) / ((c ^ 2 * s + t : ℝ≥0) : ℝ))) :
    ∀ᶠ k in atTop, R < dmcMutualInformation
      (physicalQuantizedInputPMF (gaussianReal 0 p) k)
      (contextDMC (physicalQuantizedInputPMF (gaussianReal 0 s) k)
        (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 t)
          (fun x : PhysicalQuantizerAlphabet k ↦ (b : ℝ) * (x : ℝ))
          (fun x : PhysicalQuantizerAlphabet k ↦ (c : ℝ) * (x : ℝ))
          (physicalQuantizerSymbol k)))) := by
  let cap : ℝ := (1 / 2 : ℝ) * Real.log
    (1 + ((b ^ 2 * p : ℝ≥0) : ℝ) / ((c ^ 2 * s + t : ℝ≥0) : ℝ))
  have hnoise : c ^ 2 * s + t ≠ 0 := by positivity
  have hI : GaussianZ.jointMutualInformation
      (limitContextRealJoint (gaussianReal 0 p) (gaussianReal 0 s) (gaussianReal 0 t)
        (fun x ↦ (b : ℝ) * x) (fun x ↦ (c : ℝ) * x)) = ENNReal.ofReal cap := by
    rw [jointMutualInformation_limitContextRealJoint_linear_gaussian p s t hb c]
    rw [← show (GaussianZ.jointMutualInformation
        (GaussianZ.awgnJoint (gaussianReal 0 (b ^ 2 * p)) (c ^ 2 * s + t))).toReal = cap from
      GaussianZ.SuperpositionInformation.toReal_jointMutualInformation_awgnJoint_gaussian_nonzeroNoise
        (b ^ 2 * p) (c ^ 2 * s + t) hnoise,
      ENNReal.ofReal_toReal (GaussianZ.ResidualGaussian.jointMutualInformation_ne_top
        (b ^ 2 * p) (c ^ 2 * s + t) hnoise)]
  have hof : ENNReal.ofReal R < GaussianZ.jointMutualInformation
      (limitContextRealJoint (gaussianReal 0 p) (gaussianReal 0 s) (gaussianReal 0 t)
        (fun x ↦ (b : ℝ) * x) (fun x ↦ (c : ℝ) * x)) := by
    rw [hI]
    exact (ENNReal.ofReal_lt_ofReal_iff (hR₀.trans_lt hR)).mpr hR
  apply eventually_lt_dmcMutualInformation_quantizedContext
    (μ := gaussianReal 0 p) (η := gaussianReal 0 s) (ν := gaussianReal 0 t)
    (sig := fun k x ↦ (b : ℝ) * (x : ℝ))
    (ctx := fun k x ↦ (c : ℝ) * (x : ℝ))
    (sig₀ := fun x ↦ (b : ℝ) * x) (ctx₀ := fun x ↦ (c : ℝ) * x)
    (measurable_const_mul _) (measurable_const_mul _)
  · intro x
    exact tendsto_const_nhds.mul (tendsto_physicalQuantizer x)
  · intro x
    exact tendsto_const_nhds.mul (tendsto_physicalQuantizer x)
  · exact hof

/-- Gaussian-input strict information gap for receiver two's exact finite
product-context residual channel. -/
lemma eventually_lt_dmcMutualInformation_quantizedPairContext_gaussian
    (p s u t : ℝ≥0) (ht : t ≠ 0) {b : ℝ≥0} (hb : 0 < b) (c d : ℝ≥0)
    {R : ℝ} (hR₀ : 0 ≤ R)
    (hR : R < (1 / 2 : ℝ) * Real.log
      (1 + ((b ^ 2 * p : ℝ≥0) : ℝ) /
        ((c ^ 2 * s + (d ^ 2 * u + t) : ℝ≥0) : ℝ))) :
    ∀ᶠ k in atTop, R < dmcMutualInformation
      (physicalQuantizedInputPMF (gaussianReal 0 p) k)
      (pairContextDMC (physicalQuantizedInputPMF (gaussianReal 0 s) k)
        (physicalQuantizedInputPMF (gaussianReal 0 u) k)
        (fun z ↦ tripleAdditiveChannel (gaussianReal 0 t)
          (fun x : PhysicalQuantizerAlphabet k ↦ (b : ℝ) * (x : ℝ))
          (fun x : PhysicalQuantizerAlphabet k ↦ (c : ℝ) * (x : ℝ))
          (fun x : PhysicalQuantizerAlphabet k ↦ (d : ℝ) * (x : ℝ))
          (physicalQuantizerSymbol k) z.1 z.2.1 z.2.2)) := by
  let cap : ℝ := (1 / 2 : ℝ) * Real.log
    (1 + ((b ^ 2 * p : ℝ≥0) : ℝ) / ((c ^ 2 * s + (d ^ 2 * u + t) : ℝ≥0) : ℝ))
  have hnoise : c ^ 2 * s + (d ^ 2 * u + t) ≠ 0 := by positivity
  have hI : GaussianZ.jointMutualInformation
      (limitPairContextRealJoint (gaussianReal 0 p) (gaussianReal 0 s)
        (gaussianReal 0 u) (gaussianReal 0 t)
        (fun x ↦ (b : ℝ) * x) (fun x ↦ (c : ℝ) * x) (fun x ↦ (d : ℝ) * x)) =
        ENNReal.ofReal cap := by
    rw [jointMutualInformation_limitPairContextRealJoint_linear_gaussian p s u t hb c d]
    rw [← show (GaussianZ.jointMutualInformation
        (GaussianZ.awgnJoint (gaussianReal 0 (b ^ 2 * p))
          (c ^ 2 * s + (d ^ 2 * u + t)))).toReal = cap from
      GaussianZ.SuperpositionInformation.toReal_jointMutualInformation_awgnJoint_gaussian_nonzeroNoise
        (b ^ 2 * p) (c ^ 2 * s + (d ^ 2 * u + t)) hnoise,
      ENNReal.ofReal_toReal (GaussianZ.ResidualGaussian.jointMutualInformation_ne_top
        (b ^ 2 * p) (c ^ 2 * s + (d ^ 2 * u + t)) hnoise)]
  have hof : ENNReal.ofReal R < GaussianZ.jointMutualInformation
      (limitPairContextRealJoint (gaussianReal 0 p) (gaussianReal 0 s)
        (gaussianReal 0 u) (gaussianReal 0 t)
        (fun x ↦ (b : ℝ) * x) (fun x ↦ (c : ℝ) * x) (fun x ↦ (d : ℝ) * x)) := by
    rw [hI]
    exact (ENNReal.ofReal_lt_ofReal_iff (hR₀.trans_lt hR)).mpr hR
  apply eventually_lt_dmcMutualInformation_quantizedPairContext
    (μ := gaussianReal 0 p) (η := gaussianReal 0 s) (τ := gaussianReal 0 u)
    (ν := gaussianReal 0 t)
    (sig := fun k x ↦ (b : ℝ) * (x : ℝ))
    (ctx₁ := fun k x ↦ (c : ℝ) * (x : ℝ))
    (ctx₂ := fun k x ↦ (d : ℝ) * (x : ℝ))
    (sig₀ := fun x ↦ (b : ℝ) * x) (ctx₁₀ := fun x ↦ (c : ℝ) * x)
    (ctx₂₀ := fun x ↦ (d : ℝ) * x)
    (measurable_const_mul _) (measurable_const_mul _) (measurable_const_mul _)
  · intro x
    exact tendsto_const_nhds.mul (tendsto_physicalQuantizer x)
  · intro x
    exact tendsto_const_nhds.mul (tendsto_physicalQuantizer x)
  · intro x
    exact tendsto_const_nhds.mul (tendsto_physicalQuantizer x)
  · exact hof

/-- **One quantizer for all four residual information gaps.**  The input
laws are Gaussian only before finite selection. -/
lemma eventually_four_residual_information_gaps
    (a : ℝ≥0) (ha : 0 < a) (pc pv p₂ : ℝ≥0)
    {Rc Rp R₂ : ℝ} (hRc : 0 ≤ Rc) (hRp : 0 ≤ Rp) (hR₂ : 0 ≤ R₂)
    (hI₁ : Rc < (1 / 2 : ℝ) * Real.log (1 + (pc : ℝ) / (1 + (pv : ℝ))))
    (hI₂ : Rp < (1 / 2 : ℝ) * Real.log (1 + (pv : ℝ)))
    (hI₃ : Rc < (1 / 2 : ℝ) * Real.log (1 +
      ((a : ℝ) ^ 2 * (pc : ℝ)) / (1 + (p₂ : ℝ) + (a : ℝ) ^ 2 * (pv : ℝ))))
    (hI₄ : R₂ < (1 / 2 : ℝ) * Real.log (1 +
      (p₂ : ℝ) / (1 + (a : ℝ) ^ 2 * (pv : ℝ)))) :
    ∀ᶠ k in atTop,
      (Rc < dmcMutualInformation (physicalQuantizedInputPMF (gaussianReal 0 pc) k)
        (contextDMC (physicalQuantizedInputPMF (gaussianReal 0 pv) k)
          (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1)
            (fun x : PhysicalQuantizerAlphabet k ↦ (x : ℝ))
            (fun x : PhysicalQuantizerAlphabet k ↦ (x : ℝ))
            (physicalQuantizerSymbol k))))) ∧
      (Rp < dmcMutualInformation (physicalQuantizedInputPMF (gaussianReal 0 pv) k)
        (contextDMC (physicalQuantizedInputPMF (gaussianReal 0 pc) k)
          (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1)
            (fun x : PhysicalQuantizerAlphabet k ↦ (x : ℝ))
            (fun _ : PhysicalQuantizerAlphabet k ↦ (0 : ℝ))
            (physicalQuantizerSymbol k))))) ∧
      (Rc < dmcMutualInformation (physicalQuantizedInputPMF (gaussianReal 0 pc) k)
        (pairContextDMC (physicalQuantizedInputPMF (gaussianReal 0 pv) k)
          (physicalQuantizedInputPMF (gaussianReal 0 p₂) k)
          (fun z ↦ tripleAdditiveChannel (gaussianReal 0 1)
            (fun x : PhysicalQuantizerAlphabet k ↦ (a : ℝ) * (x : ℝ))
            (fun x : PhysicalQuantizerAlphabet k ↦ (a : ℝ) * (x : ℝ))
            (fun x : PhysicalQuantizerAlphabet k ↦ (x : ℝ))
            (physicalQuantizerSymbol k) z.1 z.2.1 z.2.2))) ∧
      (R₂ < dmcMutualInformation (physicalQuantizedInputPMF (gaussianReal 0 p₂) k)
        (contextDMC (physicalQuantizedInputPMF (gaussianReal 0 pv) k)
          (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1)
            (fun x : PhysicalQuantizerAlphabet k ↦ (x : ℝ))
            (fun x : PhysicalQuantizerAlphabet k ↦ (a : ℝ) * (x : ℝ))
            (physicalQuantizerSymbol k))))) := by
  have h₁ := eventually_lt_dmcMutualInformation_quantizedContext_gaussian
    pc pv 1 one_ne_zero (b := 1) zero_lt_one 1 hRc (by simpa [add_comm] using hI₁)
  have h₂ := eventually_lt_dmcMutualInformation_quantizedContext_gaussian
    pv pc 1 one_ne_zero (b := 1) zero_lt_one 0 hRp (by simpa using hI₂)
  have h₃ := eventually_lt_dmcMutualInformation_quantizedPairContext_gaussian
    pc pv p₂ 1 one_ne_zero ha a 1 hRc (by
      simpa [add_comm, add_left_comm, add_assoc] using hI₃)
  have h₄ := eventually_lt_dmcMutualInformation_quantizedContext_gaussian
    p₂ pv 1 one_ne_zero (b := 1) zero_lt_one a hR₂ (by simpa [add_comm] using hI₄)
  filter_upwards [h₁, h₂, h₃, h₄] with k hk₁ hk₂ hk₃ hk₄
  refine ⟨?_, ?_, by simpa using hk₃, ?_⟩
  · simpa using hk₁
  · simpa using hk₂
  · simpa using hk₄

/-- Finite real-valued drawing law before selection. -/
abbrev residualInput (p : ℝ≥0) (k : ℕ) :=
  physicalQuantizedInputPMF (gaussianReal 0 p) k

/-- Receiver-one cloud residual one-letter channel. -/
noncomputable def residualCloudW (k : ℕ) :=
  Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1)
    (fun x : PhysicalQuantizerAlphabet k ↦ (x : ℝ))
    (fun x : PhysicalQuantizerAlphabet k ↦ (x : ℝ))
    (physicalQuantizerSymbol k))

/-- Receiver-one private residual one-letter channel (cloud known and
subtracted). -/
noncomputable def residualPrivateW (k : ℕ) :=
  Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1)
    (fun x : PhysicalQuantizerAlphabet k ↦ (x : ℝ))
    (fun _ : PhysicalQuantizerAlphabet k ↦ (0 : ℝ))
    (physicalQuantizerSymbol k))

/-- Receiver-two cloud residual one-letter channel, with its two actual
independent contexts. -/
noncomputable def residualReceiverTwoCloudW (a : ℝ≥0) (k : ℕ) :=
  fun z : PhysicalQuantizerAlphabet k × PhysicalQuantizerAlphabet k ×
      PhysicalQuantizerAlphabet k ↦
    tripleAdditiveChannel (gaussianReal 0 1)
      (fun x : PhysicalQuantizerAlphabet k ↦ (a : ℝ) * (x : ℝ))
      (fun x : PhysicalQuantizerAlphabet k ↦ (a : ℝ) * (x : ℝ))
      (fun x : PhysicalQuantizerAlphabet k ↦ (x : ℝ))
      (physicalQuantizerSymbol k) z.1 z.2.1 z.2.2

/-- Receiver-two sender-two residual one-letter channel. -/
noncomputable def residualSenderTwoW (a : ℝ≥0) (k : ℕ) :=
  Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1)
    (fun x : PhysicalQuantizerAlphabet k ↦ (x : ℝ))
    (fun x : PhysicalQuantizerAlphabet k ↦ (a : ℝ) * (x : ℝ))
    (physicalQuantizerSymbol k))

/-- Sum of the four exact mixed-book errors returned by the common finite
selection, with the strict-gap thresholds chosen from the actual finite DMC
informations. -/
noncomputable def quantizedCommonFourError
    (a pc pv p₂ : ℝ≥0) (Rc Rp R₂ : ℝ) (k n : ℕ)
    (c : Fin (dmcMessageCount Rc n) → Fin n → PhysicalQuantizerAlphabet k)
    (d : Fin (dmcMessageCount Rp n) → Fin n → PhysicalQuantizerAlphabet k)
    (e : Fin (dmcMessageCount R₂ n) → Fin n → PhysicalQuantizerAlphabet k) : ℝ :=
  let P := residualInput pc k
  let Q := residualInput pv k
  let T := residualInput p₂ k
  let I₁ := dmcMutualInformation P (contextDMC Q (residualCloudW k))
  let I₂ := dmcMutualInformation Q (fun s ↦ P.bind (fun x ↦ residualPrivateW k (s, x)))
  let I₃ := dmcMutualInformation P (pairContextDMC Q T (residualReceiverTwoCloudW a k))
  let I₄ := dmcMutualInformation T (fun u ↦ Q.bind (fun s ↦ residualSenderTwoW a k (u, s)))
  commonFourMixedRealError
    (codewordPMF n P) (codewordPMF n Q) (codewordPMF n T)
    (pairChannelPMF n (residualCloudW k)) (expThreshold (I₁ - (I₁ - Rc) / 2) ^ n)
    (pairChannelPMF n (residualPrivateW k)) (expThreshold (I₂ - (I₂ - Rp) / 2) ^ n)
    (tripleChannelPMF n (residualReceiverTwoCloudW a k))
      (expThreshold (I₃ - (I₃ - Rc) / 2) ^ n)
    (pairChannelPMF n (residualSenderTwoW a k)) (expThreshold (I₄ - (I₄ - R₂) / 2) ^ n)
    c d e

/-- **Actual common finite residual codes at all strict Gaussian rates.**
There are no Gaussian assumptions on the selected books and no continuous
trials in the conclusion. -/
lemma exists_commonFour_quantized_residual_codes
    (a : ℝ≥0) (ha : 0 < a) (pc pv p₂ : ℝ≥0)
    {Rc Rp R₂ : ℝ} (hRc : 0 ≤ Rc) (hRp : 0 ≤ Rp) (hR₂ : 0 ≤ R₂)
    (hI₁ : Rc < (1 / 2 : ℝ) * Real.log (1 + (pc : ℝ) / (1 + (pv : ℝ))))
    (hI₂ : Rp < (1 / 2 : ℝ) * Real.log (1 + (pv : ℝ)))
    (hI₃ : Rc < (1 / 2 : ℝ) * Real.log (1 +
      ((a : ℝ) ^ 2 * (pc : ℝ)) / (1 + (p₂ : ℝ) + (a : ℝ) ^ 2 * (pv : ℝ))))
    (hI₄ : R₂ < (1 / 2 : ℝ) * Real.log (1 +
      (p₂ : ℝ) / (1 + (a : ℝ) ^ 2 * (pv : ℝ)))) :
    ∃ (k : ℕ)
      (c : ∀ n : ℕ, Fin (dmcMessageCount Rc n) → Fin n → PhysicalQuantizerAlphabet k)
      (d : ∀ n : ℕ, Fin (dmcMessageCount Rp n) → Fin n → PhysicalQuantizerAlphabet k)
      (e : ∀ n : ℕ, Fin (dmcMessageCount R₂ n) → Fin n → PhysicalQuantizerAlphabet k),
      Tendsto (fun n ↦ Real.log (dmcMessageCount Rc n) / (n : ℝ)) atTop (nhds Rc) ∧
      Tendsto (fun n ↦ Real.log (dmcMessageCount Rp n) / (n : ℝ)) atTop (nhds Rp) ∧
      Tendsto (fun n ↦ Real.log (dmcMessageCount R₂ n) / (n : ℝ)) atTop (nhds R₂) ∧
      Tendsto (fun n ↦ quantizedCommonFourError a pc pv p₂ Rc Rp R₂ k n (c n) (d n) (e n))
        atTop (nhds 0) := by
  obtain ⟨k, hk₁, hk₂, hk₃, hk₄⟩ :=
    (eventually_four_residual_information_gaps a ha pc pv p₂ hRc hRp hR₂ hI₁ hI₂ hI₃ hI₄).exists
  have hk₁' : Rc < dmcMutualInformation (residualInput pc k)
      (contextDMC (residualInput pv k) (residualCloudW k)) := by
    simpa [residualInput, residualCloudW] using hk₁
  have hk₂' : Rp < dmcMutualInformation (residualInput pv k)
      (fun s ↦ (residualInput pc k).bind (fun x ↦ residualPrivateW k (s, x))) := by
    exact hk₂
  have hk₃' : Rc < dmcMutualInformation (residualInput pc k)
      (pairContextDMC (residualInput pv k) (residualInput p₂ k)
        (residualReceiverTwoCloudW a k)) := by
    exact hk₃
  have hk₄' : R₂ < dmcMutualInformation (residualInput p₂ k)
      (fun u ↦ (residualInput pv k).bind (fun s ↦ residualSenderTwoW a k (u, s))) := by
    exact hk₄
  obtain ⟨c, d, e, hratec, hratep, hrate₂, herr⟩ :=
    exists_commonFour_informationCode_achieves_below_mutualInformation
      (residualInput pc k) (residualInput pv k) (residualInput p₂ k)
      (residualCloudW k) (residualPrivateW k) (residualReceiverTwoCloudW a k)
      (residualSenderTwoW a k) hRc hRp hR₂ hk₁' hk₂' hk₃' hk₄'
  exact ⟨k, c, d, e, hratec, hratep, hrate₂, by
    simpa only [quantizedCommonFourError] using herr⟩

end
end GaussianZ.LayeredAchievability.ResidualQuantizedInformation

#print axioms GaussianZ.LayeredAchievability.ResidualQuantizedInformation.contextDMC_mixedAdditiveChannel
#print axioms GaussianZ.LayeredAchievability.ResidualQuantizedInformation.jointPMF_contextDMC_mixedAdditiveChannel
#print axioms GaussianZ.LayeredAchievability.ResidualQuantizedInformation.eventually_lt_dmcMutualInformation_of_tendsto_realJoint
#print axioms GaussianZ.LayeredAchievability.ResidualQuantizedInformation.jointPMF_quantizedPairContext_map_coe
#print axioms GaussianZ.LayeredAchievability.ResidualQuantizedInformation.jointMutualInformation_limitPairContextRealJoint_linear_gaussian
#print axioms GaussianZ.LayeredAchievability.ResidualQuantizedInformation.eventually_four_residual_information_gaps
#print axioms GaussianZ.LayeredAchievability.ResidualQuantizedInformation.exists_commonFour_quantized_residual_codes
