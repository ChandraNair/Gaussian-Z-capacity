import GaussianZ.SelectedPower
import GaussianZ.ReceiverTwoResidual
import GaussianZ.EndpointLayers

/-!
# Expected-power assembly for selected finite layered books

This module keeps the actual finite messages and physical Gaussian noises.  It
provides the expected-power counterpart of the older pathwise-energy layered
constructor and expresses receiver-one residual stages by their exact finite
message/noise laws.  No codebook existence or capacity theorem is assumed.
-/

namespace GaussianZ.LayeredAchievability.ExpectedResidualAssembly

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ FiniteCode FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.PositiveRateBase
open GaussianZ.LayeredAchievability
open GaussianZ.LayeredAchievability.ReceiverOneAWGN
open GaussianZ.LayeredAchievability.ReceiverTwoResidual
open GaussianZ.GaussianEnsemble.PowerSelection

/-- Receiver one's true private residual is finite-code decoding against the
ordinary Gaussian noise, for an arbitrary measurable private decoder. -/
lemma receiverOnePrivateResidualError_eq_noisyAverageError
    {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (D : LayeredDecoders Mc Mp M₂ n) (v : Fin Mp → Block n) :
    (codingLaw (Mc * Mp) M₂ n).real (receiverOnePrivateResidualError D v) =
      noisyAverageError (stdGaussian (Block n)) v D.private₁ := by
  let Q : CodingExperiment (Mc * Mp) M₂ n → Fin Mp × Block n :=
    fun ω ↦ (privateMessage ω, noise₁ ω)
  let S : Set (Fin Mp × Block n) :=
    {q | D.private₁ (v q.1 + q.2) ≠ q.1}
  have hQ : Measurable Q := measurable_privateMessage'.prodMk
    (measurable_fst.comp measurable_snd)
  have hS : MeasurableSet S := measurableSet_noisyAverageError
    (stdGaussian (Block n)) v D.private₁ D.private₁_measurable
  have hset : receiverOnePrivateResidualError D v = Q ⁻¹' S := rfl
  rw [hset, noisyAverageError, measureReal_def, measureReal_def,
    ← Measure.map_apply hQ hS, map_privateMessageNoise₁]

/-- Sender two's expected energy under the actual independent-message law is
exactly the empirical energy of its finite selected book. -/
lemma integral_messageTwo_energy {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂] (c₂ : Fin M₂ → Block n) :
    (∫ ω : CodingExperiment (Mc * Mp) M₂ n,
      ‖c₂ (message₂ ω)‖ ^ 2 ∂codingLaw (Mc * Mp) M₂ n) = bookEnergy c₂ := by
  calc
    _ = ∫ w, ‖c₂ w‖ ^ 2 ∂(codingLaw (Mc * Mp) M₂ n).map message₂ := by
      have hm : Measurable (message₂ (M₁ := Mc * Mp) (M₂ := M₂) (n := n)) :=
        measurable_snd.comp measurable_fst
      rw [integral_map hm.aemeasurable (by fun_prop)]
    _ = ∫ w, ‖c₂ w‖ ^ 2 ∂uniformMessageLaw M₂ := by rw [map_message₂]
    _ = (M₂ : ℝ)⁻¹ • ∑ w, ‖c₂ w‖ ^ 2 := integral_uniformMessageLaw M₂ _
    _ = bookEnergy c₂ := by simp [bookEnergy, smul_eq_mul]

/-- Expected-power finite layered assembly.  The two sender-one books must be
empirically centered, and sender two is controlled by its actual empirical
expected energy.  The four residual error limits concern these same books and
decoders; no pathwise power strengthening is used. -/
def gaussianSupportSequence_of_centered_expected_residual_errors
    (p : GaussianZ.Region.Params) {v : ℝ} (hv : 0 ≤ v)
    (Mc Mp M₂ : ℕ → ℕ) [∀ n, NeZero (Mc n)] [∀ n, NeZero (Mp n)]
    [∀ n, NeZero (M₂ n)]
    (u : ∀ n, Fin (Mc n) → Block n) (vp : ∀ n, Fin (Mp n) → Block n)
    (c₂ : ∀ n, Fin (M₂ n) → Block n)
    (D : ∀ n, LayeredDecoders (Mc n) (Mp n) (M₂ n) n)
    (hu : ∀ n, bookMean (u n) = 0) (hvp : ∀ n, bookMean (vp n) = 0)
    (henergy₁ : ∀ n, bookEnergy (u n) + bookEnergy (vp n) ≤ (n : ℝ) * p.P₁)
    (henergy₂ : ∀ n, bookEnergy (c₂ n) ≤ (n : ℝ) * p.P₂)
    (hratec : Tendsto (fun n ↦ Real.log (Mc n) / (n : ℝ)) atTop
      (nhds (gaussianCloudRate p v)))
    (hratep : Tendsto (fun n ↦ Real.log (Mp n) / (n : ℝ)) atTop
      (nhds (gaussianPrivateRate v)))
    (hrate₂ : Tendsto (fun n ↦ Real.log (M₂ n) / (n : ℝ)) atTop
      (nhds (GaussianZ.Region.gaussianR₂ p v)))
    (hcloud₁ : Tendsto (fun n ↦
      (codingLaw (Mc n * Mp n) (M₂ n) n).real
        (receiverOneCloudError (D n) (u n) (vp n))) atTop (nhds 0))
    (hprivate₁ : Tendsto (fun n ↦
      (codingLaw (Mc n * Mp n) (M₂ n) n).real
        (receiverOnePrivateResidualError (D n) (vp n))) atTop (nhds 0))
    (hcloud₂ : Tendsto (fun n ↦
      (codingLaw (Mc n * Mp n) (M₂ n) n).real
        (receiverTwoCloudError p.a (D n) (u n) (vp n) (c₂ n))) atTop (nhds 0))
    (hmessage₂ : Tendsto (fun n ↦
      (codingLaw (Mc n * Mp n) (M₂ n) n).real
        (receiverTwoMessageResidualError p.a (D n) (vp n) (c₂ n)))
      atTop (nhds 0)) :
    AchievableGaussianZSequence (GaussianZ.OperationalGeometry.toFiniteParams p)
      (GaussianZ.Region.gaussianPoint p v) where
  codes :=
    { code := fun n ↦ layeredSuperpositionCode p.a (u n) (vp n) (c₂ n) (D n)
      power := fun n ↦ by
        apply layeredSuperpositionCode_powerConstrained_of_bookMean_eq_zero
          p.a (u n) (vp n) (c₂ n) (D n) (hu n) (hvp n) (henergy₁ n)
        rw [integral_messageTwo_energy]
        exact henergy₂ n
      rate₁_tendsto := by
        simp only [layeredSuperpositionCode_rate₁]
        convert hratec.add hratep using 1
        funext n
        rw [Real.log_mul, add_div]
        · exact_mod_cast NeZero.ne (Mc n)
        · exact_mod_cast NeZero.ne (Mp n)
        simp only [GaussianZ.Region.gaussianPoint, gaussianR₁_eq_cloud_add_private p hv]
      rate₂_tendsto := hrate₂
      error₁_tendsto := by
        have hsum : Tendsto (fun n ↦
            (codingLaw (Mc n * Mp n) (M₂ n) n).real
              (receiverOneCloudError (D n) (u n) (vp n)) +
            (codingLaw (Mc n * Mp n) (M₂ n) n).real
              (receiverOnePrivateResidualError (D n) (vp n))) atTop (nhds 0) := by
          simpa only [zero_add] using hcloud₁.add hprivate₁
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
        · exact Eventually.of_forall fun n ↦
            (layeredSuperpositionCode p.a (u n) (vp n) (c₂ n) (D n)).error₁_nonneg
        · exact Eventually.of_forall fun n ↦
            layeredSuperpositionCode_error₁_le_residual p.a (u n) (vp n) (c₂ n) (D n)
      error₂_tendsto := by
        have hsum : Tendsto (fun n ↦
            (codingLaw (Mc n * Mp n) (M₂ n) n).real
              (receiverTwoCloudError p.a (D n) (u n) (vp n) (c₂ n)) +
            (codingLaw (Mc n * Mp n) (M₂ n) n).real
              (receiverTwoMessageResidualError p.a (D n) (vp n) (c₂ n)))
            atTop (nhds 0) := by
          simpa only [zero_add] using hcloud₂.add hmessage₂
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
        · exact Eventually.of_forall fun n ↦
            (layeredSuperpositionCode p.a (u n) (vp n) (c₂ n) (D n)).error₂_nonneg
        · exact Eventually.of_forall fun n ↦
            layeredSuperpositionCode_error₂_le_residual p.a (u n) (vp n) (c₂ n) (D n) }
  physical := fun n ↦ layeredSuperpositionPhysicalCode p.a (u n) (vp n) (c₂ n) (D n)

end
end GaussianZ.LayeredAchievability.ExpectedResidualAssembly

#print axioms GaussianZ.LayeredAchievability.ExpectedResidualAssembly.receiverOnePrivateResidualError_eq_noisyAverageError
#print axioms GaussianZ.LayeredAchievability.ExpectedResidualAssembly.integral_messageTwo_energy
#print axioms GaussianZ.LayeredAchievability.ExpectedResidualAssembly.gaussianSupportSequence_of_centered_expected_residual_errors

namespace GaussianZ.LayeredAchievability.ExpectedResidualAssembly

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ FiniteCode FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.PositiveRateBase
open GaussianZ.LayeredAchievability
open GaussianZ.LayeredAchievability.ReceiverOneAWGN
open GaussianZ.LayeredAchievability.ReceiverTwoResidual
open GaussianZ.GaussianEnsemble.PowerSelection

/-- Receiver one's exact cloud-stage interference: an arbitrary selected
private finite codeword plus standard Gaussian noise. -/
noncomputable def receiverOneCloudInterferenceLaw {Mp n : ℕ} [NeZero Mp]
    (v : Fin Mp → Block n) : Measure (Block n) :=
  ((uniformMessageLaw Mp).prod (stdGaussian (Block n))).map
    (fun q ↦ v q.1 + q.2)

lemma measurable_receiverOneCloudInterference {Mp n : ℕ} [NeZero Mp]
    (v : Fin Mp → Block n) :
    Measurable (fun q : Fin Mp × Block n ↦ v q.1 + q.2) := by
  exact ((measurable_of_finite v).comp measurable_fst).add measurable_snd

/-- The cloud message is independent of receiver one's entire exact mixed
private/Gaussian interference.  The selected private book has no distributional
hypothesis beyond finiteness. -/
lemma map_cloudMessage_receiverOneCloudInterference
    {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (v : Fin Mp → Block n) :
    (codingLaw (Mc * Mp) M₂ n).map (fun ω ↦
      (cloudMessage ω, v (privateMessage ω) + noise₁ ω)) =
      (uniformMessageLaw Mc).prod (receiverOneCloudInterferenceLaw v) := by
  let Uc := uniformMessageLaw Mc
  let Up := uniformMessageLaw Mp
  let U₂ := uniformMessageLaw M₂
  let G := stdGaussian (Block n)
  let f : (Fin (Mc * Mp) × Fin M₂) → (Fin Mc × Fin Mp) :=
    fun m ↦ finProdFinEquiv.symm m.1
  let T₀ : CodingExperiment (Mc * Mp) M₂ n → ((Fin Mc × Fin Mp) × Block n) :=
    Prod.map f Prod.fst
  let R : ((Fin Mc × Fin Mp) × Block n) → (Fin Mc × (Fin Mp × Block n)) :=
    MeasurableEquiv.prodAssoc
  have hf : Measurable f := (measurable_of_finite finProdFinEquiv.symm).comp measurable_fst
  have hT₀ : (codingLaw (Mc * Mp) M₂ n).map T₀ = (Uc.prod Up).prod G := by
    unfold T₀ codingLaw
    rw [← Measure.map_prod_map _ _ hf measurable_fst]
    rw [show f = finProdFinEquiv.symm ∘ Prod.fst by rfl,
      ← Measure.map_map (measurable_of_finite _) measurable_fst]
    simp only [Measure.map_fst_prod, measure_univ, one_smul,
      map_symm_uniformMessageLaw', Uc, Up, G]
  have hR : ((Uc.prod Up).prod G).map R = Uc.prod (Up.prod G) := by
    exact Measure.prodAssoc_prod
  let h : Fin Mp × Block n → Block n := fun q ↦ v q.1 + q.2
  have hh : Measurable h := measurable_receiverOneCloudInterference v
  have hRm : Measurable R := MeasurableEquiv.prodAssoc.measurable
  have hTm : Measurable T₀ := hf.prodMap measurable_fst
  have hHm : Measurable (Prod.map (id : Fin Mc → Fin Mc) h) :=
    (measurable_id : Measurable (id : Fin Mc → Fin Mc)).prodMap hh
  have hcomp : (fun ω : CodingExperiment (Mc * Mp) M₂ n ↦
      (cloudMessage ω, v (privateMessage ω) + noise₁ ω)) =
      (Prod.map id h ∘ R) ∘ T₀ := rfl
  rw [hcomp]
  calc
    (codingLaw (Mc * Mp) M₂ n).map ((Prod.map id h ∘ R) ∘ T₀) =
        ((codingLaw (Mc * Mp) M₂ n).map T₀).map (Prod.map id h ∘ R) := by
      exact (Measure.map_map (hHm.comp hRm) hTm).symm
    _ = (((codingLaw (Mc * Mp) M₂ n).map T₀).map R).map (Prod.map id h) := by
      exact (Measure.map_map hHm hRm).symm
    _ = (Uc.prod (Up.prod G)).map (Prod.map id h) := by rw [hT₀, hR]
    _ = (uniformMessageLaw Mc).prod (receiverOneCloudInterferenceLaw v) := by
      rw [← Measure.map_prod_map _ _ measurable_id hh]
      simp only [Measure.map_id, receiverOneCloudInterferenceLaw, Uc, Up, G, h]

/-- Cloud recovery at receiver one is finite-code decoding against the actual
mixed private/Gaussian interference law. -/
lemma receiverOneCloudError_eq_noisyAverageError
    {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (D : LayeredDecoders Mc Mp M₂ n) (u : Fin Mc → Block n)
    (v : Fin Mp → Block n) :
    (codingLaw (Mc * Mp) M₂ n).real (receiverOneCloudError D u v) =
      noisyAverageError (receiverOneCloudInterferenceLaw v) u D.cloud₁ := by
  let Q : CodingExperiment (Mc * Mp) M₂ n → Fin Mc × Block n :=
    fun ω ↦ (cloudMessage ω, v (privateMessage ω) + noise₁ ω)
  let S : Set (Fin Mc × Block n) := {q | D.cloud₁ (u q.1 + q.2) ≠ q.1}
  have hQ : Measurable Q := by
    apply Measurable.prodMk
    · exact measurable_cloudMessage
    · exact (((measurable_of_finite v).comp measurable_privateMessage).add
        (measurable_fst.comp measurable_snd))
  have hS : MeasurableSet S := measurableSet_noisyAverageError
    (receiverOneCloudInterferenceLaw v) u D.cloud₁ D.cloud₁_measurable
  have hset : receiverOneCloudError D u v = Q ⁻¹' S := by
    ext ω
    change D.cloud₁ (u (cloudMessage ω) + v (privateMessage ω) + noise₁ ω) ≠
      cloudMessage ω ↔ D.cloud₁ (u (cloudMessage ω) +
        (v (privateMessage ω) + noise₁ ω)) ≠ cloudMessage ω
    rw [show u (cloudMessage ω) + v (privateMessage ω) + noise₁ ω =
      u (cloudMessage ω) + (v (privateMessage ω) + noise₁ ω) by abel]
  rw [hset, noisyAverageError, measureReal_def, measureReal_def,
    ← Measure.map_apply hQ hS, map_cloudMessage_receiverOneCloudInterference v]

/-- Receiver one's public error is bounded by its two exact arbitrary-noise
finite-code stage errors. -/
lemma layeredSuperpositionCode_error₁_le_noisyAverageError
    {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (c₂ : Fin M₂ → Block n) (D : LayeredDecoders Mc Mp M₂ n) :
    (layeredSuperpositionCode a u v c₂ D).error₁ ≤
      noisyAverageError (receiverOneCloudInterferenceLaw v) u D.cloud₁ +
      noisyAverageError (stdGaussian (Block n)) v D.private₁ := by
  calc
    (layeredSuperpositionCode a u v c₂ D).error₁ ≤
        (codingLaw (Mc * Mp) M₂ n).real (receiverOneCloudError D u v) +
        (codingLaw (Mc * Mp) M₂ n).real (receiverOnePrivateResidualError D v) :=
      layeredSuperpositionCode_error₁_le_residual a u v c₂ D
    _ = _ := by rw [receiverOneCloudError_eq_noisyAverageError,
      receiverOnePrivateResidualError_eq_noisyAverageError]

/-- Vanishing exact receiver-one stage errors imply vanishing public
receiver-one operational error for the same selected books and decoders. -/
lemma layeredSuperpositionCode_error₁_tendsto_of_noisyAverageError
    {Mc Mp M₂ : ℕ → ℕ} [∀ n, NeZero (Mc n)] [∀ n, NeZero (Mp n)]
    [∀ n, NeZero (M₂ n)] (a : ℝ)
    (u : ∀ n, Fin (Mc n) → Block n) (v : ∀ n, Fin (Mp n) → Block n)
    (c₂ : ∀ n, Fin (M₂ n) → Block n)
    (D : ∀ n, LayeredDecoders (Mc n) (Mp n) (M₂ n) n)
    (hcloud : Tendsto (fun n ↦ noisyAverageError
      (receiverOneCloudInterferenceLaw (v n)) (u n) (D n).cloud₁) atTop (nhds 0))
    (hprivate : Tendsto (fun n ↦ noisyAverageError (stdGaussian (Block n))
      (v n) (D n).private₁) atTop (nhds 0)) :
    Tendsto (fun n ↦ (layeredSuperpositionCode a (u n) (v n) (c₂ n) (D n)).error₁)
      atTop (nhds 0) := by
  have hsum : Tendsto (fun n ↦ noisyAverageError
      (receiverOneCloudInterferenceLaw (v n)) (u n) (D n).cloud₁ +
      noisyAverageError (stdGaussian (Block n)) (v n) (D n).private₁)
      atTop (nhds 0) := by simpa only [zero_add] using hcloud.add hprivate
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · exact Eventually.of_forall fun n ↦
      (layeredSuperpositionCode a (u n) (v n) (c₂ n) (D n)).error₁_nonneg
  · exact Eventually.of_forall fun n ↦
      layeredSuperpositionCode_error₁_le_noisyAverageError a (u n) (v n) (c₂ n) (D n)

end
end GaussianZ.LayeredAchievability.ExpectedResidualAssembly

#print axioms GaussianZ.LayeredAchievability.ExpectedResidualAssembly.map_cloudMessage_receiverOneCloudInterference
#print axioms GaussianZ.LayeredAchievability.ExpectedResidualAssembly.receiverOneCloudError_eq_noisyAverageError
#print axioms GaussianZ.LayeredAchievability.ExpectedResidualAssembly.layeredSuperpositionCode_error₁_le_noisyAverageError
#print axioms GaussianZ.LayeredAchievability.ExpectedResidualAssembly.layeredSuperpositionCode_error₁_tendsto_of_noisyAverageError

namespace GaussianZ.LayeredAchievability.ExpectedResidualAssembly

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ FiniteCode FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.PositiveRateBase
open GaussianZ.LayeredAchievability
open GaussianZ.LayeredAchievability.ReceiverOneAWGN
open GaussianZ.LayeredAchievability.ReceiverTwoResidual
open GaussianZ.GaussianEnsemble.PowerSelection

/-- Fully explicit receiver-one cloud error as a finite sum of ordinary
Gaussian measures, with the actual selected private codewords as shifts. -/
lemma receiverOneCloudError_eq_double_sum
    {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (D : LayeredDecoders Mc Mp M₂ n) (u : Fin Mc → Block n)
    (v : Fin Mp → Block n) :
    (codingLaw (Mc * Mp) M₂ n).real (receiverOneCloudError D u v) =
      ∑ w : Fin Mc, (Mc : ℝ)⁻¹ * ∑ k : Fin Mp, (Mp : ℝ)⁻¹ *
        (stdGaussian (Block n)).real
          {z | D.cloud₁ (u w + (v k + z)) ≠ w} := by
  rw [receiverOneCloudError_eq_noisyAverageError]
  exact noisyAverageError_map_uniform_prod_eq_sum (stdGaussian (Block n))
    (fun q : Fin Mp × Block n ↦ v q.1 + q.2)
    (measurable_receiverOneCloudInterference v) u D.cloud₁ D.cloud₁_measurable

/-- Complete physical finite-code consumer for common selected books.  Every
error is the exact arbitrary-noise finite-message error on the corresponding
physical residual channel.  Rates are exact logarithms of the displayed finite
cardinalities and power is the empirical expected-block budget. -/
def gaussianSupportSequence_of_centered_expected_noisyAverageErrors
    (p : GaussianZ.Region.Params) {v : ℝ} (hv : 0 ≤ v)
    (Mc Mp M₂ : ℕ → ℕ) [∀ n, NeZero (Mc n)] [∀ n, NeZero (Mp n)]
    [∀ n, NeZero (M₂ n)]
    (u : ∀ n, Fin (Mc n) → Block n) (vp : ∀ n, Fin (Mp n) → Block n)
    (c₂ : ∀ n, Fin (M₂ n) → Block n)
    (D : ∀ n, LayeredDecoders (Mc n) (Mp n) (M₂ n) n)
    (hu : ∀ n, bookMean (u n) = 0) (hvp : ∀ n, bookMean (vp n) = 0)
    (henergy₁ : ∀ n, bookEnergy (u n) + bookEnergy (vp n) ≤ (n : ℝ) * p.P₁)
    (henergy₂ : ∀ n, bookEnergy (c₂ n) ≤ (n : ℝ) * p.P₂)
    (hratec : Tendsto (fun n ↦ Real.log (Mc n) / (n : ℝ)) atTop
      (nhds (gaussianCloudRate p v)))
    (hratep : Tendsto (fun n ↦ Real.log (Mp n) / (n : ℝ)) atTop
      (nhds (gaussianPrivateRate v)))
    (hrate₂ : Tendsto (fun n ↦ Real.log (M₂ n) / (n : ℝ)) atTop
      (nhds (GaussianZ.Region.gaussianR₂ p v)))
    (hcloud₁ : Tendsto (fun n ↦ noisyAverageError
      (receiverOneCloudInterferenceLaw (vp n)) (u n) (D n).cloud₁) atTop (nhds 0))
    (hprivate₁ : Tendsto (fun n ↦ noisyAverageError (stdGaussian (Block n))
      (vp n) (D n).private₁) atTop (nhds 0))
    (hcloud₂ : Tendsto (fun n ↦ noisyAverageError
      (cloudInterferenceLaw p.a (vp n) (c₂ n)) (fun w ↦ p.a • u n w)
      (D n).cloud₂) atTop (nhds 0))
    (hmessage₂ : Tendsto (fun n ↦ noisyAverageError
      (privateInterferenceLaw p.a (vp n)) (c₂ n) (D n).message₂) atTop (nhds 0)) :
    AchievableGaussianZSequence (GaussianZ.OperationalGeometry.toFiniteParams p)
      (GaussianZ.Region.gaussianPoint p v) :=
  gaussianSupportSequence_of_centered_expected_residual_errors p hv Mc Mp M₂
    u vp c₂ D hu hvp henergy₁ henergy₂ hratec hratep hrate₂
    (by simpa only [receiverOneCloudError_eq_noisyAverageError] using hcloud₁)
    (by simpa only [receiverOnePrivateResidualError_eq_noisyAverageError] using hprivate₁)
    (by simpa only [receiverTwoCloudError_eq_noisyAverageError] using hcloud₂)
    (by simpa only [receiverTwoMessageResidualError_eq_noisyAverageError] using hmessage₂)

end
end GaussianZ.LayeredAchievability.ExpectedResidualAssembly

#print axioms GaussianZ.LayeredAchievability.ExpectedResidualAssembly.receiverOneCloudError_eq_double_sum
#print axioms GaussianZ.LayeredAchievability.ExpectedResidualAssembly.gaussianSupportSequence_of_centered_expected_noisyAverageErrors
