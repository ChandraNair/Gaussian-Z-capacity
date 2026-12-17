import GaussianZ.PoweredInformationCodes
import GaussianZ.ResidualQuantizedInformation
import GaussianZ.ResidualPowerBackoff
import GaussianZ.CommonPhysicalAssembly

/-!
# Exact-rate diagonal assembly of quantized powered residual codes

Each row is a genuine sequence of finite physical codes.  The diagonal passes
from backed-off rates to the exact target while retaining the same full power
budget at every blocklength.
-/

namespace GaussianZ.LayeredAchievability.QuantizedPowerDiagonal

noncomputable section

set_option maxHeartbeats 4000000

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ GaussianZ.FiniteCode GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.PositiveRateBase GaussianZ.LayeredAchievability
open GaussianZ.LayeredAchievability.ReceiverOneAWGN
open GaussianZ.LayeredAchievability.ReceiverTwoResidual
open GaussianZ.FiniteDMC GaussianZ.GaussianEnsemble.PowerSelection
open GaussianZ.LayeredAchievability.CommonFourResidualPublic
open GaussianZ.LayeredAchievability.ResidualQuantizedInformation
open GaussianZ.LayeredAchievability.ResidualPowerBackoff
open GaussianZ.InformationApproximation
open GaussianZ.LayeredAchievability.SemanticAudit

/-- Sum of the four public residual probabilities of arbitrary real finite
books, using their common decoder tuple. -/
noncomputable def publicErrorSum (a : ℝ) {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (u : Fin Mc → Block n) (v : Fin Mp → Block n) (c₂ : Fin M₂ → Block n)
    (D : LayeredDecoders Mc Mp M₂ n) : ℝ :=
  (codingLaw (Mc * Mp) M₂ n).real (receiverOneCloudError D u v) +
  (codingLaw (Mc * Mp) M₂ n).real (receiverOnePrivateResidualError D v) +
  (codingLaw (Mc * Mp) M₂ n).real (receiverTwoCloudError a D u v c₂) +
  (codingLaw (Mc * Mp) M₂ n).real (receiverTwoMessageResidualError a D v c₂)

/-- Actual physical codes at three prescribed positive rates and full power
budgets.  This is a data package for constructed rows, not an achievability
axiom: its only inhabitants below come from finite threshold selection. -/
structure PoweredPublicSequences (a Rc Rp R₂ P₁ P₂ : ℝ) where
  u : ∀ n, Fin (dmcMessageCount Rc n) → Block n
  v : ∀ n, Fin (dmcMessageCount Rp n) → Block n
  c₂ : ∀ n, Fin (dmcMessageCount R₂ n) → Block n
  D : ∀ n, LayeredDecoders (dmcMessageCount Rc n) (dmcMessageCount Rp n)
    (dmcMessageCount R₂ n) n
  energy₁ : ∀ n, bookEnergy (u n) + bookEnergy (v n) ≤ (n : ℝ) * P₁
  energy₂ : ∀ n, bookEnergy (c₂ n) ≤ (n : ℝ) * P₂
  rateCloud : Tendsto (fun n ↦ Real.log (dmcMessageCount Rc n) / (n : ℝ))
    atTop (nhds Rc)
  ratePrivate : Tendsto (fun n ↦ Real.log (dmcMessageCount Rp n) / (n : ℝ))
    atTop (nhds Rp)
  rateTwo : Tendsto (fun n ↦ Real.log (dmcMessageCount R₂ n) / (n : ℝ))
    atTop (nhds R₂)
  errorSum : Tendsto (fun n ↦ publicErrorSum a (u n) (v n) (c₂ n) (D n))
    atTop (nhds 0)


lemma bookEnergy_zero {M n : ℕ} [NeZero M] :
    bookEnergy (fun _ : Fin M ↦ (0 : Block n)) = 0 := by
  simp [bookEnergy]

/-- Replace only a finite bad-energy initial segment by zero books. -/
def poweredPublicSequences_of_eventual
    {a Rc Rp R₂ Qc Qp Q₂ : ℝ} (hQc : 0 ≤ Qc) (hQp : 0 ≤ Qp) (hQ₂ : 0 ≤ Q₂)
    (u : ∀ n, Fin (dmcMessageCount Rc n) → Block n)
    (v : ∀ n, Fin (dmcMessageCount Rp n) → Block n)
    (c₂ : ∀ n, Fin (dmcMessageCount R₂ n) → Block n)
    (D : ∀ n, LayeredDecoders (dmcMessageCount Rc n) (dmcMessageCount Rp n)
      (dmcMessageCount R₂ n) n)
    (he : ∀ᶠ n in atTop,
      bookEnergy (u n) ≤ (n : ℝ) * Qc ∧ bookEnergy (v n) ≤ (n : ℝ) * Qp ∧
      bookEnergy (c₂ n) ≤ (n : ℝ) * Q₂)
    (hrc : Tendsto (fun n ↦ Real.log (dmcMessageCount Rc n) / (n : ℝ)) atTop (nhds Rc))
    (hrp : Tendsto (fun n ↦ Real.log (dmcMessageCount Rp n) / (n : ℝ)) atTop (nhds Rp))
    (hr₂ : Tendsto (fun n ↦ Real.log (dmcMessageCount R₂ n) / (n : ℝ)) atTop (nhds R₂))
    (he₀ : Tendsto (fun n ↦ publicErrorSum a (u n) (v n) (c₂ n) (D n))
      atTop (nhds 0)) :
    PoweredPublicSequences a Rc Rp R₂ (Qc + Qp) Q₂ := by
  classical
  let good : ℕ → Prop := fun n ↦ bookEnergy (u n) ≤ (n : ℝ) * Qc ∧
    bookEnergy (v n) ≤ (n : ℝ) * Qp ∧ bookEnergy (c₂ n) ≤ (n : ℝ) * Q₂
  let u' : ∀ n, Fin (dmcMessageCount Rc n) → Block n :=
    fun n ↦ if good n then u n else fun _ ↦ 0
  let v' : ∀ n, Fin (dmcMessageCount Rp n) → Block n :=
    fun n ↦ if good n then v n else fun _ ↦ 0
  let c₂' : ∀ n, Fin (dmcMessageCount R₂ n) → Block n :=
    fun n ↦ if good n then c₂ n else fun _ ↦ 0
  have he₁ : ∀ n, bookEnergy (u' n) + bookEnergy (v' n) ≤ (n : ℝ) * (Qc + Qp) := by
    intro n
    by_cases hn : good n
    · have hsum := add_le_add hn.1 hn.2.1
      simpa only [u', v', if_pos hn, mul_add] using hsum
    · have huc : bookEnergy (u' n) = 0 := by simp [u', hn, bookEnergy_zero]
      have hvp : bookEnergy (v' n) = 0 := by simp [v', hn, bookEnergy_zero]
      rw [huc, hvp, zero_add]
      positivity
  have he₂ : ∀ n, bookEnergy (c₂' n) ≤ (n : ℝ) * Q₂ := by
    intro n
    by_cases hn : good n
    · simpa only [c₂', if_pos hn] using hn.2.2
    · simp [c₂', hn, bookEnergy_zero]
      positivity
  have heq : (fun n ↦ publicErrorSum a (u' n) (v' n) (c₂' n) (D n)) =ᶠ[atTop]
      (fun n ↦ publicErrorSum a (u n) (v n) (c₂ n) (D n)) := by
    filter_upwards [he] with n hn
    change good n at hn
    simp only [u', v', c₂', if_pos hn]
  refine ⟨u', v', c₂', D, he₁, he₂, hrc, hrp, hr₂, ?_⟩
  exact he₀.congr' heq.symm


lemma residual_cost_mean_le (pc : ℝ≥0) (k : ℕ) :
    (∫ x : PhysicalQuantizerAlphabet k, (x : ℝ) ^ 2 ∂(residualInput pc k).toMeasure) ≤
      (pc : ℝ) := by
  have h := PhysicalPower.integral_physicalCost_quantizedGaussianPMF_le pc k
  simpa only [residualInput, PhysicalPower.quantizedGaussianPMF,
    GaussianZ.InformationApproximation.physicalQuantizedInputPMF,
    PhysicalPower.physicalCost, Real.norm_eq_abs, sq_abs] using h

/-- One quantized physical row with strict information and power gaps. -/
def exists_quantized_poweredPublicSequences
    (a : ℝ≥0) (ha : 0 < a) (pc pv p₂ : ℝ≥0)
    {Rc Rp R₂ Qc Qp Q₂ : ℝ} (hRc : 0 < Rc) (hRp : 0 < Rp) (hR₂ : 0 < R₂)
    (hI₁ : Rc < (1 / 2 : ℝ) * Real.log (1 + (pc : ℝ) / (1 + (pv : ℝ))))
    (hI₂ : Rp < (1 / 2 : ℝ) * Real.log (1 + (pv : ℝ)))
    (hI₃ : Rc < (1 / 2 : ℝ) * Real.log (1 +
      ((a : ℝ) ^ 2 * (pc : ℝ)) / (1 + (p₂ : ℝ) + (a : ℝ) ^ 2 * (pv : ℝ))))
    (hI₄ : R₂ < (1 / 2 : ℝ) * Real.log (1 +
      (p₂ : ℝ) / (1 + (a : ℝ) ^ 2 * (pv : ℝ))))
    (hQc : (pc : ℝ) < Qc) (hQp : (pv : ℝ) < Qp) (hQ₂ : (p₂ : ℝ) < Q₂) :
    Σ k : ℕ, PoweredPublicSequences (a : ℝ) Rc Rp R₂ (Qc + Qp) Q₂ := by
  classical
  let k := Classical.choose
    (eventually_four_residual_information_gaps a ha pc pv p₂ hRc.le hRp.le hR₂.le
      hI₁ hI₂ hI₃ hI₄).exists
  have hk := Classical.choose_spec
    (eventually_four_residual_information_gaps a ha pc pv p₂ hRc.le hRp.le hR₂.le
      hI₁ hI₂ hI₃ hI₄).exists
  have hk₁ := hk.1
  have hk₂ := hk.2.1
  have hk₃ := hk.2.2.1
  have hk₄ := hk.2.2.2
  let P := residualInput pc k
  let Q := residualInput pv k
  let T := residualInput p₂ k
  let cloud : PhysicalQuantizerAlphabet k → ℝ := fun x ↦ (x : ℝ)
  let priv : PhysicalQuantizerAlphabet k → ℝ := fun x ↦ (x : ℝ)
  let two : PhysicalQuantizerAlphabet k → ℝ := fun x ↦ (x : ℝ)
  let q := physicalQuantizerSymbol k
  have hk₁' : Rc < scalarCloudMI P Q cloud priv q := by
    simpa only [scalarCloudMI, P, Q, k, cloud, priv, q, residualCloudW, contextDMC,
      Function.uncurry] using hk₁
  have hk₂' : Rp < scalarPrivateMI P Q priv q := by
    exact hk₂
  have hk₃' : Rc < scalarReceiverTwoCloudMI P Q T (a : ℝ) cloud priv two q := by
    simpa only [scalarReceiverTwoCloudMI, P, Q, T, k, cloud, priv, two, q, pairContextDMC,
      residualReceiverTwoCloudW, Function.uncurry] using hk₃
  have hk₄' : R₂ < scalarSenderTwoMI Q T (a : ℝ) priv two q := by
    exact hk₄
  have hmeanC : (∫ x, (cloud x) ^ 2 ∂P.toMeasure) ≤ (pc : ℝ) := by
    simpa only [cloud, P] using residual_cost_mean_le pc k
  have hmeanP : (∫ x, (priv x) ^ 2 ∂Q.toMeasure) ≤ (pv : ℝ) := by
    simpa only [priv, Q] using residual_cost_mean_le pv k
  have hmean₂ : (∫ x, (two x) ^ 2 ∂T.toMeasure) ≤ (p₂ : ℝ) := by
    simpa only [two, T] using residual_cost_mean_le p₂ k
  have hgapC : 0 < Qc - ∫ x, (cloud x) ^ 2 ∂P.toMeasure := by linarith
  have hgapP : 0 < Qp - ∫ x, (priv x) ^ 2 ∂Q.toMeasure := by linarith
  have hgap₂ : 0 < Q₂ - ∫ x, (two x) ^ 2 ∂T.toMeasure := by linarith
  let hex := exists_commonFour_poweredInformationCode_achieves_publicPhysical
      (a : ℝ) cloud priv two q q q q
      (measurable_physicalQuantizerSymbol k) (measurable_physicalQuantizerSymbol k)
      (measurable_physicalQuantizerSymbol k) (measurable_physicalQuantizerSymbol k)
      P Q T hRc hRp hR₂ hk₁' hk₂' hk₃' hk₄'
      (BC := (k : ℝ) ^ 2) (BP := (k : ℝ) ^ 2) (B₂ := (k : ℝ) ^ 2)
      (Qc := Qc) (Qp := Qp) (Q₂ := Q₂)
      (fun x ↦ by
        simpa only [PhysicalPower.physicalCost, Real.norm_eq_abs, sq_abs] using
          (PhysicalPower.physicalCost_le x))
      (fun x ↦ by
        simpa only [PhysicalPower.physicalCost, Real.norm_eq_abs, sq_abs] using
          (PhysicalPower.physicalCost_le x))
      (fun x ↦ by
        simpa only [PhysicalPower.physicalCost, Real.norm_eq_abs, sq_abs] using
          (PhysicalPower.physicalCost_le x))
      hgapC hgapP hgap₂
  let c := Classical.choose hex
  let dhex := Classical.choose_spec hex
  let d := Classical.choose dhex
  let ehex := Classical.choose_spec dhex
  let e := Classical.choose ehex
  have hspec := Classical.choose_spec ehex
  have hrc := hspec.1
  have hrp := hspec.2.1
  have hr₂ := hspec.2.2.1
  have henergy := hspec.2.2.2.1
  have herr := hspec.2.2.2.2
  let I₁ := scalarCloudMI P Q cloud priv q
  let I₂ := scalarPrivateMI P Q priv q
  let I₃ := scalarReceiverTwoCloudMI P Q T (a : ℝ) cloud priv two q
  let I₄ := scalarSenderTwoMI Q T (a : ℝ) priv two q
  let r₁ := expThreshold (I₁ - (I₁ - Rc) / 2)
  let r₂ := expThreshold (I₂ - (I₂ - Rp) / 2)
  let r₃ := expThreshold (I₃ - (I₃ - Rc) / 2)
  let r₄ := expThreshold (I₄ - (I₄ - R₂) / 2)
  let u : ∀ n, Fin (dmcMessageCount Rc n) → Block n :=
    fun n m ↦ realBlockEmbedding cloud (c n m)
  let v : ∀ n, Fin (dmcMessageCount Rp n) → Block n :=
    fun n m ↦ realBlockEmbedding priv (d n m)
  let c₂ : ∀ n, Fin (dmcMessageCount R₂ n) → Block n :=
    fun n j ↦ realBlockEmbedding two (e n j)
  let D : ∀ n, LayeredDecoders (dmcMessageCount Rc n) (dmcMessageCount Rp n)
      (dmcMessageCount R₂ n) n := fun n ↦
    scalarSelectedThresholdDecoders (a : ℝ) cloud priv two q q q q
      (measurable_physicalQuantizerSymbol k) (measurable_physicalQuantizerSymbol k)
      (measurable_physicalQuantizerSymbol k) (measurable_physicalQuantizerSymbol k)
      P Q T (r₁ ^ n) (r₂ ^ n) (r₃ ^ n) (r₄ ^ n) (c n) (d n) (e n)
  have he' : ∀ᶠ n in atTop,
      bookEnergy (u n) ≤ (n : ℝ) * Qc ∧ bookEnergy (v n) ≤ (n : ℝ) * Qp ∧
      bookEnergy (c₂ n) ≤ (n : ℝ) * Q₂ := by
    simpa only [u, v, c₂] using henergy
  have herr' : Tendsto (fun n ↦ publicErrorSum (a : ℝ) (u n) (v n) (c₂ n) (D n))
      atTop (nhds 0) := by
    simpa only [publicErrorSum, fourPublicResidualErrors, u, v, c₂, D,
      I₁, I₂, I₃, I₄, r₁, r₂, r₃, r₄, c, d, e] using herr
  exact ⟨k, poweredPublicSequences_of_eventual
    (show 0 ≤ Qc by exact (show (0 : ℝ) ≤ (pc : ℝ) by positivity).trans hQc.le)
    (show 0 ≤ Qp by exact (show (0 : ℝ) ≤ (pv : ℝ) by positivity).trans hQp.le)
    (show 0 ≤ Q₂ by exact (show (0 : ℝ) ≤ (p₂ : ℝ) by positivity).trans hQ₂.le)
    u v c₂ D he' hrc hrp hr₂ herr'⟩


/-- The full dependent family of powered physical rows at the strict Gaussian
interior point. -/
noncomputable def backoffPoweredPublicSequences
    (p : GaussianZ.Region.Params) {v κ δ₀ : ℝ}
    (hv₀ : 0 < v) (hv₁ : v < p.P₁) (hκ : 0 < κ)
    (hδ₀ : 0 < δ₀)
    (hδc : δ₀ < gaussianCloudRate p v) (hδp : δ₀ < gaussianPrivateRate v)
    (hδ₂ : δ₀ < GaussianZ.Region.gaussianR₂ p v) :
    ∀ k : ℕ, PoweredPublicSequences p.a
      (gaussianCloudRate p v - unit δ₀ k)
      (gaussianPrivateRate v - unit δ₀ k)
      (GaussianZ.Region.gaussianR₂ p v - unit δ₀ k) p.P₁ p.P₂ :=
  fun k ↦ by
    let j := Classical.choose (((eventually_four_information_gaps p hv₀.le hv₁ κ
      (unit_pos hδ₀ k)).and (eventually_power_parameters p hv₀ hv₁ hκ)).exists)
    have hs := Classical.choose_spec (((eventually_four_information_gaps p hv₀.le hv₁ κ
      (unit_pos hδ₀ k)).and (eventually_power_parameters p hv₀ hv₁ hκ)).exists)
    have hinfo := hs.1
    have hpow := hs.2
    change (gaussianCloudRate p v - unit δ₀ k < receiverOneInfo p v κ j) ∧
      (gaussianPrivateRate v - unit δ₀ k < privateInfo v κ j) ∧
      (gaussianCloudRate p v - unit δ₀ k < receiverTwoCloudInfo p v κ j) ∧
      (GaussianZ.Region.gaussianR₂ p v - unit δ₀ k < senderTwoInfo p v κ j) at hinfo
    change 0 < cloudGen p.P₁ v ∧ 0 < privateGen v κ j ∧ 0 < twoGen p.P₂ κ j ∧
      0 < privateBudget v κ j ∧
      cloudBudget p.P₁ v κ j - cloudGen p.P₁ v = unit κ j ∧
      privateBudget v κ j - privateGen v κ j = unit κ j ∧
      p.P₂ - twoGen p.P₂ κ j = unit κ j ∧
      cloudBudget p.P₁ v κ j + privateBudget v κ j = p.P₁ ∧ 0 < unit κ j at hpow
    let pc : ℝ≥0 := Real.toNNReal (cloudGen p.P₁ v)
    let pv : ℝ≥0 := Real.toNNReal (privateGen v κ j)
    let p₂ : ℝ≥0 := Real.toNNReal (twoGen p.P₂ κ j)
    let a : ℝ≥0 := Real.toNNReal p.a
    have hpc : 0 < cloudGen p.P₁ v := hpow.1
    have hpv : 0 < privateGen v κ j := hpow.2.1
    have hp₂ : 0 < twoGen p.P₂ κ j := hpow.2.2.1
    have hpcp : (pc : ℝ) = cloudGen p.P₁ v := Real.coe_toNNReal _ hpc.le
    have hpvp : (pv : ℝ) = privateGen v κ j := Real.coe_toNNReal _ hpv.le
    have hp₂p : (p₂ : ℝ) = twoGen p.P₂ κ j := Real.coe_toNNReal _ hp₂.le
    have hap : (a : ℝ) = p.a := Real.coe_toNNReal _ p.ha.le
    have haR : (0 : ℝ) < (a : ℝ) := by rw [hap]; exact p.ha
    have ha : 0 < a := by exact_mod_cast haR
    have hunit_le : unit δ₀ k ≤ δ₀ := by
      unfold ResidualPowerBackoff.unit
      apply div_le_self hδ₀.le
      exact_mod_cast Nat.succ_pos k
    have hRc : 0 < gaussianCloudRate p v - unit δ₀ k := by linarith
    have hRp : 0 < gaussianPrivateRate v - unit δ₀ k := by linarith
    have hR₂ : 0 < GaussianZ.Region.gaussianR₂ p v - unit δ₀ k := by linarith
    have hI₁ : gaussianCloudRate p v - unit δ₀ k <
        (1 / 2 : ℝ) * Real.log (1 + (pc : ℝ) / (1 + (pv : ℝ))) := by
      have h := hinfo.1
      simpa only [receiverOneInfo, GaussianZ.Support.gaussianCapacity, hpcp, hpvp] using h
    have hI₂ : gaussianPrivateRate v - unit δ₀ k <
        (1 / 2 : ℝ) * Real.log (1 + (pv : ℝ)) := by
      have h := hinfo.2.1
      simpa only [privateInfo, gaussianPrivateRate_eq_capacity, GaussianZ.Support.gaussianCapacity, hpvp] using h
    have hI₃ : gaussianCloudRate p v - unit δ₀ k <
        (1 / 2 : ℝ) * Real.log (1 +
          ((a : ℝ) ^ 2 * (pc : ℝ)) / (1 + (p₂ : ℝ) + (a : ℝ) ^ 2 * (pv : ℝ))) := by
      have h := hinfo.2.2.1
      simpa only [receiverTwoCloudInfo, GaussianZ.Support.gaussianCapacity, hpcp, hpvp, hp₂p, hap] using h
    have hI₄ : GaussianZ.Region.gaussianR₂ p v - unit δ₀ k <
        (1 / 2 : ℝ) * Real.log (1 + (p₂ : ℝ) / (1 + (a : ℝ) ^ 2 * (pv : ℝ))) := by
      have h := hinfo.2.2.2
      simpa only [senderTwoInfo, GaussianZ.Support.gaussianCapacity, hpvp, hp₂p, hap] using h
    have hQc : (pc : ℝ) < cloudBudget p.P₁ v κ j := by
      have h := hpow.2.2.2.2.1
      have hu := hpow.2.2.2.2.2.2.2.2
      rw [hpcp]
      have hgap : 0 < cloudBudget p.P₁ v κ j - cloudGen p.P₁ v := by rw [h]; exact hu
      linarith
    have hQp : (pv : ℝ) < privateBudget v κ j := by
      have h := hpow.2.2.2.2.2.1
      have hu := hpow.2.2.2.2.2.2.2.2
      rw [hpvp]
      have hgap : 0 < privateBudget v κ j - privateGen v κ j := by rw [h]; exact hu
      linarith
    have hQ₂ : (p₂ : ℝ) < p.P₂ := by
      have h := hpow.2.2.2.2.2.2.1
      have hu := hpow.2.2.2.2.2.2.2.2
      rw [hp₂p]
      have hgap : 0 < p.P₂ - twoGen p.P₂ κ j := by rw [h]; exact hu
      linarith
    let row := exists_quantized_poweredPublicSequences a ha pc pv p₂ hRc hRp hR₂
      hI₁ hI₂ hI₃ hI₄ hQc hQp hQ₂
    have hb : cloudBudget p.P₁ v κ j + privateBudget v κ j = p.P₁ :=
      cloudBudget_add_privateBudget _ _ _ _
    simpa only [hap, hb] using row.2


/-- The exact-rate common finite physical construction at every strict
interior private power. -/
noncomputable def commonPhysicalResidualSequences
    (p : GaussianZ.Region.Params) {v : ℝ} (hv₀ : 0 < v) (hv₁ : v < p.P₁) :
    GaussianZ.LayeredAchievability.CommonPhysicalAssembly.CommonPhysicalResidualSequences p v := by
  classical
  let Rc := gaussianCloudRate p v
  let Rp := gaussianPrivateRate v
  let R₂ := GaussianZ.Region.gaussianR₂ p v
  let δ₀ := min Rc (min Rp R₂) / 2
  have hRc : 0 < Rc := gaussianCloudRate_pos_of_lt_privatePower p hv₀.le hv₁
  have hRp : 0 < Rp := gaussianPrivateRate_pos hv₀
  have hR₂ : 0 < R₂ := gaussianSenderTwoResidualRate_pos p hv₀.le
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hδc : δ₀ < Rc := by
    calc
      δ₀ ≤ Rc / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      _ < Rc := by linarith
  have hδp : δ₀ < Rp := by
    calc
      δ₀ ≤ Rp / 2 := div_le_div_of_nonneg_right
        ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
      _ < Rp := by linarith
  have hδ₂ : δ₀ < R₂ := by
    calc
      δ₀ ≤ R₂ / 2 := div_le_div_of_nonneg_right
        ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
      _ < R₂ := by linarith
  let rows := backoffPoweredPublicSequences p hv₀ hv₁ zero_lt_one hδ₀ hδc hδp hδ₂
  let X : ℕ → (((ℝ × ℝ) × ℝ) × ℝ) := fun k ↦
    (((Rc - unit δ₀ k, Rp - unit δ₀ k), R₂ - unit δ₀ k), 0)
  let Z : (((ℝ × ℝ) × ℝ) × ℝ) := (((Rc, Rp), R₂), 0)
  let A : ℕ → ℕ → (((ℝ × ℝ) × ℝ) × ℝ) := fun k n ↦
    (((Real.log (dmcMessageCount (Rc - unit δ₀ k) n) / (n : ℝ),
        Real.log (dmcMessageCount (Rp - unit δ₀ k) n) / (n : ℝ)),
      Real.log (dmcMessageCount (R₂ - unit δ₀ k) n) / (n : ℝ)),
      publicErrorSum p.a ((rows k).u n) ((rows k).v n) ((rows k).c₂ n) ((rows k).D n))
  have hA : ∀ k, Tendsto (A k) atTop (nhds (X k)) := by
    intro k
    have h := (((rows k).rateCloud.prodMk_nhds (rows k).ratePrivate).prodMk_nhds
      (rows k).rateTwo).prodMk_nhds (rows k).errorSum
    simpa only [A, X] using h
  have hx : Tendsto X atTop (nhds Z) := by
    have hu := tendsto_unit δ₀
    have hxc : Tendsto (fun k ↦ Rc - unit δ₀ k) atTop (nhds Rc) :=
      by simpa only [sub_zero] using (tendsto_const_nhds (x := Rc)).sub hu
    have hxp : Tendsto (fun k ↦ Rp - unit δ₀ k) atTop (nhds Rp) :=
      by simpa only [sub_zero] using (tendsto_const_nhds (x := Rp)).sub hu
    have hx₂ : Tendsto (fun k ↦ R₂ - unit δ₀ k) atTop (nhds R₂) :=
      by simpa only [sub_zero] using (tendsto_const_nhds (x := R₂)).sub hu
    have h := ((hxc.prodMk_nhds hxp).prodMk_nhds hx₂).prodMk_nhds
      (tendsto_const_nhds (x := (0 : ℝ)))
    simpa only [X, Z, sub_zero] using h
  let hd := GaussianZ.OperationalGeometry.exists_tendsto_diagonal X Z A hx hA
  let k : ℕ → ℕ := Classical.choose hd
  have hk : Tendsto k atTop atTop := (Classical.choose_spec hd).1
  have hdiag : Tendsto (fun n ↦ A (k n) n) atTop (nhds Z) := (Classical.choose_spec hd).2
  simp only [Z, nhds_prod_eq] at hdiag
  have hinner := hdiag.fst
  have hrc : Tendsto (fun n ↦
      Real.log (dmcMessageCount (Rc - unit δ₀ (k n)) n) / (n : ℝ)) atTop (nhds Rc) := by
    simpa only [A] using hinner.fst.fst
  have hrp : Tendsto (fun n ↦
      Real.log (dmcMessageCount (Rp - unit δ₀ (k n)) n) / (n : ℝ)) atTop (nhds Rp) := by
    simpa only [A] using hinner.fst.snd
  have hr₂ : Tendsto (fun n ↦
      Real.log (dmcMessageCount (R₂ - unit δ₀ (k n)) n) / (n : ℝ)) atTop (nhds R₂) := by
    simpa only [A] using hinner.snd
  have hesum : Tendsto (fun n ↦ publicErrorSum p.a
      ((rows (k n)).u n) ((rows (k n)).v n) ((rows (k n)).c₂ n) ((rows (k n)).D n))
      atTop (nhds 0) := by
    simpa only [A] using hdiag.snd
  let u : ∀ n, Fin (dmcMessageCount (Rc - unit δ₀ (k n)) n) → Block n :=
    fun n ↦ (rows (k n)).u n
  let vp : ∀ n, Fin (dmcMessageCount (Rp - unit δ₀ (k n)) n) → Block n :=
    fun n ↦ (rows (k n)).v n
  let c₂ : ∀ n, Fin (dmcMessageCount (R₂ - unit δ₀ (k n)) n) → Block n :=
    fun n ↦ (rows (k n)).c₂ n
  let D : ∀ n, LayeredDecoders (dmcMessageCount (Rc - unit δ₀ (k n)) n)
      (dmcMessageCount (Rp - unit δ₀ (k n)) n)
      (dmcMessageCount (R₂ - unit δ₀ (k n)) n) n :=
    fun n ↦ (rows (k n)).D n
  have he : Tendsto (fun n ↦ publicErrorSum p.a (u n) (vp n) (c₂ n) (D n))
      atTop (nhds 0) := by simpa only [u, vp, c₂, D] using hesum
  have hecomponents := tendsto_four_publicErrors_of_sum_le p.a u vp c₂ D
    (fun n ↦ publicErrorSum p.a (u n) (vp n) (c₂ n) (D n)) (fun n ↦ le_rfl) he
  exact
    { Mc := fun n ↦ dmcMessageCount (Rc - unit δ₀ (k n)) n
      Mp := fun n ↦ dmcMessageCount (Rp - unit δ₀ (k n)) n
      M₂ := fun n ↦ dmcMessageCount (R₂ - unit δ₀ (k n)) n
      u := u
      vp := vp
      c₂ := c₂
      D := D
      energy₁ := by
        intro n
        exact (rows (k n)).energy₁ n
      energy₂ := by
        intro n
        exact (rows (k n)).energy₂ n
      rateCloud := by simpa only [Rc] using hrc
      ratePrivate := by simpa only [Rp] using hrp
      rateTwo := by simpa only [R₂] using hr₂
      cloudOne := hecomponents.1
      privateOne := hecomponents.2.1
      cloudTwo := hecomponents.2.2.1
      messageTwo := hecomponents.2.2.2 }


/-- A genuine public achievable sequence at each strict interior support
point, obtained directly from the constructed common books. -/
noncomputable def achievableGaussianZSequence_strictInterior
    (p : GaussianZ.Region.Params) {v : ℝ} (hv₀ : 0 < v) (hv₁ : v < p.P₁) :
    AchievableGaussianZSequence (GaussianZ.OperationalGeometry.toFiniteParams p)
      (GaussianZ.Region.gaussianPoint p v) :=
  GaussianZ.LayeredAchievability.CommonPhysicalAssembly.achievableSequence_of_commonPhysicalResidualSequences p hv₀.le
      (commonPhysicalResidualSequences p hv₀ hv₁)

/-- Full Gaussian support achievability, including both endpoints via the
previously verified operational closedness reduction. -/
theorem gaussianSupportAchievable_quantizedPowerDiagonal
    (p : GaussianZ.Region.Params) :
    GaussianZ.Region.GaussianSupportAchievable
      (GaussianZ.OperationalGeometry.operationalModel) p := by
  apply GaussianZ.LayeredAchievability.CommonPhysicalAssembly.gaussianSupportAchievable_of_commonPhysicalResidualSequences p
  intro v hv
  exact commonPhysicalResidualSequences p hv.1 hv.2

end
end GaussianZ.LayeredAchievability.QuantizedPowerDiagonal

#print axioms GaussianZ.LayeredAchievability.QuantizedPowerDiagonal.commonPhysicalResidualSequences

#print axioms GaussianZ.LayeredAchievability.QuantizedPowerDiagonal.exists_quantized_poweredPublicSequences

#print axioms GaussianZ.LayeredAchievability.QuantizedPowerDiagonal.achievableGaussianZSequence_strictInterior
#print axioms GaussianZ.LayeredAchievability.QuantizedPowerDiagonal.gaussianSupportAchievable_quantizedPowerDiagonal
