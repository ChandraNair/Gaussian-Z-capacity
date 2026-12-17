import GaussianZ.InformationApproximation.KLQuantization
import GaussianZ.ConditionalInformation

/-!
# Mutual information of finite input/output quantizations

Separate finite-alphabet maps are applied to the two coordinates.  This is the
information-continuity input for finite DMC coding, not a Gaussian-codeword
assertion.
-/

namespace GaussianZ.InformationApproximation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open InformationTheory

/-- Mutual information converges along separate generating finite-alphabet
(partitions can have infinite codomain in this general statement) input and
output comaps. -/
theorem tendsto_jointMutualInformation_map_prodMap
    {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ]
    {α β : ℕ → Type*} [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (qx : ∀ n, X → α n) (qy : ∀ n, Y → β n)
    (hleX : ∀ n, MeasurableSpace.comap (qx n) inferInstance ≤ mX)
    (hleY : ∀ n, MeasurableSpace.comap (qy n) inferInstance ≤ mY)
    (hmonoX : Monotone (fun n ↦ MeasurableSpace.comap (qx n) inferInstance))
    (hmonoY : Monotone (fun n ↦ MeasurableSpace.comap (qy n) inferInstance))
    (hgenX : (⨆ n, MeasurableSpace.comap (qx n) inferInstance) = mX)
    (hgenY : (⨆ n, MeasurableSpace.comap (qy n) inferInstance) = mY)
    (hρ : ρ ≪ (ρ.map Prod.fst).prod (ρ.map Prod.snd)) :
    Tendsto (fun n ↦ GaussianZ.jointMutualInformation
      (ρ.map (Prod.map (qx n) (qy n)))) atTop
      (nhds (GaussianZ.jointMutualInformation ρ)) := by
  let A : ℕ → MeasurableSpace X := fun n ↦ MeasurableSpace.comap (qx n) inferInstance
  let B : ℕ → MeasurableSpace Y := fun n ↦ MeasurableSpace.comap (qy n) inferInstance
  let C : ℕ → MeasurableSpace (X × Y) := fun n ↦ (A n).prod (B n)
  let q : ∀ n, X × Y → α n × β n := fun n ↦ Prod.map (qx n) (qy n)
  have hAle (n : ℕ) : A n ≤ mX := by
    rw [← hgenX]
    exact le_iSup A n
  have hBle (n : ℕ) : B n ≤ mY := by
    rw [← hgenY]
    exact le_iSup B n
  have hmonoC : Monotone C := by
    intro i j hij
    simp only [C, MeasurableSpace.prod]
    exact sup_le
      ((MeasurableSpace.comap_mono (hmonoX hij)).trans le_sup_left)
      ((MeasurableSpace.comap_mono (hmonoY hij)).trans le_sup_right)
  have hgenC : (⨆ n, C n) = mX.prod mY := by
    apply le_antisymm
    · refine iSup_le fun n ↦ ?_
      simp only [C, MeasurableSpace.prod]
      exact sup_le
        ((MeasurableSpace.comap_mono (hAle n)).trans le_sup_left)
        ((MeasurableSpace.comap_mono (hBle n)).trans le_sup_right)
    · simp only [C, MeasurableSpace.prod]
      apply sup_le
      · rw [← hgenX, MeasurableSpace.comap_iSup]
        refine iSup_le fun n ↦ ?_
        exact le_sup_left.trans (le_iSup (fun k ↦
          (MeasurableSpace.comap Prod.fst (A k)) ⊔
            (MeasurableSpace.comap Prod.snd (B k))) n)
      · rw [← hgenY, MeasurableSpace.comap_iSup]
        refine iSup_le fun n ↦ ?_
        exact le_sup_right.trans (le_iSup (fun k ↦
          (MeasurableSpace.comap Prod.fst (A k)) ⊔
            (MeasurableSpace.comap Prod.snd (B k))) n)
  have hleC (n : ℕ) : C n ≤ mX.prod mY := by
    rw [← hgenC]
    exact le_iSup C n
  have hqx (n : ℕ) : Measurable (qx n) := measurable_iff_comap_le.mpr (hleX n)
  have hqy (n : ℕ) : Measurable (qy n) := measurable_iff_comap_le.mpr (hleY n)
  have hq (n : ℕ) : Measurable (q n) := (hqx n).prodMap (hqy n)
  have hcomap (n : ℕ) :
      MeasurableSpace.comap (q n) inferInstance = C n := by
    exact MeasurableSpace.comap_prodMap (qx n) (qy n)
  have h := tendsto_klDiv_map_of_comap_filtration ρ
    ((ρ.map Prod.fst).prod (ρ.map Prod.snd)) q
    (fun n ↦ by simpa only [← hcomap n, Prod.instMeasurableSpace] using hleC n)
    (by simpa only [C, ← hcomap, Prod.instMeasurableSpace] using hmonoC)
    (by simpa only [C, ← hcomap, Prod.instMeasurableSpace] using hgenC) hρ
  have hfst (n : ℕ) : (ρ.map (q n)).map Prod.fst =
      (ρ.map Prod.fst).map (qx n) := by
    rw [Measure.map_map measurable_fst (hq n), Measure.map_map (hqx n) measurable_fst]
    rfl
  have hsnd (n : ℕ) : (ρ.map (q n)).map Prod.snd =
      (ρ.map Prod.snd).map (qy n) := by
    rw [Measure.map_map measurable_snd (hq n), Measure.map_map (hqy n) measurable_snd]
    rfl
  have href (n : ℕ) :
      (((ρ.map Prod.fst).prod (ρ.map Prod.snd)).map (q n)) =
        ((ρ.map (q n)).map Prod.fst).prod ((ρ.map (q n)).map Prod.snd) := by
    rw [← Measure.map_prod_map (ρ.map Prod.fst) (ρ.map Prod.snd) (hqx n) (hqy n),
      hfst n, hsnd n]
  simpa only [GaussianZ.jointMutualInformation, href] using h

end

end GaussianZ.InformationApproximation

#print axioms GaussianZ.InformationApproximation.tendsto_jointMutualInformation_map_prodMap
