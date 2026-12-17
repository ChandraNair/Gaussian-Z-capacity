import GaussianZ.PhysicalCoding
import GaussianZ.OriginalInformation
import GaussianZ.ProductExperiment
import GaussianZ.BlockConcat

set_option maxHeartbeats 200000

/-!
# Concrete concatenation of physical Gaussian-Z code experiments

This file develops the raw objects for block time-sharing.  The code fields are
proved from product probability, not postulated.  In particular, conditional
Markov properties are derived from sender/noise independence, and information
finiteness is derived from AWGN second moments rather than from a new field.
-/

namespace GaussianZ.FiniteCode.TimeSharing

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.FiniteCode FiniteTwoUserBlockCode
open GaussianZ.RegularChannel GaussianZ.BlockGaussian GaussianZ.OriginalInformation

variable {n m : ℕ} (C : FiniteTwoUserBlockCode n) (D : FiniteTwoUserBlockCode m)

/-- Combine already extracted first-sender source pairs. -/
def combineSource₁ (q : (Fin C.M₁ × C.R₁) × (Fin D.M₁ × D.R₁)) :
    Fin (C.M₁ * D.M₁) × (C.R₁ × D.R₁) :=
  (finProdFinEquiv (m := C.M₁) (n := D.M₁) (q.1.1, q.2.1), (q.1.2, q.2.2))

/-- Combine already extracted second-sender source pairs. -/
def combineSource₂ (q : (Fin C.M₂ × C.R₂) × (Fin D.M₂ × D.R₂)) :
    Fin (C.M₂ * D.M₂) × (C.R₂ × D.R₂) :=
  (finProdFinEquiv (m := C.M₂) (n := D.M₂) (q.1.1, q.2.1), (q.1.2, q.2.2))

/-- First-sender message/private-randomness pair in the product experiment. -/
def concatSource₁ : C.Ω × D.Ω → Fin (C.M₁ * D.M₁) × (C.R₁ × D.R₁) := fun ω ↦
  combineSource₁ C D (C.source₁ ω.1, D.source₁ ω.2)

/-- Second-sender message/private-randomness pair in the product experiment. -/
def concatSource₂ : C.Ω × D.Ω → Fin (C.M₂ * D.M₂) × (C.R₂ × D.R₂) := fun ω ↦
  combineSource₂ C D (C.source₂ ω.1, D.source₂ ω.2)

/-- First encoder on the two segments. -/
def concatEncoder₁ : Fin (C.M₁ * D.M₁) × (C.R₁ × D.R₁) → Block (n + m) := fun q ↦
  blockConcat (C.encoder₁ (((finProdFinEquiv (m := C.M₁) (n := D.M₁)).symm q.1).1, q.2.1))
    (D.encoder₁ (((finProdFinEquiv (m := C.M₁) (n := D.M₁)).symm q.1).2, q.2.2))

/-- Second encoder on the two segments. -/
def concatEncoder₂ : Fin (C.M₂ * D.M₂) × (C.R₂ × D.R₂) → Block (n + m) := fun q ↦
  blockConcat (C.encoder₂ (((finProdFinEquiv (m := C.M₂) (n := D.M₂)).symm q.1).1, q.2.1))
    (D.encoder₂ (((finProdFinEquiv (m := C.M₂) (n := D.M₂)).symm q.1).2, q.2.2))

/-- First receiver output on the product experiment. -/
def concatY₁ : C.Ω × D.Ω → Block (n + m) := fun ω ↦
  blockConcat (C.Y₁ ω.1) (D.Y₁ ω.2)

/-- Second receiver output on the product experiment. -/
def concatY₂ : C.Ω × D.Ω → Block (n + m) := fun ω ↦
  blockConcat (C.Y₂ ω.1) (D.Y₂ ω.2)

/-- First own-output decoder on the two segments. -/
def concatDecoder₁ : Block (n + m) → Fin (C.M₁ * D.M₁) := fun y ↦
  finProdFinEquiv (m := C.M₁) (n := D.M₁) (C.decoder₁ (blockLeft y), D.decoder₁ (blockRight y))

/-- Second own-output decoder on the two segments. -/
def concatDecoder₂ : Block (n + m) → Fin (C.M₂ * D.M₂) := fun y ↦
  finProdFinEquiv (m := C.M₂) (n := D.M₂) (C.decoder₂ (blockLeft y), D.decoder₂ (blockRight y))

/-- First receiver's independent Gaussian noise on the two segments. -/
def concatZ₁ {a : ℝ} (P : GaussianZPhysicalCode C a) (Q : GaussianZPhysicalCode D a) :
    C.Ω × D.Ω → Block (n + m) := fun ω ↦ blockConcat (P.Z₁ ω.1) (Q.Z₁ ω.2)

/-- Second receiver's independent Gaussian noise on the two segments. -/
def concatZ₂ {a : ℝ} (P : GaussianZPhysicalCode C a) (Q : GaussianZPhysicalCode D a) :
    C.Ω × D.Ω → Block (n + m) := fun ω ↦ blockConcat (P.Z₂ ω.1) (Q.Z₂ ω.2)

@[simp] theorem concat_source₁_message (ω : C.Ω × D.Ω) :
    (concatSource₁ C D ω).1 = finProdFinEquiv (m := C.M₁) (n := D.M₁) (C.W₁ ω.1, D.W₁ ω.2) := rfl

@[simp] theorem concat_source₂_message (ω : C.Ω × D.Ω) :
    (concatSource₂ C D ω).1 = finProdFinEquiv (m := C.M₂) (n := D.M₂) (C.W₂ ω.1, D.W₂ ω.2) := rfl

@[simp] theorem concat_encoder₁_source (ω : C.Ω × D.Ω) :
    concatEncoder₁ C D (concatSource₁ C D ω) =
      blockConcat (C.X₁ ω.1) (D.X₁ ω.2) := by
  simp [concatEncoder₁, concatSource₁, combineSource₁, FiniteTwoUserBlockCode.X₁,
    FiniteTwoUserBlockCode.W₁]

@[simp] theorem concat_encoder₂_source (ω : C.Ω × D.Ω) :
    concatEncoder₂ C D (concatSource₂ C D ω) =
      blockConcat (C.X₂ ω.1) (D.X₂ ω.2) := by
  simp [concatEncoder₂, concatSource₂, combineSource₂, FiniteTwoUserBlockCode.X₂,
    FiniteTwoUserBlockCode.W₂]

theorem combineSource₁_measurable : Measurable (combineSource₁ C D) := by
  exact ((measurable_of_finite _).comp
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

theorem combineSource₂_measurable : Measurable (combineSource₂ C D) := by
  exact ((measurable_of_finite _).comp
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

theorem concatSource₁_measurable : Measurable (concatSource₁ C D) := by
  exact (combineSource₁_measurable C D).comp
    ((C.source₁_measurable.comp measurable_fst).prodMk
      (D.source₁_measurable.comp measurable_snd))

theorem concatSource₂_measurable : Measurable (concatSource₂ C D) := by
  exact (combineSource₂_measurable C D).comp
    ((C.source₂_measurable.comp measurable_fst).prodMk
      (D.source₂_measurable.comp measurable_snd))

theorem concatEncoder₁_measurable : Measurable (concatEncoder₁ C D) := by
  let q : Fin (C.M₁ * D.M₁) × (C.R₁ × D.R₁) → Fin C.M₁ × Fin D.M₁ :=
    fun q ↦ (finProdFinEquiv (m := C.M₁) (n := D.M₁)).symm q.1
  have hq : Measurable q := (measurable_of_finite _).comp measurable_fst
  change Measurable (fun r ↦ EuclideanSpace.finAddEquivProd.symm
    (C.encoder₁ ((q r).1, r.2.1), D.encoder₁ ((q r).2, r.2.2)))
  exact EuclideanSpace.finAddEquivProd.symm.continuous.measurable.comp
    ((C.encoder₁_measurable.comp
      ((measurable_fst.comp hq).prodMk (measurable_fst.comp measurable_snd))).prodMk
      (D.encoder₁_measurable.comp
        ((measurable_snd.comp hq).prodMk (measurable_snd.comp measurable_snd))))

theorem concatEncoder₂_measurable : Measurable (concatEncoder₂ C D) := by
  let q : Fin (C.M₂ * D.M₂) × (C.R₂ × D.R₂) → Fin C.M₂ × Fin D.M₂ :=
    fun q ↦ (finProdFinEquiv (m := C.M₂) (n := D.M₂)).symm q.1
  have hq : Measurable q := (measurable_of_finite _).comp measurable_fst
  change Measurable (fun r ↦ EuclideanSpace.finAddEquivProd.symm
    (C.encoder₂ ((q r).1, r.2.1), D.encoder₂ ((q r).2, r.2.2)))
  exact EuclideanSpace.finAddEquivProd.symm.continuous.measurable.comp
    ((C.encoder₂_measurable.comp
      ((measurable_fst.comp hq).prodMk (measurable_fst.comp measurable_snd))).prodMk
      (D.encoder₂_measurable.comp
        ((measurable_snd.comp hq).prodMk (measurable_snd.comp measurable_snd))))

theorem concatY₁_measurable : Measurable (concatY₁ C D) := by
  exact measurable_blockConcat_comp _ _ (C.Y₁_measurable.comp measurable_fst)
    (D.Y₁_measurable.comp measurable_snd)

theorem concatY₂_measurable : Measurable (concatY₂ C D) := by
  exact measurable_blockConcat_comp _ _ (C.Y₂_measurable.comp measurable_fst)
    (D.Y₂_measurable.comp measurable_snd)

theorem concatDecoder₁_measurable : Measurable (concatDecoder₁ C D) := by
  exact (measurable_of_finite (finProdFinEquiv (m := C.M₁) (n := D.M₁))).comp
    ((C.decoder₁_measurable.comp measurable_blockLeft).prodMk
      (D.decoder₁_measurable.comp measurable_blockRight))

theorem concatDecoder₂_measurable : Measurable (concatDecoder₂ C D) := by
  exact (measurable_of_finite (finProdFinEquiv (m := C.M₂) (n := D.M₂))).comp
    ((C.decoder₂_measurable.comp measurable_blockLeft).prodMk
      (D.decoder₂_measurable.comp measurable_blockRight))

theorem concatZ₁_measurable {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) : Measurable (concatZ₁ C D P Q) := by
  exact measurable_blockConcat_comp _ _ (P.Z₁_measurable.comp measurable_fst)
    (Q.Z₁_measurable.comp measurable_snd)

theorem concatZ₂_measurable {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) : Measurable (concatZ₂ C D P Q) := by
  exact measurable_blockConcat_comp _ _ (P.Z₂_measurable.comp measurable_fst)
    (Q.Z₂_measurable.comp measurable_snd)

/-- Combined first messages are uniform on the product finite alphabet. -/
theorem map_concat_message₁ :
    (C.law.prod D.law).map (fun ω ↦ (concatSource₁ C D ω).1) =
      uniformMessageLaw (C.M₁ * D.M₁) := by
  let U : C.Ω × D.Ω → Fin C.M₁ × Fin D.M₁ := fun ω ↦ (C.W₁ ω.1, D.W₁ ω.2)
  have hU : Measurable U := C.W₁_measurable.comp measurable_fst |>.prodMk
    (D.W₁_measurable.comp measurable_snd)
  have hmap : (C.law.prod D.law).map U = (C.law.map C.W₁).prod (D.law.map D.W₁) := by
    change (C.law.prod D.law).map (Prod.map C.W₁ D.W₁) = _
    exact (Measure.map_prod_map C.law D.law C.W₁_measurable D.W₁_measurable).symm
  have hCu : C.law.map C.W₁ = uniformMessageLaw C.M₁ := C.uniform₁
  have hDu : D.law.map D.W₁ = uniformMessageLaw D.M₁ := D.uniform₁
  calc
    (C.law.prod D.law).map (fun ω ↦ (concatSource₁ C D ω).1) =
        ((C.law.prod D.law).map U).map (finProdFinEquiv (m := C.M₁) (n := D.M₁)) := by
      rw [Measure.map_map (measurable_of_finite _) hU]
      rfl
    _ = ((C.law.map C.W₁).prod (D.law.map D.W₁)).map (finProdFinEquiv (m := C.M₁) (n := D.M₁)) := by rw [hmap]
    _ = ((uniformMessageLaw C.M₁).prod (uniformMessageLaw D.M₁)).map (finProdFinEquiv (m := C.M₁) (n := D.M₁)) := by
      rw [hCu, hDu]
    _ = uniformMessageLaw (C.M₁ * D.M₁) := map_finProdFinEquiv_uniformMessageLaw

/-- Combined second messages are uniform on the product finite alphabet. -/
theorem map_concat_message₂ :
    (C.law.prod D.law).map (fun ω ↦ (concatSource₂ C D ω).1) =
      uniformMessageLaw (C.M₂ * D.M₂) := by
  let U : C.Ω × D.Ω → Fin C.M₂ × Fin D.M₂ := fun ω ↦ (C.W₂ ω.1, D.W₂ ω.2)
  have hU : Measurable U := C.W₂_measurable.comp measurable_fst |>.prodMk
    (D.W₂_measurable.comp measurable_snd)
  have hmap : (C.law.prod D.law).map U = (C.law.map C.W₂).prod (D.law.map D.W₂) := by
    change (C.law.prod D.law).map (Prod.map C.W₂ D.W₂) = _
    exact (Measure.map_prod_map C.law D.law C.W₂_measurable D.W₂_measurable).symm
  have hCu : C.law.map C.W₂ = uniformMessageLaw C.M₂ := C.uniform₂
  have hDu : D.law.map D.W₂ = uniformMessageLaw D.M₂ := D.uniform₂
  calc
    (C.law.prod D.law).map (fun ω ↦ (concatSource₂ C D ω).1) =
        ((C.law.prod D.law).map U).map (finProdFinEquiv (m := C.M₂) (n := D.M₂)) := by
      rw [Measure.map_map (measurable_of_finite _) hU]
      rfl
    _ = ((C.law.map C.W₂).prod (D.law.map D.W₂)).map (finProdFinEquiv (m := C.M₂) (n := D.M₂)) := by rw [hmap]
    _ = ((uniformMessageLaw C.M₂).prod (uniformMessageLaw D.M₂)).map (finProdFinEquiv (m := C.M₂) (n := D.M₂)) := by
      rw [hCu, hDu]
    _ = uniformMessageLaw (C.M₂ * D.M₂) := map_finProdFinEquiv_uniformMessageLaw

/-- The concatenated sender sources are independent. -/
theorem indep_concat_sources : IndepFun (concatSource₁ C D) (concatSource₂ C D)
    (C.law.prod D.law) := by
  have h := indepFun_prod_experiment C.law D.law C.source₁ C.source₂ D.source₁ D.source₂
    C.source₁_measurable C.source₂_measurable D.source₁_measurable D.source₂_measurable
    C.independent_senders D.independent_senders
  exact h.comp (combineSource₁_measurable C D) (combineSource₂_measurable C D)

/-- Map both observable pairs supplied by product-experiment independence. -/
theorem indepFun_prod_experiment_comp
    {Ω₁ Ω₂ A B C' D' E F : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C'] [MeasurableSpace D'] [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Ω₁ → A) (g : Ω₁ → C') (f' : Ω₂ → B) (g' : Ω₂ → D')
    (hf : Measurable f) (hg : Measurable g) (hf' : Measurable f') (hg' : Measurable g')
    (hfg : IndepFun f g μ) (hfg' : IndepFun f' g' ν)
    (φ : A × B → E) (ψ : C' × D' → F) (hφ : Measurable φ) (hψ : Measurable ψ) :
    IndepFun (fun ω ↦ φ (f ω.1, f' ω.2)) (fun ω ↦ ψ (g ω.1, g' ω.2)) (μ.prod ν) := by
  exact (indepFun_prod_experiment μ ν f g f' g' hf hg hf' hg' hfg hfg').comp hφ hψ

/-- Independence of two pairs of block-valued observables after exact
Euclidean concatenation. -/
theorem indepFun_blockConcat_experiment {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Ω₁ → Block n) (g : Ω₁ → Block n) (f' : Ω₂ → Block m) (g' : Ω₂ → Block m)
    (hf : Measurable f) (hg : Measurable g) (hf' : Measurable f') (hg' : Measurable g')
    (hfg : IndepFun f g μ) (hfg' : IndepFun f' g' ν) :
    IndepFun (fun ω ↦ blockConcat (f ω.1) (f' ω.2))
      (fun ω ↦ blockConcat (g ω.1) (g' ω.2)) (μ.prod ν) := by
  have hc : Measurable (fun p : Block n × Block m ↦ blockConcat p.1 p.2) := by
    change Measurable (fun p : Block n × Block m ↦ EuclideanSpace.finAddEquivProd.symm p)
    exact EuclideanSpace.finAddEquivProd.symm.continuous.measurable
  exact indepFun_prod_experiment_comp μ ν f g f' g' hf hg hf' hg' hfg hfg'
    (fun p : Block n × Block m ↦ blockConcat p.1 p.2)
    (fun p : Block n × Block m ↦ blockConcat p.1 p.2) hc hc

/-- The two concatenated receiver noises are independent. -/
theorem indep_concat_noises {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) : IndepFun (concatZ₁ C D P Q) (concatZ₂ C D P Q)
      (C.law.prod D.law) := by
  exact indepFun_blockConcat_experiment C.law D.law P.Z₁ P.Z₂ Q.Z₁ Q.Z₂
    P.Z₁_measurable P.Z₂_measurable Q.Z₁_measurable Q.Z₂_measurable
    P.independent_noises Q.independent_noises

/-- The concatenated sender sources are independent of the pair of receiver
noises. -/
theorem indep_concat_sources_noises {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) :
    IndepFun (fun ω ↦ (concatSource₁ C D ω, concatSource₂ C D ω))
      (fun ω ↦ (concatZ₁ C D P Q ω, concatZ₂ C D P Q ω)) (C.law.prod D.law) := by
  let φ : ((Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂)) ×
      ((Fin D.M₁ × D.R₁) × (Fin D.M₂ × D.R₂)) →
      (Fin (C.M₁ * D.M₁) × (C.R₁ × D.R₁)) ×
        (Fin (C.M₂ * D.M₂) × (C.R₂ × D.R₂)) := fun q ↦
    (combineSource₁ C D (q.1.1, q.2.1), combineSource₂ C D (q.1.2, q.2.2))
  let ψ : (Block n × Block n) × (Block m × Block m) →
      Block (n + m) × Block (n + m) := fun q ↦
    (blockConcat q.1.1 q.2.1, blockConcat q.1.2 q.2.2)
  have hsel₁ : Measurable (fun q :
      ((Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂)) ×
        ((Fin D.M₁ × D.R₁) × (Fin D.M₂ × D.R₂)) ↦ (q.1.1, q.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have hsel₂ : Measurable (fun q :
      ((Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂)) ×
        ((Fin D.M₁ × D.R₁) × (Fin D.M₂ × D.R₂)) ↦ (q.1.2, q.2.2)) :=
    (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have hφ : Measurable φ := by
    exact ((combineSource₁_measurable C D).comp hsel₁).prodMk
      ((combineSource₂_measurable C D).comp hsel₂)
  have hψ : Measurable ψ := by
    exact (measurable_blockConcat_comp _ _ (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).prodMk
      (measurable_blockConcat_comp _ _ (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd))
  exact indepFun_prod_experiment_comp C.law D.law
    (fun c ↦ (C.source₁ c, C.source₂ c)) (fun c ↦ (P.Z₁ c, P.Z₂ c))
    (fun d ↦ (D.source₁ d, D.source₂ d)) (fun d ↦ (Q.Z₁ d, Q.Z₂ d))
    (C.source₁_measurable.prodMk C.source₂_measurable)
    (P.Z₁_measurable.prodMk P.Z₂_measurable)
    (D.source₁_measurable.prodMk D.source₂_measurable)
    (Q.Z₁_measurable.prodMk Q.Z₂_measurable)
    P.independent_senders_noises Q.independent_senders_noises φ ψ hφ hψ

/-- Concatenated first-codeword second moments are integrable. -/
theorem integrable_concat_X₁ : Integrable
    (fun ω ↦ ‖concatEncoder₁ C D (concatSource₁ C D ω)‖ ^ 2) (C.law.prod D.law) := by
  have hfun : (fun ω ↦ ‖concatEncoder₁ C D (concatSource₁ C D ω)‖ ^ 2) =
      (fun ω ↦ ‖C.X₁ ω.1‖ ^ 2) + (fun ω ↦ ‖D.X₁ ω.2‖ ^ 2) := by
    funext ω
    simp only [concat_encoder₁_source, Pi.add_apply]
    exact blockConcat_norm_sq _ _
  rw [hfun]
  exact (C.integrable_X₁.comp_fst D.law).add (D.integrable_X₁.comp_snd C.law)

/-- Concatenated second-codeword second moments are integrable. -/
theorem integrable_concat_X₂ : Integrable
    (fun ω ↦ ‖concatEncoder₂ C D (concatSource₂ C D ω)‖ ^ 2) (C.law.prod D.law) := by
  have hfun : (fun ω ↦ ‖concatEncoder₂ C D (concatSource₂ C D ω)‖ ^ 2) =
      (fun ω ↦ ‖C.X₂ ω.1‖ ^ 2) + (fun ω ↦ ‖D.X₂ ω.2‖ ^ 2) := by
    funext ω
    simp only [concat_encoder₂_source, Pi.add_apply]
    exact blockConcat_norm_sq _ _
  rw [hfun]
  exact (C.integrable_X₂.comp_fst D.law).add (D.integrable_X₂.comp_snd C.law)


/-- Independence of one component's first codeword and receiver noise follows
from its raw sender/noise independence. -/
theorem indep_component_X₁_Z₁ {a : ℝ} (P : GaussianZPhysicalCode C a) :
    IndepFun C.X₁ P.Z₁ C.law := by
  have hpair : IndepFun (fun ω ↦ (C.source₁ ω, C.source₂ ω)) P.Z₁ C.law := by
    simpa only [Function.comp_def, id_eq] using
      P.independent_senders_noises.comp measurable_id measurable_fst
  have hφ : Measurable (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦
      C.encoder₁ q.1) := C.encoder₁_measurable.comp measurable_fst
  change IndepFun (fun ω ↦ C.encoder₁ (C.source₁ ω)) P.Z₁ C.law
  simpa only [Function.comp_def, id_eq] using hpair.comp hφ measurable_id

/-- Independence of one component's second codeword and receiver noise. -/
theorem indep_component_X₂_Z₂ {a : ℝ} (P : GaussianZPhysicalCode C a) :
    IndepFun C.X₂ P.Z₂ C.law := by
  have hpair : IndepFun (fun ω ↦ (C.source₁ ω, C.source₂ ω)) P.Z₂ C.law := by
    simpa only [Function.comp_def, id_eq] using
      P.independent_senders_noises.comp measurable_id measurable_snd
  have hφ : Measurable (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦
      C.encoder₂ q.2) := C.encoder₂_measurable.comp measurable_snd
  change IndepFun (fun ω ↦ C.encoder₂ (C.source₂ ω)) P.Z₂ C.law
  simpa only [Function.comp_def, id_eq] using hpair.comp hφ measurable_id

/-- The joint pair of component codewords is independent of receiver-two
noise. -/
theorem indep_component_codewords_Z₂ {a : ℝ} (P : GaussianZPhysicalCode C a) :
    IndepFun (fun ω ↦ (C.X₁ ω, C.X₂ ω)) P.Z₂ C.law := by
  have hpair : IndepFun (fun ω ↦ (C.source₁ ω, C.source₂ ω)) P.Z₂ C.law := by
    simpa only [Function.comp_def, id_eq] using
      P.independent_senders_noises.comp measurable_id measurable_snd
  have hφ : Measurable (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦
      (C.encoder₁ q.1, C.encoder₂ q.2)) :=
    (C.encoder₁_measurable.comp measurable_fst).prodMk
      (C.encoder₂_measurable.comp measurable_snd)
  change IndepFun (fun ω ↦ (C.encoder₁ (C.source₁ ω), C.encoder₂ (C.source₂ ω)))
    P.Z₂ C.law
  simpa only [Function.comp_def, id_eq] using hpair.comp hφ measurable_id

/-- First concatenated codeword and noise are independent. -/
theorem indep_concat_X₁_Z₁ {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) :
    IndepFun (fun ω ↦ concatEncoder₁ C D (concatSource₁ C D ω)) (concatZ₁ C D P Q)
      (C.law.prod D.law) := by
  have h := indepFun_blockConcat_experiment C.law D.law C.X₁ P.Z₁ D.X₁ Q.Z₁
    C.X₁_measurable P.Z₁_measurable D.X₁_measurable Q.Z₁_measurable
    (indep_component_X₁_Z₁ C P) (indep_component_X₁_Z₁ D Q)
  exact h.congr (ae_of_all _ fun ω ↦ (concat_encoder₁_source C D ω).symm)
    (ae_of_all _ fun _ ↦ rfl)

/-- The pair of concatenated codewords is independent of receiver-two noise. -/
theorem indep_concat_codewords_Z₂ {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) :
    IndepFun (fun ω ↦ (concatEncoder₁ C D (concatSource₁ C D ω),
      concatEncoder₂ C D (concatSource₂ C D ω))) (concatZ₂ C D P Q)
      (C.law.prod D.law) := by
  let φ : (Block n × Block n) × (Block m × Block m) →
      Block (n + m) × Block (n + m) := fun q ↦
    (blockConcat q.1.1 q.2.1, blockConcat q.1.2 q.2.2)
  have hφ : Measurable φ := by
    exact (measurable_blockConcat_comp _ _ (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).prodMk
      (measurable_blockConcat_comp _ _ (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd))
  let ψ : Block n × Block m → Block (n + m) := fun q ↦ blockConcat q.1 q.2
  have hψ : Measurable ψ := measurable_blockConcat_comp _ _ measurable_fst measurable_snd
  have h := indepFun_prod_experiment_comp C.law D.law
    (fun c ↦ (C.X₁ c, C.X₂ c)) P.Z₂ (fun d ↦ (D.X₁ d, D.X₂ d)) Q.Z₂
    (C.X₁_measurable.prodMk C.X₂_measurable) P.Z₂_measurable
    (D.X₁_measurable.prodMk D.X₂_measurable) Q.Z₂_measurable
    (indep_component_codewords_Z₂ C P) (indep_component_codewords_Z₂ D Q)
    φ ψ hφ hψ
  exact h.congr (ae_of_all _ fun ω ↦ by
      simp only [φ, concat_encoder₁_source, concat_encoder₂_source])
    (ae_of_all _ fun _ ↦ rfl)

/-- Concatenated receiver-one noise has exactly the summed-block standard
Gaussian law. -/
theorem map_concatZ₁ {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) :
    (C.law.prod D.law).map (concatZ₁ C D P Q) = stdGaussian (Block (n + m)) := by
  let U : C.Ω × D.Ω → Block n × Block m := fun ω ↦ (P.Z₁ ω.1, Q.Z₁ ω.2)
  have hU : Measurable U := P.Z₁_measurable.comp measurable_fst |>.prodMk
    (Q.Z₁_measurable.comp measurable_snd)
  have hmap : (C.law.prod D.law).map U = (C.law.map P.Z₁).prod (D.law.map Q.Z₁) := by
    change (C.law.prod D.law).map (Prod.map P.Z₁ Q.Z₁) = _
    exact (Measure.map_prod_map C.law D.law P.Z₁_measurable Q.Z₁_measurable).symm
  have hc : Measurable (fun p : Block n × Block m ↦ blockConcat p.1 p.2) := by
    change Measurable (fun p : Block n × Block m ↦ EuclideanSpace.finAddEquivProd.symm p)
    exact EuclideanSpace.finAddEquivProd.symm.continuous.measurable
  calc
    (C.law.prod D.law).map (concatZ₁ C D P Q) =
        ((C.law.prod D.law).map U).map (fun p ↦ blockConcat p.1 p.2) := by
      rw [Measure.map_map hc hU]
      rfl
    _ = ((C.law.map P.Z₁).prod (D.law.map Q.Z₁)).map
        (fun p ↦ blockConcat p.1 p.2) := by rw [hmap]
    _ = ((stdGaussian (Block n)).prod (stdGaussian (Block m))).map
        (fun p ↦ blockConcat p.1 p.2) := by rw [P.noise₁_law, Q.noise₁_law]
    _ = stdGaussian (Block (n + m)) := map_blockConcat_prod_stdGaussian

/-- The corresponding receiver-two Gaussian law. -/
theorem map_concatZ₂ {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) :
    (C.law.prod D.law).map (concatZ₂ C D P Q) = stdGaussian (Block (n + m)) := by
  let U : C.Ω × D.Ω → Block n × Block m := fun ω ↦ (P.Z₂ ω.1, Q.Z₂ ω.2)
  have hU : Measurable U := P.Z₂_measurable.comp measurable_fst |>.prodMk
    (Q.Z₂_measurable.comp measurable_snd)
  have hmap : (C.law.prod D.law).map U = (C.law.map P.Z₂).prod (D.law.map Q.Z₂) := by
    change (C.law.prod D.law).map (Prod.map P.Z₂ Q.Z₂) = _
    exact (Measure.map_prod_map C.law D.law P.Z₂_measurable Q.Z₂_measurable).symm
  have hc : Measurable (fun p : Block n × Block m ↦ blockConcat p.1 p.2) := by
    change Measurable (fun p : Block n × Block m ↦ EuclideanSpace.finAddEquivProd.symm p)
    exact EuclideanSpace.finAddEquivProd.symm.continuous.measurable
  calc
    (C.law.prod D.law).map (concatZ₂ C D P Q) =
        ((C.law.prod D.law).map U).map (fun p ↦ blockConcat p.1 p.2) := by
      rw [Measure.map_map hc hU]
      rfl
    _ = ((C.law.map P.Z₂).prod (D.law.map Q.Z₂)).map
        (fun p ↦ blockConcat p.1 p.2) := by rw [hmap]
    _ = ((stdGaussian (Block n)).prod (stdGaussian (Block m))).map
        (fun p ↦ blockConcat p.1 p.2) := by rw [P.noise₂_law, Q.noise₂_law]
    _ = stdGaussian (Block (n + m)) := map_blockConcat_prod_stdGaussian

/-- Receiver-one channel equation on the concatenated block. -/
theorem concat_channel₁ {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) :
    concatY₁ C D =ᵐ[C.law.prod D.law] fun ω ↦
      concatEncoder₁ C D (concatSource₁ C D ω) + concatZ₁ C D P Q ω := by
  have hX : Measurable (fun ω ↦ concatEncoder₁ C D (concatSource₁ C D ω)) :=
    (concatEncoder₁_measurable C D).comp (concatSource₁_measurable C D)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (concatY₁_measurable C D)
    (hX.add (concatZ₁_measurable C D P Q)))).2
  filter_upwards [P.channel₁] with c hc
  filter_upwards [Q.channel₁] with d hd
  simp only [concatY₁, concat_encoder₁_source, concatZ₁]
  rw [hc, hd, blockConcat_add]
  simp only [Pi.add_apply, concatZ₁]

/-- The full Gaussian-Z receiver-two channel equation on the concatenated
block, with the same interference coefficient on both segments. -/
theorem concat_channel₂ {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) :
    concatY₂ C D =ᵐ[C.law.prod D.law] fun ω ↦ a •
      concatEncoder₁ C D (concatSource₁ C D ω) +
      concatEncoder₂ C D (concatSource₂ C D ω) + concatZ₂ C D P Q ω := by
  have hX₁ : Measurable (fun ω ↦ concatEncoder₁ C D (concatSource₁ C D ω)) :=
    (concatEncoder₁_measurable C D).comp (concatSource₁_measurable C D)
  have hX₂ : Measurable (fun ω ↦ concatEncoder₂ C D (concatSource₂ C D ω)) :=
    (concatEncoder₂_measurable C D).comp (concatSource₂_measurable C D)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (concatY₂_measurable C D)
    ((((measurable_const_smul a).comp hX₁).add hX₂).add
      (concatZ₂_measurable C D P Q)))).2
  filter_upwards [P.channel₂] with c hc
  filter_upwards [Q.channel₂] with d hd
  simp only [concatY₂, concat_encoder₁_source, concat_encoder₂_source, concatZ₂]
  rw [hc, hd]
  simp only [blockConcat_add, blockConcat_smul]
  simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, concatZ₂]

/-- Original receiver-one information is finite from raw power and Gaussian
noise, not from either old `information₁_finite` field. -/
theorem concat_information₁_ne_top {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) :
    mutualInformation (C.law.prod D.law)
      (fun ω ↦ concatEncoder₁ C D (concatSource₁ C D ω)) (concatY₁ C D) ≠ ∞ := by
  exact rawAWGN_mi_ne_top_of_add_ae (C.law.prod D.law)
    (fun ω ↦ concatEncoder₁ C D (concatSource₁ C D ω)) (concatZ₁ C D P Q)
    (concatY₁ C D)
    ((concatEncoder₁_measurable C D).comp (concatSource₁_measurable C D))
    (concatZ₁_measurable C D P Q) (concatY₁_measurable C D)
    (indep_concat_X₁_Z₁ C D P Q) (map_concatZ₁ C D P Q)
    (concat_channel₁ C D P Q) ((integrable_concat_X₁ C D).div_const 2)

/-- Original receiver-two information is finite from raw sender/noise
independence and the two raw second moments, not from either old
`information₂_finite` field. -/
theorem concat_information₂_ne_top {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) :
    mutualInformation (C.law.prod D.law)
      (fun ω ↦ concatEncoder₂ C D (concatSource₂ C D ω)) (concatY₂ C D) ≠ ∞ := by
  exact originalInformation₂_ne_top_of_raw (C.law.prod D.law) a
    (fun ω ↦ concatEncoder₁ C D (concatSource₁ C D ω))
    (fun ω ↦ concatEncoder₂ C D (concatSource₂ C D ω)) (concatZ₂ C D P Q)
    (concatY₂ C D)
    ((concatEncoder₁_measurable C D).comp (concatSource₁_measurable C D))
    ((concatEncoder₂_measurable C D).comp (concatSource₂_measurable C D))
    (concatZ₂_measurable C D P Q) (concatY₂_measurable C D)
    (indep_concat_codewords_Z₂ C D P Q) (map_concatZ₂ C D P Q)
    (concat_channel₂ C D P Q) (integrable_concat_X₁ C D) (integrable_concat_X₂ C D)


/-- Receiver-one `(message,codeword)` is independent of its concatenated
Gaussian noise. -/
theorem indep_concat_message_codeword₁_Z₁ {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) :
    IndepFun (fun ω ↦ ((concatSource₁ C D ω).1,
      concatEncoder₁ C D (concatSource₁ C D ω))) (concatZ₁ C D P Q)
      (C.law.prod D.law) := by
  have h := indep_concat_sources_noises C D P Q
  have hφ : Measurable (fun q :
      (Fin (C.M₁ * D.M₁) × (C.R₁ × D.R₁)) ×
        (Fin (C.M₂ * D.M₂) × (C.R₂ × D.R₂)) ↦
        (q.1.1, concatEncoder₁ C D q.1)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((concatEncoder₁_measurable C D).comp measurable_fst)
  simpa only [Function.comp_def, id_eq] using h.comp hφ
    (measurable_fst : Measurable (Prod.fst : Block (n + m) × Block (n + m) → Block (n + m)))

/-- Receiver-two `(message,codeword)` is independent of the joint interfering
codeword and fresh Gaussian noise needed by the original (unsubtracted)
channel. -/
theorem indep_concat_message_codeword₂_aux {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) :
    IndepFun (fun ω ↦ ((concatSource₂ C D ω).1,
      concatEncoder₂ C D (concatSource₂ C D ω)))
      (fun ω ↦ (concatEncoder₁ C D (concatSource₁ C D ω), concatZ₂ C D P Q ω))
      (C.law.prod D.law) := by
  have hpair : IndepFun (fun ω ↦ (concatSource₁ C D ω, concatSource₂ C D ω))
      (concatZ₂ C D P Q) (C.law.prod D.law) := by
    simpa only [Function.comp_def, id_eq] using
      (indep_concat_sources_noises C D P Q).comp measurable_id measurable_snd
  have hBAC : IndepFun (concatSource₂ C D)
      (fun ω ↦ (concatSource₁ C D ω, concatZ₂ C D P Q ω)) (C.law.prod D.law) :=
    indepFun_snd_prodMk_of_indepFun (C.law.prod D.law) (concatSource₁ C D)
      (concatSource₂ C D) (concatZ₂ C D P Q)
      (concatSource₁_measurable C D) (concatSource₂_measurable C D)
      (concatZ₂_measurable C D P Q) (indep_concat_sources C D) hpair
  have hφ : Measurable (fun q : Fin (C.M₂ * D.M₂) × (C.R₂ × D.R₂) ↦
        (q.1, concatEncoder₂ C D q)) :=
    measurable_fst.prodMk (concatEncoder₂_measurable C D)
  have hψ : Measurable (fun q :
      (Fin (C.M₁ * D.M₁) × (C.R₁ × D.R₁)) × Block (n + m) ↦
        (concatEncoder₁ C D q.1, q.2)) :=
    ((concatEncoder₁_measurable C D).comp measurable_fst).prodMk measurable_snd
  simpa only [Function.comp_def] using hBAC.comp hφ hψ

/-- Concatenated receiver one satisfies the actual message/codeword/output
Markov field, derived from raw independence. -/
theorem concat_markov₁ {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) :
    (fun ω ↦ (concatSource₁ C D ω).1) ⟂ᵢ[
      (fun ω ↦ concatEncoder₁ C D (concatSource₁ C D ω)),
      ((concatEncoder₁_measurable C D).comp (concatSource₁_measurable C D));
      C.law.prod D.law] concatY₁ C D := by
  let u : C.Ω × D.Ω → Fin (C.M₁ * D.M₁) × Block (n + m) := fun ω ↦
    ((concatSource₁ C D ω).1, concatEncoder₁ C D (concatSource₁ C D ω))
  have hX : Measurable (fun ω ↦ concatEncoder₁ C D (concatSource₁ C D ω)) :=
    (concatEncoder₁_measurable C D).comp (concatSource₁_measurable C D)
  have hW : Measurable (fun ω ↦ (concatSource₁ C D ω).1) :=
    measurable_fst.comp (concatSource₁_measurable C D)
  have hu : Measurable u := hW.prodMk hX
  have hm := condIndepFun_of_indepFun_sender_noise (C.law.prod D.law) u
    Prod.snd Prod.fst (concatZ₁ C D P Q)
    (fun p : Block (n + m) × Block (n + m) ↦ p.1 + p.2)
    hu measurable_snd measurable_fst (concatZ₁_measurable C D P Q) measurable_add
    (indep_concat_message_codeword₁_Z₁ C D P Q)
  have hm' : (fun ω ↦ (concatSource₁ C D ω).1) ⟂ᵢ[
      (fun ω ↦ concatEncoder₁ C D (concatSource₁ C D ω)), hX; C.law.prod D.law]
      (fun ω ↦ concatEncoder₁ C D (concatSource₁ C D ω) + concatZ₁ C D P Q ω) := by
    simpa only [u, Function.comp_def] using hm
  exact CondIndepFun.congr_right_of_ae
    (hX := hX) (hW := hW) (hY := hX.add (concatZ₁_measurable C D P Q))
    (hY' := concatY₁_measurable C D) hm' (concat_channel₁ C D P Q).symm

/-- Concatenated receiver two satisfies the actual original-output Markov
field, with no genie transformation. -/
theorem concat_markov₂ {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) :
    (fun ω ↦ (concatSource₂ C D ω).1) ⟂ᵢ[
      (fun ω ↦ concatEncoder₂ C D (concatSource₂ C D ω)),
      ((concatEncoder₂_measurable C D).comp (concatSource₂_measurable C D));
      C.law.prod D.law] concatY₂ C D := by
  let u : C.Ω × D.Ω → Fin (C.M₂ * D.M₂) × Block (n + m) := fun ω ↦
    ((concatSource₂ C D ω).1, concatEncoder₂ C D (concatSource₂ C D ω))
  let z : C.Ω × D.Ω → Block (n + m) × Block (n + m) := fun ω ↦
    (concatEncoder₁ C D (concatSource₁ C D ω), concatZ₂ C D P Q ω)
  have hX₁ : Measurable (fun ω ↦ concatEncoder₁ C D (concatSource₁ C D ω)) :=
    (concatEncoder₁_measurable C D).comp (concatSource₁_measurable C D)
  have hX₂ : Measurable (fun ω ↦ concatEncoder₂ C D (concatSource₂ C D ω)) :=
    (concatEncoder₂_measurable C D).comp (concatSource₂_measurable C D)
  have hW : Measurable (fun ω ↦ (concatSource₂ C D ω).1) :=
    measurable_fst.comp (concatSource₂_measurable C D)
  have hu : Measurable u := hW.prodMk hX₂
  have hz : Measurable z := hX₁.prodMk (concatZ₂_measurable C D P Q)
  have hm := condIndepFun_of_indepFun_sender_noise (C.law.prod D.law) u
    Prod.snd Prod.fst z
    (fun p : Block (n + m) × (Block (n + m) × Block (n + m)) ↦
      a • p.2.1 + p.1 + p.2.2)
    hu measurable_snd measurable_fst hz (by fun_prop)
    (indep_concat_message_codeword₂_aux C D P Q)
  have hm' : (fun ω ↦ (concatSource₂ C D ω).1) ⟂ᵢ[
      (fun ω ↦ concatEncoder₂ C D (concatSource₂ C D ω)), hX₂; C.law.prod D.law]
      (fun ω ↦ a • concatEncoder₁ C D (concatSource₁ C D ω) +
        concatEncoder₂ C D (concatSource₂ C D ω) + concatZ₂ C D P Q ω) := by
    simpa only [u, z, Function.comp_def] using hm
  exact CondIndepFun.congr_right_of_ae
    (hX := hX₂) (hW := hW)
    (hY := (((measurable_const_smul a).comp hX₁).add hX₂).add
      (concatZ₂_measurable C D P Q))
    (hY' := concatY₂_measurable C D) hm' (concat_channel₂ C D P Q).symm


/-- The exact finite two-user block code obtained by independently running two
physical codes on consecutive segments. -/
def concatCode {a : ℝ} (P : GaussianZPhysicalCode C a) (Q : GaussianZPhysicalCode D a) :
    FiniteTwoUserBlockCode (n + m) where
  M₁ := C.M₁ * D.M₁
  M₂ := C.M₂ * D.M₂
  Ω := C.Ω × D.Ω
  law := C.law.prod D.law
  R₁ := C.R₁ × D.R₁
  R₂ := C.R₂ × D.R₂
  source₁ := concatSource₁ C D
  source₂ := concatSource₂ C D
  source₁_measurable := concatSource₁_measurable C D
  source₂_measurable := concatSource₂_measurable C D
  encoder₁ := concatEncoder₁ C D
  encoder₂ := concatEncoder₂ C D
  encoder₁_measurable := concatEncoder₁_measurable C D
  encoder₂_measurable := concatEncoder₂_measurable C D
  Y₁ := concatY₁ C D
  Y₂ := concatY₂ C D
  Y₁_measurable := concatY₁_measurable C D
  Y₂_measurable := concatY₂_measurable C D
  decoder₁ := concatDecoder₁ C D
  decoder₂ := concatDecoder₂ C D
  decoder₁_measurable := concatDecoder₁_measurable C D
  decoder₂_measurable := concatDecoder₂_measurable C D
  uniform₁ := map_concat_message₁ C D
  uniform₂ := map_concat_message₂ C D
  independent_senders := indep_concat_sources C D
  integrable_X₁ := integrable_concat_X₁ C D
  integrable_X₂ := integrable_concat_X₂ C D
  markov₁ := concat_markov₁ C D P Q
  markov₂ := concat_markov₂ C D P Q
  information₁_finite := concat_information₁_ne_top C D P Q
  information₂_finite := concat_information₂_ne_top C D P Q

/-- The same product noises and raw independence realize `concatCode` on the
traditional Gaussian-Z channel. -/
def concatPhysicalCode {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) : GaussianZPhysicalCode (concatCode C D P Q) a where
  Z₁ := concatZ₁ C D P Q
  Z₂ := concatZ₂ C D P Q
  Z₁_measurable := concatZ₁_measurable C D P Q
  Z₂_measurable := concatZ₂_measurable C D P Q
  noise₁_law := map_concatZ₁ C D P Q
  noise₂_law := map_concatZ₂ C D P Q
  independent_senders_noises := indep_concat_sources_noises C D P Q
  independent_noises := indep_concat_noises C D P Q
  channel₁ := concat_channel₁ C D P Q
  channel₂ := concat_channel₂ C D P Q

/-- Product-experiment integral on the left coordinate. -/
theorem integral_fst_experiment {f : C.Ω → ℝ} (hf : Integrable f C.law) :
    (∫ ω, f ω.1 ∂(C.law.prod D.law)) = ∫ x, f x ∂C.law := by
  rw [integral_prod _ (hf.comp_fst D.law)]
  simp

/-- Product-experiment integral on the right coordinate. -/
theorem integral_snd_experiment {f : D.Ω → ℝ} (hf : Integrable f D.law) :
    (∫ ω, f ω.2 ∂(C.law.prod D.law)) = ∫ x, f x ∂D.law := by
  rw [integral_prod _ (hf.comp_snd C.law)]
  simp

/-- The first receiver's expected total-block power is exactly the sum of the
segment powers. -/
theorem concatCode_power₁ {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) :
    (concatCode C D P Q).power₁ = C.power₁ + D.power₁ := by
  change (∫ ω, ‖concatEncoder₁ C D (concatSource₁ C D ω)‖ ^ 2 ∂(C.law.prod D.law)) =
    C.power₁ + D.power₁
  have hfun : (fun ω ↦ ‖concatEncoder₁ C D (concatSource₁ C D ω)‖ ^ 2) =
      (fun ω ↦ ‖C.X₁ ω.1‖ ^ 2) + (fun ω ↦ ‖D.X₁ ω.2‖ ^ 2) := by
    funext ω
    simp only [concat_encoder₁_source, Pi.add_apply]
    exact blockConcat_norm_sq _ _
  rw [hfun]
  have hC : Integrable (fun ω ↦ ‖C.X₁ ω.1‖ ^ 2) (C.law.prod D.law) :=
    C.integrable_X₁.comp_fst D.law
  have hD : Integrable (fun ω ↦ ‖D.X₁ ω.2‖ ^ 2) (C.law.prod D.law) :=
    D.integrable_X₁.comp_snd C.law
  change (∫ ω, ‖C.X₁ ω.1‖ ^ 2 + ‖D.X₁ ω.2‖ ^ 2 ∂(C.law.prod D.law)) =
    C.power₁ + D.power₁
  rw [integral_add hC hD,
    integral_fst_experiment C D (f := fun c ↦ ‖C.X₁ c‖ ^ 2) C.integrable_X₁,
    integral_snd_experiment C D (f := fun d ↦ ‖D.X₁ d‖ ^ 2) D.integrable_X₁]
  rfl

/-- The second receiver's expected total-block power is exactly additive. -/
theorem concatCode_power₂ {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) :
    (concatCode C D P Q).power₂ = C.power₂ + D.power₂ := by
  change (∫ ω, ‖concatEncoder₂ C D (concatSource₂ C D ω)‖ ^ 2 ∂(C.law.prod D.law)) =
    C.power₂ + D.power₂
  have hfun : (fun ω ↦ ‖concatEncoder₂ C D (concatSource₂ C D ω)‖ ^ 2) =
      (fun ω ↦ ‖C.X₂ ω.1‖ ^ 2) + (fun ω ↦ ‖D.X₂ ω.2‖ ^ 2) := by
    funext ω
    simp only [concat_encoder₂_source, Pi.add_apply]
    exact blockConcat_norm_sq _ _
  rw [hfun]
  have hC : Integrable (fun ω ↦ ‖C.X₂ ω.1‖ ^ 2) (C.law.prod D.law) :=
    C.integrable_X₂.comp_fst D.law
  have hD : Integrable (fun ω ↦ ‖D.X₂ ω.2‖ ^ 2) (C.law.prod D.law) :=
    D.integrable_X₂.comp_snd C.law
  change (∫ ω, ‖C.X₂ ω.1‖ ^ 2 + ‖D.X₂ ω.2‖ ^ 2 ∂(C.law.prod D.law)) =
    C.power₂ + D.power₂
  rw [integral_add hC hD,
    integral_fst_experiment C D (f := fun c ↦ ‖C.X₂ c‖ ^ 2) C.integrable_X₂,
    integral_snd_experiment C D (f := fun d ↦ ‖D.X₂ d‖ ^ 2) D.integrable_X₂]
  rfl

/-- Concatenation preserves two common per-letter power budgets. -/
theorem concatCode_powerConstrained {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) {P₁ P₂ : ℝ}
    (hC : C.PowerConstrained P₁ P₂) (hD : D.PowerConstrained P₁ P₂) :
    (concatCode C D P Q).PowerConstrained P₁ P₂ := by
  constructor
  · rw [concatCode_power₁, Nat.cast_add]
    simpa only [add_mul] using add_le_add hC.1 hD.1
  · rw [concatCode_power₂, Nat.cast_add]
    simpa only [add_mul] using add_le_add hC.2 hD.2

/-- Exact rate formula, including blocklength zero. -/
theorem concatCode_rate₁ {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) :
    (concatCode C D P Q).rate₁ =
      (Real.log C.M₁ + Real.log D.M₁) / ((n + m : ℕ) : ℝ) := by
  have hC : (C.M₁ : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne C.M₁)
  have hD : (D.M₁ : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne D.M₁)
  change Real.log (C.M₁ * D.M₁ : ℕ) / ((n + m : ℕ) : ℝ) = _
  rw [Nat.cast_mul, Real.log_mul hC hD]

/-- Exact second-user rate formula, including blocklength zero. -/
theorem concatCode_rate₂ {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) :
    (concatCode C D P Q).rate₂ =
      (Real.log C.M₂ + Real.log D.M₂) / ((n + m : ℕ) : ℝ) := by
  have hC : (C.M₂ : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne C.M₂)
  have hD : (D.M₂ : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne D.M₂)
  change Real.log (C.M₂ * D.M₂ : ℕ) / ((n + m : ℕ) : ℝ) = _
  rw [Nat.cast_mul, Real.log_mul hC hD]



/-- Decoder mismatch on the concatenated first output splits into the two
component mismatches. -/
theorem concat_decoder₁_mismatch {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) (ω : C.Ω × D.Ω) :
    (concatCode C D P Q).decoder₁ ((concatCode C D P Q).Y₁ ω) ≠
      (concatCode C D P Q).W₁ ω ↔
      (C.decoder₁ (C.Y₁ ω.1) ≠ C.W₁ ω.1 ∨ D.decoder₁ (D.Y₁ ω.2) ≠ D.W₁ ω.2) := by
  simp [concatCode, concatDecoder₁, concatY₁, concatSource₁, combineSource₁,
    FiniteTwoUserBlockCode.W₁, Prod.ext_iff]
  tauto

/-- The corresponding second-decoder mismatch decomposition. -/
theorem concat_decoder₂_mismatch {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) (ω : C.Ω × D.Ω) :
    (concatCode C D P Q).decoder₂ ((concatCode C D P Q).Y₂ ω) ≠
      (concatCode C D P Q).W₂ ω ↔
      (C.decoder₂ (C.Y₂ ω.1) ≠ C.W₂ ω.1 ∨ D.decoder₂ (D.Y₂ ω.2) ≠ D.W₂ ω.2) := by
  simp [concatCode, concatDecoder₂, concatY₂, concatSource₂, combineSource₂,
    FiniteTwoUserBlockCode.W₂, Prod.ext_iff]
  tauto

/-- Real measure of a left-coordinate event in a product probability
experiment. -/
theorem measureReal_fst_experiment (s : Set C.Ω) (hs : MeasurableSet s) :
    (C.law.prod D.law).real (Prod.fst ⁻¹' s) = C.law.real s := by
  rw [measureReal_def, ← Measure.map_apply measurable_fst hs, measurePreserving_fst.map_eq]
  rfl

/-- Real measure of a right-coordinate event. -/
theorem measureReal_snd_experiment (s : Set D.Ω) (hs : MeasurableSet s) :
    (C.law.prod D.law).real (Prod.snd ⁻¹' s) = D.law.real s := by
  rw [measureReal_def, ← Measure.map_apply measurable_snd hs, measurePreserving_snd.map_eq]
  rfl

/-- First-receiver error is bounded by the sum of the two actual segment
errors. -/
theorem concatCode_error₁_le {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) :
    (concatCode C D P Q).error₁ ≤ C.error₁ + D.error₁ := by
  let EC : Set C.Ω := {c | C.decoder₁ (C.Y₁ c) ≠ C.W₁ c}
  let ED : Set D.Ω := {d | D.decoder₁ (D.Y₁ d) ≠ D.W₁ d}
  have hEC : MeasurableSet EC := by
    exact (measurableSet_eq_fun (C.decoder₁_measurable.comp C.Y₁_measurable)
      C.W₁_measurable).compl
  have hED : MeasurableSet ED := by
    exact (measurableSet_eq_fun (D.decoder₁_measurable.comp D.Y₁_measurable)
      D.W₁_measurable).compl
  have hset : {ω : C.Ω × D.Ω | (concatCode C D P Q).decoder₁
      ((concatCode C D P Q).Y₁ ω) ≠ (concatCode C D P Q).W₁ ω} =
      (Prod.fst ⁻¹' EC) ∪ (Prod.snd ⁻¹' ED) := by
    ext ω
    exact concat_decoder₁_mismatch C D P Q ω
  change (C.law.prod D.law).real {ω | (concatCode C D P Q).decoder₁
    ((concatCode C D P Q).Y₁ ω) ≠ (concatCode C D P Q).W₁ ω} ≤ C.error₁ + D.error₁
  rw [hset]
  calc
    (C.law.prod D.law).real ((Prod.fst ⁻¹' EC) ∪ (Prod.snd ⁻¹' ED)) ≤
        (C.law.prod D.law).real (Prod.fst ⁻¹' EC) +
          (C.law.prod D.law).real (Prod.snd ⁻¹' ED) := measureReal_union_le _ _
    _ = C.error₁ + D.error₁ := by
      rw [measureReal_fst_experiment C D EC hEC, measureReal_snd_experiment C D ED hED]
      rfl

/-- Second-receiver error is bounded by the sum of the two segment errors. -/
theorem concatCode_error₂_le {a : ℝ} (P : GaussianZPhysicalCode C a)
    (Q : GaussianZPhysicalCode D a) :
    (concatCode C D P Q).error₂ ≤ C.error₂ + D.error₂ := by
  let EC : Set C.Ω := {c | C.decoder₂ (C.Y₂ c) ≠ C.W₂ c}
  let ED : Set D.Ω := {d | D.decoder₂ (D.Y₂ d) ≠ D.W₂ d}
  have hEC : MeasurableSet EC := by
    exact (measurableSet_eq_fun (C.decoder₂_measurable.comp C.Y₂_measurable)
      C.W₂_measurable).compl
  have hED : MeasurableSet ED := by
    exact (measurableSet_eq_fun (D.decoder₂_measurable.comp D.Y₂_measurable)
      D.W₂_measurable).compl
  have hset : {ω : C.Ω × D.Ω | (concatCode C D P Q).decoder₂
      ((concatCode C D P Q).Y₂ ω) ≠ (concatCode C D P Q).W₂ ω} =
      (Prod.fst ⁻¹' EC) ∪ (Prod.snd ⁻¹' ED) := by
    ext ω
    exact concat_decoder₂_mismatch C D P Q ω
  change (C.law.prod D.law).real {ω | (concatCode C D P Q).decoder₂
    ((concatCode C D P Q).Y₂ ω) ≠ (concatCode C D P Q).W₂ ω} ≤ C.error₂ + D.error₂
  rw [hset]
  calc
    (C.law.prod D.law).real ((Prod.fst ⁻¹' EC) ∪ (Prod.snd ⁻¹' ED)) ≤
        (C.law.prod D.law).real (Prod.fst ⁻¹' EC) +
          (C.law.prod D.law).real (Prod.snd ⁻¹' ED) := measureReal_union_le _ _
    _ = C.error₂ + D.error₂ := by
      rw [measureReal_fst_experiment C D EC hEC, measureReal_snd_experiment C D ED hED]
      rfl

end
end GaussianZ.FiniteCode.TimeSharing

#print axioms GaussianZ.FiniteCode.TimeSharing.indep_concat_sources
#print axioms GaussianZ.FiniteCode.TimeSharing.indep_concat_sources_noises
#print axioms GaussianZ.FiniteCode.TimeSharing.map_concat_message₁
#print axioms GaussianZ.FiniteCode.TimeSharing.map_concat_message₂
#print axioms GaussianZ.FiniteCode.TimeSharing.integrable_concat_X₁
#print axioms GaussianZ.FiniteCode.TimeSharing.integrable_concat_X₂
#print axioms GaussianZ.FiniteCode.TimeSharing.concat_markov₁
#print axioms GaussianZ.FiniteCode.TimeSharing.concat_markov₂
#print axioms GaussianZ.FiniteCode.TimeSharing.concat_information₁_ne_top
#print axioms GaussianZ.FiniteCode.TimeSharing.concat_information₂_ne_top
#print axioms GaussianZ.FiniteCode.TimeSharing.concatCode
#print axioms GaussianZ.FiniteCode.TimeSharing.concatPhysicalCode
#print axioms GaussianZ.FiniteCode.TimeSharing.concatCode_power₁
#print axioms GaussianZ.FiniteCode.TimeSharing.concatCode_power₂
#print axioms GaussianZ.FiniteCode.TimeSharing.concatCode_powerConstrained
#print axioms GaussianZ.FiniteCode.TimeSharing.concatCode_rate₁
#print axioms GaussianZ.FiniteCode.TimeSharing.concatCode_rate₂
#print axioms GaussianZ.FiniteCode.TimeSharing.concatCode_error₁_le
#print axioms GaussianZ.FiniteCode.TimeSharing.concatCode_error₂_le
