import GaussianZ.FiniteCodeFano

/-!
# Operational zero-rate endpoints for the concrete finite-code model

A sender's message can be reclassified as independent private encoder
randomness.  This does not change any codeword, output, channel law, power, or
mutual information.  The selected receiver instead uses the constant decoder,
so its error and its operational rate are exactly zero.  Thus these are genuine
code transformations, not new achievability axioms.
-/

namespace GaussianZ.FiniteCode

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace FiniteTwoUserBlockCode

variable {n : ℕ}

/-- Make the first message singleton while retaining it as private encoder
randomness.  Every random variable describing the second user is unchanged. -/
def zeroFirstCode (C : FiniteTwoUserBlockCode n) : FiniteTwoUserBlockCode n where
  M₁ := 1
  M₂ := C.M₂
  Ω := C.Ω
  law := C.law
  R₁ := Fin C.M₁ × C.R₁
  R₂ := C.R₂
  source₁ := fun ω ↦ (0, C.source₁ ω)
  source₂ := C.source₂
  source₁_measurable := measurable_const.prodMk C.source₁_measurable
  source₂_measurable := C.source₂_measurable
  encoder₁ := fun q ↦ C.encoder₁ q.2
  encoder₂ := C.encoder₂
  encoder₁_measurable := C.encoder₁_measurable.comp measurable_snd
  encoder₂_measurable := C.encoder₂_measurable
  Y₁ := C.Y₁
  Y₂ := C.Y₂
  Y₁_measurable := C.Y₁_measurable
  Y₂_measurable := C.Y₂_measurable
  decoder₁ := fun _ ↦ 0
  decoder₂ := C.decoder₂
  decoder₁_measurable := measurable_const
  decoder₂_measurable := C.decoder₂_measurable
  uniform₁ := by
    simp [uniformMessageLaw, Measure.uniformOfFinset, Measure.map_const]
  uniform₂ := C.uniform₂
  independent_senders := by
    simpa only [Function.comp_def, id_eq] using
      C.independent_senders.comp
        (show Measurable (fun s : Fin C.M₁ × C.R₁ ↦ ((0 : Fin 1), s)) from
          measurable_const.prodMk measurable_id)
        (measurable_id : Measurable (fun s : Fin C.M₂ × C.R₂ ↦ s))
  integrable_X₁ := C.integrable_X₁
  integrable_X₂ := C.integrable_X₂
  markov₁ := by
    exact condIndepFun_const_left (0 : Fin 1) C.Y₁
  markov₂ := C.markov₂
  information₁_finite := C.information₁_finite
  information₂_finite := C.information₂_finite

/-- Make the second message singleton while retaining it as private encoder
randomness.  Every random variable describing the first user is unchanged. -/
def zeroSecondCode (C : FiniteTwoUserBlockCode n) : FiniteTwoUserBlockCode n where
  M₁ := C.M₁
  M₂ := 1
  Ω := C.Ω
  law := C.law
  R₁ := C.R₁
  R₂ := Fin C.M₂ × C.R₂
  source₁ := C.source₁
  source₂ := fun ω ↦ (0, C.source₂ ω)
  source₁_measurable := C.source₁_measurable
  source₂_measurable := measurable_const.prodMk C.source₂_measurable
  encoder₁ := C.encoder₁
  encoder₂ := fun q ↦ C.encoder₂ q.2
  encoder₁_measurable := C.encoder₁_measurable
  encoder₂_measurable := C.encoder₂_measurable.comp measurable_snd
  Y₁ := C.Y₁
  Y₂ := C.Y₂
  Y₁_measurable := C.Y₁_measurable
  Y₂_measurable := C.Y₂_measurable
  decoder₁ := C.decoder₁
  decoder₂ := fun _ ↦ 0
  decoder₁_measurable := C.decoder₁_measurable
  decoder₂_measurable := measurable_const
  uniform₁ := C.uniform₁
  uniform₂ := by
    simp [uniformMessageLaw, Measure.uniformOfFinset, Measure.map_const]
  independent_senders := by
    simpa only [Function.comp_def, id_eq] using
      C.independent_senders.comp
        (measurable_id : Measurable (fun s : Fin C.M₁ × C.R₁ ↦ s))
        (show Measurable (fun s : Fin C.M₂ × C.R₂ ↦ ((0 : Fin 1), s)) from
          measurable_const.prodMk measurable_id)
  integrable_X₁ := C.integrable_X₁
  integrable_X₂ := C.integrable_X₂
  markov₁ := C.markov₁
  markov₂ := by
    exact condIndepFun_const_left (0 : Fin 1) C.Y₂
  information₁_finite := C.information₁_finite
  information₂_finite := C.information₂_finite

@[simp] theorem zeroFirstCode_X₁ (C : FiniteTwoUserBlockCode n) (ω : C.Ω) :
    C.zeroFirstCode.X₁ ω = C.X₁ ω := rfl

@[simp] theorem zeroFirstCode_X₂ (C : FiniteTwoUserBlockCode n) (ω : C.Ω) :
    C.zeroFirstCode.X₂ ω = C.X₂ ω := rfl

@[simp] theorem zeroSecondCode_X₁ (C : FiniteTwoUserBlockCode n) (ω : C.Ω) :
    C.zeroSecondCode.X₁ ω = C.X₁ ω := rfl

@[simp] theorem zeroSecondCode_X₂ (C : FiniteTwoUserBlockCode n) (ω : C.Ω) :
    C.zeroSecondCode.X₂ ω = C.X₂ ω := rfl

@[simp] theorem zeroFirstCode_rate₁ (C : FiniteTwoUserBlockCode n) :
    C.zeroFirstCode.rate₁ = 0 := by
  exact C.zeroFirstCode.rate_of_card_one₁ rfl

@[simp] theorem zeroFirstCode_rate₂ (C : FiniteTwoUserBlockCode n) :
    C.zeroFirstCode.rate₂ = C.rate₂ := rfl

@[simp] theorem zeroSecondCode_rate₁ (C : FiniteTwoUserBlockCode n) :
    C.zeroSecondCode.rate₁ = C.rate₁ := rfl

@[simp] theorem zeroSecondCode_rate₂ (C : FiniteTwoUserBlockCode n) :
    C.zeroSecondCode.rate₂ = 0 := by
  exact C.zeroSecondCode.rate_of_card_one₂ rfl

@[simp] theorem zeroFirstCode_power₁ (C : FiniteTwoUserBlockCode n) :
    C.zeroFirstCode.power₁ = C.power₁ := rfl

@[simp] theorem zeroFirstCode_power₂ (C : FiniteTwoUserBlockCode n) :
    C.zeroFirstCode.power₂ = C.power₂ := rfl

@[simp] theorem zeroSecondCode_power₁ (C : FiniteTwoUserBlockCode n) :
    C.zeroSecondCode.power₁ = C.power₁ := rfl

@[simp] theorem zeroSecondCode_power₂ (C : FiniteTwoUserBlockCode n) :
    C.zeroSecondCode.power₂ = C.power₂ := rfl

@[simp] theorem zeroFirstCode_information₁ (C : FiniteTwoUserBlockCode n) :
    C.zeroFirstCode.information₁ = C.information₁ := rfl

@[simp] theorem zeroFirstCode_information₂ (C : FiniteTwoUserBlockCode n) :
    C.zeroFirstCode.information₂ = C.information₂ := rfl

@[simp] theorem zeroSecondCode_information₁ (C : FiniteTwoUserBlockCode n) :
    C.zeroSecondCode.information₁ = C.information₁ := rfl

@[simp] theorem zeroSecondCode_information₂ (C : FiniteTwoUserBlockCode n) :
    C.zeroSecondCode.information₂ = C.information₂ := rfl

@[simp] theorem zeroFirstCode_error₁ (C : FiniteTwoUserBlockCode n) :
    C.zeroFirstCode.error₁ = 0 := by
  have hset : {ω : C.Ω | C.zeroFirstCode.decoder₁ (C.zeroFirstCode.Y₁ ω) ≠
      C.zeroFirstCode.W₁ ω} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
    rfl
  unfold error₁
  exact (congrArg C.zeroFirstCode.law.real hset).trans measureReal_empty

@[simp] theorem zeroFirstCode_error₂ (C : FiniteTwoUserBlockCode n) :
    C.zeroFirstCode.error₂ = C.error₂ := rfl

@[simp] theorem zeroSecondCode_error₁ (C : FiniteTwoUserBlockCode n) :
    C.zeroSecondCode.error₁ = C.error₁ := rfl

@[simp] theorem zeroSecondCode_error₂ (C : FiniteTwoUserBlockCode n) :
    C.zeroSecondCode.error₂ = 0 := by
  have hset : {ω : C.Ω | C.zeroSecondCode.decoder₂ (C.zeroSecondCode.Y₂ ω) ≠
      C.zeroSecondCode.W₂ ω} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
    rfl
  unfold error₂
  exact (congrArg C.zeroSecondCode.law.real hset).trans measureReal_empty

/-- The transformation preserves the same two total-block power budgets. -/
theorem zeroFirstCode_powerConstrained (C : FiniteTwoUserBlockCode n) {P₁ P₂ : ℝ}
    (h : C.PowerConstrained P₁ P₂) : C.zeroFirstCode.PowerConstrained P₁ P₂ := h

/-- The transformation preserves the same two total-block power budgets. -/
theorem zeroSecondCode_powerConstrained (C : FiniteTwoUserBlockCode n) {P₁ P₂ : ℝ}
    (h : C.PowerConstrained P₁ P₂) : C.zeroSecondCode.PowerConstrained P₁ P₂ := h

end FiniteTwoUserBlockCode

open FiniteTwoUserBlockCode

variable {n : ℕ} {C : FiniteTwoUserBlockCode n} {a : ℝ}

/-- The same Gaussian noises realize the first-endpoint code; in particular,
no independence or physical-channel premise is added. -/
def zeroFirstPhysicalCode (P : GaussianZPhysicalCode C a) :
    GaussianZPhysicalCode C.zeroFirstCode a where
  Z₁ := P.Z₁
  Z₂ := P.Z₂
  Z₁_measurable := P.Z₁_measurable
  Z₂_measurable := P.Z₂_measurable
  noise₁_law := P.noise₁_law
  noise₂_law := P.noise₂_law
  independent_senders_noises := by
    change IndepFun (fun ω : C.Ω ↦ (((0 : Fin 1), C.source₁ ω), C.source₂ ω))
      (fun ω ↦ (P.Z₁ ω, P.Z₂ ω)) C.law
    simpa only [Function.comp_def, id_eq] using
      P.independent_senders_noises.comp
        (show Measurable (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦
            (((0 : Fin 1), q.1), q.2)) from
          (measurable_const.prodMk measurable_fst).prodMk measurable_snd)
        (measurable_id : Measurable (fun z : Block n × Block n ↦ z))
  independent_noises := P.independent_noises
  channel₁ := P.channel₁
  channel₂ := P.channel₂

/-- The analogous realization after making the second message singleton. -/
def zeroSecondPhysicalCode (P : GaussianZPhysicalCode C a) :
    GaussianZPhysicalCode C.zeroSecondCode a where
  Z₁ := P.Z₁
  Z₂ := P.Z₂
  Z₁_measurable := P.Z₁_measurable
  Z₂_measurable := P.Z₂_measurable
  noise₁_law := P.noise₁_law
  noise₂_law := P.noise₂_law
  independent_senders_noises := by
    change IndepFun (fun ω : C.Ω ↦ (C.source₁ ω, (0 : Fin 1), C.source₂ ω))
      (fun ω ↦ (P.Z₁ ω, P.Z₂ ω)) C.law
    simpa only [Function.comp_def, id_eq] using
      P.independent_senders_noises.comp
        (show Measurable (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦
            (q.1, (0 : Fin 1), q.2)) from
          measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
        (measurable_id : Measurable (fun z : Block n × Block n ↦ z))
  independent_noises := P.independent_noises
  channel₁ := P.channel₁
  channel₂ := P.channel₂

namespace AchievableCodeSequence

variable {P₁ P₂ : ℝ} {r : ℝ × ℝ}

/-- Operational closure under replacing the first rate by zero. -/
def zeroFirst (S : AchievableCodeSequence P₁ P₂ r) :
    AchievableCodeSequence P₁ P₂ (0, r.2) where
  code := fun n ↦ (S.code n).zeroFirstCode
  power := fun n ↦ (S.code n).zeroFirstCode_powerConstrained (S.power n)
  rate₁_tendsto := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))
  rate₂_tendsto := S.rate₂_tendsto
  error₁_tendsto := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))
  error₂_tendsto := S.error₂_tendsto

/-- Operational closure under replacing the second rate by zero. -/
def zeroSecond (S : AchievableCodeSequence P₁ P₂ r) :
    AchievableCodeSequence P₁ P₂ (r.1, 0) where
  code := fun n ↦ (S.code n).zeroSecondCode
  power := fun n ↦ (S.code n).zeroSecondCode_powerConstrained (S.power n)
  rate₁_tendsto := S.rate₁_tendsto
  rate₂_tendsto := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))
  error₁_tendsto := S.error₁_tendsto
  error₂_tendsto := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))

end AchievableCodeSequence

namespace AchievableGaussianZSequence

variable {p : GaussianZParameters} {r : ℝ × ℝ}

/-- Physical Gaussian-Z operational achievability of `(0,r₂)` from an actual
sequence achieving `(r₁,r₂)`. -/
def zeroFirst (S : AchievableGaussianZSequence p r) :
    AchievableGaussianZSequence p (0, r.2) where
  codes := S.codes.zeroFirst
  physical := fun n ↦ zeroFirstPhysicalCode (S.physical n)

/-- Physical Gaussian-Z operational achievability of `(r₁,0)` from an actual
sequence achieving `(r₁,r₂)`. -/
def zeroSecond (S : AchievableGaussianZSequence p r) :
    AchievableGaussianZSequence p (r.1, 0) where
  codes := S.codes.zeroSecond
  physical := fun n ↦ zeroSecondPhysicalCode (S.physical n)

end AchievableGaussianZSequence

end
end GaussianZ.FiniteCode

#print axioms GaussianZ.FiniteCode.FiniteTwoUserBlockCode.zeroFirstCode
#print axioms GaussianZ.FiniteCode.FiniteTwoUserBlockCode.zeroSecondCode
#print axioms GaussianZ.FiniteCode.zeroFirstPhysicalCode
#print axioms GaussianZ.FiniteCode.zeroSecondPhysicalCode
#print axioms GaussianZ.FiniteCode.AchievableCodeSequence.zeroFirst
#print axioms GaussianZ.FiniteCode.AchievableCodeSequence.zeroSecond
#print axioms GaussianZ.FiniteCode.AchievableGaussianZSequence.zeroFirst
#print axioms GaussianZ.FiniteCode.AchievableGaussianZSequence.zeroSecond
