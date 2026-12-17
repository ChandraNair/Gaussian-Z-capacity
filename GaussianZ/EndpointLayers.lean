import GaussianZ.SuperpositionAudit

/-!
# Exact degenerate layers and strict-interior endpoint reduction

The singleton zero private/zero cloud codebooks are genuine finite codes.  We
also use the already-proved operational diagonal lemma to pass from all strict
private powers to the two endpoint private powers.
-/

namespace GaussianZ.LayeredAchievability

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.OperationalGeometry
open GaussianZ.PositiveRateBase

/-- Achievability at every strict private power implies it at both endpoints.
The approximants are convex combinations with the fixed strict midpoint, and
`operational_isClosed` supplies the diagonal finite-code sequence. -/
theorem gaussianSupportAchievable_of_strict_interior
    (p : GaussianZ.Region.Params)
    (hstrict : ∀ v ∈ Set.Ioo 0 p.P₁,
      Nonempty (AchievableGaussianZSequence (toFiniteParams p)
        (GaussianZ.Region.gaussianPoint p v))) :
    GaussianZ.Region.GaussianSupportAchievable operationalModel p := by
  intro v hv
  change GaussianZ.Region.gaussianPoint p v ∈ OperationalRegion p
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let w : ℕ → ℝ := fun n ↦ (1 - t n) * v + t n * (p.P₁ / 2)
  have ht : Tendsto t atTop (nhds 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have ht₀ (n : ℕ) : 0 < t n := by
    dsimp [t]
    positivity
  have ht₁ (n : ℕ) : t n ≤ 1 := by
    dsimp [t]
    apply (div_le_one (by positivity)).2
    have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith
  have hw (n : ℕ) : w n ∈ Set.Ioo 0 p.P₁ := by
    have hv₀ : 0 ≤ (1 - t n) * v :=
      mul_nonneg (sub_nonneg.mpr (ht₁ n)) hv.1
    have hmid : 0 < p.P₁ / 2 := by linarith [p.hP₁]
    have hm₀ : 0 < t n * (p.P₁ / 2) := mul_pos (ht₀ n) hmid
    have hvP : (1 - t n) * v ≤ (1 - t n) * p.P₁ :=
      mul_le_mul_of_nonneg_left hv.2 (sub_nonneg.mpr (ht₁ n))
    have hmidP : p.P₁ / 2 < p.P₁ := by linarith [p.hP₁]
    have hmP : t n * (p.P₁ / 2) < t n * p.P₁ :=
      mul_lt_mul_of_pos_left hmidP (ht₀ n)
    constructor
    · dsimp [w]
      linarith
    · dsimp [w]
      nlinarith [mul_nonneg (ht₀ n).le (sub_nonneg.mpr (ht₁ n))]
  have hwlim : Tendsto w atTop (nhds v) := by
    have hone : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    have h := ((hone.sub ht).mul_const v).add (ht.mul_const (p.P₁ / 2))
    simpa [w] using h
  have hwwithin : Tendsto w atTop (nhdsWithin v (Set.Icc 0 p.P₁)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hwlim, Eventually.of_forall fun n ↦
      ⟨(hw n).1.le, (hw n).2.le⟩⟩
  have hgauss : Tendsto (fun n ↦ GaussianZ.Region.gaussianPoint p (w n))
      atTop (nhds (GaussianZ.Region.gaussianPoint p v)) :=
    Filter.Tendsto.comp (GaussianZ.Region.continuousOn_gaussianPoint p v hv) hwwithin
  exact (operational_isClosed p).mem_of_tendsto hgauss
    (Eventually.of_forall fun n ↦ hstrict (w n) (hw n))

/-- Replace the private decoder by the unique-message decoder. -/
def zeroPrivateDecoders {Mc M₂ n : ℕ}
    (D : LayeredDecoders Mc 1 M₂ n) : LayeredDecoders Mc 1 M₂ n where
  cloud₁ := D.cloud₁
  private₁ := fun _ ↦ 0
  cloud₂ := D.cloud₂
  message₂ := D.message₂
  cloud₁_measurable := D.cloud₁_measurable
  private₁_measurable := measurable_const
  cloud₂_measurable := D.cloud₂_measurable
  message₂_measurable := D.message₂_measurable

@[simp] lemma zeroPrivateDecoders_cloud₁ {Mc M₂ n : ℕ}
    (D : LayeredDecoders Mc 1 M₂ n) :
    (zeroPrivateDecoders D).cloud₁ = D.cloud₁ := rfl

@[simp] lemma zeroPrivateDecoders_cloud₂ {Mc M₂ n : ℕ}
    (D : LayeredDecoders Mc 1 M₂ n) :
    (zeroPrivateDecoders D).cloud₂ = D.cloud₂ := rfl

@[simp] lemma zeroPrivateDecoders_message₂ {Mc M₂ n : ℕ}
    (D : LayeredDecoders Mc 1 M₂ n) :
    (zeroPrivateDecoders D).message₂ = D.message₂ := rfl

/-- The singleton zero private book has exactly zero residual error. -/
@[simp] lemma receiverOnePrivateResidualError_zero_private {Mc M₂ n : ℕ}
    [NeZero Mc] [NeZero M₂] (D : LayeredDecoders Mc 1 M₂ n) :
    (codingLaw (Mc * 1) M₂ n).real
      (receiverOnePrivateResidualError (zeroPrivateDecoders D)
        (fun _ : Fin 1 ↦ (0 : Block n))) = 0 := by
  have hset : receiverOnePrivateResidualError (zeroPrivateDecoders D)
      (fun _ : Fin 1 ↦ (0 : Block n)) = ∅ := by
    ext ω
    have hp : (privateMessage (Mc := Mc) (Mp := 1) (M₂ := M₂) (n := n) ω) = 0 :=
      Subsingleton.elim _ _
    simp [receiverOnePrivateResidualError, zeroPrivateDecoders, hp]
  rw [hset, measureReal_empty]

/-- Replace both cloud decoders by the unique-message decoder. -/
def zeroCloudDecoders {Mp M₂ n : ℕ} [NeZero Mp]
    (D : LayeredDecoders 1 Mp M₂ n) : LayeredDecoders 1 Mp M₂ n where
  cloud₁ := fun _ ↦ 0
  private₁ := D.private₁
  cloud₂ := fun _ ↦ 0
  message₂ := D.message₂
  cloud₁_measurable := measurable_const
  private₁_measurable := D.private₁_measurable
  cloud₂_measurable := measurable_const
  message₂_measurable := D.message₂_measurable

@[simp] lemma zeroCloudDecoders_private₁ {Mp M₂ n : ℕ} [NeZero Mp]
    (D : LayeredDecoders 1 Mp M₂ n) :
    (zeroCloudDecoders D).private₁ = D.private₁ := rfl

@[simp] lemma zeroCloudDecoders_message₂ {Mp M₂ n : ℕ} [NeZero Mp]
    (D : LayeredDecoders 1 Mp M₂ n) :
    (zeroCloudDecoders D).message₂ = D.message₂ := rfl

@[simp] lemma receiverOneCloudError_zero_cloud {Mp M₂ n : ℕ}
    [NeZero Mp] [NeZero M₂] (D : LayeredDecoders 1 Mp M₂ n)
    (u : Fin 1 → Block n) (v : Fin Mp → Block n) :
    (codingLaw (1 * Mp) M₂ n).real
      (receiverOneCloudError (zeroCloudDecoders D) u v) = 0 := by
  have hset : receiverOneCloudError (zeroCloudDecoders D) u v = ∅ := by
    ext ω
    have hc : (cloudMessage (Mc := 1) (Mp := Mp) (M₂ := M₂) (n := n) ω) = 0 :=
      Subsingleton.elim _ _
    simp [receiverOneCloudError, zeroCloudDecoders, hc]
  rw [hset, measureReal_empty]

@[simp] lemma receiverTwoCloudError_zero_cloud {Mp M₂ n : ℕ}
    [NeZero Mp] [NeZero M₂] (a : ℝ) (D : LayeredDecoders 1 Mp M₂ n)
    (u : Fin 1 → Block n) (v : Fin Mp → Block n) (c₂ : Fin M₂ → Block n) :
    (codingLaw (1 * Mp) M₂ n).real
      (receiverTwoCloudError a (zeroCloudDecoders D) u v c₂) = 0 := by
  have hset : receiverTwoCloudError a (zeroCloudDecoders D) u v c₂ = ∅ := by
    ext ω
    have hc : (cloudMessage (Mc := 1) (Mp := Mp) (M₂ := M₂) (n := n) ω) = 0 :=
      Subsingleton.elim _ _
    simp [receiverTwoCloudError, zeroCloudDecoders, hc]
  rw [hset, measureReal_empty]

/-- The one-message private book whose unique codeword is zero. -/
def zeroPrivateBook (n : ℕ) : Fin 1 → Block n := fun _ ↦ 0

/-- The one-message cloud book whose unique codeword is zero. -/
def zeroCloudBook (n : ℕ) : Fin 1 → Block n := fun _ ↦ 0

@[simp] lemma layeredCodeword_zero_private {Mc n : ℕ} [NeZero Mc]
    (u : Fin Mc → Block n) (w : Fin (Mc * 1)) :
    layeredCodeword u (zeroPrivateBook n) w = u (cloudIndex w) := by
  simp [layeredCodeword, zeroPrivateBook]

@[simp] lemma layeredCodeword_zero_cloud {Mp n : ℕ} [NeZero Mp]
    (v : Fin Mp → Block n) (w : Fin (1 * Mp)) :
    layeredCodeword (zeroCloudBook n) v w = v (privateIndex w) := by
  simp [layeredCodeword, zeroCloudBook]

/-- Direct Costa-endpoint assembly.  Only the two positive-rate cloud stages
and sender-two residual stage remain as error hypotheses. -/
def gaussianSupportSequence_zero_private
    (p : GaussianZ.Region.Params) (Mc M₂ : ℕ → ℕ)
    [∀ n, NeZero (Mc n)] [∀ n, NeZero (M₂ n)]
    (u : ∀ n, Fin (Mc n) → Block n) (c₂ : ∀ n, Fin (M₂ n) → Block n)
    (D : ∀ n, LayeredDecoders (Mc n) 1 (M₂ n) n)
    (hu : ∀ n w, ‖u n w‖ ^ 2 ≤ (n : ℝ) * p.P₁)
    (hc₂ : ∀ n w, ‖c₂ n w‖ ^ 2 ≤ (n : ℝ) * p.P₂)
    (hratec : Tendsto (fun n ↦ Real.log (Mc n) / (n : ℝ)) atTop
      (nhds (gaussianCloudRate p 0)))
    (hrate₂ : Tendsto (fun n ↦ Real.log (M₂ n) / (n : ℝ)) atTop
      (nhds (GaussianZ.Region.gaussianR₂ p 0)))
    (hcloud₁ : Tendsto (fun n ↦ (codingLaw (Mc n * 1) (M₂ n) n).real
      (receiverOneCloudError (D n) (u n) (zeroPrivateBook n))) atTop (nhds 0))
    (hcloud₂ : Tendsto (fun n ↦ (codingLaw (Mc n * 1) (M₂ n) n).real
      (receiverTwoCloudError p.a (D n) (u n) (zeroPrivateBook n) (c₂ n)))
      atTop (nhds 0))
    (hmessage₂ : Tendsto (fun n ↦ (codingLaw (Mc n * 1) (M₂ n) n).real
      (receiverTwoMessageResidualError p.a (D n) (zeroPrivateBook n) (c₂ n)))
      atTop (nhds 0)) :
    AchievableGaussianZSequence (toFiniteParams p)
      (GaussianZ.Region.gaussianPoint p 0) := by
  refine gaussianSupportSequence_of_true_residual_errors p (v := 0) (le_refl 0)
    Mc (fun _ ↦ 1) M₂ u zeroPrivateBook c₂
    (fun n ↦ zeroPrivateDecoders (D n)) ?_ hc₂ hratec ?_ hrate₂
    hcloud₁ ?_ hcloud₂ hmessage₂
  · intro n w
    simpa only [layeredCodeword_zero_private, toFiniteParams] using
      hu n (cloudIndex (Mc := Mc n) (Mp := 1) w)
  · simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ))
      atTop (nhds 0))
  · have hp : (fun n ↦ (layeredSuperpositionCode p.a (u n) (zeroPrivateBook n)
        (c₂ n) (zeroPrivateDecoders (D n))).law.real
        (receiverOnePrivateResidualError (zeroPrivateDecoders (D n))
          (zeroPrivateBook n))) = (fun _ : ℕ ↦ (0 : ℝ)) := by
      funext n
      exact receiverOnePrivateResidualError_zero_private (D n)
    rw [hp]
    exact tendsto_const_nhds

/-- Direct Sato-endpoint assembly.  The unique zero cloud is decoded with no
error at either receiver; only the positive private and sender-two stages
remain as error hypotheses. -/
def gaussianSupportSequence_zero_cloud
    (p : GaussianZ.Region.Params) (Mp M₂ : ℕ → ℕ)
    [∀ n, NeZero (Mp n)] [∀ n, NeZero (M₂ n)]
    (vp : ∀ n, Fin (Mp n) → Block n) (c₂ : ∀ n, Fin (M₂ n) → Block n)
    (D : ∀ n, LayeredDecoders 1 (Mp n) (M₂ n) n)
    (hvp : ∀ n w, ‖vp n w‖ ^ 2 ≤ (n : ℝ) * p.P₁)
    (hc₂ : ∀ n w, ‖c₂ n w‖ ^ 2 ≤ (n : ℝ) * p.P₂)
    (hratep : Tendsto (fun n ↦ Real.log (Mp n) / (n : ℝ)) atTop
      (nhds (gaussianPrivateRate p.P₁)))
    (hrate₂ : Tendsto (fun n ↦ Real.log (M₂ n) / (n : ℝ)) atTop
      (nhds (GaussianZ.Region.gaussianR₂ p p.P₁)))
    (hprivate₁ : Tendsto (fun n ↦ (codingLaw (1 * Mp n) (M₂ n) n).real
      (receiverOnePrivateResidualError (D n) (vp n))) atTop (nhds 0))
    (hmessage₂ : Tendsto (fun n ↦ (codingLaw (1 * Mp n) (M₂ n) n).real
      (receiverTwoMessageResidualError p.a (D n) (vp n) (c₂ n)))
      atTop (nhds 0)) :
    AchievableGaussianZSequence (toFiniteParams p)
      (GaussianZ.Region.gaussianPoint p p.P₁) := by
  refine gaussianSupportSequence_of_true_residual_errors p (v := p.P₁) p.hP₁.le
    (fun _ ↦ 1) Mp M₂ zeroCloudBook vp c₂
    (fun n ↦ zeroCloudDecoders (D n)) ?_ hc₂ ?_ hratep hrate₂
    ?_ hprivate₁ ?_ hmessage₂
  · intro n w
    simpa only [layeredCodeword_zero_cloud, toFiniteParams] using
      hvp n (privateIndex (Mc := 1) (Mp := Mp n) w)
  · simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ))
      atTop (nhds 0))
  · have hc : (fun n ↦ (layeredSuperpositionCode p.a (zeroCloudBook n) (vp n)
        (c₂ n) (zeroCloudDecoders (D n))).law.real
        (receiverOneCloudError (zeroCloudDecoders (D n))
          (zeroCloudBook n) (vp n))) = (fun _ : ℕ ↦ (0 : ℝ)) := by
      funext n
      exact receiverOneCloudError_zero_cloud (D n) (zeroCloudBook n) (vp n)
    rw [hc]
    exact tendsto_const_nhds
  · have hc : (fun n ↦ (layeredSuperpositionCode p.a (zeroCloudBook n) (vp n)
        (c₂ n) (zeroCloudDecoders (D n))).law.real
        (receiverTwoCloudError p.a (zeroCloudDecoders (D n))
          (zeroCloudBook n) (vp n) (c₂ n))) = (fun _ : ℕ ↦ (0 : ℝ)) := by
      funext n
      exact receiverTwoCloudError_zero_cloud p.a (D n) (zeroCloudBook n) (vp n) (c₂ n)
    rw [hc]
    exact tendsto_const_nhds

end
end GaussianZ.LayeredAchievability

#print axioms GaussianZ.LayeredAchievability.gaussianSupportAchievable_of_strict_interior
#print axioms GaussianZ.LayeredAchievability.gaussianSupportSequence_zero_private
#print axioms GaussianZ.LayeredAchievability.gaussianSupportSequence_zero_cloud
#print axioms GaussianZ.LayeredAchievability.receiverOnePrivateResidualError_zero_private
#print axioms GaussianZ.LayeredAchievability.receiverOneCloudError_zero_cloud
#print axioms GaussianZ.LayeredAchievability.receiverTwoCloudError_zero_cloud
