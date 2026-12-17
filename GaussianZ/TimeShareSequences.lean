import GaussianZ.PhysicalConcat

/-!
# Genuine block time-sharing of operational Gaussian-Z code sequences

A zero-length segment is replaced by the explicit Gaussian singleton code.
Thus endpoint weights do not depend on an arbitrary code's blocklength-zero
messages.  Every positive-length segment uses the corresponding input
sequence code and its own physical realization.
-/

namespace GaussianZ.FiniteCode.TimeSharing

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.FiniteCode FiniteTwoUserBlockCode
open GaussianZ.RegularChannel GaussianZ.BlockGaussian GaussianZ.OriginalInformation

/-- Reindex a finite block code along an equality of blocklengths. -/
def reindexCode {n m : ℕ} (h : n = m) (C : FiniteTwoUserBlockCode n) :
    FiniteTwoUserBlockCode m := by
  subst m
  exact C

/-- Reindex the traditional physical realization along the same equality. -/
def reindexPhysicalCode {n m : ℕ} (h : n = m) {C : FiniteTwoUserBlockCode n} {a : ℝ}
    (P : GaussianZPhysicalCode C a) : GaussianZPhysicalCode (reindexCode h C) a := by
  subst m
  exact P

@[simp] theorem reindexCode_rate₁ {n m : ℕ} (h : n = m)
    (C : FiniteTwoUserBlockCode n) : (reindexCode h C).rate₁ = C.rate₁ := by
  subst m
  rfl

@[simp] theorem reindexCode_rate₂ {n m : ℕ} (h : n = m)
    (C : FiniteTwoUserBlockCode n) : (reindexCode h C).rate₂ = C.rate₂ := by
  subst m
  rfl

@[simp] theorem reindexCode_error₁ {n m : ℕ} (h : n = m)
    (C : FiniteTwoUserBlockCode n) : (reindexCode h C).error₁ = C.error₁ := by
  subst m
  rfl

@[simp] theorem reindexCode_error₂ {n m : ℕ} (h : n = m)
    (C : FiniteTwoUserBlockCode n) : (reindexCode h C).error₂ = C.error₂ := by
  subst m
  rfl

theorem reindexCode_powerConstrained {n m : ℕ} (h : n = m)
    (C : FiniteTwoUserBlockCode n) {P₁ P₂ : ℝ}
    (hC : C.PowerConstrained P₁ P₂) : (reindexCode h C).PowerConstrained P₁ P₂ := by
  subst m
  exact hC

/-- First segment length for a real time-sharing weight. -/
def leftLength (θ : ℝ) (N : ℕ) : ℕ := ⌊θ * (N : ℝ)⌋₊

/-- Second segment length. -/
def rightLength (θ : ℝ) (N : ℕ) : ℕ := N - leftLength θ N

theorem leftLength_le (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (N : ℕ) :
    leftLength θ N ≤ N := by
  have hx : θ * (N : ℝ) ≤ (N : ℝ) := by
    calc
      θ * (N : ℝ) ≤ 1 * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hθ₁ (Nat.cast_nonneg N)
      _ = (N : ℝ) := one_mul _
  have hmono := Nat.floor_mono hx
  simpa only [leftLength, Nat.floor_natCast] using hmono

theorem leftLength_add_rightLength {θ : ℝ} {N : ℕ} (hθ : leftLength θ N ≤ N) :
    leftLength θ N + rightLength θ N = N := by
  rw [rightLength, Nat.add_comm]
  exact Nat.sub_add_cancel hθ

@[simp] theorem leftLength_zero (N : ℕ) : leftLength 0 N = 0 := by
  simp [leftLength]

@[simp] theorem leftLength_one (N : ℕ) : leftLength 1 N = N := by
  simp [leftLength]

@[simp] theorem rightLength_zero (N : ℕ) : rightLength 0 N = N := by
  simp [rightLength]

@[simp] theorem rightLength_one (N : ℕ) : rightLength 1 N = 0 := by
  simp [rightLength]

variable {p : GaussianZParameters} {r s : ℝ × ℝ}

/-- The first segment, explicitly made singleton when its length is zero. -/
def leftSegment (S : AchievableGaussianZSequence p r) (θ : ℝ) (N : ℕ) :
    FiniteTwoUserBlockCode (leftLength θ N) :=
  if leftLength θ N = 0 then gaussianSingletonCode (leftLength θ N)
  else S.codes.code (leftLength θ N)

/-- Its physical realization, matching the same branch of `leftSegment`. -/
def leftSegmentPhysical (S : AchievableGaussianZSequence p r) (θ : ℝ) (N : ℕ) :
    GaussianZPhysicalCode (leftSegment S θ N) p.a := by
  unfold leftSegment
  split_ifs with h
  · exact gaussianSingletonPhysicalCode _ p.a
  · exact S.physical _

/-- The second segment, explicitly singleton at zero length. -/
def rightSegment (T : AchievableGaussianZSequence p s) (θ : ℝ) (N : ℕ) :
    FiniteTwoUserBlockCode (rightLength θ N) :=
  if rightLength θ N = 0 then gaussianSingletonCode (rightLength θ N)
  else T.codes.code (rightLength θ N)

/-- Its physical realization. -/
def rightSegmentPhysical (T : AchievableGaussianZSequence p s) (θ : ℝ) (N : ℕ) :
    GaussianZPhysicalCode (rightSegment T θ N) p.a := by
  unfold rightSegment
  split_ifs with h
  · exact gaussianSingletonPhysicalCode _ p.a
  · exact T.physical _

/-- The concatenated total code, transported back to blocklength `N`. -/
noncomputable def timeShareCode (S : AchievableGaussianZSequence p r)
    (T : AchievableGaussianZSequence p s) (θ : ℝ) (N : ℕ)
    (hθ : leftLength θ N ≤ N) : FiniteTwoUserBlockCode N :=
  reindexCode (C := concatCode (leftSegment S θ N) (rightSegment T θ N)
      (leftSegmentPhysical S θ N) (rightSegmentPhysical T θ N))
    (leftLength_add_rightLength hθ)

/-- Its physical Gaussian-Z realization at the same blocklength. -/
noncomputable def timeSharePhysicalCode (S : AchievableGaussianZSequence p r)
    (T : AchievableGaussianZSequence p s) (θ : ℝ) (N : ℕ)
    (hθ : leftLength θ N ≤ N) :
    GaussianZPhysicalCode (timeShareCode S T θ N hθ) p.a :=
  reindexPhysicalCode (C := concatCode (leftSegment S θ N) (rightSegment T θ N)
      (leftSegmentPhysical S θ N) (rightSegmentPhysical T θ N))
    (leftLength_add_rightLength hθ)
    (concatPhysicalCode (leftSegment S θ N) (rightSegment T θ N)
      (leftSegmentPhysical S θ N) (rightSegmentPhysical T θ N))

/-- Zero-length singleton branches and positive-length input-code branches
satisfy the same power budgets. -/
theorem leftSegment_power (S : AchievableGaussianZSequence p r) (θ : ℝ) (N : ℕ) :
    (leftSegment S θ N).PowerConstrained p.P₁ p.P₂ := by
  by_cases h : leftLength θ N = 0
  · rw [leftSegment, if_pos h]
    exact gaussianSingletonCode_powerConstrained _ p.hP₁.le p.hP₂.le
  · rw [leftSegment, if_neg h]
    exact S.codes.power _

/-- Same power budgets for the second segment. -/
theorem rightSegment_power (T : AchievableGaussianZSequence p s) (θ : ℝ) (N : ℕ) :
    (rightSegment T θ N).PowerConstrained p.P₁ p.P₂ := by
  by_cases h : rightLength θ N = 0
  · rw [rightSegment, if_pos h]
    exact gaussianSingletonCode_powerConstrained _ p.hP₁.le p.hP₂.le
  · rw [rightSegment, if_neg h]
    exact T.codes.power _

/-- Total-block power is constrained at every split. -/
theorem timeShareCode_power (S : AchievableGaussianZSequence p r)
    (T : AchievableGaussianZSequence p s) (θ : ℝ) (N : ℕ)
    (hθ : leftLength θ N ≤ N) :
    (timeShareCode S T θ N hθ).PowerConstrained p.P₁ p.P₂ := by
  rw [timeShareCode]
  exact reindexCode_powerConstrained _ _
    (concatCode_powerConstrained _ _ _ _ (leftSegment_power S θ N) (rightSegment_power T θ N))

/-- First-segment log-cardinality is the segment length times the original
sequence rate, including the singleton zero-length convention. -/
theorem leftSegment_log_card₁ (S : AchievableGaussianZSequence p r) (θ : ℝ) (N : ℕ) :
    Real.log (leftSegment S θ N).M₁ =
      (leftLength θ N : ℝ) * (S.codes.code (leftLength θ N)).rate₁ := by
  by_cases h : leftLength θ N = 0
  · rw [leftSegment, if_pos h, h]
    norm_num [gaussianSingletonCode]
  · rw [leftSegment, if_neg h]
    exact (S.codes.code _).log_card_eq_mul_rate₁ (Nat.pos_of_ne_zero h)

/-- Same exact log-cardinality statement for the second user. -/
theorem leftSegment_log_card₂ (S : AchievableGaussianZSequence p r) (θ : ℝ) (N : ℕ) :
    Real.log (leftSegment S θ N).M₂ =
      (leftLength θ N : ℝ) * (S.codes.code (leftLength θ N)).rate₂ := by
  by_cases h : leftLength θ N = 0
  · rw [leftSegment, if_pos h, h]
    norm_num [gaussianSingletonCode]
  · rw [leftSegment, if_neg h]
    exact (S.codes.code _).log_card_eq_mul_rate₂ (Nat.pos_of_ne_zero h)

/-- Second segment log-cardinality identities. -/
theorem rightSegment_log_card₁ (T : AchievableGaussianZSequence p s) (θ : ℝ) (N : ℕ) :
    Real.log (rightSegment T θ N).M₁ =
      (rightLength θ N : ℝ) * (T.codes.code (rightLength θ N)).rate₁ := by
  by_cases h : rightLength θ N = 0
  · rw [rightSegment, if_pos h, h]
    norm_num [gaussianSingletonCode]
  · rw [rightSegment, if_neg h]
    exact (T.codes.code _).log_card_eq_mul_rate₁ (Nat.pos_of_ne_zero h)

/-- Second segment, second-user log-cardinality identity. -/
theorem rightSegment_log_card₂ (T : AchievableGaussianZSequence p s) (θ : ℝ) (N : ℕ) :
    Real.log (rightSegment T θ N).M₂ =
      (rightLength θ N : ℝ) * (T.codes.code (rightLength θ N)).rate₂ := by
  by_cases h : rightLength θ N = 0
  · rw [rightSegment, if_pos h, h]
    norm_num [gaussianSingletonCode]
  · rw [rightSegment, if_neg h]
    exact (T.codes.code _).log_card_eq_mul_rate₂ (Nat.pos_of_ne_zero h)

/-- Exact time-shared log-cardinality rate before algebraic normalization. -/
theorem timeShareCode_rate₁_raw (S : AchievableGaussianZSequence p r)
    (T : AchievableGaussianZSequence p s) (θ : ℝ) (N : ℕ)
    (hθ : leftLength θ N ≤ N) :
    (timeShareCode S T θ N hθ).rate₁ =
      (Real.log (leftSegment S θ N).M₁ + Real.log (rightSegment T θ N).M₁) / (N : ℝ) := by
  rw [timeShareCode, reindexCode_rate₁, concatCode_rate₁, leftLength_add_rightLength hθ]

/-- Exact second-user log-cardinality rate. -/
theorem timeShareCode_rate₂_raw (S : AchievableGaussianZSequence p r)
    (T : AchievableGaussianZSequence p s) (θ : ℝ) (N : ℕ)
    (hθ : leftLength θ N ≤ N) :
    (timeShareCode S T θ N hθ).rate₂ =
      (Real.log (leftSegment S θ N).M₂ + Real.log (rightSegment T θ N).M₂) / (N : ℝ) := by
  rw [timeShareCode, reindexCode_rate₂, concatCode_rate₂, leftLength_add_rightLength hθ]

/-- The first segment never has more error than the input sequence segment;
at zero length its singleton error is zero. -/
theorem leftSegment_error₁_le (S : AchievableGaussianZSequence p r) (θ : ℝ) (N : ℕ) :
    (leftSegment S θ N).error₁ ≤ (S.codes.code (leftLength θ N)).error₁ := by
  by_cases h : leftLength θ N = 0
  · rw [leftSegment, if_pos h, gaussianSingletonCode_error₁]
    exact (S.codes.code _).error₁_nonneg
  · rw [leftSegment, if_neg h]

/-- Second-user error on the first segment. -/
theorem leftSegment_error₂_le (S : AchievableGaussianZSequence p r) (θ : ℝ) (N : ℕ) :
    (leftSegment S θ N).error₂ ≤ (S.codes.code (leftLength θ N)).error₂ := by
  by_cases h : leftLength θ N = 0
  · rw [leftSegment, if_pos h, gaussianSingletonCode_error₂]
    exact (S.codes.code _).error₂_nonneg
  · rw [leftSegment, if_neg h]

/-- First-user error on the second segment. -/
theorem rightSegment_error₁_le (T : AchievableGaussianZSequence p s) (θ : ℝ) (N : ℕ) :
    (rightSegment T θ N).error₁ ≤ (T.codes.code (rightLength θ N)).error₁ := by
  by_cases h : rightLength θ N = 0
  · rw [rightSegment, if_pos h, gaussianSingletonCode_error₁]
    exact (T.codes.code _).error₁_nonneg
  · rw [rightSegment, if_neg h]

/-- Second-user error on the second segment. -/
theorem rightSegment_error₂_le (T : AchievableGaussianZSequence p s) (θ : ℝ) (N : ℕ) :
    (rightSegment T θ N).error₂ ≤ (T.codes.code (rightLength θ N)).error₂ := by
  by_cases h : rightLength θ N = 0
  · rw [rightSegment, if_pos h, gaussianSingletonCode_error₂]
    exact (T.codes.code _).error₂_nonneg
  · rw [rightSegment, if_neg h]

/-- Total first-receiver error bound across both segments. -/
theorem timeShareCode_error₁_le (S : AchievableGaussianZSequence p r)
    (T : AchievableGaussianZSequence p s) (θ : ℝ) (N : ℕ)
    (hθ : leftLength θ N ≤ N) :
    (timeShareCode S T θ N hθ).error₁ ≤
      (S.codes.code (leftLength θ N)).error₁ + (T.codes.code (rightLength θ N)).error₁ := by
  rw [timeShareCode, reindexCode_error₁]
  exact (concatCode_error₁_le _ _ _ _).trans
    (add_le_add (leftSegment_error₁_le S θ N) (rightSegment_error₁_le T θ N))

/-- Total second-receiver error bound across both segments. -/
theorem timeShareCode_error₂_le (S : AchievableGaussianZSequence p r)
    (T : AchievableGaussianZSequence p s) (θ : ℝ) (N : ℕ)
    (hθ : leftLength θ N ≤ N) :
    (timeShareCode S T θ N hθ).error₂ ≤
      (S.codes.code (leftLength θ N)).error₂ + (T.codes.code (rightLength θ N)).error₂ := by
  rw [timeShareCode, reindexCode_error₂]
  exact (concatCode_error₂_le _ _ _ _).trans
    (add_le_add (leftSegment_error₂_le S θ N) (rightSegment_error₂_le T θ N))

/-- Rate of a convex time share, written coordinatewise to avoid any abstract
rate/achievability convention. -/
def timeShareRate (θ : ℝ) (r s : ℝ × ℝ) : ℝ × ℝ :=
  (θ * r.1 + (1 - θ) * s.1, θ * r.2 + (1 - θ) * s.2)


/-- Weighted first-user time-share rate at positive total blocklength. -/
theorem timeShareCode_rate₁_weighted (S : AchievableGaussianZSequence p r)
    (T : AchievableGaussianZSequence p s) (θ : ℝ) (N : ℕ)
    (hθ : leftLength θ N ≤ N) (hN : 0 < N) :
    (timeShareCode S T θ N hθ).rate₁ =
      (leftLength θ N : ℝ) / N * (S.codes.code (leftLength θ N)).rate₁ +
      (rightLength θ N : ℝ) / N * (T.codes.code (rightLength θ N)).rate₁ := by
  rw [timeShareCode_rate₁_raw S T θ N hθ, leftSegment_log_card₁, rightSegment_log_card₁]
  have hcast : (rightLength θ N : ℝ) = (N : ℝ) - (leftLength θ N : ℝ) := by
    exact Nat.cast_sub hθ
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [hcast]
  field_simp [hN']

/-- Weighted second-user time-share rate at positive total blocklength. -/
theorem timeShareCode_rate₂_weighted (S : AchievableGaussianZSequence p r)
    (T : AchievableGaussianZSequence p s) (θ : ℝ) (N : ℕ)
    (hθ : leftLength θ N ≤ N) (hN : 0 < N) :
    (timeShareCode S T θ N hθ).rate₂ =
      (leftLength θ N : ℝ) / N * (S.codes.code (leftLength θ N)).rate₂ +
      (rightLength θ N : ℝ) / N * (T.codes.code (rightLength θ N)).rate₂ := by
  rw [timeShareCode_rate₂_raw S T θ N hθ, leftSegment_log_card₂, rightSegment_log_card₂]
  have hcast : (rightLength θ N : ℝ) = (N : ℝ) - (leftLength θ N : ℝ) := by
    exact Nat.cast_sub hθ
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [hcast]
  field_simp [hN']

/-- Floor-ratio limit for the first segment. -/
theorem leftLength_ratio_tendsto (θ : ℝ) (hθ : 0 ≤ θ) :
    Tendsto (fun N ↦ (leftLength θ N : ℝ) / (N : ℝ)) atTop (nhds θ) := by
  have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hθ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, leftLength] using h

/-- Floor-ratio limit for the complementary segment. -/
theorem rightLength_ratio_tendsto (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    Tendsto (fun N ↦ (rightLength θ N : ℝ) / (N : ℝ)) atTop (nhds (1 - θ)) := by
  have hlim := (leftLength_ratio_tendsto θ hθ₀).const_sub 1
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (show 0 < N by omega))
  change 1 - (leftLength θ N : ℝ) / N = (rightLength θ N : ℝ) / N
  rw [rightLength, Nat.cast_sub (leftLength_le θ hθ₀ hθ₁ N)]
  field_simp [hN']

/-- Positive interior first-segment lengths diverge. -/
theorem leftLength_tendsto_atTop (θ : ℝ) (hθ : 0 < θ) :
    Tendsto (leftLength θ) atTop atTop := by
  change Tendsto (fun N : ℕ ↦ ⌊θ * (N : ℝ)⌋₊) atTop atTop
  exact tendsto_nat_floor_mul_atTop θ hθ

/-- Positive-complement second-segment lengths diverge. -/
theorem rightLength_tendsto_atTop (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    Tendsto (rightLength θ) atTop atTop := by
  have hlower : ∀ N : ℕ, (1 - θ) * (N : ℝ) ≤ (rightLength θ N : ℝ) := by
    intro N
    rw [rightLength, Nat.cast_sub (leftLength_le θ hθ₀ hθ₁.le N)]
    have hfloor : (leftLength θ N : ℝ) ≤ θ * (N : ℝ) := Nat.floor_le (by positivity)
    linarith
  have htop : Tendsto (fun N : ℕ ↦ (1 - θ) * (N : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (l := atTop) (f := fun N : ℕ ↦ (N : ℝ))
      (r := 1 - θ) (sub_pos.mpr hθ₁) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hreal := tendsto_atTop_mono hlower htop
  exact (tendsto_natCast_atTop_iff (R := ℝ)).mp hreal


/-- Replace a sequence value by zero exactly at zero segment length. -/
def zeroOnZero (E : ℕ → ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else E k

/-- Adjusted errors vanish for a full-length, zero-length, or diverging
segment. -/
theorem zeroOnZero_tendsto_of_length_cases (E : ℕ → ℝ)
    (hE : Tendsto E atTop (nhds 0)) (L : ℕ → ℕ)
    (hL : (∀ N, L N = N) ∨ (∀ N, L N = 0) ∨ Tendsto L atTop atTop) :
    Tendsto (fun N ↦ zeroOnZero E (L N)) atTop (nhds 0) := by
  rcases hL with hfull | hzero | htop
  · apply hE.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hpos : 0 < N := by omega
    simp [zeroOnZero, hfull, Nat.ne_of_gt hpos]
  · simpa [zeroOnZero, hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))
  · apply (hE.comp htop).congr'
    filter_upwards [htop.eventually (eventually_ge_atTop 1)] with N hN
    have hpos : 0 < L N := hN
    simp [zeroOnZero, Nat.ne_of_gt hpos]

/-- Adjusted-error bound on the first segment. -/
theorem leftSegment_zeroOnZero_error₁_le (S : AchievableGaussianZSequence p r)
    (θ : ℝ) (N : ℕ) : (leftSegment S θ N).error₁ ≤
      zeroOnZero (fun k ↦ (S.codes.code k).error₁) (leftLength θ N) := by
  by_cases h : leftLength θ N = 0
  · simp [leftSegment, zeroOnZero, h, gaussianSingletonCode_error₁]
  · simp [leftSegment, zeroOnZero, h]

/-- Second-user adjusted-error bound on the first segment. -/
theorem leftSegment_zeroOnZero_error₂_le (S : AchievableGaussianZSequence p r)
    (θ : ℝ) (N : ℕ) : (leftSegment S θ N).error₂ ≤
      zeroOnZero (fun k ↦ (S.codes.code k).error₂) (leftLength θ N) := by
  by_cases h : leftLength θ N = 0
  · simp [leftSegment, zeroOnZero, h, gaussianSingletonCode_error₂]
  · simp [leftSegment, zeroOnZero, h]

/-- First-user adjusted-error bound on the second segment. -/
theorem rightSegment_zeroOnZero_error₁_le (T : AchievableGaussianZSequence p s)
    (θ : ℝ) (N : ℕ) : (rightSegment T θ N).error₁ ≤
      zeroOnZero (fun k ↦ (T.codes.code k).error₁) (rightLength θ N) := by
  by_cases h : rightLength θ N = 0
  · simp [rightSegment, zeroOnZero, h, gaussianSingletonCode_error₁]
  · simp [rightSegment, zeroOnZero, h]

/-- Second-user adjusted-error bound on the second segment. -/
theorem rightSegment_zeroOnZero_error₂_le (T : AchievableGaussianZSequence p s)
    (θ : ℝ) (N : ℕ) : (rightSegment T θ N).error₂ ≤
      zeroOnZero (fun k ↦ (T.codes.code k).error₂) (rightLength θ N) := by
  by_cases h : rightLength θ N = 0
  · simp [rightSegment, zeroOnZero, h, gaussianSingletonCode_error₂]
  · simp [rightSegment, zeroOnZero, h]

/-- Total first error bounded by adjusted segment errors, including both
weight endpoints. -/
theorem timeShareCode_zeroOnZero_error₁_le (S : AchievableGaussianZSequence p r)
    (T : AchievableGaussianZSequence p s) (θ : ℝ) (N : ℕ)
    (hθ : leftLength θ N ≤ N) : (timeShareCode S T θ N hθ).error₁ ≤
      zeroOnZero (fun k ↦ (S.codes.code k).error₁) (leftLength θ N) +
      zeroOnZero (fun k ↦ (T.codes.code k).error₁) (rightLength θ N) := by
  rw [timeShareCode, reindexCode_error₁]
  exact (concatCode_error₁_le _ _ _ _).trans
    (add_le_add (leftSegment_zeroOnZero_error₁_le S θ N)
      (rightSegment_zeroOnZero_error₁_le T θ N))

/-- Total second error bounded by adjusted segment errors. -/
theorem timeShareCode_zeroOnZero_error₂_le (S : AchievableGaussianZSequence p r)
    (T : AchievableGaussianZSequence p s) (θ : ℝ) (N : ℕ)
    (hθ : leftLength θ N ≤ N) : (timeShareCode S T θ N hθ).error₂ ≤
      zeroOnZero (fun k ↦ (S.codes.code k).error₂) (leftLength θ N) +
      zeroOnZero (fun k ↦ (T.codes.code k).error₂) (rightLength θ N) := by
  rw [timeShareCode, reindexCode_error₂]
  exact (concatCode_error₂_le _ _ _ _).trans
    (add_le_add (leftSegment_zeroOnZero_error₂_le S θ N)
      (rightSegment_zeroOnZero_error₂_le T θ N))

/-- First-user error vanishes at all weights, including exact zero and unit
weights. -/
theorem timeShareCode_error₁_tendsto (S : AchievableGaussianZSequence p r)
    (T : AchievableGaussianZSequence p s) (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    Tendsto (fun N ↦ timeShareCode S T θ N (leftLength_le θ hθ₀ hθ₁ N) |>.error₁)
      atTop (nhds 0) := by
  have hleft : Tendsto (fun N ↦ zeroOnZero (fun k ↦ (S.codes.code k).error₁)
      (leftLength θ N)) atTop (nhds 0) := by
    rcases hθ₀.eq_or_lt with rfl | hpos
    · exact zeroOnZero_tendsto_of_length_cases _ S.codes.error₁_tendsto _ (Or.inr (Or.inl leftLength_zero))
    · rcases hθ₁.eq_or_lt with rfl | hlt
      · exact zeroOnZero_tendsto_of_length_cases _ S.codes.error₁_tendsto _ (Or.inl leftLength_one)
      · exact zeroOnZero_tendsto_of_length_cases _ S.codes.error₁_tendsto _
          (Or.inr (Or.inr (leftLength_tendsto_atTop θ hpos)))
  have hright : Tendsto (fun N ↦ zeroOnZero (fun k ↦ (T.codes.code k).error₁)
      (rightLength θ N)) atTop (nhds 0) := by
    rcases hθ₀.eq_or_lt with rfl | hpos
    · exact zeroOnZero_tendsto_of_length_cases _ T.codes.error₁_tendsto _ (Or.inl rightLength_zero)
    · rcases hθ₁.eq_or_lt with rfl | hlt
      · exact zeroOnZero_tendsto_of_length_cases _ T.codes.error₁_tendsto _ (Or.inr (Or.inl rightLength_one))
      · exact zeroOnZero_tendsto_of_length_cases _ T.codes.error₁_tendsto _
          (Or.inr (Or.inr (rightLength_tendsto_atTop θ hθ₀ hlt)))
  apply squeeze_zero
    (fun N ↦ (timeShareCode S T θ N (leftLength_le θ hθ₀ hθ₁ N)).error₁_nonneg)
    (fun N ↦ timeShareCode_zeroOnZero_error₁_le S T θ N (leftLength_le θ hθ₀ hθ₁ N))
  simpa only [zero_add] using hleft.add hright

/-- Second-user error vanishes at all weights. -/
theorem timeShareCode_error₂_tendsto (S : AchievableGaussianZSequence p r)
    (T : AchievableGaussianZSequence p s) (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    Tendsto (fun N ↦ timeShareCode S T θ N (leftLength_le θ hθ₀ hθ₁ N) |>.error₂)
      atTop (nhds 0) := by
  have hleft : Tendsto (fun N ↦ zeroOnZero (fun k ↦ (S.codes.code k).error₂)
      (leftLength θ N)) atTop (nhds 0) := by
    rcases hθ₀.eq_or_lt with rfl | hpos
    · exact zeroOnZero_tendsto_of_length_cases _ S.codes.error₂_tendsto _ (Or.inr (Or.inl leftLength_zero))
    · rcases hθ₁.eq_or_lt with rfl | hlt
      · exact zeroOnZero_tendsto_of_length_cases _ S.codes.error₂_tendsto _ (Or.inl leftLength_one)
      · exact zeroOnZero_tendsto_of_length_cases _ S.codes.error₂_tendsto _
          (Or.inr (Or.inr (leftLength_tendsto_atTop θ hpos)))
  have hright : Tendsto (fun N ↦ zeroOnZero (fun k ↦ (T.codes.code k).error₂)
      (rightLength θ N)) atTop (nhds 0) := by
    rcases hθ₀.eq_or_lt with rfl | hpos
    · exact zeroOnZero_tendsto_of_length_cases _ T.codes.error₂_tendsto _ (Or.inl rightLength_zero)
    · rcases hθ₁.eq_or_lt with rfl | hlt
      · exact zeroOnZero_tendsto_of_length_cases _ T.codes.error₂_tendsto _ (Or.inr (Or.inl rightLength_one))
      · exact zeroOnZero_tendsto_of_length_cases _ T.codes.error₂_tendsto _
          (Or.inr (Or.inr (rightLength_tendsto_atTop θ hθ₀ hlt)))
  apply squeeze_zero
    (fun N ↦ (timeShareCode S T θ N (leftLength_le θ hθ₀ hθ₁ N)).error₂_nonneg)
    (fun N ↦ timeShareCode_zeroOnZero_error₂_le S T θ N (leftLength_le θ hθ₀ hθ₁ N))
  simpa only [zero_add] using hleft.add hright


/-- First-user rate converges to the time-share convex combination for every
weight in `[0,1]`. -/
theorem timeShareCode_rate₁_tendsto (S : AchievableGaussianZSequence p r)
    (T : AchievableGaussianZSequence p s) (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    Tendsto (fun N ↦ timeShareCode S T θ N (leftLength_le θ hθ₀ hθ₁ N) |>.rate₁)
      atTop (nhds (θ * r.1 + (1 - θ) * s.1)) := by
  rcases hθ₀.eq_or_lt with rfl | hpos
  · simp only [zero_mul, sub_zero, zero_add, one_mul]
    have hlim := T.codes.rate₁_tendsto
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hp : 0 < N := by omega
    have hw := timeShareCode_rate₁_weighted S T 0 N (leftLength_le 0 hθ₀ hθ₁ N) hp
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
    simp only [leftLength_zero, rightLength_zero] at hw
    rw [show (T.codes.code N).rate₁ = (T.codes.code (rightLength 0 N)).rate₁ by
      rw [rightLength_zero]]
    convert hw.symm using 1 <;> simp [leftLength_zero, rightLength_zero, div_self hN']
  · rcases hθ₁.eq_or_lt with rfl | hlt
    · simp only [one_mul, sub_self, zero_mul, add_zero]
      have hlim := S.codes.rate₁_tendsto
      apply hlim.congr'
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hp : 0 < N := by omega
      have hw := timeShareCode_rate₁_weighted S T 1 N (leftLength_le 1 hθ₀ hθ₁ N) hp
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
      simp only [leftLength_one, rightLength_one] at hw
      rw [show (S.codes.code N).rate₁ = (S.codes.code (leftLength 1 N)).rate₁ by
        rw [leftLength_one]]
      convert hw.symm using 1 <;> simp [leftLength_one, rightLength_one, div_self hN']
    · have hk := leftLength_tendsto_atTop θ hpos
      have hl := rightLength_tendsto_atTop θ hθ₀ hlt
      have hS := S.codes.rate₁_tendsto.comp hk
      have hT := T.codes.rate₁_tendsto.comp hl
      have hlim := ((leftLength_ratio_tendsto θ hθ₀).mul hS).add
        ((rightLength_ratio_tendsto θ hθ₀ hθ₁).mul hT)
      apply hlim.congr'
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hp : 0 < N := by omega
      exact (timeShareCode_rate₁_weighted S T θ N (leftLength_le θ hθ₀ hθ₁ N) hp).symm

/-- Second-user rate converges to the same time-sharing weight. -/
theorem timeShareCode_rate₂_tendsto (S : AchievableGaussianZSequence p r)
    (T : AchievableGaussianZSequence p s) (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    Tendsto (fun N ↦ timeShareCode S T θ N (leftLength_le θ hθ₀ hθ₁ N) |>.rate₂)
      atTop (nhds (θ * r.2 + (1 - θ) * s.2)) := by
  rcases hθ₀.eq_or_lt with rfl | hpos
  · simp only [zero_mul, sub_zero, zero_add, one_mul]
    have hlim := T.codes.rate₂_tendsto
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hp : 0 < N := by omega
    have hw := timeShareCode_rate₂_weighted S T 0 N (leftLength_le 0 hθ₀ hθ₁ N) hp
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
    simp only [leftLength_zero, rightLength_zero] at hw
    rw [show (T.codes.code N).rate₂ = (T.codes.code (rightLength 0 N)).rate₂ by
      rw [rightLength_zero]]
    convert hw.symm using 1 <;> simp [leftLength_zero, rightLength_zero, div_self hN']
  · rcases hθ₁.eq_or_lt with rfl | hlt
    · simp only [one_mul, sub_self, zero_mul, add_zero]
      have hlim := S.codes.rate₂_tendsto
      apply hlim.congr'
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hp : 0 < N := by omega
      have hw := timeShareCode_rate₂_weighted S T 1 N (leftLength_le 1 hθ₀ hθ₁ N) hp
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
      simp only [leftLength_one, rightLength_one] at hw
      rw [show (S.codes.code N).rate₂ = (S.codes.code (leftLength 1 N)).rate₂ by
        rw [leftLength_one]]
      convert hw.symm using 1 <;> simp [leftLength_one, rightLength_one, div_self hN']
    · have hk := leftLength_tendsto_atTop θ hpos
      have hl := rightLength_tendsto_atTop θ hθ₀ hlt
      have hS := S.codes.rate₂_tendsto.comp hk
      have hT := T.codes.rate₂_tendsto.comp hl
      have hlim := ((leftLength_ratio_tendsto θ hθ₀).mul hS).add
        ((rightLength_ratio_tendsto θ hθ₀ hθ₁).mul hT)
      apply hlim.congr'
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hp : 0 < N := by omega
      exact (timeShareCode_rate₂_weighted S T θ N (leftLength_le θ hθ₀ hθ₁ N) hp).symm

@[simp] theorem timeShareRate_zero (r s : ℝ × ℝ) : timeShareRate 0 r s = s := by
  rcases r with ⟨r₁, r₂⟩
  rcases s with ⟨s₁, s₂⟩
  simp [timeShareRate]

@[simp] theorem timeShareRate_one (r s : ℝ × ℝ) : timeShareRate 1 r s = r := by
  rcases r with ⟨r₁, r₂⟩
  rcases s with ⟨s₁, s₂⟩
  simp [timeShareRate]

/-- Genuine operational Gaussian-Z time sharing: independent product messages
and noises, own-output segment decoders, exact total power budgets, and convex
asymptotic rates at every weight in `[0,1]`. -/
noncomputable def timeShareSequence (S : AchievableGaussianZSequence p r)
    (T : AchievableGaussianZSequence p s) (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    AchievableGaussianZSequence p (timeShareRate θ r s) where
  codes :=
    { code := fun N ↦ timeShareCode S T θ N (leftLength_le θ hθ₀ hθ₁ N)
      power := fun N ↦ timeShareCode_power S T θ N (leftLength_le θ hθ₀ hθ₁ N)
      rate₁_tendsto := by
        simpa only [timeShareRate] using timeShareCode_rate₁_tendsto S T θ hθ₀ hθ₁
      rate₂_tendsto := by
        simpa only [timeShareRate] using timeShareCode_rate₂_tendsto S T θ hθ₀ hθ₁
      error₁_tendsto := timeShareCode_error₁_tendsto S T θ hθ₀ hθ₁
      error₂_tendsto := timeShareCode_error₂_tendsto S T θ hθ₀ hθ₁ }
  physical := fun N ↦ timeSharePhysicalCode S T θ N (leftLength_le θ hθ₀ hθ₁ N)

end
end GaussianZ.FiniteCode.TimeSharing

#print axioms GaussianZ.FiniteCode.TimeSharing.timeShareCode
#print axioms GaussianZ.FiniteCode.TimeSharing.timeSharePhysicalCode
#print axioms GaussianZ.FiniteCode.TimeSharing.timeShareCode_power
#print axioms GaussianZ.FiniteCode.TimeSharing.timeShareCode_rate₁_weighted
#print axioms GaussianZ.FiniteCode.TimeSharing.timeShareCode_rate₂_weighted
#print axioms GaussianZ.FiniteCode.TimeSharing.timeShareCode_rate₁_tendsto
#print axioms GaussianZ.FiniteCode.TimeSharing.timeShareCode_rate₂_tendsto
#print axioms GaussianZ.FiniteCode.TimeSharing.timeShareCode_error₁_tendsto
#print axioms GaussianZ.FiniteCode.TimeSharing.timeShareCode_error₂_tendsto
#print axioms GaussianZ.FiniteCode.TimeSharing.timeShareRate_zero
#print axioms GaussianZ.FiniteCode.TimeSharing.timeShareRate_one
#print axioms GaussianZ.FiniteCode.TimeSharing.timeShareSequence
