import GaussianZ.InformationApproximation.GaussianAWGNQuantization

/-!
# Physical finite-range real quantizers

The alphabet of a quantizer in this file is literally a finite subset of `ℝ`.
Symmetric integer truncation is toward zero, so quantization can only shrink a
codeword coordinate in norm.  Dyadic grids with saturation form a filtration;
the same maps may therefore be applied at channel inputs and outputs.
-/

namespace GaussianZ.InformationApproximation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

/-- Integer truncation toward zero. -/
def towardZero (x : ℝ) : ℤ := if 0 ≤ x then ⌊x⌋ else ⌈x⌉

/-- Saturate at `[-n,n]` before applying a dyadic grid. -/
def gridClamp (n : ℕ) (x : ℝ) : ℝ := max (-(n : ℝ)) (min x (n : ℝ))

/-- Integer index of the saturated dyadic grid with spacing `1 / 2^n`. -/
def physicalQuantizerIndex (n : ℕ) (x : ℝ) : ℤ :=
  towardZero (((2 : ℝ) ^ n) * gridClamp n x)

/-- A measurable finite-range real quantizer.  Its values are actual real
numbers, not abstract cell names or selected Gaussian codewords. -/
def physicalQuantizer (n : ℕ) (x : ℝ) : ℝ :=
  (physicalQuantizerIndex n x : ℝ) / ((2 : ℝ) ^ n)

/-- A convenient integer bound for the grid indices. -/
def physicalQuantizerBound (n : ℕ) : ℕ := n * 2 ^ n

lemma towardZero_abs_le (x : ℝ) : |(towardZero x : ℝ)| ≤ |x| := by
  unfold towardZero
  split_ifs with hx
  · rw [abs_of_nonneg (by exact_mod_cast Int.floor_nonneg.mpr hx),
      abs_of_nonneg hx]
    exact Int.floor_le x
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [abs_of_nonpos (by exact_mod_cast Int.ceil_nonpos.mpr hx'),
      abs_of_nonpos hx']
    exact neg_le_neg (Int.le_ceil x)

lemma towardZero_sub_abs_lt_one (x : ℝ) : |(towardZero x : ℝ) - x| < 1 := by
  unfold towardZero
  split_ifs <;> rw [abs_lt] <;> constructor
  · linarith [Int.lt_floor_add_one x]
  · linarith [Int.floor_le x]
  · linarith [Int.le_ceil x]
  · linarith [Int.ceil_lt_add_one x]

lemma towardZero_neg (x : ℝ) : towardZero (-x) = -towardZero x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [towardZero]
  by_cases hx : 0 ≤ x
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hnx : ¬0 ≤ -x := by simp only [not_le]; linarith
    simp [towardZero, hx, hnx, Int.ceil_neg]
  · have hx' : 0 ≤ -x := by linarith [le_of_not_ge hx]
    simp [towardZero, hx, hx', Int.floor_neg]

lemma measurable_towardZero : Measurable towardZero := by
  apply Measurable.ite (measurableSet_le measurable_const measurable_id)
  · exact Int.measurable_floor
  · exact Int.measurable_ceil

lemma measurable_gridClamp (n : ℕ) : Measurable (gridClamp n) := by
  exact measurable_const.max (measurable_id.min measurable_const)

lemma gridClamp_of_abs_le {n : ℕ} {x : ℝ} (h : |x| ≤ (n : ℝ)) :
    gridClamp n x = x := by
  rw [abs_le] at h
  simp [gridClamp, min_eq_left h.2, max_eq_right h.1]

lemma gridClamp_neg (n : ℕ) (x : ℝ) : gridClamp n (-x) = -gridClamp n x := by
  by_cases hx : 0 ≤ x
  · have hx0 : 0 ≤ min x (n : ℝ) := le_min hx (Nat.cast_nonneg n)
    have hnx : min (-x) (n : ℝ) = -x :=
      min_eq_left ((neg_nonpos.mpr hx).trans (Nat.cast_nonneg n))
    rw [gridClamp, gridClamp, hnx, max_eq_right ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans hx0)]
    simpa [min_comm] using max_neg_neg (n : ℝ) x
  · have hx' : x < 0 := lt_of_not_ge hx
    have hnx : 0 ≤ -x := by linarith
    have hnx0 : 0 ≤ min (-x) (n : ℝ) := le_min hnx (Nat.cast_nonneg n)
    have hmin : min x (n : ℝ) = x :=
      min_eq_left (hx'.le.trans (Nat.cast_nonneg n))
    rw [gridClamp, gridClamp, hmin,
      max_eq_right ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans hnx0)]
    calc
      min (-x) (n : ℝ) = min (n : ℝ) (-x) := min_comm _ _
      _ = -max (-(n : ℝ)) x := by
        simpa using congrArg (fun r : ℝ ↦ -r) (max_neg_neg (n : ℝ) (-x)).symm

lemma abs_gridClamp_le (n : ℕ) (x : ℝ) : |gridClamp n x| ≤ |x| := by
  by_cases hx : 0 ≤ x
  · have hx0 : 0 ≤ min x (n : ℝ) := le_min hx (Nat.cast_nonneg n)
    rw [gridClamp, max_eq_right ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans hx0), abs_of_nonneg hx0,
      abs_of_nonneg hx]
    exact min_le_left _ _
  · have hx' : x < 0 := lt_of_not_ge hx
    have hmin : min x (n : ℝ) = x :=
      min_eq_left (hx'.le.trans (Nat.cast_nonneg n))
    have hmax0 : max (-(n : ℝ)) x ≤ 0 :=
      max_le (neg_nonpos.mpr (Nat.cast_nonneg n)) hx'.le
    rw [gridClamp, hmin, abs_of_nonpos hmax0, abs_of_neg hx']
    exact neg_le_neg (le_max_right _ _)

lemma abs_gridClamp_le_bound (n : ℕ) (x : ℝ) : |gridClamp n x| ≤ (n : ℝ) := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg n))
    (min_le_right _ _)⟩

lemma measurable_physicalQuantizerIndex (n : ℕ) :
    Measurable (physicalQuantizerIndex n) := by
  exact measurable_towardZero.comp (measurable_const.mul (measurable_gridClamp n))

lemma measurable_physicalQuantizer (n : ℕ) : Measurable (physicalQuantizer n) := by
  exact (measurable_of_countable (fun z : ℤ ↦
    (z : ℝ) / ((2 : ℝ) ^ n))).comp (measurable_physicalQuantizerIndex n)

lemma norm_physicalQuantizer_le (n : ℕ) (x : ℝ) :
    ‖physicalQuantizer n x‖ ≤ ‖x‖ := by
  simp only [Real.norm_eq_abs, physicalQuantizer]
  have hn : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  rw [abs_div, abs_of_pos hn]
  apply (div_le_iff₀ hn).2
  calc
    |(physicalQuantizerIndex n x : ℝ)| =
        |(towardZero (((2 : ℝ) ^ n) * gridClamp n x) : ℝ)| := rfl
    _ ≤ |((2 : ℝ) ^ n) * gridClamp n x| := towardZero_abs_le _
    _ = ((2 : ℝ) ^ n) * |gridClamp n x| := by rw [abs_mul, abs_of_pos hn]
    _ ≤ ((2 : ℝ) ^ n) * |x| := mul_le_mul_of_nonneg_left (abs_gridClamp_le n x) hn.le
    _ = |x| * ((2 : ℝ) ^ n) := mul_comm _ _

lemma physicalQuantizerIndex_cast_abs_le (n : ℕ) (x : ℝ) :
    |(physicalQuantizerIndex n x : ℝ)| ≤ (physicalQuantizerBound n : ℝ) := by
  have hn : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  calc
    |(physicalQuantizerIndex n x : ℝ)| ≤
        |((2 : ℝ) ^ n) * gridClamp n x| := towardZero_abs_le _
    _ = ((2 : ℝ) ^ n) * |gridClamp n x| := by rw [abs_mul, abs_of_pos hn]
    _ ≤ ((2 : ℝ) ^ n) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (abs_gridClamp_le_bound n x) hn.le
    _ = (physicalQuantizerBound n : ℝ) := by
      simp [physicalQuantizerBound, Nat.cast_mul, Nat.cast_pow]
      ring

lemma physicalQuantizerIndex_mem_Icc (n : ℕ) (x : ℝ) :
    physicalQuantizerIndex n x ∈
      Set.Icc (-(physicalQuantizerBound n : ℤ)) (physicalQuantizerBound n : ℤ) := by
  have h := physicalQuantizerIndex_cast_abs_le n x
  rw [abs_le] at h
  constructor
  · exact_mod_cast h.1
  · exact_mod_cast h.2

/-- The real codomain is infinite, but the actual alphabet is explicitly
finite: all values come from a bounded integer interval. -/
lemma finite_range_physicalQuantizer (n : ℕ) :
    (Set.range (physicalQuantizer n)).Finite := by
  apply ((Set.finite_Icc (-(physicalQuantizerBound n : ℤ))
    (physicalQuantizerBound n : ℤ)).image
      (fun z : ℤ ↦ (z : ℝ) / ((2 : ℝ) ^ n))).subset
  rintro y ⟨x, rfl⟩
  exact ⟨physicalQuantizerIndex n x, physicalQuantizerIndex_mem_Icc n x, rfl⟩


/-- The finite real-valued output alphabet, packaged as a subtype for direct
use by finite-PMF channel constructions. -/
def PhysicalQuantizerAlphabet (n : ℕ) := Set.range (physicalQuantizer n)

instance physicalQuantizerAlphabet_nonempty (n : ℕ) : Nonempty (PhysicalQuantizerAlphabet n) :=
  ⟨⟨physicalQuantizer n 0, Set.mem_range_self 0⟩⟩

instance physicalQuantizerAlphabet_finite (n : ℕ) : Finite (PhysicalQuantizerAlphabet n) :=
  (finite_range_physicalQuantizer n).to_subtype

noncomputable instance physicalQuantizerAlphabet_fintype (n : ℕ) : Fintype (PhysicalQuantizerAlphabet n) :=
  Fintype.ofFinite _

/-- The same physical quantizer with its finite range made explicit in the
codomain. -/
def physicalQuantizerSymbol (n : ℕ) (x : ℝ) : PhysicalQuantizerAlphabet n :=
  ⟨physicalQuantizer n x, Set.mem_range_self x⟩

@[simp] lemma physicalQuantizerSymbol_val (n : ℕ) (x : ℝ) :
    (physicalQuantizerSymbol n x : ℝ) = physicalQuantizer n x := rfl

lemma measurable_physicalQuantizerSymbol (n : ℕ) :
    Measurable (physicalQuantizerSymbol n) :=
  (measurable_physicalQuantizer n).subtype_mk

lemma physicalQuantizer_sub_abs_lt (n : ℕ) (x : ℝ) (h : |x| ≤ (n : ℝ)) :
    |physicalQuantizer n x - x| < 1 / ((2 : ℝ) ^ n) := by
  have hn : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  simp only [physicalQuantizer, physicalQuantizerIndex, gridClamp_of_abs_le h]
  have heq : (towardZero (((2 : ℝ) ^ n) * x) : ℝ) / ((2 : ℝ) ^ n) - x =
      ((towardZero (((2 : ℝ) ^ n) * x) : ℝ) - ((2 : ℝ) ^ n) * x) /
        ((2 : ℝ) ^ n) := by
    field_simp
  rw [heq, abs_div, abs_of_pos hn]
  exact (div_lt_div_iff_of_pos_right hn).2 (towardZero_sub_abs_lt_one _)

lemma sq_norm_physicalQuantizer_le (n : ℕ) (x : ℝ) :
    ‖physicalQuantizer n x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_physicalQuantizer_le n x) 2

lemma physicalQuantizer_neg (n : ℕ) (x : ℝ) :
    physicalQuantizer n (-x) = -physicalQuantizer n x := by
  unfold physicalQuantizer physicalQuantizerIndex
  rw [gridClamp_neg, mul_neg, towardZero_neg, Int.cast_neg]
  ring


lemma gridClamp_of_ge {n : ℕ} {x : ℝ} (h : (n : ℝ) ≤ x) : gridClamp n x = n := by
  rw [gridClamp, min_eq_right h, max_eq_right]
  exact (neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg n)

lemma physicalQuantizerIndex_eq_natCast_of_ge {n : ℕ} {x : ℝ} (h : (n : ℝ) ≤ x) :
    physicalQuantizerIndex n x = ((2 ^ n * n : ℕ) : ℤ) := by
  have hsint : ((2 : ℝ) ^ n) * (n : ℝ) = ((2 ^ n * n : ℕ) : ℝ) := by simp
  rw [physicalQuantizerIndex, gridClamp_of_ge h, hsint]
  have hnonneg : 0 ≤ ((2 ^ n * n : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [towardZero, if_pos hnonneg, Int.floor_natCast]

lemma physicalQuantizer_eq_cutoff_of_ge {n : ℕ} {x : ℝ} (h : (n : ℝ) ≤ x) :
    physicalQuantizer n x = n := by
  rw [physicalQuantizer, physicalQuantizerIndex_eq_natCast_of_ge h]
  have hn : ((2 : ℝ) ^ n) ≠ 0 := ne_of_gt (pow_pos (by norm_num) n)
  norm_num [Nat.cast_mul, Nat.cast_pow]

lemma floor_floor_two_mul_div_two (a : ℝ) :
    ⌊((⌊(2 : ℝ) * a⌋ : ℝ) / (2 : ℕ))⌋ = ⌊a⌋ := by
  rw [Int.floor_div_natCast, Int.floor_intCast]
  exact Int.natCast_mul_floor_div_cancel (by norm_num : (2 : ℕ) ≠ 0) a

lemma towardZero_coarsen_of_nonneg (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    towardZero (((2 : ℝ) ^ n) *
      ((towardZero (((2 : ℝ) ^ (n + 1)) * a) : ℝ) / ((2 : ℝ) ^ (n + 1)))) =
      towardZero (((2 : ℝ) ^ n) * a) := by
  have hs : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hss : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := pow_pos (by norm_num) (n + 1)
  have hfine : 0 ≤ ((2 : ℝ) ^ (n + 1)) * a := mul_nonneg hss.le ha
  have hfineFloor : (0 : ℝ) ≤ (⌊((2 : ℝ) ^ (n + 1)) * a⌋ : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr hfine
  have hcoarse : 0 ≤ ((2 : ℝ) ^ n) *
      ((⌊((2 : ℝ) ^ (n + 1)) * a⌋ : ℝ) / ((2 : ℝ) ^ (n + 1))) :=
    mul_nonneg hs.le (div_nonneg hfineFloor hss.le)
  have ha' : 0 ≤ ((2 : ℝ) ^ n) * a := mul_nonneg hs.le ha
  simp only [towardZero, if_pos ha', if_pos hfine, if_pos hcoarse]
  have heq : ((2 : ℝ) ^ n) *
      ((⌊((2 : ℝ) ^ (n + 1)) * a⌋ : ℝ) / ((2 : ℝ) ^ (n + 1))) =
      ((⌊(2 : ℝ) * (((2 : ℝ) ^ n) * a)⌋ : ℝ) / (2 : ℕ)) := by
    rw [pow_succ]
    field_simp
    ring
  rw [heq, floor_floor_two_mul_div_two]


lemma le_physicalQuantizer_succ_of_nonneg_of_ge (n : ℕ) {x : ℝ}
    (hx : 0 ≤ x) (hnx : (n : ℝ) ≤ x) :
    (n : ℝ) ≤ physicalQuantizer (n + 1) x := by
  have hs : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := pow_pos (by norm_num) (n + 1)
  have hns : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
  have hc : (n : ℝ) ≤ gridClamp (n + 1) x :=
    (le_min hnx hns).trans (le_max_right _ _)
  have hc0 : 0 ≤ gridClamp (n + 1) x := (Nat.cast_nonneg n).trans hc
  have hfloor : ((n * 2 ^ (n + 1) : ℕ) : ℤ) ≤ physicalQuantizerIndex (n + 1) x := by
    rw [physicalQuantizerIndex, towardZero, if_pos (mul_nonneg hs.le hc0)]
    apply Int.le_floor.2
    have hmul : ((2 : ℝ) ^ (n + 1)) * (n : ℝ) ≤
        ((2 : ℝ) ^ (n + 1)) * gridClamp (n + 1) x :=
      mul_le_mul_of_nonneg_left hc hs.le
    simpa [Nat.cast_mul, Nat.cast_pow, mul_comm] using hmul
  apply (le_div_iff₀ hs).2
  change (n : ℝ) * ((2 : ℝ) ^ (n + 1)) ≤ (physicalQuantizerIndex (n + 1) x : ℝ)
  exact_mod_cast hfloor

lemma physicalQuantizer_comp_succ_of_nonneg_of_le (n : ℕ) {x : ℝ}
    (hx : 0 ≤ x) (hxn : x ≤ (n : ℝ)) :
    physicalQuantizer n (physicalQuantizer (n + 1) x) = physicalQuantizer n x := by
  have hxabs : |x| ≤ (n : ℝ) := by rwa [abs_of_nonneg hx]
  have hns : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
  have hxabsFine : |x| ≤ (n + 1 : ℕ) := hxabs.trans hns
  have hyabs : |physicalQuantizer (n + 1) x| ≤ (n : ℝ) := by
    have hnorm := norm_physicalQuantizer_le (n + 1) x
    simp only [Real.norm_eq_abs, abs_of_nonneg hx] at hnorm
    exact hnorm.trans hxn
  have hyabs' : |(towardZero (((2 : ℝ) ^ (n + 1)) * gridClamp (n + 1) x) : ℝ) /
      ((2 : ℝ) ^ (n + 1))| ≤ (n : ℝ) := hyabs
  unfold physicalQuantizer physicalQuantizerIndex
  rw [gridClamp_of_abs_le hyabs', gridClamp_of_abs_le hxabsFine,
    gridClamp_of_abs_le hxabs, towardZero_coarsen_of_nonneg n hx]

lemma physicalQuantizer_comp_succ_of_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    physicalQuantizer n (physicalQuantizer (n + 1) x) = physicalQuantizer n x := by
  by_cases hxn : x ≤ (n : ℝ)
  · exact physicalQuantizer_comp_succ_of_nonneg_of_le n hx hxn
  · have hnx : (n : ℝ) ≤ x := le_of_lt (lt_of_not_ge hxn)
    have hy := le_physicalQuantizer_succ_of_nonneg_of_ge n hx hnx
    rw [physicalQuantizer_eq_cutoff_of_ge hy, physicalQuantizer_eq_cutoff_of_ge hnx]

lemma physicalQuantizer_comp_succ (n : ℕ) (x : ℝ) :
    physicalQuantizer n (physicalQuantizer (n + 1) x) = physicalQuantizer n x := by
  by_cases hx : 0 ≤ x
  · exact physicalQuantizer_comp_succ_of_nonneg n hx
  · have hx' : 0 ≤ -x := by linarith [lt_of_not_ge hx]
    have hpos := physicalQuantizer_comp_succ_of_nonneg n hx'
    have hnegSucc : physicalQuantizer (n + 1) x = -physicalQuantizer (n + 1) (-x) := by
      simpa using physicalQuantizer_neg (n + 1) (-x)
    calc
      physicalQuantizer n (physicalQuantizer (n + 1) x) =
          physicalQuantizer n (-physicalQuantizer (n + 1) (-x)) :=
        congrArg (physicalQuantizer n) hnegSucc
      _ = -physicalQuantizer n (physicalQuantizer (n + 1) (-x)) :=
        physicalQuantizer_neg n _
      _ = -physicalQuantizer n (-x) := congrArg (fun r : ℝ ↦ -r) hpos
      _ = physicalQuantizer n x := by simpa using (physicalQuantizer_neg n (-x)).symm

lemma monotone_comap_physicalQuantizer :
    Monotone (fun n ↦ MeasurableSpace.comap (physicalQuantizer n) inferInstance) := by
  apply monotone_nat_of_le_succ
  intro n
  apply MeasurableSpace.comap_le_comap_of_eq_comp (physicalQuantizer n)
    (measurable_physicalQuantizer n)
  funext x
  exact (physicalQuantizer_comp_succ n x).symm

lemma tendsto_one_div_two_pow :
    Tendsto (fun n : ℕ ↦ 1 / ((2 : ℝ) ^ n)) atTop (nhds 0) := by
  simpa only [one_div_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))

lemma tendsto_physicalQuantizer (x : ℝ) :
    Tendsto (fun n ↦ physicalQuantizer n x) atTop (nhds x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  have hcut : ∀ᶠ n : ℕ in atTop, |x| ≤ (n : ℝ) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.trans (by exact_mod_cast hn)
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((2 : ℝ) ^ n) < ε :=
    tendsto_one_div_two_pow.eventually (Iio_mem_nhds hε)
  rcases eventually_atTop.1 (hcut.and hsmall) with ⟨M, hM⟩
  refine ⟨M, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  exact (physicalQuantizer_sub_abs_lt n x (hM n hn).1).trans (hM n hn).2


lemma iSup_comap_physicalQuantizer :
    (⨆ n, MeasurableSpace.comap (physicalQuantizer n) Real.measurableSpace) =
      Real.measurableSpace := by
  apply le_antisymm
  · apply iSup_le
    intro n
    exact (measurable_physicalQuantizer n).comap_le
  · have hq (n : ℕ) : @Measurable ℝ ℝ
        (⨆ k, MeasurableSpace.comap (physicalQuantizer k) Real.measurableSpace)
        Real.measurableSpace (physicalQuantizer n) := by
      apply measurable_iff_comap_le.mpr
      exact le_iSup
        (fun k ↦ MeasurableSpace.comap (physicalQuantizer k) Real.measurableSpace) n
    have hlim : Tendsto (fun n x ↦ physicalQuantizer n x) atTop (nhds id) := by
      rw [tendsto_pi_nhds]
      intro x
      exact tendsto_physicalQuantizer x
    have hid : @Measurable ℝ ℝ
        (⨆ k, MeasurableSpace.comap (physicalQuantizer k) Real.measurableSpace)
        Real.measurableSpace id :=
      @measurable_of_tendsto_metrizable ℝ ℝ
        (⨆ k, MeasurableSpace.comap (physicalQuantizer k) Real.measurableSpace)
        inferInstance inferInstance Real.measurableSpace inferInstance
        (fun n x ↦ physicalQuantizer n x) id hq hlim
    simpa only [MeasurableSpace.comap_id] using
      (measurable_iff_comap_le.mp hid)

/-- Joint input-and-output quantization by actual finite subsets of the real
line recovers the full mutual information.  No Gaussian or continuous law is
assumed for `ρ`. -/
theorem tendsto_jointMutualInformation_physicalQuantizer
    (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ]
    (hρ : ρ ≪ (ρ.map Prod.fst).prod (ρ.map Prod.snd)) :
    Tendsto (fun n ↦ GaussianZ.jointMutualInformation
      (ρ.map (Prod.map (physicalQuantizer n) (physicalQuantizer n)))) atTop
      (nhds (GaussianZ.jointMutualInformation ρ)) := by
  exact tendsto_jointMutualInformation_map_prodMap ρ physicalQuantizer physicalQuantizer
    (fun n ↦ measurable_iff_comap_le.mp (measurable_physicalQuantizer n))
    (fun n ↦ measurable_iff_comap_le.mp (measurable_physicalQuantizer n))
    monotone_comap_physicalQuantizer monotone_comap_physicalQuantizer
    iSup_comap_physicalQuantizer iSup_comap_physicalQuantizer hρ

/-- A physical scalar Gaussian-noise channel, with an arbitrary probability
law on its real input, admits finite real input/output quantizations whose
mutual information approaches the full channel information. -/
theorem tendsto_jointMutualInformation_awgnJoint_physicalQuantizer
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (fun n ↦ GaussianZ.jointMutualInformation
      ((GaussianZ.awgnJoint μ v).map
        (Prod.map (physicalQuantizer n) (physicalQuantizer n)))) atTop
      (nhds (GaussianZ.jointMutualInformation (GaussianZ.awgnJoint μ v))) := by
  apply tendsto_jointMutualInformation_physicalQuantizer
  have hfst : (GaussianZ.awgnJoint μ v).map Prod.fst = μ := by
    change (GaussianZ.awgnJoint μ v).fst = μ
    rw [← GaussianZ.compProd_awgnKernel μ v]
    exact Measure.fst_compProd μ (GaussianZ.awgnKernel v)
  rw [hfst]
  exact GaussianZ.awgnJoint_absolutelyContinuous_prod_marginals μ hv

/-- For scalar Gaussian input, the limit is the exact AWGN capacity
expression.  The quantized maps themselves remain finite-valued and
power-shrinking; no selected codeword is asserted to be Gaussian. -/
theorem tendsto_jointMutualInformation_gaussianAWGN_physicalQuantizer (v : ℝ≥0) :
    Tendsto (fun n ↦ GaussianZ.jointMutualInformation
      ((GaussianZ.awgnJoint (gaussianReal 0 v) 1).map
        (Prod.map (physicalQuantizer n) (physicalQuantizer n)))) atTop
      (nhds (ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + (v : ℝ))))) := by
  have h := tendsto_jointMutualInformation_physicalQuantizer
    (GaussianZ.awgnJoint (gaussianReal 0 v) 1)
    (awgnJoint_gaussian_absolutelyContinuous_prod_marginals v)
  have hlimit : GaussianZ.jointMutualInformation
      (GaussianZ.awgnJoint (gaussianReal 0 v) 1) =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + (v : ℝ))) := by
    rw [← toReal_jointMutualInformation_awgnJoint_gaussian v,
      ENNReal.ofReal_toReal (jointMutualInformation_awgnJoint_gaussian_ne_top v)]
  simpa only [hlimit] using h





/-- Packing the values in a range subtype does not change the generated
σ-algebra. -/
lemma comap_physicalQuantizerSymbol (n : ℕ) :
    MeasurableSpace.comap (physicalQuantizerSymbol n) inferInstance =
      MeasurableSpace.comap (physicalQuantizer n) inferInstance := by
  rw [show physicalQuantizer n =
      (fun x : PhysicalQuantizerAlphabet n ↦ (x : ℝ)) ∘ physicalQuantizerSymbol n from rfl,
    ← MeasurableSpace.comap_comp]
  rfl

/-- Finite-type version of joint real quantization, directly suitable for
finite-PMF channels. -/
theorem tendsto_jointMutualInformation_physicalQuantizerSymbol
    (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ]
    (hρ : ρ ≪ (ρ.map Prod.fst).prod (ρ.map Prod.snd)) :
    Tendsto (fun n ↦ GaussianZ.jointMutualInformation
      (ρ.map (Prod.map (physicalQuantizerSymbol n) (physicalQuantizerSymbol n)))) atTop
      (nhds (GaussianZ.jointMutualInformation ρ)) := by
  apply tendsto_jointMutualInformation_map_prodMap ρ
    physicalQuantizerSymbol physicalQuantizerSymbol
  · intro n
    rw [comap_physicalQuantizerSymbol]
    exact measurable_iff_comap_le.mp (measurable_physicalQuantizer n)
  · intro n
    rw [comap_physicalQuantizerSymbol]
    exact measurable_iff_comap_le.mp (measurable_physicalQuantizer n)
  · simpa only [comap_physicalQuantizerSymbol] using monotone_comap_physicalQuantizer
  · simpa only [comap_physicalQuantizerSymbol] using monotone_comap_physicalQuantizer
  · simpa only [comap_physicalQuantizerSymbol] using iSup_comap_physicalQuantizer
  · simpa only [comap_physicalQuantizerSymbol] using iSup_comap_physicalQuantizer
  · exact hρ

/-- Arbitrary-input AWGN information convergence in the explicitly finite
input and output alphabets. -/
theorem tendsto_jointMutualInformation_awgnJoint_physicalQuantizerSymbol
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (fun n ↦ GaussianZ.jointMutualInformation
      ((GaussianZ.awgnJoint μ v).map
        (Prod.map (physicalQuantizerSymbol n) (physicalQuantizerSymbol n)))) atTop
      (nhds (GaussianZ.jointMutualInformation (GaussianZ.awgnJoint μ v))) := by
  apply tendsto_jointMutualInformation_physicalQuantizerSymbol
  have hfst : (GaussianZ.awgnJoint μ v).map Prod.fst = μ := by
    change (GaussianZ.awgnJoint μ v).fst = μ
    rw [← GaussianZ.compProd_awgnKernel μ v]
    exact Measure.fst_compProd μ (GaussianZ.awgnKernel v)
  rw [hfst]
  exact GaussianZ.awgnJoint_absolutelyContinuous_prod_marginals μ hv

/-- Gaussian AWGN capacity as a limit of information in explicitly finite
real-valued input/output alphabets. -/
theorem tendsto_jointMutualInformation_gaussianAWGN_physicalQuantizerSymbol (v : ℝ≥0) :
    Tendsto (fun n ↦ GaussianZ.jointMutualInformation
      ((GaussianZ.awgnJoint (gaussianReal 0 v) 1).map
        (Prod.map (physicalQuantizerSymbol n) (physicalQuantizerSymbol n)))) atTop
      (nhds (ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + (v : ℝ))))) := by
  have h := tendsto_jointMutualInformation_physicalQuantizerSymbol
    (GaussianZ.awgnJoint (gaussianReal 0 v) 1)
    (awgnJoint_gaussian_absolutelyContinuous_prod_marginals v)
  have hlimit : GaussianZ.jointMutualInformation
      (GaussianZ.awgnJoint (gaussianReal 0 v) 1) =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + (v : ℝ))) := by
    rw [← toReal_jointMutualInformation_awgnJoint_gaussian v,
      ENNReal.ofReal_toReal (jointMutualInformation_awgnJoint_gaussian_ne_top v)]
  simpa only [hlimit] using h

#print axioms GaussianZ.InformationApproximation.tendsto_jointMutualInformation_physicalQuantizerSymbol
#print axioms GaussianZ.InformationApproximation.tendsto_jointMutualInformation_awgnJoint_physicalQuantizerSymbol
#print axioms GaussianZ.InformationApproximation.tendsto_jointMutualInformation_gaussianAWGN_physicalQuantizerSymbol

/-- Exact physical law after quantization: the first coordinate quantizes the
sent real input and the second quantizes the same input plus the independent
Gaussian noise. -/
lemma awgnJoint_map_prodMap_physicalQuantizer (μ : Measure ℝ) (v : ℝ≥0) (n : ℕ) :
    (GaussianZ.awgnJoint μ v).map
      (Prod.map (physicalQuantizer n) (physicalQuantizer n)) =
      (μ.prod (gaussianReal 0 v)).map (fun p ↦
        (physicalQuantizer n p.1, physicalQuantizer n (p.1 + p.2))) := by
  rw [GaussianZ.awgnJoint, Measure.map_map
    ((measurable_physicalQuantizer n).prodMap (measurable_physicalQuantizer n))
    (MeasurableEquiv.shearAddRight ℝ).measurable]
  rfl

/-- Quantization preserves integrability of expected square under the same
finite-second-moment hypothesis. -/
lemma integrable_sq_norm_physicalQuantizer (μ : Measure ℝ) (n : ℕ)
    (h : Integrable (fun x ↦ ‖x‖ ^ 2) μ) :
    Integrable (fun x ↦ ‖physicalQuantizer n x‖ ^ 2) μ := by
  apply h.mono' ((measurable_physicalQuantizer n).norm.pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_norm_physicalQuantizer_le n x

/-- Expected scalar power cannot increase under the physical quantizer. -/
lemma integral_sq_norm_physicalQuantizer_le (μ : Measure ℝ) (n : ℕ)
    (h : Integrable (fun x ↦ ‖x‖ ^ 2) μ) :
    (∫ x, ‖physicalQuantizer n x‖ ^ 2 ∂μ) ≤ ∫ x, ‖x‖ ^ 2 ∂μ := by
  exact integral_mono (integrable_sq_norm_physicalQuantizer μ n h) h
    (fun x ↦ sq_norm_physicalQuantizer_le n x)

#print axioms GaussianZ.InformationApproximation.awgnJoint_map_prodMap_physicalQuantizer
#print axioms GaussianZ.InformationApproximation.integral_sq_norm_physicalQuantizer_le

#print axioms GaussianZ.InformationApproximation.finite_range_physicalQuantizer
#print axioms GaussianZ.InformationApproximation.measurable_physicalQuantizerSymbol
#print axioms GaussianZ.InformationApproximation.norm_physicalQuantizer_le
#print axioms GaussianZ.InformationApproximation.physicalQuantizer_comp_succ
#print axioms GaussianZ.InformationApproximation.tendsto_jointMutualInformation_physicalQuantizer
#print axioms GaussianZ.InformationApproximation.tendsto_jointMutualInformation_awgnJoint_physicalQuantizer
#print axioms GaussianZ.InformationApproximation.tendsto_jointMutualInformation_gaussianAWGN_physicalQuantizer

end

end GaussianZ.InformationApproximation
