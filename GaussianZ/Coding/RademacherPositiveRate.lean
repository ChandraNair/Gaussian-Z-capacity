import GaussianZ.Coding.AsymptoticAssembly

/-!
# Positive-rate exact-energy Rademacher codebooks

This file supplies a concrete finite-ensemble selection argument for the public
Gaussian-superposition operational model.  It does not assert a capacity
region theorem.
-/

namespace GaussianZ.PositiveRateBase

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode


/-- Binary phase with amplitude `t`. -/
def phase (t : ℝ) (b : Bool) : ℝ := if b then t else -t

/-- A finite Rademacher codebook realization, indexed by signs for every
message and coordinate. -/
noncomputable def rademacherCode {M n : ℕ} (t : ℝ)
    (s : Fin M → Fin n → Bool) : Fin M → Block n :=
  fun w ↦ WithLp.toLp 2 (fun i ↦ phase t (s w i))

/-- The scalar exponential factor contributed by one coordinate. -/
noncomputable def coordinateFactor (t : ℝ) (b d : Bool) : ℝ :=
  Real.exp (-(phase t b - phase t d) ^ 2 / 8)

/-- The one-coordinate average over independent uniform phases. -/
noncomputable def coordinateMean (t : ℝ) : ℝ :=
  (1 + Real.exp (-(t ^ 2) / 2)) / 2


/-- Transpose a coordinate-major sign realization into a codebook. -/
noncomputable def transposedRademacherCode {M n : ℕ} (t : ℝ)
    (s : Fin n → Fin M → Bool) : Fin M → Block n :=
  rademacherCode t (fun w i ↦ s i w)

lemma phase_sq (t : ℝ) (b : Bool) : phase t b ^ 2 = t ^ 2 := by
  cases b <;> simp [phase]

lemma rademacherCode_norm_sq {M n : ℕ} (t : ℝ)
    (s : Fin M → Fin n → Bool) (w : Fin M) :
    ‖rademacherCode t s w‖ ^ 2 = (n : ℝ) * t ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [rademacherCode, phase_sq]

lemma rademacherCode_norm_sq_le {M n : ℕ} {t P : ℝ} (ht : t ^ 2 ≤ P)
    (s : Fin M → Fin n → Bool) (w : Fin M) :
    ‖rademacherCode t s w‖ ^ 2 ≤ (n : ℝ) * P := by
  rw [rademacherCode_norm_sq]
  exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)

lemma rademacherCode_pair_exp {M n : ℕ} (t : ℝ)
    (s : Fin M → Fin n → Bool) (w j : Fin M) :
    Real.exp (-‖rademacherCode t s j - rademacherCode t s w‖ ^ 2 / 8) =
      ∏ i, coordinateFactor t (s j i) (s w i) := by
  have hnorm : ‖rademacherCode t s j - rademacherCode t s w‖ ^ 2 =
      ∑ i, (phase t (s j i) - phase t (s w i)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hnorm]
  simp only [coordinateFactor, ← Real.exp_sum]
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- Averages of coordinatewise products over a finite product of nonempty
finite types factor into the product of the coordinate averages. -/
lemma expect_pi_prod {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (f : ι → κ → ℝ) :
    (𝔼 x : ι → κ, ∏ i, f i (x i)) = ∏ i, 𝔼 b : κ, f i b := by
  classical
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_pi, Nat.cast_prod,
    ← Fintype.prod_sum, Finset.prod_div_distrib]

/-- The one-coordinate two-phase average has the advertised closed form. -/
lemma coordinateFactor_mean (t : ℝ) :
    (𝔼 b : Bool, 𝔼 d : Bool, coordinateFactor t b d) = coordinateMean t := by
  simp [Finset.expect, NNRat.smul_def, coordinateFactor, coordinateMean, phase]
  ring_nf


/-- Two distinct evaluations of a uniformly random finite function are two
independent uniform values.  This is formulated as a finite-average identity,
with no external probabilistic existence assertion. -/
lemma expect_eval_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j w : ι) (hwj : w ≠ j) (F : Bool → Bool → ℝ) :
    (𝔼 s : ι → Bool, F (s j) (s w)) = 𝔼 b : Bool, 𝔼 d : Bool, F b d := by
  classical
  let w' : {u : ι // u ≠ j} := ⟨w, hwj⟩
  calc
    (𝔼 s : ι → Bool, F (s j) (s w)) =
        𝔼 p : Bool × ({u : ι // u ≠ j} → Bool), F p.1 (p.2 w') := by
      exact Fintype.expect_equiv (Equiv.funSplitAt j Bool) _ _ (fun _ ↦ rfl)
    _ = 𝔼 b : Bool, 𝔼 r : {u : ι // u ≠ j} → Bool, F b (r w') := by
      rw [← Finset.univ_product_univ]
      exact Finset.expect_product (Finset.univ : Finset Bool)
        (Finset.univ : Finset ({u : ι // u ≠ j} → Bool))
        (fun p ↦ F p.1 (p.2 w'))
    _ = 𝔼 b : Bool, 𝔼 q : Bool × ({u : {u : ι // u ≠ j} // u ≠ w'} → Bool),
        F b q.1 := by
      apply Finset.expect_congr rfl
      intro b _
      exact Fintype.expect_equiv (Equiv.funSplitAt w' Bool) _ _ (fun _ ↦ rfl)
    _ = 𝔼 b : Bool, 𝔼 d : Bool,
        𝔼 _r : {u : {u : ι // u ≠ j} // u ≠ w'} → Bool, F b d := by
      apply Finset.expect_congr rfl
      intro b _
      rw [← Finset.univ_product_univ]
      exact Finset.expect_product (Finset.univ : Finset Bool)
        (Finset.univ : Finset ({u : {u : ι // u ≠ j} // u ≠ w'} → Bool))
        (fun q ↦ F b q.1)
    _ = 𝔼 b : Bool, 𝔼 d : Bool, F b d := by simp

lemma transposedRademacherCode_pair_exp_mean {M n : ℕ} (t : ℝ)
    (w j : Fin M) (hwj : j ≠ w) :
    (𝔼 s : Fin n → Fin M → Bool,
      Real.exp (-‖transposedRademacherCode t s j -
        transposedRademacherCode t s w‖ ^ 2 / 8)) = coordinateMean t ^ n := by
  unfold transposedRademacherCode
  simp_rw [rademacherCode_pair_exp]
  refine (expect_pi_prod (fun (i : Fin n) (v : Fin M → Bool) ↦
    coordinateFactor t (v j) (v w))).trans ?_
  simp_rw [expect_eval_pair j w hwj.symm, coordinateFactor_mean]
  exact Fin.prod_const n (coordinateMean t)


lemma expect_firstPairwiseBound_le {M n : ℕ} [NeZero M] (t : ℝ) :
    (𝔼 s : Fin n → Fin M → Bool,
      firstPairwiseBound (transposedRademacherCode t s)) ≤
        (M : ℝ) * coordinateMean t ^ n := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  calc
    (𝔼 s : Fin n → Fin M → Bool,
        firstPairwiseBound (transposedRademacherCode t s)) =
        (M : ℝ)⁻¹ * ∑ w : Fin M, ∑ j ∈ Finset.univ.erase w,
          (𝔼 s : Fin n → Fin M → Bool,
            Real.exp (-‖transposedRademacherCode t s j -
              transposedRademacherCode t s w‖ ^ 2 / 8)) := by
      simp only [firstPairwiseBound, ← Finset.mul_expect, Finset.expect_sum_comm]
    _ = (M : ℝ)⁻¹ * ∑ w : Fin M, ∑ _j ∈ Finset.univ.erase w,
          coordinateMean t ^ n := by
      congr 1
      apply Finset.sum_congr rfl
      intro w _
      apply Finset.sum_congr rfl
      intro j hj
      exact transposedRademacherCode_pair_exp_mean t w j
        (Finset.mem_erase.mp hj).1
    _ = ((M - 1 : ℕ) : ℝ) * coordinateMean t ^ n := by
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))]
      field_simp
    _ ≤ (M : ℝ) * coordinateMean t ^ n := by
      have hMn : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))]
        norm_num
      have hmean₀ : 0 ≤ coordinateMean t := by
        unfold coordinateMean
        positivity
      have hmean : 0 ≤ coordinateMean t ^ n := pow_nonneg hmean₀ n
      exact mul_le_mul_of_nonneg_right hMn hmean


lemma jointPairwiseBound_singleton_zero {M n : ℕ} [NeZero M]
    (a : ℝ) (c : Fin M → Block n) :
    jointPairwiseBound a c (fun _ : Fin 1 ↦ 0) =
      firstPairwiseBound (fun w ↦ a • c w) := by
  unfold jointPairwiseBound firstPairwiseBound
  simp [superposedCodeword, finProdFinEquiv]
  left
  let e : Fin (M * 1) ≃ Fin M := finCongr (Nat.mul_one M)
  rw [← Equiv.sum_comp e (fun x : Fin M ↦ ∑ y : Fin M,
    Real.exp (-‖a • c y - a • c x‖ ^ 2 / 8))]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp e (fun y : Fin M ↦
    Real.exp (-‖a • c y - a • c (e x)‖ ^ 2 / 8))]
  apply Finset.sum_congr rfl
  intro y _
  have hx : x.divNat = e x := by ext; simp [e]
  have hy : y.divNat = e y := by ext; simp [e]
  rw [hx, hy]


lemma smul_transposedRademacherCode {M n : ℕ} (a t : ℝ)
    (s : Fin n → Fin M → Bool) :
    (fun w ↦ a • transposedRademacherCode t s w) =
      transposedRademacherCode (a * t) s := by
  funext w
  ext i
  cases s i w <;> simp [transposedRademacherCode, rademacherCode, phase]

lemma expect_jointPairwiseBound_le {M n : ℕ} [NeZero M] (a t : ℝ) :
    (𝔼 s : Fin n → Fin M → Bool,
      jointPairwiseBound a (transposedRademacherCode t s) (fun _ : Fin 1 ↦ 0)) ≤
        (M : ℝ) * coordinateMean (a * t) ^ n := by
  calc
    (𝔼 s : Fin n → Fin M → Bool,
        jointPairwiseBound a (transposedRademacherCode t s) (fun _ : Fin 1 ↦ 0)) =
        𝔼 s : Fin n → Fin M → Bool,
          firstPairwiseBound (transposedRademacherCode (a * t) s) := by
      apply Finset.expect_congr rfl
      intro s _
      rw [jointPairwiseBound_singleton_zero, smul_transposedRademacherCode]
    _ ≤ (M : ℝ) * coordinateMean (a * t) ^ n := expect_firstPairwiseBound_le _

lemma firstPairwiseBound_nonneg {M n : ℕ} [NeZero M] (c : Fin M → Block n) :
    0 ≤ firstPairwiseBound c := by
  unfold firstPairwiseBound
  positivity

lemma jointPairwiseBound_nonneg {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂]
    (a : ℝ) (c₁ : Fin M₁ → Block n) (c₂ : Fin M₂ → Block n) :
    0 ≤ jointPairwiseBound a c₁ c₂ := by
  unfold jointPairwiseBound
  positivity

/-- One realization simultaneously controls both public pairwise majorants.
The selected codewords retain exact block energy `n*t²`. -/
lemma exists_simultaneous_rademacher_bounds {M n : ℕ} [NeZero M] (a t : ℝ) :
    ∃ s : Fin n → Fin M → Bool,
      firstPairwiseBound (transposedRademacherCode t s) +
        jointPairwiseBound a (transposedRademacherCode t s) (fun _ : Fin 1 ↦ 0) ≤
      (M : ℝ) * coordinateMean t ^ n + (M : ℝ) * coordinateMean (a * t) ^ n := by
  have h : (𝔼 s : Fin n → Fin M → Bool,
      (firstPairwiseBound (transposedRademacherCode t s) +
        jointPairwiseBound a (transposedRademacherCode t s) (fun _ : Fin 1 ↦ 0))) ≤
      (M : ℝ) * coordinateMean t ^ n + (M : ℝ) * coordinateMean (a * t) ^ n := by
    rw [Finset.expect_add_distrib]
    exact add_le_add (expect_firstPairwiseBound_le t) (expect_jointPairwiseBound_le a t)
  obtain ⟨s, _, hs⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h
  exact ⟨s, hs⟩


/-- Exponentially many messages, with integer rounding performed only on the
base-two exponent. -/
noncomputable def floorPowTwoCard (α : ℝ) (n : ℕ) : ℕ := 2 ^ ⌊α * (n : ℝ)⌋₊

instance floorPowTwoCard_neZero (α : ℝ) (n : ℕ) : NeZero (floorPowTwoCard α n) :=
  ⟨pow_ne_zero _ (by decide)⟩

lemma floorPowTwoCard_rate {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun n ↦ Real.log (floorPowTwoCard α n) / (n : ℝ)) atTop
      (nhds (α * Real.log 2)) := by
  have hfloor : Tendsto (fun n : ℕ ↦ (⌊α * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop
      (nhds α) := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hα).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  convert hfloor.mul_const (Real.log 2) using 1
  ext n
  simp only [floorPowTwoCard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  ring_nf

lemma floorPowTwoCard_mul_pow_eq_exp {α q : ℝ} (hq : 0 < q) (n : ℕ) :
    (floorPowTwoCard α n : ℝ) * q ^ n = Real.exp
      ((⌊α * (n : ℝ)⌋₊ : ℝ) * Real.log 2 + (n : ℝ) * Real.log q) := by
  rw [floorPowTwoCard, Nat.cast_pow, Nat.cast_ofNat, Real.exp_add,
    Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    Real.exp_log hq]

lemma tendsto_floorPowTwoCard_mul_pow_zero {α q : ℝ}
    (hα : 0 ≤ α) (hq : 0 < q) (hdecay : α * Real.log 2 + Real.log q < 0) :
    Tendsto (fun n ↦ (floorPowTwoCard α n : ℝ) * q ^ n) atTop (nhds 0) := by
  have hfloor : Tendsto (fun n : ℕ ↦ (⌊α * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop
      (nhds α) := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hα).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hratio : Tendsto (fun n : ℕ ↦ (⌊α * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) *
      Real.log 2 + Real.log q) atTop (nhds (α * Real.log 2 + Real.log q)) :=
    hfloor.mul_const _ |>.add_const _
  have hmul := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_neg hdecay hratio
  have hexponent : Tendsto (fun n : ℕ ↦ (⌊α * (n : ℝ)⌋₊ : ℝ) * Real.log 2 +
      (n : ℝ) * Real.log q) atTop atBot := by
    apply hmul.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    field_simp
  exact (Real.tendsto_exp_atBot.comp hexponent).congr'
    (Filter.Eventually.of_forall fun n ↦ (floorPowTwoCard_mul_pow_eq_exp hq n).symm)

lemma coordinateMean_pos (t : ℝ) : 0 < coordinateMean t := by
  unfold coordinateMean
  positivity

lemma coordinateMean_lt_one {t : ℝ} (ht : t ≠ 0) : coordinateMean t < 1 := by
  have hexp : Real.exp (-(t ^ 2) / 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero ht)) (by norm_num)
  unfold coordinateMean
  linarith


/-- A concrete base-two exponent sized simultaneously for the first-receiver
and joint-cloud pairwise exponents. -/
noncomputable def rademacherExponent (a t : ℝ) : ℝ :=
  min (-Real.log (coordinateMean t)) (-Real.log (coordinateMean (a * t))) /
    (2 * Real.log 2)

noncomputable def rademacherRate (a t : ℝ) : ℝ :=
  rademacherExponent a t * Real.log 2

lemma rademacherExponent_pos {a t : ℝ} (ha : a ≠ 0) (ht : t ≠ 0) :
    0 < rademacherExponent a t := by
  have hq : Real.log (coordinateMean t) < 0 :=
    Real.log_neg (coordinateMean_pos t) (coordinateMean_lt_one ht)
  have hqa : Real.log (coordinateMean (a * t)) < 0 :=
    Real.log_neg (coordinateMean_pos (a * t)) (coordinateMean_lt_one (mul_ne_zero ha ht))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold rademacherExponent
  exact div_pos (lt_min (neg_pos.mpr hq) (neg_pos.mpr hqa)) (by positivity)

lemma rademacherExponent_decay {a t q : ℝ} (hq : Real.log q < 0)
    (hmin : min (-Real.log (coordinateMean t)) (-Real.log (coordinateMean (a * t)))
      ≤ -Real.log q) :
    rademacherExponent a t * Real.log 2 + Real.log q < 0 := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hid : rademacherExponent a t * Real.log 2 =
      min (-Real.log (coordinateMean t)) (-Real.log (coordinateMean (a * t))) / 2 := by
    unfold rademacherExponent
    field_simp
  rw [hid]
  have hhalf : min (-Real.log (coordinateMean t)) (-Real.log (coordinateMean (a * t))) / 2 ≤
      -Real.log q / 2 := div_le_div_of_nonneg_right hmin (by norm_num)
  have hle : min (-Real.log (coordinateMean t)) (-Real.log (coordinateMean (a * t))) / 2 +
      Real.log q ≤ -Real.log q / 2 + Real.log q := add_le_add hhalf (le_refl _)
  linarith

lemma rademacherExponent_decay₁ {a t : ℝ} (_ha : a ≠ 0) (ht : t ≠ 0) :
    rademacherExponent a t * Real.log 2 + Real.log (coordinateMean t) < 0 := by
  apply rademacherExponent_decay
  · exact Real.log_neg (coordinateMean_pos t) (coordinateMean_lt_one ht)
  · exact min_le_left _ _

lemma rademacherExponent_decay₂ {a t : ℝ} (ha : a ≠ 0) (ht : t ≠ 0) :
    rademacherExponent a t * Real.log 2 + Real.log (coordinateMean (a * t)) < 0 := by
  apply rademacherExponent_decay
  · exact Real.log_neg (coordinateMean_pos (a * t)) (coordinateMean_lt_one (mul_ne_zero ha ht))
  · exact min_le_right _ _

/-- A selected realization at each blocklength and each explicit message
cardinality. -/
noncomputable def selectedSigns (a t : ℝ) (n : ℕ) :
    Fin n → Fin (floorPowTwoCard (rademacherExponent a t) n) → Bool :=
  Classical.choose (exists_simultaneous_rademacher_bounds
    (M := floorPowTwoCard (rademacherExponent a t) n) (n := n) a t)

lemma selectedSigns_spec (a t : ℝ) (n : ℕ) :
    firstPairwiseBound (transposedRademacherCode t (selectedSigns a t n)) +
      jointPairwiseBound a (transposedRademacherCode t (selectedSigns a t n))
        (fun _ : Fin 1 ↦ 0) ≤
    (floorPowTwoCard (rademacherExponent a t) n : ℝ) * coordinateMean t ^ n +
    (floorPowTwoCard (rademacherExponent a t) n : ℝ) * coordinateMean (a * t) ^ n :=
  Classical.choose_spec (exists_simultaneous_rademacher_bounds
    (M := floorPowTwoCard (rademacherExponent a t) n) (n := n) a t)

noncomputable def selectedRademacherCode (a t : ℝ) (n : ℕ) :
    Fin (floorPowTwoCard (rademacherExponent a t) n) → Block n :=
  transposedRademacherCode t (selectedSigns a t n)


/-- The positive rate achieved by the concrete Rademacher-superposition
construction.  The second coordinate is deliberately zero. -/
noncomputable def gaussianZRademacherRate (p : GaussianZParameters) : ℝ × ℝ :=
  (rademacherRate p.a (Real.sqrt p.P₁), 0)

lemma gaussianZRademacherRate_pos (p : GaussianZParameters) :
    0 < (gaussianZRademacherRate p).1 := by
  have ha : p.a ≠ 0 := ne_of_gt p.ha
  have ht : Real.sqrt p.P₁ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr p.hP₁)
  exact mul_pos (rademacherExponent_pos ha ht) (Real.log_pos (by norm_num))

/-- **Nonvacuous positive-rate operational achievability.**  Concrete selected
Rademacher codewords, exact expected total-block energy bounds, and the actual
Gaussian-superposition channel/decoders give an achievable sequence with a
strictly positive first rate coordinate.  This is not a capacity or full-region
claim. -/
noncomputable def gaussianZRademacherSequence (p : GaussianZParameters) :
    AchievableGaussianZSequence p (gaussianZRademacherRate p) := by
  let a := p.a
  let t := Real.sqrt p.P₁
  let M₁ : ℕ → ℕ := fun n ↦ floorPowTwoCard (rademacherExponent a t) n
  let M₂ : ℕ → ℕ := fun _ ↦ 1
  let c₁ : ∀ n, Fin (M₁ n) → Block n := fun n ↦ selectedRademacherCode a t n
  let c₂ : ∀ n, Fin (M₂ n) → Block n := fun _ _ ↦ 0
  have ha : a ≠ 0 := ne_of_gt p.ha
  have ht : t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr p.hP₁)
  have hα : 0 < rademacherExponent a t := rademacherExponent_pos ha ht
  letI : ∀ n, NeZero (M₁ n) := fun _ ↦ inferInstance
  letI : ∀ n, NeZero (M₂ n) := fun _ ↦ inferInstance
  have hdec₁ : Tendsto (fun n ↦ (M₁ n : ℝ) * coordinateMean t ^ n) atTop (nhds 0) := by
    exact tendsto_floorPowTwoCard_mul_pow_zero hα.le (coordinateMean_pos t)
      (rademacherExponent_decay₁ ha ht)
  have hdec₂ : Tendsto (fun n ↦ (M₁ n : ℝ) * coordinateMean (a * t) ^ n) atTop
      (nhds 0) := by
    exact tendsto_floorPowTwoCard_mul_pow_zero hα.le (coordinateMean_pos (a * t))
      (rademacherExponent_decay₂ ha ht)
  have hsum : Tendsto (fun n ↦ (M₁ n : ℝ) * coordinateMean t ^ n +
      (M₁ n : ℝ) * coordinateMean (a * t) ^ n) atTop (nhds 0) := by
    simpa using hdec₁.add hdec₂
  have hspec (n : ℕ) : firstPairwiseBound (c₁ n) +
      jointPairwiseBound p.a (c₁ n) (c₂ n) ≤
      (M₁ n : ℝ) * coordinateMean t ^ n + (M₁ n : ℝ) * coordinateMean (a * t) ^ n := by
    simpa only [c₁, c₂, a, M₁, selectedRademacherCode] using selectedSigns_spec a t n
  apply achievableGaussianZSequence_of_pairwise_vanishing p
    (gaussianZRademacherRate p) M₁ M₂ c₁ c₂
  · intro n w
    change ‖selectedRademacherCode a t n w‖ ^ 2 ≤ (n : ℝ) * p.P₁
    rw [selectedRademacherCode, transposedRademacherCode, rademacherCode_norm_sq]
    exact le_of_eq (congrArg ((n : ℝ) * ·) (Real.sq_sqrt p.hP₁.le))
  · intro n w
    change ‖(0 : Block n)‖ ^ 2 ≤ (n : ℝ) * p.P₂
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (Nat.cast_nonneg n) p.hP₂.le
  · simpa only [M₁, gaussianZRademacherRate, rademacherRate, a, t] using
      floorPowTwoCard_rate hα.le
  · simpa only [M₂, gaussianZRademacherRate, Nat.cast_one, Real.log_one, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    · exact Filter.Eventually.of_forall fun n ↦ firstPairwiseBound_nonneg (c₁ n)
    · exact Filter.Eventually.of_forall fun n ↦ by
        calc
          firstPairwiseBound (c₁ n) ≤ firstPairwiseBound (c₁ n) +
              jointPairwiseBound p.a (c₁ n) (c₂ n) := by
            linarith [jointPairwiseBound_nonneg p.a (c₁ n) (c₂ n)]
          _ ≤ _ := hspec n
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    · exact Filter.Eventually.of_forall fun n ↦ jointPairwiseBound_nonneg p.a (c₁ n) (c₂ n)
    · exact Filter.Eventually.of_forall fun n ↦ by
        calc
          jointPairwiseBound p.a (c₁ n) (c₂ n) ≤ firstPairwiseBound (c₁ n) +
              jointPairwiseBound p.a (c₁ n) (c₂ n) := by
            linarith [firstPairwiseBound_nonneg (c₁ n)]
          _ ≤ _ := hspec n

end
end GaussianZ.PositiveRateBase
