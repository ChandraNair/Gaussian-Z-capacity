import GaussianZ.Hypercontractivity.ITALogSobolev
import GaussianZ.Hypercontractivity.ITARotationTransport
import GaussianZ.EnlargedFrontier
import Mathlib

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace NNReal

namespace GaussianZ.ITALogSobolev.EnlargedRotation

open GaussianZ GaussianZ.V11 GaussianZ.ITAFisher GaussianZ.ITARotation
  GaussianZ.ITAFibre GaussianZ.ITALogSobolev

/-- The two algebraic forms of the denominator obtained by the second
application of the midpoint bound. -/
lemma refined_denominator_identity (K : ℝ) (hK : 1 ≤ K) :
    K + 1 + (1 + 2 / (K + 5)) = K + 2 + 2 / (K + 5) := by
  ring

lemma refined_reciprocal_identity (K : ℝ) (hK : 1 ≤ K) :
    (1 + 2 / (K + 5)) / (K + 2 + 2 / (K + 5)) =
      1 / (K + 12 / (K + 7)) := by
  have h5 : K + 5 ≠ 0 := by linarith
  have h7 : K + 7 ≠ 0 := by linarith
  have hden : K + 2 + 2 / (K + 5) ≠ 0 := by positivity
  field_simp
  ring

lemma refined_denominator_le (K : ℝ) (hK : 1 ≤ K) :
    K + 12 / (K + 7) ≤ K + 3 / 2 := by
  have h7 : 0 < K + 7 := by linarith
  have h : K + 3 / 2 - (K + 12 / (K + 7)) =
      (3 * (K - 1)) / (2 * (K + 7)) := by
    field_simp
    ring
  have hn : 0 ≤ (3 * (K - 1)) / (2 * (K + 7)) := by positivity
  linarith

lemma refined_slope_weakening (K : ℝ) (hK : 1 ≤ K) :
    1 + 1 / (K + 3 / 2) ≤ 1 + 1 / (K + 12 / (K + 7)) := by
  have h₁ : 0 < K + 12 / (K + 7) := by positivity
  have h₂ : 0 < K + 3 / 2 := by linarith
  have h := one_div_le_one_div_of_le h₁ (refined_denominator_le K hK)
  linarith

/-- Logarithmic derivative of the integrating factor, expressed without
division by the divergence profile. -/
def rotationWeight (A ell v : ℝ) : ℝ :=
  (A + v) * (2 * ell + 3 * A + 5 * v) ^ ((2 : ℝ) / 5)

lemma hasDerivAt_rotationWeight {A ell v : ℝ} (hA : 0 < A) (hell : A ≤ ell)
    (hv : 0 ≤ v) :
    HasDerivAt (rotationWeight A ell)
      ((1 / (A + v) + 2 / (2 * ell + 3 * A + 5 * v)) * rotationWeight A ell v) v := by
  have hB : 0 < A + v := by linarith
  have hC : 0 < 2 * ell + 3 * A + 5 * v := by nlinarith
  let p : ℝ := 2 / 5
  have hp : 5 * p = 2 := by dsimp [p]; norm_num
  have hpow : (2 * ell + 3 * A + 5 * v) ^ p =
      (2 * ell + 3 * A + 5 * v) ^ (p - 1) * (2 * ell + 3 * A + 5 * v) := by
    calc
      _ = (2 * ell + 3 * A + 5 * v) ^ ((p - 1) + 1) := by congr 1; ring
      _ = (2 * ell + 3 * A + 5 * v) ^ (p - 1) *
          (2 * ell + 3 * A + 5 * v) ^ (1 : ℝ) := Real.rpow_add hC _ _
      _ = _ := by rw [Real.rpow_one]
  have hdB : HasDerivAt (fun x : ℝ => A + x) 1 v := by
    simpa using (hasDerivAt_id v).const_add A
  have hdC : HasDerivAt (fun x : ℝ => 2 * ell + 3 * A + 5 * x) 5 v := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id v).const_mul 5).const_add (2 * ell + 3 * A)
  have hdPow := hdC.rpow_const (p := p) (Or.inl hC.ne')
  have hd := hdB.mul hdPow
  change HasDerivAt (fun x => (A + x) * (2 * ell + 3 * A + 5 * x) ^ p) _ v at hd
  convert hd using 1
  · rfl
  · dsimp [rotationWeight]
    change (1 / (A + v) + 2 / (2 * ell + 3 * A + 5 * v)) *
        ((A + v) * (2 * ell + 3 * A + 5 * v) ^ p) = _
    rw [hpow, hp]
    have halg (B C R : ℝ) (hB0 : B ≠ 0) (hC0 : C ≠ 0) :
        (1 / B + 2 / C) * (B * (R * C)) = 1 * (R * C) + B * (2 * R) := by
      field_simp
    exact halg (A + v) (2 * ell + 3 * A + 5 * v)
      ((2 * ell + 3 * A + 5 * v) ^ (p - 1)) hB.ne' hC.ne'

/-- General integrating-factor comparison.  Only nonnegativity, continuity,
and the displayed differential inequality on the interior are used. -/
theorem antitoneOn_weighted_profile {A ell N : ℝ} (D D' : ℝ → ℝ)
    (hA : 0 < A) (hell : A ≤ ell) (hN : 0 ≤ N)
    (hD : ∀ v ∈ Icc 0 N, 0 ≤ D v)
    (hcont : ContinuousOn D (Icc 0 N))
    (hderiv : ∀ v ∈ Ioo 0 N, HasDerivAt D (D' v) v)
    (hbound : ∀ v ∈ Ioo 0 N,
      D' v ≤ -(1 / (A + v) + 2 / (2 * ell + 3 * A + 5 * v)) * D v) :
    AntitoneOn (fun v => rotationWeight A ell v * D v) (Icc 0 N) := by
  let r : ℝ → ℝ := fun v => 1 / (A + v) + 2 / (2 * ell + 3 * A + 5 * v)
  have hWcont : ContinuousOn (rotationWeight A ell) (Icc 0 N) := by
    intro v hv
    exact (hasDerivAt_rotationWeight hA hell hv.1).continuousAt.continuousWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 N)
  · exact hWcont.mul hcont
  · intro v hv
    rw [interior_Icc] at hv
    exact ((hasDerivAt_rotationWeight hA hell hv.1.le).mul (hderiv v hv)).differentiableAt.differentiableWithinAt
  · intro v hv
    rw [interior_Icc] at hv
    have hWder := (hasDerivAt_rotationWeight hA hell hv.1.le).mul (hderiv v hv)
    change deriv (rotationWeight A ell * D) v ≤ 0
    rw [hWder.deriv]
    have hvN : v ≤ N := hv.2.le
    have hDv : 0 ≤ D v := hD v ⟨hv.1.le, hvN⟩
    have hv0 : 0 < v := hv.1
    have hB : 0 < A + v := by linarith
    have hC : 0 < 2 * ell + 3 * A + 5 * v := by nlinarith
    have hW : 0 ≤ rotationWeight A ell v := by
      exact mul_nonneg hB.le (Real.rpow_nonneg hC.le _)
    have hb := mul_le_mul_of_nonneg_left (hbound v hv) hW
    change rotationWeight A ell v * D' v ≤
      rotationWeight A ell v * (-r v * D v) at hb
    dsimp [r] at hb
    nlinarith

lemma weighted_endpoint_comparison {A ell N : ℝ} (D D' : ℝ → ℝ)
    (hA : 0 < A) (hell : A ≤ ell) (hN : 0 ≤ N)
    (hD : ∀ v ∈ Icc 0 N, 0 ≤ D v)
    (hcont : ContinuousOn D (Icc 0 N))
    (hderiv : ∀ v ∈ Ioo 0 N, HasDerivAt D (D' v) v)
    (hbound : ∀ v ∈ Ioo 0 N,
      D' v ≤ -(1 / (A + v) + 2 / (2 * ell + 3 * A + 5 * v)) * D v) :
    rotationWeight A ell N * D N ≤ rotationWeight A ell 0 * D 0 := by
  exact antitoneOn_weighted_profile D D' hA hell hN hD hcont hderiv hbound
    (left_mem_Icc.2 hN) (right_mem_Icc.2 hN) hN

lemma heatProfile_eq_klReal_heatLaw {d : ℕ} (P : Measure (Block d)) (t : ℝ) :
    heatProfile P t = KLReal (heatLaw P t) (stdGaussian (Block d)) := by
  simp only [heatProfile, entropyProfile, GaussianZ.V11.ouD, heatLaw_eq_ouSmoothing]

/-- A right-hand secant bound gives the corresponding bound on an ordinary
derivative. -/
lemma le_of_hasDerivAt_right_slope {g : ℝ → ℝ} {x g' b : ℝ}
    (hg : HasDerivAt g g' x)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (g (x + t) - g x) ≤ b) : g' ≤ b :=
  le_of_tendsto hg.tendsto_slope_zero_right h

/-- The second application of the midpoint estimate, expressed directly as a
lower bound for the half-time Fisher information. -/
theorem refined_half_fisher_lower {d : ℕ} (P : Measure (Block d))
    [IsProbabilityMeasure P] (K : ℝ) (hK : 1 ≤ K)
    (hSub : DirectionalSubgaussian K P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤) :
    2 * (1 + 2 / (K + 5)) * heatProfile P (1 / 2) ≤ heatFisher P (1 / 2) := by
  let P' : Measure (Block d) := heatLaw P (1 / 2)
  let K' : ℝ := (K + 1) / 2
  let D : ℝ → ℝ := heatProfile P
  let c : ℝ := 1 + 1 / (K' + 2)
  have hK' : 1 ≤ K' := by dsimp [K']; linarith
  have hSub' : DirectionalSubgaussian K' P' := by
    dsimp [P', K']
    rw [heatLaw_eq_ouSmoothing, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact RotationPrerequisites.halfSmoothing_subgaussian P K hSub
  have hKL' : klDiv P' (stdGaussian (Block d)) ≠ ⊤ := by
    have hle := OUEndpoints.ouSmoothing_KL_le P (1 / 2) (by norm_num) (by norm_num)
    dsimp [P']
    rw [heatLaw_eq_ouSmoothing, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact ne_top_of_le_ne_top hKL hle
  have hsemi (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      heatProfile P' t = heatProfile P ((1 + t) / 2) := by
    rw [heatProfile_eq_klReal_heatLaw, heatProfile_eq_klReal_heatLaw]
    dsimp [P']
    rw [heatLaw_semigroup P (1 / 2) t (by norm_num) (by norm_num) ht0 ht1]
    congr 2
    ring
  have hD : HasDerivAt D (-heatFisher P (1 / 2)) (1 / 2) := by
    have h := hasDerivAt_heatProfile P K (zero_le_one.trans hK) hSub
      (t := 1 / 2) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hder : -heatFisher P (1 / 2) ≤ -2 * c * D (1 / 2) := by
    apply le_of_hasDerivAt_right_slope hD
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with t ht0 ht1
    have ht0' : 0 < t := ht0
    have ht1' : t < 1 / 4 := ht1
    have hP0 : heatProfile P' 0 = heatProfile P (1 / 2) := by
      convert hsemi 0 le_rfl zero_le_one using 1 <;> norm_num
    have hbranch := heatProfile_le_high_branch P' K' hK' hSub' hKL'
      (2 * t) (by positivity) (by linarith)
    rw [hsemi (2 * t) (by positivity) (by linarith), hP0] at hbranch
    have heq : (1 + 2 * t) / 2 = (1 : ℝ) / 2 + t := by ring
    rw [heq] at hbranch
    simp only [smul_eq_mul]
    rw [inv_mul_eq_div, div_le_iff₀ ht0']
    dsimp [c, D]
    linear_combination hbranch
  have hc : c = 1 + 2 / (K + 5) := by
    dsimp [c, K']
    field_simp
    ring
  rw [hc] at hder
  dsimp [D] at hder
  linarith

/-- Strengthened midpoint contraction underlying Lemma 15′. -/
theorem heatProfile_refined_midpoint_bound {d : ℕ} (P : Measure (Block d))
    [IsProbabilityMeasure P] (K : ℝ) (hK : 1 ≤ K)
    (hSub : DirectionalSubgaussian K P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤) :
    heatProfile P (1 / 2) ≤
      (1 / 2) * (1 - 1 / (K + 12 / (K + 7))) * heatProfile P 0 := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hP : HasFiniteSecondMoment P := directionalSubgaussian_finiteMoment P K hK0 hSub
  have hInt : Integrable (id : Block d → Block d) P := integrable_id_of_finiteMoment P hP
  have hD1 : heatProfile P 0 = (klDiv P (stdGaussian (Block d))).toReal := by
    simp only [heatProfile, entropyProfile, GaussianZ.V11.ouD, KLReal,
      RotationPrerequisites.ouSmoothing_one, sub_zero]
  have hDhalf : heatProfile P (1 / 2) =
      (klDiv (halfSmoothing P) (stdGaussian (Block d))).toReal := by
    rw [heatProfile_eq_klReal_heatLaw, heatLaw_half]
    rfl
  have hrot := rotation_kl_identity_real P hKL
  have hrot' : heatProfile P 0 = 2 * heatProfile P (1 / 2) +
      (GaussianZ.ITAKLChain.mutualInformation (rotatedPairLaw P)).toReal := by
    rw [hD1, hDhalf]
    exact hrot
  have hF := halfFisher_le_information P K hK0 hSub hInt hKL
  rw [← heatFisher_half] at hF
  have hIeq : (GaussianZ.ITAKLChain.mutualInformation (rotatedPairLaw P)).toReal =
      heatProfile P 0 - 2 * heatProfile P (1 / 2) := by linarith
  rw [hIeq] at hF
  have hlower := refined_half_fisher_lower P K hK hSub hKL
  have hmain : 2 * (1 + 2 / (K + 5)) * heatProfile P (1 / 2) ≤
      (K + 1) * (heatProfile P 0 - 2 * heatProfile P (1 / 2)) := hlower.trans hF
  let c : ℝ := 1 + 2 / (K + 5)
  let B : ℝ := K + 1 + c
  have hcB : K + 1 + c = K + 2 + 2 / (K + 5) := by dsimp [c]; ring
  have hc : c / B = 1 / (K + 12 / (K + 7)) := by
    dsimp [B]
    rw [hcB]
    exact refined_reciprocal_identity K hK
  have hB : 0 < B := by dsimp [B, c]; positivity
  have hcoef : (1 / 2) * (1 - 1 / (K + 12 / (K + 7))) = (K + 1) / (2 * B) := by
    rw [← hc]
    field_simp
    ring
  rw [hcoef]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < 2 * B)).2
  dsimp [c, B] at *
  nlinarith

/-- High heat-time branch with the strengthened midpoint constant. -/
theorem heatProfile_le_refined_high_branch {d : ℕ} (P : Measure (Block d))
    [IsProbabilityMeasure P] (K : ℝ) (hK : 1 ≤ K)
    (hSub : DirectionalSubgaussian K P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    heatProfile P t ≤
      (1 - t - t / (K + 12 / (K + 7))) * heatProfile P 0 := by
  have hconv := convexOn_heatProfile_unit P K hK hSub hKL
  have ha : 0 ≤ 1 - 2 * t := by linarith
  have hb : 0 ≤ 2 * t := by positivity
  have hinterp := hconv.2 (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num) ha hb (by ring)
  have heq : (1 - 2 * t) * (0 : ℝ) + (2 * t) * (1 / 2) = t := by ring
  simp only [smul_eq_mul] at hinterp heq
  rw [heq] at hinterp
  have hmid := heatProfile_refined_midpoint_bound P K hK hSub hKL
  have hweight := mul_le_mul_of_nonneg_left hmid hb
  calc
    heatProfile P t ≤ (1 - 2 * t) * heatProfile P 0 +
        2 * t * heatProfile P (1 / 2) := hinterp
    _ ≤ (1 - 2 * t) * heatProfile P 0 + 2 * t *
        ((1 / 2) * (1 - 1 / (K + 12 / (K + 7))) * heatProfile P 0) :=
      add_le_add (le_refl _) hweight
    _ = (1 - t - t / (K + 12 / (K + 7))) * heatProfile P 0 := by ring

/-- Weakened high branch used in the differential inequality. -/
theorem heatProfile_le_simple_refined_high_branch {d : ℕ} (P : Measure (Block d))
    [IsProbabilityMeasure P] (K : ℝ) (hK : 1 ≤ K)
    (hSub : DirectionalSubgaussian K P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    heatProfile P t ≤ (1 - t - t / (K + 3 / 2)) * heatProfile P 0 := by
  have h := heatProfile_le_refined_high_branch P K hK hSub hKL t ht0 ht1
  have hD : 0 ≤ heatProfile P 0 := by
    rw [heatProfile_eq_klReal_heatLaw]
    exact ENNReal.toReal_nonneg
  have hs := refined_slope_weakening K hK
  have hdiv : 1 / (K + 3 / 2) ≤ 1 / (K + 12 / (K + 7)) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdiv ht0
  have hcoef : 1 - t - t / (K + 12 / (K + 7)) ≤
      1 - t - t / (K + 3 / 2) := by linear_combination hmul
  exact h.trans (mul_le_mul_of_nonneg_right hcoef hD)

/-- Local form of the refined initial-slope bound at a positive heat time.
The exact subgaussian constant of the already smoothed law is used. -/
theorem heatProfile_deriv_le_refined {d : ℕ} (P : Measure (Block d))
    [IsProbabilityMeasure P] (K : ℝ) (hK : 1 ≤ K)
    (hSub : DirectionalSubgaussian K P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    deriv (heatProfile P) u ≤
      -(1 / (1 - u)) * (1 + 1 / ((K * (1 - u) + u) + 3 / 2)) * heatProfile P u := by
  let P' : Measure (Block d) := heatLaw P u
  let K' : ℝ := K * (1 - u) + u
  let D : ℝ → ℝ := heatProfile P
  let c : ℝ := 1 + 1 / (K' + 3 / 2)
  let a : ℝ := -(heatFisher P u) / (2 * (1 - u))
  let g : ℝ → ℝ := fun t => D (u + (1 - u) * t)
  have h1 : 0 < 1 - u := by linarith
  have hK' : 1 ≤ K' := by dsimp [K']; nlinarith [mul_nonneg h1.le (sub_nonneg.mpr hK)]
  have hSub' : DirectionalSubgaussian K' P' := by
    dsimp [P', K']
    rw [heatLaw_eq_ouSmoothing]
    convert RotationPrerequisites.ouSmoothing_subgaussian_exact P K (1 - u)
      (by linarith) (by linarith) hSub using 1 <;> ring
  have hKL' : klDiv P' (stdGaussian (Block d)) ≠ ⊤ := by
    have hle := OUEndpoints.ouSmoothing_KL_le P (1 - u) (by linarith) (by linarith)
    exact ne_top_of_le_ne_top hKL (by simpa [P', heatLaw_eq_ouSmoothing] using hle)
  have hsemi (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      heatProfile P' t = g t := by
    rw [heatProfile_eq_klReal_heatLaw]
    dsimp [P', g]
    rw [heatLaw_semigroup P u t hu0.le hu1.le ht0 ht1]
    change KLReal (heatLaw P (u + t - u * t)) _ = heatProfile P (u + (1 - u) * t)
    rw [show u + t - u * t = u + (1 - u) * t by ring]
    exact (heatProfile_eq_klReal_heatLaw P _).symm
  have hP0 : heatProfile P' 0 = D u := by
    convert hsemi 0 le_rfl zero_le_one using 1 <;> simp [g]
  have hD : HasDerivAt D a u := by
    dsimp [D, a]
    exact hasDerivAt_heatProfile P K (zero_le_one.trans hK) hSub hu0 hu1
  have hmap : HasDerivAt (fun t : ℝ => u + (1 - u) * t) (1 - u) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (1 - u)).const_add u
  have hG : HasDerivAt g (a * (1 - u)) 0 := by
    have hD0 : HasDerivAt D a (u + (1 - u) * 0) := by simpa using hD
    have h := hD0.comp 0 hmap
    simpa [g, Function.comp_def] using h
  have hslope : a * (1 - u) ≤ -c * D u := by
    apply le_of_hasDerivAt_right_slope hG
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with t ht0 ht1
    have ht0' : 0 < t := ht0
    have ht1' : t < 1 / 2 := ht1
    have hbranch := heatProfile_le_simple_refined_high_branch P' K' hK' hSub' hKL'
      t ht0'.le ht1'.le
    rw [hsemi t ht0'.le (by linarith), hP0] at hbranch
    simp only [smul_eq_mul]
    rw [inv_mul_eq_div, div_le_iff₀ ht0']
    dsimp [c]
    simp only [zero_add, mul_zero, add_zero]
    have hg0 : g 0 = D u := by simp [g]
    rw [hg0]
    linear_combination hbranch
  rw [hD.deriv]
  calc
    a ≤ (-(1 + 1 / (K' + 3 / 2)) * D u) / (1 - u) := (le_div_iff₀ h1).2 hslope
    _ = -(1 / (1 - u)) * (1 + 1 / (K' + 3 / 2)) * D u := by
      field_simp

lemma rotationWeight_ratio {A ell N : ℝ} (hA : 0 < A) (hell : A ≤ ell)
    (hN : 0 ≤ N) :
    rotationWeight A ell 0 / rotationWeight A ell N =
      A / (A + N) * (1 + 5 * N / (2 * ell + 3 * A)) ^ (-((2 : ℝ) / 5)) := by
  let p : ℝ := 2 / 5
  let C : ℝ := 2 * ell + 3 * A
  let x : ℝ := 1 + 5 * N / C
  have hB : 0 < A + N := by linarith
  have hC : 0 < C := by dsimp [C]; nlinarith
  have hx : 0 < x := by dsimp [x]; positivity
  have hCN : 2 * ell + 3 * A + 5 * N = C * x := by
    dsimp [C, x] at hC ⊢
    field_simp [hC.ne']
  change (A + 0) * (2 * ell + 3 * A + 5 * 0) ^ p /
      ((A + N) * (2 * ell + 3 * A + 5 * N) ^ p) = _
  simp only [add_zero, mul_zero]
  change A * C ^ p / ((A + N) * (2 * ell + 3 * A + 5 * N) ^ p) =
    A / (A + N) * x ^ (-p)
  rw [hCN, Real.mul_rpow hC.le hx.le, Real.rpow_neg hx.le]
  have hCp : C ^ p ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
  have hxp : x ^ p ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  field_simp

/-- Heat time corresponding to adding variance `v` to initial variance `A`. -/
def noiseTime (A v : ℝ) : ℝ := v / (A + v)

/-- Divergence against the standard Gaussian after physical Gaussian noise
has been added and the result has been standardized. -/
def noiseProfile {d : ℕ} (P : Measure (Block d)) (A v : ℝ) : ℝ :=
  heatProfile P (noiseTime A v)

lemma one_sub_noiseTime {A v : ℝ} (hA : 0 < A) (hv : 0 ≤ v) :
    1 - noiseTime A v = A / (A + v) := by
  have hB : 0 < A + v := by linarith
  dsimp [noiseTime]
  field_simp
  ring

lemma noiseTime_mem_unit {A v : ℝ} (hA : 0 < A) (hv : 0 ≤ v) :
    noiseTime A v ∈ Icc (0 : ℝ) 1 := by
  have hB : 0 < A + v := by linarith
  exact ⟨div_nonneg hv hB.le, (div_le_one hB).2 (by linarith)⟩

lemma hasDerivAt_noiseTime {A v : ℝ} (hA : 0 < A) (hv : 0 ≤ v) :
    HasDerivAt (noiseTime A) (A / (A + v) ^ 2) v := by
  have hB : 0 < A + v := by linarith
  have hd := (hasDerivAt_id v).div ((hasDerivAt_id v).const_add A) hB.ne'
  change HasDerivAt (fun x : ℝ => x / (A + x)) _ v
  convert hd using 1
  · ext x
    rfl
  · simp only [id_eq]
    ring

lemma smoothed_constant_noiseTime {K A v : ℝ} (hA : 0 < A) (hv : 0 ≤ v) :
    K * (1 - noiseTime A v) + noiseTime A v =
      (K * A + v) / (A + v) := by
  have hB : 0 < A + v := by linarith
  rw [one_sub_noiseTime hA hv]
  dsimp [noiseTime]
  field_simp

lemma noise_derivative_factor {A ell v : ℝ} (hA : 0 < A) (hell : A ≤ ell)
    (hv : 0 ≤ v) :
    (1 / (1 - noiseTime A v)) *
        (1 + 1 / (((ell / A) * (1 - noiseTime A v) + noiseTime A v) + 3 / 2)) *
        (A / (A + v) ^ 2) =
      1 / (A + v) + 2 / (2 * ell + 3 * A + 5 * v) := by
  have hB : 0 < A + v := by linarith
  have hC : 0 < 2 * ell + 3 * A + 5 * v := by nlinarith
  rw [one_sub_noiseTime hA hv]
  have hu : noiseTime A v = v / (A + v) := rfl
  rw [hu]
  field_simp
  ring

lemma continuousOn_noiseProfile {d : ℕ} (P : Measure (Block d))
    [IsProbabilityMeasure P] (K A N : ℝ) (hK : 1 ≤ K) (hA : 0 < A)
    (hSub : DirectionalSubgaussian K P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤) (hN : 0 ≤ N) :
    ContinuousOn (noiseProfile P A) (Icc 0 N) := by
  have hc := continuousOn_heatProfile_unit P K (zero_le_one.trans hK) hSub hKL
  have hi : ContinuousOn (noiseTime A) (Icc 0 N) := by
    apply ContinuousOn.div continuousOn_id (continuousOn_const.add continuousOn_id)
    intro v hv
    have hB : 0 < A + v := by linarith [hv.1]
    exact hB.ne'
  exact hc.comp hi (fun v hv => noiseTime_mem_unit hA hv.1)

lemma hasDerivAt_noiseProfile {d : ℕ} (P : Measure (Block d))
    [IsProbabilityMeasure P] (K A v : ℝ) (hK : 1 ≤ K) (hA : 0 < A)
    (hSub : DirectionalSubgaussian K P) (hv : 0 < v) :
    HasDerivAt (noiseProfile P A)
      ((-(heatFisher P (noiseTime A v)) / (2 * (1 - noiseTime A v))) *
        (A / (A + v) ^ 2)) v := by
  have hB : 0 < A + v := by linarith
  have hu0 : 0 < noiseTime A v := div_pos hv hB
  have hu1 : noiseTime A v < 1 := by
    dsimp [noiseTime]
    exact (div_lt_one hB).2 (by linarith)
  have hD := hasDerivAt_heatProfile P K (zero_le_one.trans hK) hSub hu0 hu1
  have hT := hasDerivAt_noiseTime hA hv.le
  exact hD.comp v hT

/-- Arbitrary-width contraction in normalized physical noise variance. -/
theorem noiseProfile_le_arbitrary_width {d : ℕ} (P : Measure (Block d))
    [IsProbabilityMeasure P] (A ell N : ℝ) (hA : 0 < A) (hell : A ≤ ell)
    (hN : 0 ≤ N) (hSub : DirectionalSubgaussian (ell / A) P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤) :
    noiseProfile P A N ≤
      A / (A + N) * (1 + 5 * N / (2 * ell + 3 * A)) ^ (-((2 : ℝ) / 5)) *
        noiseProfile P A 0 := by
  have hK : 1 ≤ ell / A := (one_le_div hA).2 hell
  let D : ℝ → ℝ := noiseProfile P A
  have hD : ∀ v ∈ Icc (0 : ℝ) N, 0 ≤ D v := by
    intro v hv
    dsimp [D, noiseProfile]
    rw [heatProfile_eq_klReal_heatLaw]
    exact ENNReal.toReal_nonneg
  have hcont : ContinuousOn D (Icc 0 N) := by
    exact continuousOn_noiseProfile P (ell / A) A N hK hA hSub hKL hN
  have hderiv : ∀ v ∈ Ioo (0 : ℝ) N,
      HasDerivAt D (deriv D v) v := by
    intro v hv
    exact (hasDerivAt_noiseProfile P (ell / A) A v hK hA hSub hv.1).differentiableAt.hasDerivAt
  have hbound : ∀ v ∈ Ioo (0 : ℝ) N,
      deriv D v ≤ -(1 / (A + v) + 2 / (2 * ell + 3 * A + 5 * v)) * D v := by
    intro v hv
    have hB : 0 < A + v := by linarith [hv.1]
    have hu0 : 0 < noiseTime A v := div_pos hv.1 hB
    have hu1 : noiseTime A v < 1 := by
      dsimp [noiseTime]
      exact (div_lt_one hB).2 (by linarith)
    have hcomp := hasDerivAt_noiseProfile P (ell / A) A v hK hA hSub hv.1
    have hDheat := hasDerivAt_heatProfile P (ell / A) (zero_le_one.trans hK) hSub hu0 hu1
    have hchain : deriv D v = deriv (heatProfile P) (noiseTime A v) *
        (A / (A + v) ^ 2) := by
      dsimp [D]
      rw [hcomp.deriv, hDheat.deriv]
    rw [hchain]
    have hlocal := heatProfile_deriv_le_refined P (ell / A) hK hSub hKL hu0 hu1
    have hm : 0 ≤ A / (A + v) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hlocal hm
    calc
      deriv (heatProfile P) (noiseTime A v) * (A / (A + v) ^ 2) ≤
          (-(1 / (1 - noiseTime A v)) *
            (1 + 1 / (((ell / A) * (1 - noiseTime A v) + noiseTime A v) + 3 / 2)) *
            heatProfile P (noiseTime A v)) * (A / (A + v) ^ 2) := hmul
      _ = -((1 / (1 - noiseTime A v)) *
            (1 + 1 / (((ell / A) * (1 - noiseTime A v) + noiseTime A v) + 3 / 2)) *
            (A / (A + v) ^ 2)) * heatProfile P (noiseTime A v) := by ring
      _ = -(1 / (A + v) + 2 / (2 * ell + 3 * A + 5 * v)) * D v := by
        rw [noise_derivative_factor hA hell hv.1.le]
        rfl
  have hW := weighted_endpoint_comparison D (deriv D) hA hell hN hD hcont hderiv hbound
  have hB : 0 < A + N := by linarith
  have hC : 0 < 2 * ell + 3 * A + 5 * N := by nlinarith
  have hWpos : 0 < rotationWeight A ell N := by
    exact mul_pos hB (Real.rpow_pos_of_pos hC _)
  have hdiv : D N ≤ (rotationWeight A ell 0 / rotationWeight A ell N) * D 0 := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hWpos).2
    simpa only [mul_comm] using hW
  dsimp [D] at hdiv ⊢
  calc
    noiseProfile P A N ≤ (rotationWeight A ell 0 / rotationWeight A ell N) *
        noiseProfile P A 0 := hdiv
    _ = _ := by rw [rotationWeight_ratio hA hell hN]

/-- **Lemma 15′, (32′): arbitrary-width component rotation.** -/
theorem component_rotation_arbitrary_width {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (q : Block n) (A N ell : ℝ)
    (hA : 0 < A) (hN : 0 ≤ N) (hell : A ≤ ell)
    (hSub : DirectionalSubgaussianAbout ell P q)
    (hFin : KL P (isotropicGaussian q A) ≠ ∞) :
    KLReal (independentSum P (isotropicGaussian 0 N))
        (isotropicGaussian q (A + N)) ≤
      A / (A + N) * (1 + 5 * N / (2 * ell + 3 * A)) ^ (-((2 : ℝ) / 5)) *
        KLReal P (isotropicGaussian q A) := by
  let H : Measure (Block n) := P.map (normalizationEquiv q A hA)
  have hscale : ell / A * A = ell := by field_simp
  have hSub' : DirectionalSubgaussian (ell / A) H := by
    apply normalization_subgaussian P q hA
    rwa [hscale]
  have hKL : klDiv H (stdGaussian (Block n)) ≠ ⊤ := by
    change KL H (stdGaussian (Block n)) ≠ ⊤
    dsimp [H]
    rw [normalization_kl P q hA]
    exact hFin
  have h := noiseProfile_le_arbitrary_width H A ell N hA hell hN hSub' hKL
  have h0 : noiseProfile H A 0 = KLReal P (isotropicGaussian q A) := by
    calc
      noiseProfile H A 0 = KLReal H (stdGaussian (Block n)) := by
        simp [noiseProfile, noiseTime, heatProfile, entropyProfile,
          GaussianZ.V11.ouD, RotationPrerequisites.ouSmoothing_one]
      _ = KLReal P (isotropicGaussian q A) := by
        exact normalization_klReal P q hA
  have hids := normalized_affine_klReal_identities P q hA hN
  have hNid : noiseProfile H A N =
      KLReal (independentSum P (isotropicGaussian 0 N))
        (isotropicGaussian q (A + N)) := by
    change entropyProfile H (1 - noiseTime A N) = _
    rw [one_sub_noiseTime hA hN]
    exact hids.2
  rwa [h0, hNid] at h

/-- The condition (H) gives exactly the scalar gate needed to combine (32′)
with `θ DY - DT ≥ s DT`. -/
theorem theta_gate_of_H {A N Q ell s : ℝ} (hA : 0 < A) (hN : 0 < N)
    (hQ : 0 < Q) (hell : A ≤ ell) (hs : 0 ≤ s)
    (hH : (1 + s) * (1 + N / Q) ≤
      (1 + 5 * N / (2 * ell + 3 * A)) ^ ((2 : ℝ) / 5)) :
    (1 + s) * (A / (A + N) *
        (1 + 5 * N / (2 * ell + 3 * A)) ^ (-((2 : ℝ) / 5))) ≤
      EnlargedFrontier.theta A N Q := by
  let B : ℝ := A + N
  let W : ℝ := Q + N
  let C : ℝ := 1 + 5 * N / (2 * ell + 3 * A)
  let R : ℝ := C ^ ((2 : ℝ) / 5)
  have hB : 0 < B := by dsimp [B]; linarith
  have hW : 0 < W := by dsimp [W]; linarith
  have hC : 0 < C := by
    dsimp [C]
    have : 0 < 2 * ell + 3 * A := by nlinarith
    positivity
  have hR : 0 < R := Real.rpow_pos_of_pos hC _
  have hH' : (1 + s) * W ≤ R * Q := by
    have hform : (1 + s) * (1 + N / Q) = (1 + s) * W / Q := by
      dsimp [W]
      field_simp
    change (1 + s) * (1 + N / Q) ≤ R at hH
    rw [hform] at hH
    exact (div_le_iff₀ hQ).1 hH
  rw [show (1 + 5 * N / (2 * ell + 3 * A)) ^ (-((2 : ℝ) / 5)) = R⁻¹ by
    dsimp [R, C]
    exact Real.rpow_neg hC.le _]
  have hcancel : (1 + s) * (A / B * R⁻¹) = (A / B) * ((1 + s) / R) := by
    field_simp
  have htheta : EnlargedFrontier.theta A N Q = (A / B) * (Q / W) := by
    dsimp [B, W, EnlargedFrontier.theta]
    field_simp
  change (1 + s) * (A / B * R⁻¹) ≤ EnlargedFrontier.theta A N Q
  rw [hcancel, htheta]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hA.le hB.le)
  apply (div_le_div_iff₀ hR hW).2
  simpa only [mul_comm] using hH'

/-- Consequence (H) of Lemma 15′, in the exact scalar form used in (R5). -/
theorem theta_DY_sub_DT_ge_s_DT {A N Q ell s DY DT : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hell : A ≤ ell)
    (hs : 0 ≤ s) (hDY : 0 ≤ DY)
    (hrot : DT ≤ A / (A + N) *
      (1 + 5 * N / (2 * ell + 3 * A)) ^ (-((2 : ℝ) / 5)) * DY)
    (hH : (1 + s) * (1 + N / Q) ≤
      (1 + 5 * N / (2 * ell + 3 * A)) ^ ((2 : ℝ) / 5)) :
    EnlargedFrontier.theta A N Q * DY - DT ≥ s * DT := by
  have hg := theta_gate_of_H hA hN hQ hell hs hH
  have hmul := mul_le_mul_of_nonneg_left hrot (show 0 ≤ 1 + s by linarith)
  have hg' := mul_le_mul_of_nonneg_right hg hDY
  nlinarith

/-- Averaged arbitrary-width rotation for a reproduction kernel. -/
theorem reproduction_rotation_arbitrary_width {n : ℕ} (Qc : Reproduction n)
    (A N ell : ℝ) (hA : 0 < A) (hN : 0 ≤ N) (hell : A ≤ ell)
    (hSub : ∀ᵐ q ∂Qc.ν, DirectionalSubgaussianAbout ell (Qc.κ q) q)
    (hFin : ∀ᵐ q ∂Qc.ν, KL (Qc.κ q) (isotropicGaussian q A) ≠ ∞)
    (hIntY : Integrable (fun q => KLReal (Qc.κ q) (isotropicGaussian q A)) Qc.ν)
    (hIntT : Integrable (fun q => KLReal (addIndependent Qc.κ (isotropicGaussian 0 N) q)
      (isotropicGaussian q (A + N))) Qc.ν) :
    Qc.averagedDiv (addIndependent Qc.κ (isotropicGaussian 0 N)) (A + N) ≤
      (A / (A + N) * (1 + 5 * N / (2 * ell + 3 * A)) ^ (-((2 : ℝ) / 5))) *
        Qc.averagedDiv Qc.κ A := by
  have hPoint : ∀ᵐ q ∂Qc.ν,
      KLReal (addIndependent Qc.κ (isotropicGaussian 0 N) q)
          (isotropicGaussian q (A + N)) ≤
        (A / (A + N) * (1 + 5 * N / (2 * ell + 3 * A)) ^ (-((2 : ℝ) / 5))) *
          KLReal (Qc.κ q) (isotropicGaussian q A) := by
    filter_upwards [hSub, hFin] with q hsub hfin
    rw [addIndependent_apply]
    exact component_rotation_arbitrary_width (Qc.κ q) q A N ell hA hN hell hsub hfin
  have h := integral_mono_ae hIntT
    (hIntY.const_mul (A / (A + N) *
      (1 + 5 * N / (2 * ell + 3 * A)) ^ (-((2 : ℝ) / 5)))) hPoint
  simpa only [Reproduction.averagedDiv, integral_const_mul] using h

end GaussianZ.ITALogSobolev.EnlargedRotation

#print axioms GaussianZ.ITALogSobolev.EnlargedRotation.heatProfile_refined_midpoint_bound
#print axioms GaussianZ.ITALogSobolev.EnlargedRotation.heatProfile_deriv_le_refined
#print axioms GaussianZ.ITALogSobolev.EnlargedRotation.noiseProfile_le_arbitrary_width
#print axioms GaussianZ.ITALogSobolev.EnlargedRotation.component_rotation_arbitrary_width
#print axioms GaussianZ.ITALogSobolev.EnlargedRotation.reproduction_rotation_arbitrary_width
#print axioms GaussianZ.ITALogSobolev.EnlargedRotation.theta_DY_sub_DT_ge_s_DT
