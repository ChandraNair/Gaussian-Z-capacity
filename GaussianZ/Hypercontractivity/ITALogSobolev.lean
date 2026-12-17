/-
# Component 8: Gaussian log-Sobolev and the two-branch interpolation on the heat flow

This file proves the analytic input of the manuscript's `lem:two-branch` (the
two-branch contraction `eq:two-branch`) on the heat-flow parameterisation
`H_t = √(1 - t) H + √t G`, `t ∈ [0,1]`, which is the reparameterisation
`z = 1 - t` of the OU attenuation `ouSmoothing P z`.

The dictionary between the two times is recorded first: `heatLaw P t` is the
law of `√(1 - t) H + √t G` and agrees with `ouSmoothing P (1 - t)`;
`heatProfile P t` and `heatFisher P t` are the divergence profile and the
relative Fisher information at heat time `t`, so with `z = 1 - t` they are
`ITAFisher.entropyProfile P z` and `ITAFisher.relativeFisher P z`.

What is proved here, in order:

* `hasDerivAt_heatProfile`: de Bruijn's identity in heat-flow time,
  `d/dt D_heat(t) = - F_heat(t) / (2(1 - t))`, obtained by the chain rule
  from `ITAFisher.hasDerivAt_entropyProfile`;
* `gaussian_lsi`: the Gaussian log-Sobolev inequality along the smoothing,
  `2 D(z) ≤ F(z)` for `0 < z < 1`, from monotonicity of `F(z)/z`
  (`ITAFisher.fisher_ratio_monotone`) via the mean-value inequality
  `GaussianZ.V11.Rotation.ou_slope_upper` (the same device used for the
  endpoint form `2 D(1/2) ≤ F(1/2)`); in heat time: `heat_lsi`;
* `continuousOn_entropyProfile_unit` and `convexOn_entropyProfile_unit`:
  the OU regularity of the profile on `[0,1]`;
* `entropyProfile_le_attenuation_mul`: the chord `D(z) ≤ z D(1)`;
* `midpoint_bound`: `D(1/2) ≤ (1/2)(1 - 1/(K+2)) D(1)`, proved end to end
  from the rotation identity (`ITARotation.rotation_kl_identity_real`),
  the fibre bound (`ITAFibre.halfFisher_le_information`) and Gaussian
  log-Sobolev `2D(1/2) ≤ F(1/2)`;
* `entropyProfile_le_two_branch` (attenuation form) and
  `heatProfile_le_two_branch` (heat-flow form): the two-branch estimate
  `eq:two-branch`.  The high branch `1/2 ≤ z ≤ 1` is convex interpolation
  between `1/2` and `1`; the low branch `0 ≤ z ≤ 1/2` applies the midpoint
  bound to `ouSmoothing P (2z)`, whose exact subgaussian constant is
  `1 + 2z(K-1)`, and uses the semigroup law and the chord.

All hypotheses are the manuscript's: `1 ≤ K`, directional `K`-subgaussianity
of `P`, and finite `D(P‖γ)`.  The original law is never differentiated; only
positive-noise mixtures are.
-/
import GaussianZ.Hypercontractivity.ITAFibre
import GaussianZ.RotationPrerequisites
import GaussianZ.Analysis.OUEndpointOne

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace NNReal
open GaussianZ.V11 GaussianZ.ITAFisher GaussianZ.ITARotation GaussianZ.ITAScore
  GaussianZ.ITAFibre

namespace GaussianZ.ITALogSobolev

variable {d : ℕ}

/-! ## The heat-flow dictionary -/

/-- The heat-flow law at time `t`: the law of `√(1 - t) • H + √t • G` for an independent
standard Gaussian `G`.  It is used for `t ∈ [0,1]`. -/
noncomputable def heatLaw (P : Measure (Block d)) (t : ℝ) : Measure (Block d) :=
  (P.prod (stdGaussian (Block d))).map
    (fun x : Block d × Block d => Real.sqrt (1 - t) • x.1 + Real.sqrt t • x.2)

/-- The heat-flow law of a probability law is a probability law. -/
instance heatLaw_isProbabilityMeasure (P : Measure (Block d)) [IsProbabilityMeasure P] (t : ℝ) :
    IsProbabilityMeasure (heatLaw P t) := by
  unfold heatLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

/-- The heat-flow law is the OU smoothing at attenuation `1 - t`. -/
lemma heatLaw_eq_ouSmoothing (P : Measure (Block d)) (t : ℝ) :
    heatLaw P t = ouSmoothing P (1 - t) := by
  unfold heatLaw ouSmoothing
  congr 1
  funext p
  simp

lemma heatLaw_zero (P : Measure (Block d)) : heatLaw P 0 = P := by
  rw [heatLaw_eq_ouSmoothing, sub_zero]
  exact RotationPrerequisites.ouSmoothing_one P

lemma heatLaw_one (P : Measure (Block d)) [IsProbabilityMeasure P] :
    heatLaw P 1 = stdGaussian (Block d) := by
  rw [heatLaw_eq_ouSmoothing, sub_self]
  exact RotationPrerequisites.ouSmoothing_zero P

/-- The heat flow is a semigroup in the heat time: `(t, s) ↦ t + s - t s`. -/
lemma heatLaw_semigroup (P : Measure (Block d)) [IsProbabilityMeasure P]
    (t s : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    heatLaw (heatLaw P t) s = heatLaw P (t + s - t * s) := by
  simp only [heatLaw_eq_ouSmoothing]
  rw [OUEndpoints.ouSmoothing_semigroup P (1 - t) (1 - s)
    (by linarith) (by linarith) (by linarith) (by linarith)]
  congr 1
  ring

/-- The divergence profile along the heat flow: `D_heat(t) = D(P_{H_t} ‖ γ)`. -/
noncomputable def heatProfile (P : Measure (Block d)) (t : ℝ) : ℝ :=
  entropyProfile P (1 - t)

/-- The relative Fisher information along the heat flow. -/
noncomputable def heatFisher (P : Measure (Block d)) (t : ℝ) : ℝ :=
  relativeFisher P (1 - t)

lemma heatProfile_zero (P : Measure (Block d)) :
    heatProfile P 0 = entropyProfile P 1 := by
  rw [heatProfile, sub_zero]

lemma heatProfile_one (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) : heatProfile P 1 = 0 := by
  rw [heatProfile, sub_self]
  exact ouD_zero P hP

lemma heatProfile_half (P : Measure (Block d)) :
    heatProfile P (1 / 2) = entropyProfile P (1 / 2) := by
  rw [heatProfile]
  norm_num

lemma heatFisher_zero (P : Measure (Block d)) :
    heatFisher P 0 = relativeFisher P 1 := by
  rw [heatFisher, sub_zero]

lemma heatFisher_half (P : Measure (Block d)) :
    heatFisher P (1 / 2) = relativeFisher P (1 / 2) := by
  rw [heatFisher]
  norm_num

/-! ## De Bruijn's identity in heat-flow time -/

/-- **de Bruijn's identity in heat-flow time.**  For a directionally `K`-subgaussian input
law, the derivative of `t ↦ D(P_{H_t} ‖ γ)` on `(0,1)` is `- F_heat(t)/(2(1 - t))`, the
heat-time form of `D'(z) = F(z)/(2z)` under `z = 1 - t`. -/
theorem hasDerivAt_heatProfile (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 0 ≤ K) (hSub : DirectionalSubgaussian K P)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (heatProfile P) (-(heatFisher P t) / (2 * (1 - t))) t := by
  have hD := hasDerivAt_entropyProfile P K hK hSub (z := 1 - t) (by linarith) (by linarith)
  have hinner : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
    (hasDerivAt_id t).const_sub 1
  have hcomp := hD.comp t hinner
  have hderiv : relativeFisher P (1 - t) / (2 * (1 - t)) * (-1) =
      -(heatFisher P t) / (2 * (1 - t)) := by
    rw [heatFisher]
    ring
  rw [hderiv] at hcomp
  have hcomp' : HasDerivAt (heatProfile P) (-(heatFisher P t) / (2 * (1 - t))) t := hcomp
  exact hcomp'

/-! ## Gaussian log-Sobolev -/

/-- **Gaussian log-Sobolev inequality along the OU smoothing**: for a directionally
`K`-subgaussian law `P` and every `0 < z < 1`,
`2 D(P_z ‖ γ) ≤ F(P_z)`, where `D(z) = D(P_z‖γ)` and `F(z)` is the relative Fisher
information of `P_z` against `γ`. -/
theorem gaussian_lsi (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 0 ≤ K) (hSub : DirectionalSubgaussian K P)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    2 * entropyProfile P z ≤ relativeFisher P z := by
  have hP : HasFiniteSecondMoment P := directionalSubgaussian_finiteMoment P K hK hSub
  have hderiv : ∀ w ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (ouD P) (ouFisher P w / (2 * w)) w :=
    fun w hw => hasDerivAt_entropyProfile P K hK hSub hw.1 hw.2
  have hcont : ContinuousOn (ouD P) (Ico (0 : ℝ) 1) := ouD_continuousOn P hP hderiv
  have hmono : ∀ w v : ℝ, 0 < w → w ≤ v → v < 1 →
      ouFisher P w / w ≤ ouFisher P v / v :=
    fun w v hw hwv hv => fisher_ratio_monotone P hP hw hwv hv
  have h := Rotation.ou_slope_upper (ouD P) (ouFisher P) hcont hderiv hmono 0 z le_rfl hz0.le hz1
  rw [ouD_zero P hP, sub_zero] at h
  have he : (z - 0) * (ouFisher P z / (2 * z)) = ouFisher P z / 2 := by
    field_simp [hz0.ne']
    ring
  rw [he] at h
  have h2 : 2 * ouD P z ≤ ouFisher P z := by linarith
  simpa only [entropyProfile, relativeFisher] using h2

/-- Gaussian log-Sobolev in heat-flow time: `2 D_heat(t) ≤ F_heat(t)` on `(0,1)`. -/
theorem heat_lsi (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 0 ≤ K) (hSub : DirectionalSubgaussian K P)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    2 * heatProfile P t ≤ heatFisher P t :=
  gaussian_lsi P K hK hSub (z := 1 - t) (by linarith) (by linarith)

/-- The half-noise Gaussian log-Sobolev inequality `2 D(1/2) ≤ F(1/2)`. -/
theorem gaussian_lsi_half (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 0 ≤ K) (hSub : DirectionalSubgaussian K P) :
    2 * entropyProfile P (1 / 2) ≤ relativeFisher P (1 / 2) :=
  gaussian_lsi P K hK hSub (by norm_num) (by norm_num)

/-- The half-noise Gaussian log-Sobolev inequality at heat time `t = 1/2`. -/
theorem heat_lsi_half (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 0 ≤ K) (hSub : DirectionalSubgaussian K P) :
    2 * heatProfile P (1 / 2) ≤ heatFisher P (1 / 2) :=
  heat_lsi P K hK hSub (by norm_num) (by norm_num)

/-! ## OU regularity of the profile on `[0,1]` -/

/-- Continuity of the divergence profile on the closed attenuation interval `[0,1]`,
including the finite-KL endpoint `z = 1`. -/
theorem continuousOn_entropyProfile_unit (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤)
    (hderiv : ∀ z ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (entropyProfile P) (relativeFisher P z / (2 * z)) z) :
    ContinuousOn (entropyProfile P) (Icc 0 1) := by
  intro z hz
  rcases hz.1.eq_or_lt with hz0 | hz0
  · subst z
    have h := (ouD_continuousOn P hP hderiv) 0 (by norm_num)
    apply h.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      (nhdsWithin_le_nhds : 𝓝[Icc (0 : ℝ) 1] 0 ≤ 𝓝 0)
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with w hw hw1
    exact ⟨hw.1, hw1⟩
  rcases hz.2.eq_or_lt with hz1 | hz1
  · subst z
    have ht := GaussianZ.OUModel.tendsto_ouDeficit_one_left P hKL
    have hleft : ContinuousWithinAt (entropyProfile P) (Iio 1) 1 := ht
    have hclosed : ContinuousWithinAt (entropyProfile P) (Iic 1) 1 := by
      rw [← Set.Iio_insert]
      exact hleft.insert
    exact hclosed.mono Icc_subset_Iic_self
  · exact (hderiv z ⟨hz0, hz1⟩).continuousAt.continuousWithinAt

/-- Convexity of the divergence profile on `[0,1]`, from monotonicity of the normalized
Fisher information `F(z)/z`. -/
theorem convexOn_entropyProfile_unit (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤) :
    ConvexOn ℝ (Icc 0 1) (entropyProfile P) := by
  have hP := directionalSubgaussian_finiteMoment P K (zero_le_one.trans hK) hSub
  have hderiv : ∀ z ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (entropyProfile P) (relativeFisher P z / (2 * z)) z :=
    fun z hz => hasDerivAt_entropyProfile P K (zero_le_one.trans hK) hSub hz.1 hz.2
  apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
    (continuousOn_entropyProfile_unit P hP hKL hderiv)
  · intro z hz
    rw [interior_Icc] at hz
    exact (hderiv z hz).differentiableAt.differentiableWithinAt
  · intro z hz w hw hzw
    rw [interior_Icc] at hz hw
    rw [(hderiv z hz).deriv, (hderiv w hw).deriv]
    have h := fisher_ratio_monotone P hP hz.1 hzw hw.2
    rw [show relativeFisher P z / (2 * z) = (relativeFisher P z / z) / 2 by ring,
      show relativeFisher P w / (2 * w) = (relativeFisher P w / w) / 2 by ring]
    linarith

/-- The chord bound `D(z) ≤ z D(1)` on `[0,1]`, from convexity and `D(0) = 0`. -/
theorem entropyProfile_le_attenuation_mul (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤)
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    entropyProfile P z ≤ z * entropyProfile P 1 := by
  have hP := directionalSubgaussian_finiteMoment P K (zero_le_one.trans hK) hSub
  have hconv := convexOn_entropyProfile_unit P K hK hSub hKL
  have hinterp := hconv.2 (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (sub_nonneg.mpr hz1) hz0
    (show 1 - z + z = 1 by ring)
  have heq : (1 - z) • (0 : ℝ) + z • (1 : ℝ) = z := by simp
  rw [heq] at hinterp
  have h0 : entropyProfile P 0 = 0 := ouD_zero P hP
  rw [h0] at hinterp
  simpa using hinterp

/-! ## The midpoint bound from rotation, fibre variance and log-Sobolev -/

/-- **The midpoint bound** `D(1/2) ≤ (1/2)(1 - 1/(K+2)) D(1)`.

This composes the three verified estimates of the manuscript: the orthogonal rotation
identity `D(1) = 2D(1/2) + I(H_+;H_-)`, the fibre bound
`F(1/2) ≤ (K+1) I(H_+;H_-)`, and Gaussian log-Sobolev `2D(1/2) ≤ F(1/2)`. -/
theorem midpoint_bound (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤) :
    entropyProfile P (1 / 2) ≤
      (1 / 2) * (1 - 1 / (K + 2)) * entropyProfile P 1 := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hP : HasFiniteSecondMoment P := directionalSubgaussian_finiteMoment P K hK0 hSub
  have hInt : Integrable (id : Block d → Block d) P := integrable_id_of_finiteMoment P hP
  have hD1 : entropyProfile P 1 = (klDiv P (stdGaussian (Block d))).toReal := by
    simp only [entropyProfile, ouD, KLReal, KL, RotationPrerequisites.ouSmoothing_one]
  have hDhalf : entropyProfile P (1 / 2) =
      (klDiv (halfSmoothing P) (stdGaussian (Block d))).toReal := by
    simp only [entropyProfile, ouD, KLReal, KL]
    rw [← halfSmoothing_eq_ouSmoothing P]
  have hrot := rotation_kl_identity_real P hKL
  have hrot' : entropyProfile P 1 =
      2 * entropyProfile P (1 / 2) +
        (GaussianZ.ITAKLChain.mutualInformation (rotatedPairLaw P)).toReal := by
    rw [hD1, hDhalf]
    exact hrot
  have hF := halfFisher_le_information P K hK0 hSub hInt hKL
  have hLSI := gaussian_lsi_half P K hK0 hSub
  have hIeq : (GaussianZ.ITAKLChain.mutualInformation (rotatedPairLaw P)).toReal =
      entropyProfile P 1 - 2 * entropyProfile P (1 / 2) := by
    linarith
  have hmain : 2 * entropyProfile P (1 / 2) ≤
      (K + 1) * (entropyProfile P 1 - 2 * entropyProfile P (1 / 2)) := by
    rw [← hIeq]
    exact hLSI.trans hF
  have hK2 : (0 : ℝ) < K + 2 := by linarith
  have hcoef : (1 / 2) * (1 - 1 / (K + 2)) * entropyProfile P 1 =
      ((K + 1) * entropyProfile P 1) / (2 * (K + 2)) := by
    field_simp [ne_of_gt hK2]
    ring
  rw [hcoef]
  apply (le_div_iff₀ (show (0 : ℝ) < 2 * (K + 2) by positivity)).2
  nlinarith

/-! ## The two-branch interpolation -/

/-- The high-attenuation branch `1/2 ≤ z ≤ 1`: convex interpolation between the midpoint
`1/2` and the unit endpoint `1`. -/
theorem entropyProfile_le_high_branch (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤)
    (z : ℝ) (hzHalf : 1 / 2 ≤ z) (hz1 : z ≤ 1) :
    entropyProfile P z ≤ (z - (1 - z) / (K + 2)) * entropyProfile P 1 := by
  have hconv := convexOn_entropyProfile_unit P K hK hSub hKL
  have hhalf := midpoint_bound P K hK hSub hKL
  have ha : 0 ≤ 2 * (1 - z) := by linarith
  have hb : 0 ≤ 2 * z - 1 := by linarith
  have hab : 2 * (1 - z) + (2 * z - 1) = 1 := by ring
  have hinterp := hconv.2 (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) ha hb hab
  have heq : 2 * (1 - z) * (1 / 2 : ℝ) + (2 * z - 1) * 1 = z := by ring
  simp only [smul_eq_mul] at hinterp heq
  rw [heq] at hinterp
  have hweight := mul_le_mul_of_nonneg_left hhalf ha
  have hK2 : 0 < K + 2 := by linarith
  field_simp at hweight ⊢
  nlinarith

/-- The low-attenuation branch `0 ≤ z ≤ 1/2`: apply the midpoint bound to the further
smoothed law `ouSmoothing P (2z)`, whose exact subgaussian constant is
`1 + 2z(K - 1)`, use the semigroup law `H_{2z}` at half time equals `H_z`, and the chord
`D(2z) ≤ 2z D(1)`. -/
theorem entropyProfile_le_low_branch (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤)
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    entropyProfile P z ≤ z * (1 - 1 / (3 + 2 * z * (K - 1))) * entropyProfile P 1 := by
  let K' : ℝ := 1 + 2 * z * (K - 1)
  let P' : Measure (Block d) := ouSmoothing P (2 * z)
  have h2z0 : 0 ≤ 2 * z := by linarith
  have h2z1 : 2 * z ≤ 1 := by linarith
  have hK'1 : 1 ≤ K' := by dsimp [K']; nlinarith
  have hP'prob : IsProbabilityMeasure P' := by
    dsimp [P', ouSmoothing]
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  have hSub' : DirectionalSubgaussian K' P' := by
    have h := RotationPrerequisites.ouSmoothing_subgaussian_exact P K (2 * z) h2z0 h2z1 hSub
    have heq : K * (2 * z) + (1 - 2 * z) = K' := by dsimp [K']; ring
    rwa [heq] at h
  have hKL' : klDiv P' (stdGaussian (Block d)) ≠ ⊤ := by
    have hle := OUEndpoints.ouSmoothing_KL_le P (2 * z) h2z0 h2z1
    exact ne_top_of_le_ne_top hKL hle
  have hmid := midpoint_bound P' K' hK'1 hSub' hKL'
  have hhalf : entropyProfile P' (1 / 2) = entropyProfile P z := by
    simp only [P', entropyProfile, ouD]
    rw [OUEndpoints.ouSmoothing_semigroup P (2 * z) (1 / 2) h2z0 h2z1
      (by norm_num) (by norm_num)]
    congr 2
    ring
  have hone : entropyProfile P' 1 = entropyProfile P (2 * z) := by
    simp only [P', entropyProfile, ouD, RotationPrerequisites.ouSmoothing_one]
  have hK'eq : K' + 2 = 3 + 2 * z * (K - 1) := by dsimp [K']; ring
  rw [hhalf, hone, hK'eq] at hmid
  have hchord := entropyProfile_le_attenuation_mul P K hK hSub hKL (2 * z) h2z0 h2z1
  have hden : 0 < 3 + 2 * z * (K - 1) := by nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hK)]
  have hcoef : 0 ≤ (1 / 2) * (1 - 1 / (3 + 2 * z * (K - 1))) := by
    have hle : (1 : ℝ) / (3 + 2 * z * (K - 1)) ≤ 1 := by
      rw [div_le_one hden]
      linarith
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hchord hcoef
  calc entropyProfile P z
      ≤ (1 / 2) * (1 - 1 / (3 + 2 * z * (K - 1))) * entropyProfile P (2 * z) := hmid
    _ ≤ (1 / 2) * (1 - 1 / (3 + 2 * z * (K - 1))) *
          ((2 * z) * entropyProfile P 1) := hmul
    _ = z * (1 - 1 / (3 + 2 * z * (K - 1))) * entropyProfile P 1 := by ring

/-- **The two-branch contraction** (`eq:two-branch`) in attenuation form, proved from the
components of this development. -/
theorem entropyProfile_le_two_branch (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤)
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    entropyProfile P z ≤
      (if 1 / 2 ≤ z then z - (1 - z) / (K + 2)
       else z * (1 - 1 / (3 + 2 * z * (K - 1)))) * entropyProfile P 1 := by
  split_ifs with hz
  · exact entropyProfile_le_high_branch P K hK hSub hKL z hz hz1
  · exact entropyProfile_le_low_branch P K hK hSub hKL z hz0 (le_of_not_ge hz)

/-- **The two-branch contraction** (`eq:two-branch`) in heat-flow time `t = 1 - z`:
for `0 ≤ t ≤ 1`,

* `D_heat(t) ≤ (1 - t - t/(K+2)) D_heat(0)` for `0 ≤ t ≤ 1/2` (high branch, `z ≥ 1/2`);
* `D_heat(t) ≤ (1 - t)(1 - 1/(3 + 2(1 - t)(K - 1))) D_heat(0)` for `1/2 ≤ t ≤ 1`
  (low branch, `z ≤ 1/2`). -/
theorem heatProfile_le_two_branch (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    heatProfile P t ≤
      (if t ≤ 1 / 2 then 1 - t - t / (K + 2)
       else (1 - t) * (1 - 1 / (3 + 2 * (1 - t) * (K - 1)))) * heatProfile P 0 := by
  have h := entropyProfile_le_two_branch P K hK hSub hKL (1 - t) (by linarith) (by linarith)
  by_cases ht : t ≤ 1 / 2
  · have hz' : (1 : ℝ) / 2 ≤ 1 - t := by linarith
    rw [ite_eq_left hz'] at h
    rw [ite_eq_left ht]
    have h' : entropyProfile P (1 - t) ≤ (1 - t - t / (K + 2)) * entropyProfile P 1 := by
      have heq : (1 : ℝ) - (1 - t) = t := by ring
      simpa only [heq] using h
    simpa only [heatProfile, sub_zero] using h'
  · have hz' : ¬ ((1 : ℝ) / 2 ≤ 1 - t) := by linarith
    rw [ite_eq_right hz'] at h
    rw [ite_eq_right ht]
    simpa only [heatProfile, sub_zero] using h


/-! ## Heat-flow forms of the remaining regularity displays -/

/-- The relative score of the heat-flow marginal at time `t`:
`heatRelativeScore P t = ∇ log p_t + ·` with `p_t` the density of `heatLaw P t`. -/
def heatRelativeScore (P : Measure (Block d)) (t : ℝ) (y : Block d) : Block d :=
  Score.ouRelativeScore P (1 - t) y

/-- At half time the heat-flow law is the half-smoothing of the rotation identity. -/
lemma heatLaw_half (P : Measure (Block d)) :
    heatLaw P (1 / 2) = halfSmoothing P := by
  rw [heatLaw_eq_ouSmoothing, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  exact (halfSmoothing_eq_ouSmoothing P).symm

/-- **Stam's identity in heat-flow time** (conditional Gaussian-score identity): for heat times
`0 < a < b < 1` and `r = (1 - b)/(1 - a)`, the relative score at time `b` is
`sqrt r` times the posterior mean of the score at time `a` under the further heat step
`delta = (b - a)/(1 - a) = 1 - r`. -/
theorem gaussian_score_identity_heat (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∀ᵐ y ∂(heatLaw P b),
      heatRelativeScore P b y =
        Real.sqrt ((1 - b) / (1 - a)) •
          (∫ x, heatRelativeScore P a x
            ∂Score.posteriorKernel (heatLaw P a) (1 - (1 - b) / (1 - a))
                (Real.sqrt ((1 - b) / (1 - a))) y) := by
  let w : ℝ := 1 - a
  let r : ℝ := (1 - b) / (1 - a)
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hw1 : w < 1 := by dsimp [w]; linarith
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact div_nonneg (by linarith) (by linarith)
  have hr1 : r < 1 := by
    dsimp [r]
    exact (div_lt_one (by linarith)).2 (by linarith)
  have h := gaussian_score_identity P hP w r hw0 hw1 hr0 hr1
  have ha1 : (1 - a) ≠ 0 := by linarith
  have hwr : w * r = 1 - b := by
    dsimp [w, r]
    field_simp [ha1]
  rw [hwr] at h
  rw [← heatLaw_eq_ouSmoothing P b] at h
  have hlaw : ouSmoothing P w = heatLaw P a := by
    dsimp [w]
    exact (heatLaw_eq_ouSmoothing P a).symm
  simp only [hlaw] at h
  simpa [heatRelativeScore, r] using h

/-- **Monotonicity of the normalized heat-flow Fisher information**: for
`0 < a < b < 1`, `F_h(b)/(1 - b) ≤ F_h(a)/(1 - a)`. -/
theorem heatFisher_ratio_antitone (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    heatFisher P b / (1 - b) ≤ heatFisher P a / (1 - a) := by
  have h := fisher_ratio_monotone P hP (z := 1 - b) (w := 1 - a)
    (by linarith) (by linarith) (by linarith)
  simpa [heatFisher] using h

/-- **Gaussian channel bound in heat-flow time**:
`D_h(t) ≤ ((1-t) m_2 + d(-(1-t) - log t))/2` for `0 < t ≤ 1`. -/
theorem heatProfile_channel_bound (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    heatProfile P t ≤
      ((1 - t) * secondMoment P + (d : ℝ) * (-(1 - t) - Real.log t)) / 2 := by
  have h := (OUEndpoints.ouSmoothing_KL_upper P hP (1 - t) (by linarith) (by linarith)).2
  simpa [heatProfile, entropyProfile, ouD, KLReal, sub_sub_cancel] using h

/-- **The heat-flow profile tends to zero at the Gaussian endpoint**:
`D_h(t) → 0` as `t ↑ 1`. -/
theorem heatProfile_tendsto_one (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) :
    Tendsto (heatProfile P) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hz := OUEndpoints.ouSmoothing_KL_tendsto_zero P hP
  have hmap : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] (1 : ℝ)) (𝓝[Ico (0 : ℝ) 1] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] (1 : ℝ)) (𝓝 (1 - 1)) :=
        (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
      simpa using hc
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht ht0
      have ht1 : t < 1 := ht
      have ht0' : (0 : ℝ) < t := ht0
      exact ⟨by linarith, by linarith⟩
  have hcomp := hz.comp hmap
  change Tendsto (fun t : ℝ => entropyProfile P (1 - t)) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) at hcomp ⊢
  exact hcomp

/-- Continuity of the heat-flow profile on the closed heat-time interval `[0,1]`. -/
theorem continuousOn_heatProfile_unit (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 0 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤) :
    ContinuousOn (heatProfile P) (Icc 0 1) := by
  have hP := directionalSubgaussian_finiteMoment P K hK hSub
  have hderiv : ∀ z ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (entropyProfile P) (relativeFisher P z / (2 * z)) z :=
    fun z hz => hasDerivAt_entropyProfile P K hK hSub hz.1 hz.2
  have hcont := continuousOn_entropyProfile_unit P hP hKL hderiv
  have hinner : ContinuousOn (fun t : ℝ => 1 - t) (Icc 0 1) := by fun_prop
  have hmap : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := by
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcomp := hcont.comp hinner hmap
  change ContinuousOn (fun t : ℝ => entropyProfile P (1 - t)) (Icc 0 1) at hcomp ⊢
  exact hcomp

/-- Convexity of the heat-flow profile on `[0,1]`, from monotonicity of
`F_h(t)/(1 - t)`. -/
theorem convexOn_heatProfile_unit (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤) :
    ConvexOn ℝ (Icc 0 1) (heatProfile P) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hP := directionalSubgaussian_finiteMoment P K hK0 hSub
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (heatProfile P) (-(heatFisher P t) / (2 * (1 - t))) t :=
    fun t ht => hasDerivAt_heatProfile P K hK0 hSub ht.1 ht.2
  have hcont := continuousOn_heatProfile_unit P K hK0 hSub hKL
  apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) hcont
  · intro t ht
    rw [interior_Icc] at ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  · intro s hs t ht hst
    rw [interior_Icc] at hs ht
    rw [(hderiv s hs).deriv, (hderiv t ht).deriv]
    have h := heatFisher_ratio_antitone P hP hs.1 hst ht.2
    have e1 : -(heatFisher P s) / (2 * (1 - s)) = -(heatFisher P s / (1 - s)) / 2 := by
      field_simp [ne_of_gt (show (0 : ℝ) < 1 - s by linarith [hs.2])]
    have e2 : -(heatFisher P t) / (2 * (1 - t)) = -(heatFisher P t / (1 - t)) / 2 := by
      field_simp [ne_of_gt (show (0 : ℝ) < 1 - t by linarith [ht.2])]
    rw [e1, e2]
    linarith

/-- The chord bound in heat-flow time: `D_h(t) ≤ (1 - t) D_h(0)` on `[0,1]`. -/
theorem heatProfile_le_chord (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    heatProfile P t ≤ (1 - t) * heatProfile P 0 := by
  have h := entropyProfile_le_attenuation_mul P K hK hSub hKL (1 - t) (by linarith) (by linarith)
  rw [heatProfile_zero]
  simpa only [heatProfile] using h

/-- The midpoint bound in heat-flow time. -/
theorem heatProfile_midpoint_bound (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤) :
    heatProfile P (1 / 2) ≤
      (1 / 2) * (1 - 1 / (K + 2)) * heatProfile P 0 := by
  have h := midpoint_bound P K hK hSub hKL
  rw [heatProfile_half, heatProfile_zero]
  exact h

/-- The high branch in heat-flow time: for `0 ≤ t ≤ 1/2`,
`D_h(t) ≤ (1 - t - t/(K+2)) D_h(0)`. -/
theorem heatProfile_le_high_branch (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    heatProfile P t ≤ (1 - t - t / (K + 2)) * heatProfile P 0 := by
  have h := entropyProfile_le_high_branch P K hK hSub hKL (1 - t) (by linarith) (by linarith)
  rw [heatProfile_zero]
  have heq : (1 : ℝ) - (1 - t) = t := by ring
  simpa [heatProfile, heq] using h

/-- The low branch in heat-flow time: for `1/2 ≤ t ≤ 1`,
`D_h(t) ≤ (1 - t)(1 - 1/(3 + 2(1 - t)(K - 1))) D_h(0)`. -/
theorem heatProfile_le_low_branch (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 1 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤)
    (t : ℝ) (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    heatProfile P t ≤
      (1 - t) * (1 - 1 / (3 + 2 * (1 - t) * (K - 1))) * heatProfile P 0 := by
  have h := entropyProfile_le_low_branch P K hK hSub hKL (1 - t) (by linarith) (by linarith)
  rw [heatProfile_zero]
  simpa only [heatProfile] using h

end GaussianZ.ITALogSobolev
