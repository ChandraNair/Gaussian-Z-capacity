import GaussianZ.V11.ExactBoundaryEnvelope
import GaussianZ.CenteredRawTrial
import GaussianZ.StandardGaussianSmoothing

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open GaussianZ FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode

namespace GaussianZ.RawV11Bridge

noncomputable section

open GaussianZ.V11

variable {n : ℕ}

/-- The constant-auxiliary V11 trial induced by the two actual codeword laws.
The second sender is Costa-rescaled, while the first conditional kernel is the
constant kernel at the first codeword's pushforward law. -/
noncomputable def codeTrial (a : ℝ) (C : FiniteTwoUserBlockCode n) :
    V11.Trial n Unit where
  standardBorel := inferInstance
  P_U := Measure.dirac ()
  probability_U := inferInstance
  P_X1_given_U := Kernel.const Unit (C.law.map C.X₁)
  markov_X1 := inferInstance
  P_X2 := C.law.map (fun ω ↦ a⁻¹ • C.X₂ ω)
  probability_X2 := inferInstance
  finitePower_X1 := by
    change V11.HasFiniteSecondMoment
      ((Measure.dirac ()).bind ⇑(Kernel.const Unit (C.law.map C.X₁)))
    rw [Measure.dirac_bind (by fun_prop)]
    exact (integrable_map_measure (by fun_prop) C.X₁_measurable.aemeasurable).2
      C.integrable_X₁
  finitePower_X2 := by
    exact (integrable_map_measure (by fun_prop)
      (C.X₂_measurable.const_smul a⁻¹).aemeasurable).2
      (GaussianZ.WeightedInformation.integrable_norm_sq_inv_smul
        C.law C.X₂ a C.integrable_X₂)

@[simp] lemma codeTrial_P_X1 (a : ℝ) (C : FiniteTwoUserBlockCode n) :
    (codeTrial a C).P_X1 = C.law.map C.X₁ := by
  unfold V11.Trial.P_X1 codeTrial
  exact Measure.dirac_bind (by fun_prop) ()

lemma codeTrial_secondMoment_one (a : ℝ) (C : FiniteTwoUserBlockCode n) :
    V11.secondMoment (codeTrial a C).P_X1 = C.power₁ := by
  rw [codeTrial_P_X1]
  unfold V11.secondMoment FiniteTwoUserBlockCode.power₁
  exact integral_map C.X₁_measurable.aemeasurable (by fun_prop)

lemma codeTrial_secondMoment_two (a : ℝ) (C : FiniteTwoUserBlockCode n) :
    V11.secondMoment (codeTrial a C).P_X2 =
      GaussianZ.WeightedInformation.blockPower C.law
        (fun ω ↦ a⁻¹ • C.X₂ ω) := by
  unfold V11.secondMoment GaussianZ.WeightedInformation.blockPower codeTrial
  exact integral_map (C.X₂_measurable.const_smul a⁻¹).aemeasurable (by fun_prop)

end
end GaussianZ.RawV11Bridge


namespace GaussianZ.RawV11Bridge

noncomputable section

open GaussianZ.V11

variable {n : ℕ}

/-- Pushforward of a sum of independent block-valued random variables is the
archive's independent-sum law. -/
lemma map_add_eq_independentSum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Z : Ω → V11.Block n)
    (hX : Measurable X) (hZ : Measurable Z) (h : IndepFun X Z μ) :
    μ.map (fun ω ↦ X ω + Z ω) =
      V11.independentSum (μ.map X) (μ.map Z) := by
  exact GaussianZ.RegularChannel.map_of_indepFun_sender_noise
    μ X Z hX hZ h (fun p : V11.Block n × V11.Block n ↦ p.1 + p.2) measurable_add

lemma indep_X1_Z1 (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) : IndepFun C.X₁ P.Z₁ C.law := by
  have hpair : IndepFun (fun ω ↦ (C.source₁ ω, C.source₂ ω)) P.Z₁ C.law := by
    simpa only [Function.comp_def, id_eq] using
      P.independent_senders_noises.comp measurable_id measurable_fst
  have hφ : Measurable (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦
      C.encoder₁ q.1) := C.encoder₁_measurable.comp measurable_fst
  change IndepFun (fun ω ↦ C.encoder₁ (C.source₁ ω)) P.Z₁ C.law
  exact hpair.comp hφ measurable_id

/-- After Costa rescaling, sender 2's codeword is independent of the complete
interference-plus-noise term seen at receiver 2. -/
lemma indep_interference_scaled_X2 (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) :
    IndepFun (fun ω ↦ C.X₁ ω + a⁻¹ • P.Z₂ ω)
      (fun ω ↦ a⁻¹ • C.X₂ ω) C.law := by
  change IndepFun (fun ω ↦ C.encoder₁ (C.source₁ ω) + a⁻¹ • P.Z₂ ω)
    (fun ω ↦ a⁻¹ • C.encoder₂ (C.source₂ ω)) C.law
  have hpair : IndepFun (fun ω ↦ (C.source₁ ω, C.source₂ ω)) P.Z₂ C.law := by
    simpa only [Function.comp_def, id_eq] using
      P.independent_senders_noises.comp measurable_id measurable_snd
  have hBAC : IndepFun C.source₂ (fun ω ↦ (C.source₁ ω, P.Z₂ ω)) C.law :=
    GaussianZ.RegularChannel.indepFun_snd_prodMk_of_indepFun
      C.law C.source₁ C.source₂ P.Z₂ C.source₁_measurable C.source₂_measurable
      P.Z₂_measurable C.independent_senders hpair
  have hφ : Measurable (fun q : (Fin C.M₁ × C.R₁) × V11.Block n ↦
      C.encoder₁ q.1 + a⁻¹ • q.2) :=
    (C.encoder₁_measurable.comp measurable_fst).add
      ((measurable_const_smul a⁻¹).comp measurable_snd)
  have hψ : Measurable (fun q : Fin C.M₂ × C.R₂ ↦ a⁻¹ • C.encoder₂ q) :=
    (C.encoder₂_measurable.const_smul a⁻¹)
  simpa only [Function.comp_def, id_eq] using (hBAC.comp hψ hφ).symm

lemma scaled_channel_two (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) (ha : a ≠ 0) :
    (fun ω ↦ a⁻¹ • C.Y₂ ω) =ᵐ[C.law]
      fun ω ↦ (C.X₁ ω + a⁻¹ • P.Z₂ ω) + a⁻¹ • C.X₂ ω := by
  filter_upwards [P.channel₂] with ω hω
  rw [hω]
  simp only [smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul]
  abel

@[simp] lemma codeTrial_P_Y1_given_U (a : ℝ) (C : FiniteTwoUserBlockCode n)
    (u : Unit) : (codeTrial a C).P_Y1_given_U u =
      V11.independentSum (C.law.map C.X₁) (V11.isotropicGaussian 0 1) := by
  rw [V11.Trial.P_Y1_given_U, V11.addIndependent_apply]
  rfl

lemma codeTrial_P_Y1 (a : ℝ) (C : FiniteTwoUserBlockCode n) :
    (codeTrial a C).P_Y1 =
      V11.independentSum (C.law.map C.X₁) (V11.isotropicGaussian 0 1) := by
  unfold V11.Trial.P_Y1 V11.Trial.P_Y1_given_U
  rw [V11.bind_addIndependent]
  change V11.independentSum (codeTrial a C).P_X1 _ = _
  rw [codeTrial_P_X1]

lemma physical_Y1_law (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) :
    C.law.map C.Y₁ = V11.independentSum (C.law.map C.X₁)
      (V11.isotropicGaussian 0 1) := by
  calc
    C.law.map C.Y₁ = C.law.map (fun ω ↦ C.X₁ ω + P.Z₁ ω) :=
      Measure.map_congr P.channel₁
    _ = V11.independentSum (C.law.map C.X₁) (C.law.map P.Z₁) :=
      map_add_eq_independentSum C.law C.X₁ P.Z₁ C.X₁_measurable P.Z₁_measurable
        (indep_X1_Z1 C P)
    _ = _ := by rw [P.noise₁_law, V11.OUEndpoints.isotropicGaussian_zero_one]

/-- The normalized unit noise and the archive's extra noise combine to the
 Costa-rescaled physical receiver-2 noise variance. -/
lemma codeTrial_P_T_of_variance (a : ℝ) (C : FiniteTwoUserBlockCode n)
    {N : ℝ} (hN : 0 ≤ N) :
    (codeTrial a C).P_T N = V11.independentSum (C.law.map C.X₁)
      (V11.isotropicGaussian 0 (1 + N)) := by
  unfold V11.Trial.P_T V11.Trial.P_T_given_U
  rw [V11.bind_addIndependent]
  change V11.independentSum (codeTrial a C).P_Y1
    (V11.isotropicGaussian 0 N) = _
  rw [codeTrial_P_Y1]
  change (Measure.conv (C.law.map C.X₁) (V11.isotropicGaussian 0 1)).conv
    (V11.isotropicGaussian 0 N) = _
  rw [Measure.conv_assoc]
  change V11.independentSum (C.law.map C.X₁)
    (V11.independentSum (V11.isotropicGaussian 0 1)
      (V11.isotropicGaussian 0 N)) = _
  rw [V11.independentSum_isotropicGaussian _ _ (by norm_num) hN]
  simp

lemma scaled_noise_law (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) :
    C.law.map (fun ω ↦ a⁻¹ • P.Z₂ ω) =
      V11.isotropicGaussian 0 ((a⁻¹) ^ 2) := by
  calc
    C.law.map (fun ω ↦ a⁻¹ • P.Z₂ ω) =
        (C.law.map P.Z₂).map (fun z ↦ a⁻¹ • z) :=
      (Measure.map_map (measurable_const_smul a⁻¹) P.Z₂_measurable).symm
    _ = (stdGaussian (V11.Block n)).map (fun z ↦ a⁻¹ • z) := by rw [P.noise₂_law]
    _ = (V11.isotropicGaussian (0 : V11.Block n) 1).map (fun z ↦ a⁻¹ • z) := by
      rw [V11.OUEndpoints.isotropicGaussian_zero_one]
    _ = _ := by
      simpa using (V11.isotropicGaussian_zero_map_smul (n := n) a⁻¹ 1
        (by norm_num))

lemma interference_law_of_variance (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) {N : ℝ} (hN : 1 + N = (a⁻¹) ^ 2) :
    C.law.map (fun ω ↦ C.X₁ ω + a⁻¹ • P.Z₂ ω) =
      V11.independentSum (C.law.map C.X₁) (V11.isotropicGaussian 0 (1 + N)) := by
  rw [map_add_eq_independentSum C.law C.X₁ (fun ω ↦ a⁻¹ • P.Z₂ ω)
    C.X₁_measurable (P.Z₂_measurable.const_smul a⁻¹) ?_, scaled_noise_law C P, ← hN]
  have hp : IndepFun C.X₁ P.Z₂ C.law := by
    have hpair : IndepFun (fun ω ↦ (C.source₁ ω, C.source₂ ω)) P.Z₂ C.law := by
      simpa only [Function.comp_def, id_eq] using
        P.independent_senders_noises.comp measurable_id measurable_snd
    have hφ : Measurable (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦
        C.encoder₁ q.1) := C.encoder₁_measurable.comp measurable_fst
    change IndepFun (fun ω ↦ C.encoder₁ (C.source₁ ω)) P.Z₂ C.law
    exact hpair.comp hφ measurable_id
  exact hp.comp measurable_id (measurable_const_smul a⁻¹)

lemma codeTrial_P_Y2_of_variance (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) (ha : a ≠ 0) {N : ℝ}
    (hN₀ : 0 ≤ N) (hN : 1 + N = (a⁻¹) ^ 2) :
    (codeTrial a C).P_Y2 N = C.law.map (fun ω ↦ a⁻¹ • C.Y₂ ω) := by
  unfold V11.Trial.P_Y2 V11.Trial.P_Y2_given_U
  rw [V11.bind_addIndependent]
  change V11.independentSum ((codeTrial a C).P_T N) (codeTrial a C).P_X2 = _
  rw [codeTrial_P_T_of_variance a C hN₀]
  rw [← interference_law_of_variance C P hN]
  symm
  calc
    C.law.map (fun ω ↦ a⁻¹ • C.Y₂ ω) = C.law.map
        (fun ω ↦ (C.X₁ ω + a⁻¹ • P.Z₂ ω) + a⁻¹ • C.X₂ ω) :=
      Measure.map_congr (scaled_channel_two C P ha)
    _ = _ := map_add_eq_independentSum C.law _ _
      (C.X₁_measurable.add (P.Z₂_measurable.const_smul a⁻¹))
      (C.X₂_measurable.const_smul a⁻¹) (indep_interference_scaled_X2 C P)

end
end GaussianZ.RawV11Bridge


namespace GaussianZ.RawV11Bridge

noncomputable section

open GaussianZ.V11

variable {n : ℕ}

/-- Genuine mutual information of an independent input passed through an
isotropic Gaussian additive channel, computed by output minus noise entropy.
Every needed logarithm is integrable by the proved Gaussian smoothing and
Gaussian entropy packages. -/
lemma mutualInformation_translationJoint_isotropic_toReal
    (μ : Measure (V11.Block n)) [IsProbabilityMeasure μ]
    (hμ : V11.HasFiniteSecondMoment μ) {v : ℝ} (hv : 0 < v) :
    (V11.mutualInformation
      (GaussianZ.translationJoint μ (V11.isotropicGaussian 0 v))).toReal =
      V11.differentialEntropy (V11.independentSum μ (V11.isotropicGaussian 0 v)) -
        V11.gaussianEntropy n v := by
  let γ : Measure (V11.Block n) := V11.isotropicGaussian 0 v
  let density : V11.Block n → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
    (Real.exp (-(n : ℝ) * Real.log (2 * Real.pi * v) / 2 - ‖x‖ ^ 2 / (2 * v)))
  have hdensity : γ = volume.withDensity density := by
    simpa only [density, γ, sub_zero] using
      V11.isotropicGaussian_eq_withDensity (0 : V11.Block n) hv
  have hγac : γ ≪ volume := V11.isotropicGaussian_ac_volume 0 hv
  have hrn : γ.rnDeriv volume =ᵐ[γ] density := by
    filter_upwards [hγac.ae_le (V11.isotropicGaussian_rnDeriv_ae 0 hv)] with x hx
    simpa only [density, γ, sub_zero] using hx
  have hγentropy : V11.HasFiniteDifferentialEntropy γ :=
    (V11.isotropicGaussian_entropy (0 : V11.Block n) hv).1
  have hlog : Integrable (fun z ↦ Real.log ((density z).toReal)) γ := by
    apply hγentropy.2.congr
    filter_upwards [hrn] with z hz
    rw [hz]
  have hsmooth := V11.Smoothing.independentSum_gaussian_finiteEntropy
    (V11.Smoothing.gaussianDensityFormula n) μ hμ v hv
  have hlogout : Integrable
      (fun y ↦ Real.log (((GaussianZ.translationJoint μ γ).snd.rnDeriv
        volume y).toReal)) (GaussianZ.translationJoint μ γ).snd := by
    rw [GaussianZ.translationJoint_snd]
    exact hsmooth.2
  have h := GaussianZ.toReal_jointMutualInformation_translationJoint
    volume μ γ density (by fun_prop) hdensity
    (V11.volume_ac_isotropicGaussian 0 hv) hlog hlogout
  rw [GaussianZ.translationJoint_snd] at h
  change (V11.mutualInformation (GaussianZ.translationJoint μ γ)).toReal =
    V11.differentialEntropy (V11.independentSum μ γ) -
      V11.differentialEntropy γ at h
  change (V11.mutualInformation (GaussianZ.translationJoint μ γ)).toReal = _
  calc
    _ = V11.differentialEntropy (V11.independentSum μ γ) -
        V11.differentialEntropy γ := h
    _ = _ := by rw [show V11.differentialEntropy γ = V11.gaussianEntropy n v from
      (V11.isotropicGaussian_entropy (0 : V11.Block n) hv).2]

/-- Raw independent additive-noise joint laws coincide with the translation
joint used in the archive's mutual-information definition. -/
lemma mi_add_eq_translationJoint {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Z : Ω → V11.Block n)
    (hX : Measurable X) (hZ : Measurable Z) (h : IndepFun X Z μ) :
    GaussianZ.WeightedInformation.mi μ X (fun ω ↦ X ω + Z ω) =
      V11.mutualInformation (GaussianZ.translationJoint (μ.map X) (μ.map Z)) := by
  have hj : μ.map (fun ω ↦ (X ω, X ω + Z ω)) =
      GaussianZ.translationJoint (μ.map X) (μ.map Z) := by
    exact GaussianZ.RegularChannel.map_of_indepFun_sender_noise
      μ X Z hX hZ h _ (measurable_fst.prodMk measurable_add)
  have ho : μ.map (fun ω ↦ X ω + Z ω) =
      (GaussianZ.translationJoint (μ.map X) (μ.map Z)).snd := by
    rw [GaussianZ.translationJoint_snd]
    exact map_add_eq_independentSum μ X Z hX hZ h
  unfold GaussianZ.WeightedInformation.mi V11.mutualInformation
  change InformationTheory.klDiv _ _ = GaussianZ.jointMutualInformation _
  unfold GaussianZ.jointMutualInformation
  rw [hj, ho]
  have hf : (GaussianZ.translationJoint (μ.map X) (μ.map Z)).map Prod.fst =
      μ.map X := by
    rw [GaussianZ.translationJoint, Measure.map_map measurable_fst
      (MeasurableEquiv.shearAddRight _).measurable]
    calc
      _ = ((μ.map X).prod (μ.map Z)).map Prod.fst := by
        congr 1
      _ = _ := by simp
  rw [hf]
  rfl

end
end GaussianZ.RawV11Bridge


namespace GaussianZ.RawV11Bridge

noncomputable section

open GaussianZ.V11

variable {n : ℕ}

lemma mi_congr_right_ae {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (U : Ω → X) (Y Y' : Ω → V11.Block n)
    (h : Y =ᵐ[μ] Y') : GaussianZ.WeightedInformation.mi μ U Y =
      GaussianZ.WeightedInformation.mi μ U Y' := by
  unfold GaussianZ.WeightedInformation.mi
  have hj : μ.map (fun ω ↦ (U ω, Y ω)) = μ.map (fun ω ↦ (U ω, Y' ω)) := by
    apply Measure.map_congr
    filter_upwards [h] with ω hω
    rw [hω]
  rw [hj, Measure.map_congr h]

lemma independentSum_comm (μ ν : Measure (V11.Block n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    V11.independentSum μ ν = V11.independentSum ν μ := by
  change μ.conv ν = ν.conv μ
  exact Measure.conv_comm μ ν

/-- Translation-channel information at an arbitrary properly normalized noise
law.  The two entropy-finiteness inputs are proved below for the exact raw code
laws; none is encoded into the definition of mutual information. -/
lemma mutualInformation_translationJoint_toReal_of_density
    (μ γ : Measure (V11.Block n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (density : V11.Block n → ℝ≥0∞) (hdmeas : Measurable density)
    (hdensity : γ = volume.withDensity density) (hvolγ : volume ≪ γ)
    (hlog : Integrable (fun z ↦ Real.log ((density z).toReal)) γ)
    (hout : V11.HasFiniteDifferentialEntropy (V11.independentSum μ γ)) :
    (V11.mutualInformation (GaussianZ.translationJoint μ γ)).toReal =
      V11.differentialEntropy (V11.independentSum μ γ) -
        V11.differentialEntropy γ := by
  have hlogout : Integrable
      (fun y ↦ Real.log (((GaussianZ.translationJoint μ γ).snd.rnDeriv
        volume y).toReal)) (GaussianZ.translationJoint μ γ).snd := by
    rw [GaussianZ.translationJoint_snd]
    exact hout.2
  have h := GaussianZ.toReal_jointMutualInformation_translationJoint
    volume μ γ density hdmeas hdensity hvolγ hlog hlogout
  rw [GaussianZ.translationJoint_snd] at h
  exact h

/-- The Gaussian-mixture noise after deleting the first receiver's unit-noise
component from the normalized second channel has an everywhere-positive
explicit Lebesgue density. -/
lemma smoothed_volume_ac (μ : Measure (V11.Block n)) [IsProbabilityMeasure μ]
    {v : ℝ} (hv : 0 < v) :
    volume ≪ V11.independentSum μ (V11.isotropicGaussian 0 v) := by
  rw [V11.Smoothing.independentSum_gaussian_withDensity
    (V11.Smoothing.gaussianDensityFormula n) μ v hv]
  apply withDensity_absolutelyContinuous' (by fun_prop)
  exact ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr
    (V11.Smoothing.smoothedDensity_pos μ v hv x)).ne'

lemma smoothed_log_density_integrable
    (μ : Measure (V11.Block n)) [IsProbabilityMeasure μ]
    (hμ : V11.HasFiniteSecondMoment μ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun z ↦ Real.log ((ENNReal.ofReal
      (V11.Smoothing.smoothedDensity μ v z)).toReal))
      (V11.independentSum μ (V11.isotropicGaussian 0 v)) := by
  have hlog := V11.Smoothing.smoothedDensity_log_integrable μ
    (V11.independentSum μ (V11.isotropicGaussian 0 v)) hμ
    (V11.independentSum_finiteSecondMoment μ (V11.isotropicGaussian 0 v) hμ
      (V11.isotropicGaussian_finiteSecondMoment 0 v)) v hv
  apply hlog.congr
  exact ae_of_all _ fun z ↦ by
    change Real.log (V11.Smoothing.smoothedDensity μ v z) =
      Real.log ((ENNReal.ofReal (V11.Smoothing.smoothedDensity μ v z)).toReal)
    rw [ENNReal.toReal_ofReal (V11.Smoothing.smoothedDensity_pos μ v hv z).le]

lemma independentSum_input_finiteMoment
    (μ ν : Measure (V11.Block n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : V11.HasFiniteSecondMoment μ) (hν : V11.HasFiniteSecondMoment ν) :
    V11.HasFiniteSecondMoment (V11.independentSum μ ν) :=
  V11.independentSum_finiteSecondMoment μ ν hμ hν

end
end GaussianZ.RawV11Bridge


namespace GaussianZ.RawV11Bridge

noncomputable section

open GaussianZ.V11

variable {n : ℕ}

lemma finiteMoment_map_X1 (C : FiniteTwoUserBlockCode n) :
    V11.HasFiniteSecondMoment (C.law.map C.X₁) :=
  (integrable_map_measure (by fun_prop) C.X₁_measurable.aemeasurable).2 C.integrable_X₁

lemma finiteMoment_map_scaled_X2 (C : FiniteTwoUserBlockCode n) (a : ℝ) :
    V11.HasFiniteSecondMoment (C.law.map (fun ω ↦ a⁻¹ • C.X₂ ω)) :=
  (integrable_map_measure (by fun_prop)
    (C.X₂_measurable.const_smul a⁻¹).aemeasurable).2
    (GaussianZ.WeightedInformation.integrable_norm_sq_inv_smul
      C.law C.X₂ a C.integrable_X₂)

lemma codeTrial_P_Y2_eq_independentSum (a : ℝ) (C : FiniteTwoUserBlockCode n)
    (N : ℝ) : (codeTrial a C).P_Y2 N =
      V11.independentSum ((codeTrial a C).P_T N) (codeTrial a C).P_X2 := by
  unfold V11.Trial.P_Y2 V11.Trial.P_Y2_given_U
  rw [V11.bind_addIndependent]
  change V11.independentSum ((codeTrial a C).P_T N) (codeTrial a C).P_X2 = _
  rfl

lemma information_one_toReal_entropy (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) :
    (GaussianZ.WeightedInformation.mi C.law C.X₁ C.Y₁).toReal =
      V11.differentialEntropy (codeTrial a C).P_Y1 - V11.gaussianEntropy n 1 := by
  have hnoise : C.law.map P.Z₁ = V11.isotropicGaussian 0 1 :=
    P.noise₁_law.trans V11.OUEndpoints.isotropicGaussian_zero_one.symm
  calc
    _ = (GaussianZ.WeightedInformation.mi C.law C.X₁
        (fun ω ↦ C.X₁ ω + P.Z₁ ω)).toReal := congrArg ENNReal.toReal
      (mi_congr_right_ae C.law C.X₁ C.Y₁ _ P.channel₁)
    _ = (V11.mutualInformation (GaussianZ.translationJoint
        (C.law.map C.X₁) (C.law.map P.Z₁))).toReal := congrArg ENNReal.toReal
      (mi_add_eq_translationJoint C.law C.X₁ P.Z₁ C.X₁_measurable P.Z₁_measurable
        (indep_X1_Z1 C P))
    _ = _ := by
      rw [hnoise, mutualInformation_translationJoint_isotropic_toReal
        (C.law.map C.X₁) (finiteMoment_map_X1 C) (by norm_num : (0 : ℝ) < 1),
        codeTrial_P_Y1]

lemma information_two_toReal_entropy (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) (ha : a ≠ 0) {N : ℝ}
    (hN₀ : 0 ≤ N) (hNv : 0 < 1 + N) (hN : 1 + N = (a⁻¹) ^ 2) :
    (GaussianZ.WeightedInformation.mi C.law (fun ω ↦ a⁻¹ • C.X₂ ω)
      (fun ω ↦ a⁻¹ • C.Y₂ ω)).toReal =
      V11.differentialEntropy ((codeTrial a C).P_Y2 N) -
        V11.differentialEntropy ((codeTrial a C).P_T N) := by
  let T : C.Ω → V11.Block n := fun ω ↦ C.X₁ ω + a⁻¹ • P.Z₂ ω
  let μ₁ : Measure (V11.Block n) := C.law.map C.X₁
  let μ₂ : Measure (V11.Block n) := C.law.map (fun ω ↦ a⁻¹ • C.X₂ ω)
  let γ : Measure (V11.Block n) := V11.isotropicGaussian 0 (1 + N)
  have hμ₁ : V11.HasFiniteSecondMoment μ₁ := finiteMoment_map_X1 C
  have hμ₂ : V11.HasFiniteSecondMoment μ₂ := finiteMoment_map_scaled_X2 C a
  have hT : C.law.map T = V11.independentSum μ₁ γ :=
    interference_law_of_variance C P hN
  have hchannel : (fun ω ↦ a⁻¹ • C.Y₂ ω) =ᵐ[C.law]
      fun ω ↦ a⁻¹ • C.X₂ ω + T ω := by
    filter_upwards [scaled_channel_two C P ha] with ω hω
    dsimp only [T] at *
    rw [hω]
    abel
  have hout : V11.HasFiniteDifferentialEntropy
      (V11.independentSum μ₂ (V11.independentSum μ₁ γ)) := by
    have hreorder : V11.independentSum μ₂ (V11.independentSum μ₁ γ) =
        V11.independentSum (V11.independentSum μ₂ μ₁) γ := by
      change μ₂.conv (μ₁.conv γ) = (μ₂.conv μ₁).conv γ
      rw [Measure.conv_assoc]
    rw [hreorder]
    exact V11.Smoothing.independentSum_gaussian_finiteEntropy
      (V11.Smoothing.gaussianDensityFormula n) (V11.independentSum μ₂ μ₁)
      (V11.independentSum_finiteSecondMoment μ₂ μ₁ hμ₂ hμ₁) (1 + N) hNv
  have hnoiseDensity : V11.independentSum μ₁ γ = volume.withDensity
      (fun y ↦ ENNReal.ofReal (V11.Smoothing.smoothedDensity μ₁ (1 + N) y)) :=
    V11.Smoothing.independentSum_gaussian_withDensity
      (V11.Smoothing.gaussianDensityFormula n) μ₁ (1 + N) hNv
  have hmi : (V11.mutualInformation (GaussianZ.translationJoint μ₂
      (V11.independentSum μ₁ γ))).toReal =
      V11.differentialEntropy (V11.independentSum μ₂ (V11.independentSum μ₁ γ)) -
        V11.differentialEntropy (V11.independentSum μ₁ γ) :=
    mutualInformation_translationJoint_toReal_of_density μ₂ (V11.independentSum μ₁ γ)
      (fun y ↦ ENNReal.ofReal (V11.Smoothing.smoothedDensity μ₁ (1 + N) y))
      (by fun_prop) hnoiseDensity (smoothed_volume_ac μ₁ hNv)
      (smoothed_log_density_integrable μ₁ hμ₁ hNv) hout
  calc
    _ = (GaussianZ.WeightedInformation.mi C.law (fun ω ↦ a⁻¹ • C.X₂ ω)
        (fun ω ↦ a⁻¹ • C.X₂ ω + T ω)).toReal := congrArg ENNReal.toReal
      (mi_congr_right_ae C.law (fun ω ↦ a⁻¹ • C.X₂ ω) _ _ hchannel)
    _ = (V11.mutualInformation (GaussianZ.translationJoint μ₂
        (C.law.map T))).toReal := congrArg ENNReal.toReal
      (mi_add_eq_translationJoint C.law (fun ω ↦ a⁻¹ • C.X₂ ω) T
        (C.X₂_measurable.const_smul a⁻¹) (C.X₁_measurable.add
          (P.Z₂_measurable.const_smul a⁻¹)) (indep_interference_scaled_X2 C P).symm)
    _ = V11.differentialEntropy (V11.independentSum μ₂ (V11.independentSum μ₁ γ)) -
        V11.differentialEntropy (V11.independentSum μ₁ γ) := by rw [hT]; exact hmi
    _ = V11.differentialEntropy (V11.independentSum (V11.independentSum μ₁ γ) μ₂) -
        V11.differentialEntropy (V11.independentSum μ₁ γ) := by
      rw [independentSum_comm μ₂ (V11.independentSum μ₁ γ)]
    _ = _ := by
      rw [codeTrial_P_Y2_eq_independentSum,
        codeTrial_P_T_of_variance a C (N := N) hN₀]
      rfl

end
end GaussianZ.RawV11Bridge


namespace GaussianZ.RawV11Bridge

noncomputable section

open GaussianZ.V11

variable {n : ℕ}

lemma codeTrial_conditionalEntropy_Y1 (a : ℝ) (C : FiniteTwoUserBlockCode n) :
    V11.conditionalDifferentialEntropy (codeTrial a C).P_U
      (codeTrial a C).P_Y1_given_U =
      V11.differentialEntropy (codeTrial a C).P_Y1 := by
  have h : (codeTrial a C).P_Y1 = (codeTrial a C).P_Y1_given_U () := by
    unfold V11.Trial.P_Y1
    exact Measure.dirac_bind (by fun_prop) ()
  unfold V11.conditionalDifferentialEntropy
  change (∫ u : Unit, _ ∂Measure.dirac ()) = _
  rw [integral_dirac, ← h]

lemma codeTrial_conditionalEntropy_T (a : ℝ) (C : FiniteTwoUserBlockCode n)
    (N : ℝ) : V11.conditionalDifferentialEntropy (codeTrial a C).P_U
      ((codeTrial a C).P_T_given_U N) =
      V11.differentialEntropy ((codeTrial a C).P_T N) := by
  have h : (codeTrial a C).P_T N = (codeTrial a C).P_T_given_U N () := by
    unfold V11.Trial.P_T
    exact Measure.dirac_bind (by fun_prop) ()
  unfold V11.conditionalDifferentialEntropy
  change (∫ u : Unit, _ ∂Measure.dirac ()) = _
  rw [integral_dirac, ← h]

lemma codeTrial_conditionalEntropy_Y2 (a : ℝ) (C : FiniteTwoUserBlockCode n)
    (N : ℝ) : V11.conditionalDifferentialEntropy (codeTrial a C).P_U
      ((codeTrial a C).P_Y2_given_U N) =
      V11.differentialEntropy ((codeTrial a C).P_Y2 N) := by
  have h : (codeTrial a C).P_Y2 N = (codeTrial a C).P_Y2_given_U N () := by
    unfold V11.Trial.P_Y2
    exact Measure.dirac_bind (by fun_prop) ()
  unfold V11.conditionalDifferentialEntropy
  change (∫ u : Unit, _ ∂Measure.dirac ()) = _
  rw [integral_dirac, ← h]

/-- Exact conversion of the raw physical priced expression into the archive's
constant-auxiliary priced trial.  The subtracted term is the genuine entropy
of the normalized first-receiver Gaussian noise. -/
lemma rawPriced_eq_trialF_sub_noise (R : V11.Reference) (C : FiniteTwoUserBlockCode n)
    {a : ℝ} (P : GaussianZPhysicalCode C a) (ha : a ≠ 0)
    (hN : 1 + R.N₂ = (a⁻¹) ^ 2) (hβ : 0 ≤ R.β) :
    GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
        (fun ω ↦ a⁻¹ • C.X₂ ω) (fun ω ↦ a⁻¹ • C.Y₂ ω) R.β -
      R.lambda₁ * C.power₁ - R.lambda₂ *
        GaussianZ.WeightedInformation.blockPower C.law
          (fun ω ↦ a⁻¹ • C.X₂ ω) =
    V11.trialF R (codeTrial a C) - V11.gaussianEntropy n 1 := by
  have hfin1 : GaussianZ.WeightedInformation.mi C.law C.X₁ C.Y₁ ≠ ∞ :=
    GaussianZ.PhysicalCoding.physical_information₁_ne_top C P
  have hfin2 : GaussianZ.WeightedInformation.mi C.law
      (fun ω ↦ a⁻¹ • C.X₂ ω) (fun ω ↦ a⁻¹ • C.Y₂ ω) ≠ ∞ :=
    GaussianZ.OriginalInformation.physical_information₂_inv_smul_ne_top C P ha
  have hWI := GaussianZ.WeightedInformation.weightedInformation_eq
    C.law C.X₁ C.Y₁ (fun ω ↦ a⁻¹ • C.X₂ ω) (fun ω ↦ a⁻¹ • C.Y₂ ω)
    hβ hfin1 hfin2
  have hI1 := information_one_toReal_entropy C P (a := a)
  have hI2 := information_two_toReal_entropy C P ha R.N₂_pos.le
    (by linarith [R.N₂_pos] : 0 < 1 + R.N₂) hN
  rw [hWI]
  unfold V11.trialF V11.F
  rw [codeTrial_conditionalEntropy_Y2, codeTrial_conditionalEntropy_Y1,
    codeTrial_conditionalEntropy_T, codeTrial_secondMoment_one,
    codeTrial_secondMoment_two]
  rw [hI1, hI2]
  ring

end
end GaussianZ.RawV11Bridge


namespace GaussianZ.RawV11Bridge

noncomputable section

open GaussianZ.V11
open GaussianZ.V11.ExactBoundaryPhysical
open GaussianZ.OperationalGeometry

/-- The archive contact reference attached to a physical Gaussian-Z contact,
under the exact physical threshold at the largest private power. -/
def contactReference (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hExact : physicalThreshold p.a p.P₁ ≤ p.P₂) : V11.Reference where
  P₁ := p.P₁
  P₂ := Q p.a p.P₂
  N₂ := N p.a
  P₁P_star := v
  P₁_pos := p.hP₁
  P₂_pos := Q_pos p.a p.P₂ p.ha p.hP₂
  N₂_pos := N_pos p.a p.ha p.ha_one
  private_nonneg := hv.1
  private_le := hv.2
  contact_power := exact_threshold_at_every_contact p.a p.P₁ p.P₂ v
    p.ha p.ha_one hv.1 hv.2 hExact

lemma contactReference_beta (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hExact : physicalThreshold p.a p.P₁ ≤ p.P₂) :
    (contactReference p hv hExact).β = GaussianZ.Region.contactBeta p v := by
  change V11.Parameters.betaOfPrivatePower (N p.a) (Q p.a p.P₂) v = _
  rw [betaOfPrivatePower_eq_note p.a p.P₂ v p.ha p.hP₂ hv.1]
  rfl

lemma contactReference_one_plus_N (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hExact : physicalThreshold p.a p.P₁ ≤ p.P₂) :
    1 + (contactReference p hv hExact).N₂ = (p.a⁻¹) ^ 2 := by
  change 1 + N p.a = (p.a⁻¹) ^ 2
  unfold N
  rw [inv_pow]
  ring

lemma contactReference_lambda1 (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hExact : physicalThreshold p.a p.P₁ ≤ p.P₂) :
    (contactReference p hv hExact).lambda₁ = contactLambda₁ p := by
  change 1 / (2 * (p.P₁ + 1 + N p.a + Q p.a p.P₂)) = _
  unfold contactLambda₁ equivalentPower GaussianZ.WeightedInformation.normalizedPower
  unfold N Q
  rw [inv_pow]
  congr 2
  ring

lemma contactReference_C (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hExact : physicalThreshold p.a p.P₁ ≤ p.P₂) :
    (contactReference p hv hExact).C =
      v + (p.a⁻¹) ^ 2 + equivalentPower p := by
  change 1 + v + N p.a + Q p.a p.P₂ = _
  have hN := contactReference_one_plus_N p hv hExact
  change 1 + N p.a = (p.a⁻¹) ^ 2 at hN
  unfold equivalentPower GaussianZ.WeightedInformation.normalizedPower Q
  nlinarith

lemma contactReference_lambda2 (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hExact : physicalThreshold p.a p.P₁ ≤ p.P₂) :
    (contactReference p hv hExact).lambda₂ = contactLambda₂ p v := by
  let R := contactReference p hv hExact
  have hβ := contactReference_beta p hv hExact
  have hC := contactReference_C p hv hExact
  have hL1 := contactReference_lambda1 p hv hExact
  have hV : 1 / R.V = 2 * R.lambda₁ := by
    unfold V11.Reference.lambda₁
    ring
  change (1 / R.V + (R.β - 1) / R.C) / 2 = contactLambda₂ p v
  unfold contactLambda₂
  rw [← hL1, ← hβ, ← hC, hV]
  ring

end
end GaussianZ.RawV11Bridge


namespace GaussianZ.RawV11Bridge

noncomputable section

open GaussianZ.V11
open GaussianZ.V11.ExactBoundaryPhysical
open GaussianZ.OperationalGeometry

lemma gs_point_eq_public (p : GaussianZ.Region.Params) {v : ℝ} (hv : 0 ≤ v) :
    V11.ExactBoundaryEnvelope.GS_point p.P₁ (N p.a) (Q p.a p.P₂) v =
      GaussianZ.Region.gaussianPoint p v := by
  apply Prod.ext
  · change V11.ExactBoundaryEnvelope.GS_R1 p.P₁ (N p.a) (Q p.a p.P₂) v = _
    rw [V11.ExactBoundaryEnvelope.GS_R1_eq_physical p.a p.P₁ p.P₂ v
      p.ha p.hP₂.le hv]
    change V11.ExactBoundaryEnvelope.physicalGS_R1 p.a p.P₁ p.P₂ v =
      GaussianZ.Region.gaussianR₁ p v
    unfold V11.ExactBoundaryEnvelope.physicalGS_R1 GaussianZ.Region.gaussianR₁
    ring
  · change V11.ExactBoundaryEnvelope.GS_R2 (N p.a) (Q p.a p.P₂) v = _
    rw [V11.ExactBoundaryEnvelope.GS_R2_eq_physical p.a p.P₂ v p.ha hv]
    change V11.ExactBoundaryEnvelope.physicalGS_R2 p.a p.P₂ v =
      GaussianZ.Region.gaussianR₂ p v
    unfold V11.ExactBoundaryEnvelope.physicalGS_R2 GaussianZ.Region.gaussianR₂
    ring

lemma gs_support_eq_public (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hExact : physicalThreshold p.a p.P₁ ≤ p.P₂) :
    V11.ExactBoundaryEnvelope.GS_support p.P₁ (N p.a) (Q p.a p.P₂) v
        (contactReference p hv hExact).β =
      GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p v)
        (GaussianZ.Region.gaussianPoint p v) := by
  have hp := gs_point_eq_public p hv.1
  have hβ := contactReference_beta p hv hExact
  unfold V11.ExactBoundaryEnvelope.GS_support V11.ExactBoundaryEnvelope.weightedRate
    GaussianZ.Region.weightedValue
  rw [hp, hβ]

lemma contactReference_FG_sub_noise (p : GaussianZ.Region.Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    (hExact : physicalThreshold p.a p.P₁ ≤ p.P₂) (n : ℕ) :
    (contactReference p hv hExact).FG n - V11.gaussianEntropy n 1 =
      (n : ℝ) * (GaussianZ.Region.weightedValue
          (GaussianZ.Region.contactBeta p v) (GaussianZ.Region.gaussianPoint p v) -
        contactLambda₁ p * p.P₁ - contactLambda₂ p v * equivalentPower p) := by
  let R := contactReference p hv hExact
  have hnorm := V11.ExactBoundaryEnvelope.gaussian_obj_eq_support n
    R.P₁ R.N₂ R.P₂ R.P₁P_star R.β R.lambda₁ R.lambda₂
    R.P₁_pos.le R.N₂_pos.le R.P₂_pos.le R.private_nonneg
  change R.FG n + R.lambda₁ * (n : ℝ) * p.P₁ +
    R.lambda₂ * (n : ℝ) * equivalentPower p - V11.gaussianEntropy n 1 =
      (n : ℝ) * V11.ExactBoundaryEnvelope.GS_support p.P₁ (N p.a) (Q p.a p.P₂) v
        R.β at hnorm
  rw [gs_support_eq_public p hv hExact, contactReference_lambda1 p hv hExact,
    contactReference_lambda2 p hv hExact] at hnorm
  change R.FG n - V11.gaussianEntropy n 1 = _
  linear_combination hnorm

/-- Every actual raw finite code satisfies the public raw priced contact dual,
at every contact, under the exact physical threshold. -/
theorem rawPricedContactDual_of_exactThreshold (p : GaussianZ.Region.Params)
    (hExact : physicalThreshold p.a p.P₁ ≤ p.P₂) :
    GaussianZ.OperationalGeometry.RawPricedContactDual p := by
  intro v hv n C P _hn
  let R := contactReference p hv hExact
  have hConvert := rawPriced_eq_trialF_sub_noise R C P p.ha.ne'
    (contactReference_one_plus_N p hv hExact) (show 0 ≤ R.β from
      (show 1 ≤ R.β from R.beta_ge_one).trans' zero_le_one)
  rw [contactReference_beta p hv hExact, contactReference_lambda1 p hv hExact,
    contactReference_lambda2 p hv hExact] at hConvert
  simp only [toFiniteParams] at hConvert
  rw [hConvert]
  rw [← contactReference_FG_sub_noise p hv hExact n]
  exact sub_le_sub_right (V11.trialUpper_exact R (codeTrial p.a C)) _

/-- The simpler physical power line is sufficient for the same raw dual. -/
theorem rawPricedContactDual_of_simpleThreshold (p : GaussianZ.Region.Params)
    (hSimple : 6 + 56 * p.a ^ 2 + 62 * p.a ^ 2 * p.P₁ ≤ p.P₂) :
    GaussianZ.OperationalGeometry.RawPricedContactDual p := by
  apply rawPricedContactDual_of_exactThreshold p
  simpa only [physicalThreshold, N_eq_zpow] using
    exact_threshold_of_simple p.a p.P₁ p.P₂ p.ha p.ha_one p.hP₁.le hSimple

end
end GaussianZ.RawV11Bridge

#print axioms GaussianZ.RawV11Bridge.rawPriced_eq_trialF_sub_noise
#print axioms GaussianZ.RawV11Bridge.contactReference_FG_sub_noise
#print axioms GaussianZ.RawV11Bridge.rawPricedContactDual_of_exactThreshold
#print axioms GaussianZ.RawV11Bridge.rawPricedContactDual_of_simpleThreshold

-- Complete trust-anchor audit for this module.
#print axioms GaussianZ.RawV11Bridge.codeTrial
#print axioms GaussianZ.RawV11Bridge.codeTrial_P_X1
#print axioms GaussianZ.RawV11Bridge.codeTrial_secondMoment_one
#print axioms GaussianZ.RawV11Bridge.codeTrial_secondMoment_two
#print axioms GaussianZ.RawV11Bridge.map_add_eq_independentSum
#print axioms GaussianZ.RawV11Bridge.indep_X1_Z1
#print axioms GaussianZ.RawV11Bridge.indep_interference_scaled_X2
#print axioms GaussianZ.RawV11Bridge.scaled_channel_two
#print axioms GaussianZ.RawV11Bridge.codeTrial_P_Y1_given_U
#print axioms GaussianZ.RawV11Bridge.codeTrial_P_Y1
#print axioms GaussianZ.RawV11Bridge.physical_Y1_law
#print axioms GaussianZ.RawV11Bridge.codeTrial_P_T_of_variance
#print axioms GaussianZ.RawV11Bridge.scaled_noise_law
#print axioms GaussianZ.RawV11Bridge.interference_law_of_variance
#print axioms GaussianZ.RawV11Bridge.codeTrial_P_Y2_of_variance
#print axioms GaussianZ.RawV11Bridge.mutualInformation_translationJoint_isotropic_toReal
#print axioms GaussianZ.RawV11Bridge.mi_add_eq_translationJoint
#print axioms GaussianZ.RawV11Bridge.mi_congr_right_ae
#print axioms GaussianZ.RawV11Bridge.independentSum_comm
#print axioms GaussianZ.RawV11Bridge.mutualInformation_translationJoint_toReal_of_density
#print axioms GaussianZ.RawV11Bridge.smoothed_volume_ac
#print axioms GaussianZ.RawV11Bridge.smoothed_log_density_integrable
#print axioms GaussianZ.RawV11Bridge.independentSum_input_finiteMoment
#print axioms GaussianZ.RawV11Bridge.finiteMoment_map_X1
#print axioms GaussianZ.RawV11Bridge.finiteMoment_map_scaled_X2
#print axioms GaussianZ.RawV11Bridge.codeTrial_P_Y2_eq_independentSum
#print axioms GaussianZ.RawV11Bridge.information_one_toReal_entropy
#print axioms GaussianZ.RawV11Bridge.information_two_toReal_entropy
#print axioms GaussianZ.RawV11Bridge.codeTrial_conditionalEntropy_Y1
#print axioms GaussianZ.RawV11Bridge.codeTrial_conditionalEntropy_T
#print axioms GaussianZ.RawV11Bridge.codeTrial_conditionalEntropy_Y2
#print axioms GaussianZ.RawV11Bridge.contactReference
#print axioms GaussianZ.RawV11Bridge.contactReference_beta
#print axioms GaussianZ.RawV11Bridge.contactReference_one_plus_N
#print axioms GaussianZ.RawV11Bridge.contactReference_lambda1
#print axioms GaussianZ.RawV11Bridge.contactReference_C
#print axioms GaussianZ.RawV11Bridge.contactReference_lambda2
#print axioms GaussianZ.RawV11Bridge.gs_point_eq_public
#print axioms GaussianZ.RawV11Bridge.gs_support_eq_public
