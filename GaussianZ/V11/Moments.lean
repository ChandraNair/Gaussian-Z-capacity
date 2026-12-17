import GaussianZ.V11.Main
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Translation invariance and second-moment identities
Actual Gaussian-channel distributions, not abstract entropy or variance inputs. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace GaussianZ.V11

variable {n : ℕ}

def translate (P : Measure (Block n)) (c : Block n) : Measure (Block n) :=
  P.map (fun x => c + x)

instance translate_probability (P : Measure (Block n)) [IsProbabilityMeasure P] (c : Block n) :
    IsProbabilityMeasure (translate P c) := by
  unfold translate
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem integrable_id_of_finiteMoment (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) : Integrable (fun x => x) P := by
  exact ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hP).integrable (by norm_num)

theorem translate_finiteMoment (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) (c : Block n) : HasFiniteSecondMoment (translate P c) := by
  have hLp : MemLp id 2 P := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hP
  apply (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1
  unfold translate
  apply (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2
  exact (memLp_const c).add hLp

/-- Entropy is invariant under a translation of an absolutely continuous distribution. -/
theorem differentialEntropy_translate (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hP : P ≪ volume) (c : Block n) :
    differentialEntropy (translate P c) = differentialEntropy P := by
  let e : Block n ≃ᵐ Block n := MeasurableEquiv.addLeft c
  have hmap : (volume : Measure (Block n)).map e = volume :=
    (measurePreserving_add_left volume c).map_eq
  have h := e.measurableEmbedding.rnDeriv_map P volume
  have h' : (fun x => ((translate P c).rnDeriv volume (c+x))) =ᵐ[P] P.rnDeriv volume := by
    rw [hmap] at h
    exact hP.ae_le h
  unfold differentialEntropy translate
  have hm : AEStronglyMeasurable (fun x : Block n =>
      Real.log (((P.map (fun x => c+x)).rnDeriv volume x).toReal)) (P.map (fun x => c+x)) :=
    (Real.measurable_log.comp (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _))).aestronglyMeasurable
  rw [integral_map (by fun_prop) hm]
  congr 1
  exact integral_congr_ae (h'.fun_comp (fun x => Real.log x.toReal))

theorem mean_translate (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) (c : Block n) : mean (translate P c) = c + mean P := by
  unfold mean translate
  rw [integral_map (by fun_prop) (by fun_prop), integral_add (integrable_const c) (integrable_id_of_finiteMoment P hP)]
  simp

/-- Translate the second moment, with the exact mean correction. -/
theorem secondMoment_translate (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) (c : Block n) :
    secondMoment (translate P c) = secondMoment P + 2 * ⟪c, mean P⟫ + ‖c‖^2 := by
  have hId := integrable_id_of_finiteMoment P hP
  have hInner : Integrable (fun x : Block n => ⟪c,x⟫) P :=
    (innerSL ℝ c).integrable_comp hId
  have h2Inner : Integrable (fun x : Block n => 2 * ⟪c,x⟫) P := hInner.const_mul 2
  unfold secondMoment translate
  rw [integral_map (by fun_prop) (by fun_prop)]
  have heq : ∀ x : Block n, ‖c+x‖^2 = ‖x‖^2 + 2 * ⟪c,x⟫ + ‖c‖^2 := by
    intro x
    rw [norm_add_sq_real]
    ring
  simp_rw [heq]
  have h₁ := integral_add (hP.add h2Inner) (integrable_const (‖c‖ ^ 2))
  have h₂ := integral_add hP h2Inner
  change (∫ x, ‖x‖ ^ 2 + 2 * ⟪c,x⟫ + ‖c‖ ^ 2 ∂P) = _ at h₁
  change (∫ x, ‖x‖ ^ 2 + 2 * ⟪c,x⟫ ∂P) = _ at h₂
  rw [h₁]; simp only [Pi.add_apply]; rw [h₂, integral_const_mul, integral_inner hId]
  simp [mean]

theorem varianceTrace_eq_centered_secondMoment (P : Measure (Block n)) [IsProbabilityMeasure P] :
    varianceTrace P = secondMoment (translate P (-mean P)) := by
  unfold varianceTrace secondMoment translate
  rw [integral_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  congr 2; abel

theorem varianceTrace_eq_secondMoment_sub (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) : varianceTrace P = secondMoment P - ‖mean P‖^2 := by
  rw [varianceTrace_eq_centered_secondMoment, secondMoment_translate P hP]
  simp
  ring

theorem varianceTrace_integrable_cost (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) (m : Block n) :
    Integrable (fun x => ‖x - m‖ ^ 2) P := by
  have h := translate_finiteMoment P hP (-m)
  unfold HasFiniteSecondMoment translate at h
  have hh := (integrable_map_measure (by fun_prop : AEStronglyMeasurable
    (fun x : Block n => ‖x‖ ^ 2) (P.map (fun x => -m+x))) (by fun_prop)).1 h
  convert hh using 1
  funext x
  congr 2; abel

instance independentSum_probability (P Q : Measure (Block n)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : IsProbabilityMeasure (independentSum P Q) := by
  unfold independentSum
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem mean_independentSum (P Q : Measure (Block n)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : HasFiniteSecondMoment P) (hQ : HasFiniteSecondMoment Q) :
    mean (independentSum P Q) = mean P + mean Q := by
  have hIp := integrable_id_of_finiteMoment P hP
  have hIq := integrable_id_of_finiteMoment Q hQ
  unfold mean independentSum
  rw [integral_map (by fun_prop) (by fun_prop), integral_add (hIp.comp_fst Q) (hIq.comp_snd P)]
  rw [← integral_map (μ := P.prod Q) measurable_fst.aemeasurable (by fun_prop : AEStronglyMeasurable (fun x : Block n => x) ((P.prod Q).map Prod.fst)),
    ← integral_map (μ := P.prod Q) measurable_snd.aemeasurable (by fun_prop : AEStronglyMeasurable (fun x : Block n => x) ((P.prod Q).map Prod.snd))]
  simp

theorem secondMoment_independentSum (P Q : Measure (Block n)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : HasFiniteSecondMoment P) (hQ : HasFiniteSecondMoment Q) :
    secondMoment (independentSum P Q) = secondMoment P + secondMoment Q + 2 * ⟪mean P, mean Q⟫ := by
  have hIp := integrable_id_of_finiteMoment P hP
  have hIq := integrable_id_of_finiteMoment Q hQ
  have hi : Integrable (fun p : Block n × Block n => ⟪p.1,p.2⟫) (P.prod Q) :=
    ((hP.comp_fst Q).add (hQ.comp_snd P)).mono' (by fun_prop) (ae_of_all _ fun p => by
      calc
        ‖⟪p.1,p.2⟫‖ ≤ ‖p.1‖ * ‖p.2‖ := norm_inner_le_norm _ _
        _ ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by nlinarith [sq_nonneg (‖p.1‖-‖p.2‖), mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)])
  have hi₂ : Integrable (fun p : Block n × Block n => 2 * ⟪p.1,p.2⟫) (P.prod Q) := hi.const_mul 2
  have hInt : (∫ p : Block n × Block n, ⟪p.1,p.2⟫ ∂P.prod Q) = ⟪mean P,mean Q⟫ := by
    rw [integral_prod _ hi]
    simp_rw [integral_inner hIq]
    change (∫ x, ⟪x, mean Q⟫ ∂P) = _
    calc
      (∫ x, ⟪x, mean Q⟫ ∂P) = ∫ x, ⟪mean Q,x⟫ ∂P := integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
      _ = ⟪mean Q, mean P⟫ := integral_inner hIp _
      _ = _ := real_inner_comm _ _
  unfold secondMoment independentSum
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp_rw [norm_add_sq_real]
  have h₁ := integral_add ((hP.comp_fst Q).add hi₂) (hQ.comp_snd P)
  have h₂ := integral_add (hP.comp_fst Q) hi₂
  change (∫ p : Block n × Block n, ‖p.1‖^2 + 2*⟪p.1,p.2⟫ + ‖p.2‖^2 ∂P.prod Q) = _ at h₁
  change (∫ p : Block n × Block n, ‖p.1‖^2 + 2*⟪p.1,p.2⟫ ∂P.prod Q) = _ at h₂
  rw [h₁]; simp only [Pi.add_apply]; rw [h₂, integral_const_mul, hInt]
  rw [← integral_map (μ := P.prod Q) measurable_fst.aemeasurable (by fun_prop : AEStronglyMeasurable (fun x : Block n => ‖x‖ ^ 2) ((P.prod Q).map Prod.fst)),
    ← integral_map (μ := P.prod Q) measurable_snd.aemeasurable (by fun_prop : AEStronglyMeasurable (fun x : Block n => ‖x‖ ^ 2) ((P.prod Q).map Prod.snd))]
  simp
  ring

theorem varianceTrace_independentSum (P Q : Measure (Block n)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : HasFiniteSecondMoment P) (hQ : HasFiniteSecondMoment Q) :
    varianceTrace (independentSum P Q) = varianceTrace P + varianceTrace Q := by
  rw [varianceTrace_eq_secondMoment_sub _ (independentSum_finiteSecondMoment P Q hP hQ),
    varianceTrace_eq_secondMoment_sub P hP, varianceTrace_eq_secondMoment_sub Q hQ,
    secondMoment_independentSum P Q hP hQ, mean_independentSum P Q hP hQ, norm_add_sq_real]
  ring

end GaussianZ.V11
