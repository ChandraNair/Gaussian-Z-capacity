import GaussianZ.RD.ReferenceChain
import GaussianZ.RD.NormalizedCloud
import GaussianZ.RD.GaussianCloud
import GaussianZ.RD.CloudReference
import GaussianZ.RD.GaussianCloudMGF
import GaussianZ.RD.AtomVariation
import GaussianZ.RD.GaussianAtomVariation
import GaussianZ.RD.GaussianNormalization

/- Axiom audit for every named theorem/lemma in the RD/cloud modules. -/
#print axioms GaussianZ.RD.klDiv_compProd_right_eq_lintegral
#print axioms GaussianZ.RD.klDiv_compProd_eq_add_lintegral
#print axioms GaussianZ.RD.rnDeriv_prod_right
#print axioms GaussianZ.RD.klDiv_prod_right
#print axioms GaussianZ.RD.klDiv_compProd_const_ne_top_and_toReal_eq
#print axioms GaussianZ.RD.klDiv_compProd_const_ne_top
#print axioms GaussianZ.RD.toReal_klDiv_compProd_eq_add_output
#print axioms GaussianZ.RD.measurable_cloudMass
#print axioms GaussianZ.RD.measurable_normalizedCloudDensity
#print axioms GaussianZ.RD.cloudKernel_apply
#print axioms GaussianZ.RD.cloudMass_pos
#print axioms GaussianZ.RD.cloudMass_lt_top_of_bounded
#print axioms GaussianZ.RD.isMarkovKernel_cloudKernel
#print axioms GaussianZ.RD.cloudKernel_absolutelyContinuous
#print axioms GaussianZ.RD.rnDeriv_cloudKernel
#print axioms GaussianZ.RD.integrable_cloudKernel_of_bound
#print axioms GaussianZ.RD.cloudMass_add_smul_dirac
#print axioms GaussianZ.RD.isProbabilityMeasure_atomMixture
#print axioms GaussianZ.RD.cloudMass_atomMixture
#print axioms GaussianZ.RD.backwardCloudMeasure_univ
#print axioms GaussianZ.RD.gaussianLogDensity_sub
#print axioms GaussianZ.RD.measurable_gaussianWeight
#print axioms GaussianZ.RD.gaussianWeight_pos
#print axioms GaussianZ.RD.gaussianWeight_le_normalizer
#print axioms GaussianZ.RD.gaussianWeight_bounded
#print axioms GaussianZ.RD.gaussianCloudMass_pos
#print axioms GaussianZ.RD.gaussianCloudMass_lt_top
#print axioms GaussianZ.RD.isMarkovKernel_gaussianCloud
#print axioms GaussianZ.RD.gaussianCloud_eq_integral
#print axioms GaussianZ.RD.gaussianCloud_pos
#print axioms GaussianZ.RD.llr_gaussianCloud_ae
#print axioms GaussianZ.RD.integrable_llr_gaussianCloud
#print axioms GaussianZ.RD.klDiv_gaussianCloud_ne_top
#print axioms GaussianZ.RD.gaussianCloud_kl_add_distortion
#print axioms GaussianZ.RD.gaussian_shift_exponent
#print axioms GaussianZ.RD.gaussianLogDensity_shift
#print axioms GaussianZ.RD.normalizedGaussianWeight_shift
#print axioms GaussianZ.RD.norm_sub_sq_le_two
#print axioms GaussianZ.RD.integrable_shifted_sq_of_secondMoment
#print axioms GaussianZ.RD.gaussianCloud_distortion_integrable_of_secondMoment
#print axioms GaussianZ.RD.klDiv_gaussianCloud_ne_top_of_secondMoment
#print axioms GaussianZ.RD.gaussianCloud_kl_add_distortion_of_secondMoment
#print axioms GaussianZ.RD.klDiv_cloud_product_reference_ne_top_and_toReal_eq
#print axioms GaussianZ.RD.cloud_conditional_kl_ne_top_and_toReal_eq
#print axioms GaussianZ.RD.normalizedGaussianWeight_mul_exp_inner
#print axioms GaussianZ.RD.measurable_normalizedGaussianWeight_left
#print axioms GaussianZ.RD.lintegral_backwardCloud_exp_inner
#print axioms GaussianZ.RD.gaussian_backward_mgf_le_of_all_actions
#print axioms GaussianZ.RD.integrable_exp_inner_backwardCloud_of_all_actions
#print axioms GaussianZ.RD.atomRatio_nonneg
#print axioms GaussianZ.RD.atomMixture_cloudMass_toReal
#print axioms GaussianZ.RD.atomMixture_log_div
#print axioms GaussianZ.RD.div_one_add_le_log_one_add
#print axioms GaussianZ.RD.neg_two_le_atom_log_ratio
#print axioms GaussianZ.RD.neg_one_le_atomRatio_sub_one
#print axioms GaussianZ.RD.neg_two_le_atomMixture_log_div
#print axioms GaussianZ.RD.gaussian_atomMixture_cloud_toReal
#print axioms GaussianZ.RD.neg_two_le_gaussian_atomMixture_log_div
#print axioms GaussianZ.RD.gaussian_exp_normalizer_eq
#print axioms GaussianZ.RD.gaussian_exp_logDensity_eq_prod
#print axioms GaussianZ.RD.integrable_and_integral_gaussianLogDensity_exp
#print axioms GaussianZ.RD.integrable_gaussianLogDensity_exp
#print axioms GaussianZ.RD.integral_gaussianLogDensity_exp_eq_one
#print axioms GaussianZ.RD.lintegral_gaussianWeight_volume
