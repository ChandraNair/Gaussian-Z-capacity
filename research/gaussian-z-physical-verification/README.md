# Lean verification for the Heat Flow manuscript

Companion declaration map and build record for
`paper/gaussian-z-capacity/GaussianZEnlargedCapacity_HeatFlow.tex`
("Weighted Sum-Rate Characterizations for the Gaussian Z-Interference Channel
in an Enlarged Power Regime").

This file collects the formal-verification pointers that were previously
listed in Appendix C of the manuscript.  It is metadata: it records what the
machine-checked development establishes and does not replace the mathematical
proof of the paper.

## Scope and headline declarations

The formal package has a **source-isolated build of 332 modules**.  Its direct
and isolated selected axiom audits each contain **850 reports** and use only
the standard foundational axioms (`[propext, Classical.choice, Quot.sound]`);
there is no `sorryAx`.  The main declarations have no added capacity axiom or
extra achievability premise.

The core entry points are

```lean
GaussianZ.V11.GeneralReference.gaussianOptimality
GaussianZ.RawV11Bridge.rawPricedContactDual_of_allPhysicalContactsEnlarged
GaussianZ.EnlargedIntegration.operational_full_region_of_allPhysicalContactsEnlarged
```

The two physical hypograph and endpoint forms adjoin the final operational
file.  The full verification record is

```
research/gaussian-z-physical-verification/checks/enlarged-capacity/enlarged-capacity-verification.md
```

## How to check

* Full source-isolated rebuild driver and report:
  `checks/rebuild_public.py`, `checks/enlarged-capacity/source-manifest.json`
  (332 sources, Lean 4.35.0), `checks/enlarged-capacity/public-full-rebuild-332.log`
  and the axiom-audit inputs/outputs in
  `checks/enlarged-capacity/` and `checks/PublicSmoke.lean`.
* Selected axiom audit: `checks/PublicSmoke.lean` (850 executable
  `#print axioms` commands); validation scripts and saved validations are in
  `checks/validate_axiom_reports.py` and `checks/enlarged-capacity/`.
* A single module can also be rebuilt from the repository root with

  ```sh
  LEAN_PATH="$PWD:$LEAN_PATH" lean -o GaussianZ/Hypercontractivity/<File>.olean \
      GaussianZ/Hypercontractivity/<File>.lean
  ```

## Core path

The statements of Section 2 of the manuscript ("Proof of the Main Theorem")
are proved in the order in which these modules are listed:

* `GaussianZ/GeneralReference.lean`: physical positivity, complete contact, optimal width and strict witness;
* `GaussianZ/ReplicaConstruction.lean` and `PosteriorReplica.lean`: reverse disintegration, common replica law and conditional decomposition;
* `GaussianZ/FirstReceiver.lean`; `FirstReceiverOrthogonality.lean`; and `ReceiverC.lean`: first receiver, residual identities and regressions;
* `GaussianZ/LateReceiver.lean`: the degraded receiver (the formal identifier retains that filename);
* `GaussianZ/OptimizedRotation.lean`: the optimized two-branch contraction;
* `GaussianZ/GeneralReferenceOptimality.lean`: arbitrary finite-power trial upper bound and equality of the unrestricted/Gaussian duals;
* `GaussianZ/RawPhysicalBlockComplete.lean`: actual finite-code priced, expected-power and Fano consequences;
* `GaussianZ/EnlargedOperationalComplete.lean`: operational and normalized/physical region equalities with endpoint cuts;
* `GaussianZ/Legacy/GaussianDeficitAudit.lean`: the exact priced deficit;
* `GaussianZ/V11/ReproductionCost.lean` with `V11/Attainment.lean`: the rate-distortion minimiser and the backward reproduction identities;
* `GaussianZ/V11/ComponentIdentity.lean`: the component identity (R1)--(R4) behind the reassembly, and `GaussianZ/V11/RotationIdentity.lean`: the variational bound;
* `GaussianZ/SingleRotationEstimate.lean` with `AffineRotationEndpoints.lean`: the two-branch contraction and its affine transport, and `GaussianZ/EnlargedFrontier.lean`: width feasibility.

## Heat-flow declarations for the two-branch estimate

In `GaussianZ/Hypercontractivity/ITALogSobolev.lean` the heat-flow objects and
the displays of the two-branch subsection are the following verified Lean
declarations (all with only the standard axioms):

```
heatLaw, heatLaw_eq_ouSmoothing, heatLaw_half,
heatProfile, heatFisher, heatRelativeScore;
hasDerivAt_heatProfile (de Bruijn, eq:debruijn-heat);
heatProfile_channel_bound, heatProfile_tendsto_one;
gaussian_score_identity_heat (Stam's identity in heat-flow form);
heatFisher_ratio_antitone (monotonicity of F_h(t)/(1-t));
continuousOn_heatProfile_unit, convexOn_heatProfile_unit,
heatProfile_le_chord;
gaussian_lsi, heat_lsi (eq:heat-lsi),
gaussian_lsi_half, heat_lsi_half;
heatProfile_midpoint_bound, heatProfile_le_high_branch,
heatProfile_le_low_branch,
heatProfile_le_two_branch (eq:two-branch).
```

The half-time ingredients of the rotation identity and fibre bound are

```
GaussianZ.ITARotation.rotation_kl_identity_real;
GaussianZ.ITAScore.halfSmoothing_eq_ouSmoothing,
    mixtureDensity_eq_explicit, tweedie_score_identity,
    rhoPlus_eq_ouRelativeScore, compProd_minusConditionalKernel;
GaussianZ.V11.HalfFisher.minusMarginal_subgaussian;
GaussianZ.ITAFibre.fibre_variance_bound, halfFisher_le_information.
```

The attenuation forms from which the heat-flow forms follow by `z = 1 - t`
are

```
ITALogSobolev: entropyProfile_le_two_branch;
ITAFisher: hasDerivAt_entropyProfile, gaussian_score_identity,
    fisher_ratio_monotone;
V11.OUEndpoints: ouSmoothing_KL_upper, ouSmoothing_KL_tendsto_zero.
```

These gave the channel bound and the endpoint limit.

The prose justifications in Appendix A-C (`app:heat-flow`) and in the heat-flow subsection are covered by

```
Hypercontractivity/ITAHeatFlowJustification:
    memLp_id_of_directionalSubgaussian,
        integrable_norm_pow_of_directionalSubgaussian, integrable_norm_pow_heatLaw;
    heatDensity, heatLaw_eq_withDensity, heatDensity_pos,
        heatDensity_contDiff, heatDensity_continuous, heatDensity_log_hasFDerivAt;
    heatFisher_eq_integral, heatFisher_nonneg, heatRelativeScore_sq_integrable,
        heatDensity_fderiv_integrable, heatDensity_directionalFisher_integrable;
    heatProbability, heatLaw_tendsto_zero, klDiv_heatLaw_le_liminf,
        heatProfile_eq_zero_of_klDiv_eq_zero,
        heatProfile_continuousWithinAt_zero, heatProfile_deriv_monotone;
    ouDensity_isotropicGaussian, ouRelativeScore_isotropicGaussian,
        rhoPlus_isotropicGaussian, rhoPlus_stdGaussian,
        rotatedPairLaw_stdGaussian, mutualInformation_rotatedPairLaw_stdGaussian;
Hypercontractivity/ITARotationTransport:
    normalization_maps_gaussian, normalization_subgaussian,
        normalization_mean_zero, normalized_independentSum_eq_ouSmoothing,
        normalization_kl, normalization_klReal,
        normalized_affine_kl_identities, normalized_affine_klReal_identities,
        noised_affine_kl_ne_top;
    upper_residual_eq, lower_residual_eq,
        contact_margin_gates, contact_margin_strict_gates.
```

## Component counterparts for Section 2 of the manuscript

The remaining steps of Section 2 have the following verified Lean
counterparts (standard axioms only); module paths are relative to
`GaussianZ/`:

```
exact priced deficit (eq:priced-deficit):
    Legacy/GaussianDeficitAudit: exact_priced_deficit_of_crossEntropy,
        priced_deficit_le_neg_D0;
backward reproduction (eq:gibbs)--(eq:subgaussian):
    V11/Attainment: exists_subgaussian_reproduction;
    V11/ReproductionBridge: exists_gibbsReproduction;
posterior replica: PosteriorReplica, LateReceiver;
first receiver (eq:orthogonality)--(eq:first-receiver):
    FirstReceiver: firstReceiver;
    FirstReceiverOrthogonality: orthogonality_of_output_moments,
        firstReceiver_public_of_output_moments;
degraded receiver (eq:degraded-receiver)--(eq:degraded-exact):
    Hypercontractivity/ITADegraded: jointKL_eq_integral,
        integral_klDiv_eq_averagedDivergence_add_error,
        degradedReceiverBound;
intermediate chain: LateReceiver: canonical_chain_decompositions;
    ReceiverC: intermediate_information_eq_residual_add_noise,
        intermediateReceiver_of_actual_chains (theta+delta=1, i.e. alpha and 1-alpha);
variational bound (lem:var-bound):
    Hypercontractivity/ITAVarBound: klDiv_tiltv, varBound_vec,
        varBound_one;
Cramér–Rao bounds (lem:regressions):
    ReceiverC: noiseRegression_of_actual_fibers,
        residualRegression_of_actual_fibers;
    ReplicaRegression: gaussianCNoise_regression;
constraint on ℓ for the information inequality (lem:width): EnlargedFrontier,
    OptimizedComparison, OptimizedRotation;
width counterexamples (f(ell)<=0 and Q<A):
    EnlargedFrontier: counterexample_missing_Q_ge_A;
component rotation (lem:component-rotation):
    OptimizedRotation: optimal_contact_gates,
        optimized_component_rotation, optimized_reproduction_rotation;
    EnlargedBlockInterface: Certificate.reproduction_rotation,
        ReceiverAnalyticCertificate.receiver_comparison;
reassembly (prop:reassembly):
    ReplicaAssemblyComplete:
        GaussianZ.V11.GeneralReference.localComparison_of_actual_outputs;
    EnlargedOperational: operational_full_region_of_sato_enlarged;
    EnlargedOperationalComplete:
        operational_full_region_of_allPhysicalContactsEnlarged.
```

The new-series restatements of the backward reproduction and the Cramér–Rao
bounds are

```
Hypercontractivity/ITAReproduction: BackwardReproduction, gibbsJoint_eq_withDensity,
    exists_backwardReproduction;
Hypercontractivity/ITARegressions: norm_mean_sq_le_two_mul_klReal,
    kernel_variational_regression, gaussian_reference_regression,
    residual_regression, noise_regression, regression_bounds.
```

## Primed enlargement: arbitrary-width operational proof

The current package contains **393 Lean source modules**: 389 under
`GaussianZ/` and the four root aggregates. The historical 332-source core
audit above is unchanged; the current tree also includes the 38
`GaussianZ/Hypercontractivity/` modules and the 23 primed-integration modules.
Every primed module uses only the standard foundational axioms, with no
`sorry`, `admit`, custom axiom, old width-polynomial gate, or old contact-margin
premise in the completed chain.

The declaration map for the primed additions is:

```
(4′), propagation and old-condition comparison:
    EnlargedPowerCondition:
        complete_implies_primed_strict, complete_implies_primed,
        primed_propagate, primed_propagate_privatePower;
Lemma 13′ (26′), (27′) and the joint estimate (24′):
    RefinedReceiver:
        refined_receiver_comparison_actual, replica_joint_eighth;
    RefinedComponentKL:
        replica_jointKL_ne_top_of_actual_data,
        replica_jointKL_ne_top_of_original_gaussian_noise,
        refined_receiver_comparison_actual_of_original_gaussian_noise;
Lemma 15′ (32′) and the gate (H):
    EnlargedRotationPrime:
        component_rotation_arbitrary_width,
        reproduction_rotation_arbitrary_width,
        theta_DY_sub_DT_ge_s_DT;
Proposition 16′, (R5), (R6), Case 1 and Case 2:
    EnlargedJointBracket: replica_neg_discriminant,
        replicaB_nonneg_iff_r6_nonneg, r4Residual_nonneg_of_H_of_r6;
    EnlargedCaseOne: case1_scalar_test;
    EnlargedCaseTwo: case2_scalar_test;
    EnlargedJointAssembly: localComparison_of_disintegrations;
    RefinedScalarCertificate:
        ScalarCertificate.ofPrimedPowerCondition;
Actual arbitrary-width statewise comparison:
    RefinedReplicaAssembly:
        statewiseReplicaCertificate_of_gibbs_actual,
        exists_statewiseReplicaCertificate_actual;
    RefinedActualComparison:
        localComparison_of_actual_outputs, universalActualLocalComparison;
Centered-trial optimality and raw finite-code dual:
    RefinedOptimality:
        gaussianOptimality_of_actualLocalComparison,
        universal_trialUpper_of_actualLocalComparison;
    RefinedCompleteIntegration:
        gaussianOptimality_actual,
        rawPricedContactDual_of_satoPrimed_actual;
Theorems 1′ and 2′, including the physical power line (6′):
    RefinedOperational:
        operational_full_region_of_sato_primed,
        operational_full_region_of_primedPowerLine,
        operational_weightedSupport_of_primedContact;
    RefinedCompleteIntegration:
        operational_full_region_of_sato_primed_actual,
        operational_full_region_of_primedPowerLine_actual,
        operational_eq_GSRegion_of_sato_primed_actual,
        operational_physical_region_of_sato_primed_actual,
        operational_weightedSupport_of_primedContact_actual,
        operational_weightedSupport_of_sato_primed_actual;
Strict physical non-vacuity:
    RefinedStrictPhysicalWitness:
        rationalWitness_sato_primedContact,
        rationalWitness_not_sato_enlargedContact,
        manuscriptWitness_primed_not_old;
    RefinedCompleteIntegration:
        operational_full_region_strict_enlargement_witness_actual.
```

The exact local entropy/divergence equivalence (9) ↔ (9′) is in
`EnlargedEntropyEquivalence`, and the endpoint and numerical certificates are
in `EnlargedNumericalAudit`. The complete public operational composition can
be elaborated from the repository root with

```sh
LEAN_PATH="$PWD:$LEAN_PATH" lean \
  -o GaussianZ/RefinedCompleteIntegration.olean \
  GaussianZ/RefinedCompleteIntegration.lean
```

The strict instance `operational_full_region_strict_enlargement_witness_actual`
has no analytic premise: it proves the operational full-region equality at a
channel that also fails the actual old complete contact condition.

## Literature comparisons and the Gaussian ratio remark

The endpoint-weight comparisons of Section 3.1 and Appendix B are formalised in
the module

```
GaussianZ/Hypercontractivity/ITALiterature.lean
```

which includes the source form of `betaCr` and both branches of `lambda1`:

```
betaV, betaS, betaC, beta0, nzCostaOnset, lambda2, rho2, lambda1, betaCr;
betaS_eq, betaC_eq, betaS_ratio, one_le_betaS, betaS_le_betaC,
betaS_eq_beta0, betaC_sub_one, betaC_eq_inv_add;
costaNg_first_term_eq_betaS, nzCostaOnset_eq_betaC;
one_lt_rho2, rho2_eq_add, lambda2_eq, one_lt_betaC, lambda2_gt_betaC;
lambda1_eq_first, lambda1_eq_second, lambda1_gt_betaC_first,
lambda1_gt_betaC_second, lambda1_gt_betaC;
betaC_le_betaCr, betaCr_strict_example, exists_betaCr_ne_betaC;
tendsto_betaC_atTop (betaC -> 1/a^2 as P2 -> infinity).
```

The numerical remark in the two-branch subsection is formalised in the module

```
GaussianZ/Hypercontractivity/ITAGaussianRatio.lean
```

as follows:

```
truncA, truncB, polyP, sixTerm; ratio_bound_real, scalar_bound;
ouSmoothing_isotropicGaussian, halfSmoothing_isotropicGaussian,
isotropicGaussian_KLReal_stdGaussian,
two_mul_heatProfile_half_isotropicGaussian, mutualInformation_isotropicGaussian;
gaussian_ratio_bound, gaussian_ratio_le;
ratio_gt_at_two_fifths (y=2/5, K=7/3),
ratio_witness_seven_thirds, gaussian_ratio_witness_seven_thirds.
```

## Manifest notes

The contact definitions are in `GaussianZ/GeneralReferencePhysical.lean`.
The public Gaussian rates and geometry are in
`GaussianZ/Extensions/Region.lean`.  The receiver and rotation modules are
listed above.  Source references for earlier endpoint comparisons are
`CN2016`, `CostaNg2017`, `GohariNairNg2021`, `GohariNair2022`.  The frozen older
analytic manuscript is retained as provenance and not assumed line-by-line
correct; the enlarged proof here uses the corrected posterior-replica and
two-branch optimized-width route.
