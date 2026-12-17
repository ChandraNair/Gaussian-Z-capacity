import v11_archive
import GaussianZ.Coding.WeightedInformation
import GaussianZ.Extensions
import GaussianZ.RegionGeometry
import GaussianZ.SourceAudit
import GaussianZ.FiniteCodeFano
import GaussianZ.ConditionalInformation
import GaussianZ.ConditionalSmoothing
import GaussianZ.PhysicalConditionalSmoothing
import GaussianZ.StandardGaussianSmoothing
import GaussianZ.PhysicalCoding
import GaussianZ.ReceiverTwoAWGN
import GaussianZ.RawOperationalAudit
import GaussianZ.OriginalInformation
import GaussianZ.OperationalEndpoints
import GaussianZ.TimeShareSequences
import GaussianZ.TimeSharingInterpolation
import LayeredAssembly
import LayeredPower
import GaussianZ.KnownCloudPrivate
import GaussianZ.OperationalRatePowerAudit
import GaussianZ.GaussianEnsemble
import GaussianZ.FiniteDMCPacking
import GaussianZ.FiniteDMCInformation
import GaussianZ.CommonSuperposition
import GaussianZ.CommonSuperpositionInformation
import GaussianZ.CommonSuperpositionPhysical
import GaussianZ.CommonFourResidualSelection
import GaussianZ.CommonFourResidualPhysical
import GaussianZ.CommonFourResidualInformation
import GaussianZ.ResidualQuantizedInformation
import GaussianZ.InformationApproximation.GaussianAWGNQuantization
import GaussianZ.PhysicalRealQuantization
import GaussianZ.DirectionBTransport
import GaussianZ.PostInputLowerSemicontinuity
import GaussianZ.SuperpositionInformation
import GaussianZ.DirectGaussianInformationDensity
import GaussianZ.RealMeasureThresholdPacking
import GaussianZ.ProductInformationDensity
import GaussianZ.GaussianBlockThreshold
import GaussianZ.DirectPhysicalTransport
import GaussianZ.ResidualGaussianInformationDensity
import GaussianZ.ResidualGaussianBlockThreshold
import GaussianZ.ResidualGaussianEnsembles
import GaussianZ.SuperpositionAudit
import GaussianZ.ReceiverTwoResidual
import GaussianZ.ReceiverTwoConditionalPacking
import GaussianZ.SemanticInterfaceAudit
import GaussianZ.EndpointLayers
import GaussianZ.SelectedPower
import GaussianZ.ExpectedResidualAssembly
import GaussianZ.CommonPhysicalAssembly
import GaussianZ.ThresholdPowerSelection
import GaussianZ.OperationalGeometry
import GaussianZ.FinalIntegrationAudit
import GaussianZ.FinalRoot
import GaussianZ.OperationalCapacity
import GaussianZ.SemanticNonvacuity
import GaussianZ.WeightedSupportReduction
import GaussianZ.CriticalSlopeOperational
import GaussianZ.CriticalEndpointReduction
import GaussianZ.Analysis.Intermediate
import GaussianZ.Analysis.Intermediate.BAverage
import GaussianZ.Analysis.Intermediate.LateCloudMixture
import GaussianZ.Analysis.Intermediate.Gaussian.FullIntermediate
import GaussianZ.Analysis.Intermediate.BackwardA
import GaussianZ.Analysis.Intermediate.BackwardBoundary
import GaussianZ.PhysicalBridge.Bridge
import GaussianZ.PhysicalBridge.SubGaussianCentering
import GaussianZ.ResidualMeanKL
import GaussianZ.ConditionalPhysicalOU
import GaussianZ.RotationIntegration
import GaussianZ.Coding.AsymptoticAssembly
import GaussianZ.Coding.TwoMessageExample
import GaussianZ.Coding.RademacherOperational
import GaussianZ.Coding.RademacherTwoPositive
import GaussianZ.GaussianAchievabilityObstruction
import GaussianZ.BlockGaussianCrossEntropy
import GaussianZ.PhysicalEnvelope
import GaussianZ.ContactTrialAuxiliaryGap
-- PhysicalEnvelope is a conditional raw finite-code/constant-auxiliary
-- realization, not the full frozen nonconstant-U admissible-trial envelope.
import GaussianZ.CenteredRawTrial
import GaussianZ.RawTrialBridge
import GaussianZ.Analysis
import GaussianZ.RD.BackwardSelfConsistency
import GaussianZ.RD
import GaussianZ.Integration.Swarm
-- Enlarged posterior-replica/contact supplement.  The previous exact/simple
-- operational capacity results above are unchanged.
import GaussianZ.EnlargedFrontier
import GaussianZ.OptimizedComparison
import GaussianZ.ParameterDomain
import GaussianZ.RotationArithmetic
import GaussianZ.EnlargedOperational
import GaussianZ.EnlargedBlockInterface
import GaussianZ.EnlargedPropagation
import GaussianZ.EnlargedOperationalComplete

/-!
# Gaussian Z: integrated verified development

The former `gaussian_z_extensions.lean` semantic interfaces are not imported.
That root contains incorrect universally quantified coding abstractions and an
uninhabited scalar block-dual predicate. This new development instead retains
explicit operational coding and information models and collects verified, or
precisely bounded, supporting components.

Current integrated components: the source-scoped extension and region layer;
actual finite-code Fano and regular-conditional Markov DPI; raw receiver-Markov
and genie facts derived from sender/noise independence; kernel-based CMI,
entropy/RN and translation-channel identities; finite block AWGN mutual
information from input moments; bounded-test variational Gibbs and
weak-convergence machinery; the intermediate reference, Hölder/log and
physical-width checks; and the OU/support/finite-block layer. The earlier bounded-test
wrapper now has a bounded-continuous variational proof supplied by
`RD.KLAttainment`, including truncated RN, singular tests and extended values.
None imports the former bad universal interfaces.

`OriginalInformation.physical_information₂_ne_top` proves original-output finite
information from raw sender/noise independence and codeword second moments,
without assuming Gaussian inputs or using `C.information₂_finite`. Its rescaling
and zero-block specializations also compile. The raw shifted-AWGN/reference proof
does not assume Gaussian inputs or exchange it for a genie-subtracted statement.

`ReceiverTwoAWGN.physical_pointwise_awgn_bounds` also proves the two single-user
rate bounds for the same physical achievable sequence and expected block-power
budgets. It uses the arbitrary-variance Gaussian-reference AWGN estimate and
an independently reviewed genie/DPI comparison. It is only the pair of
point-to-point constraints, not the weighted block dual or the full region.

`TimeSharing.timeShareSequence` closes the actual achievable class under block
time sharing for every weight in `[0,1]`. The construction uses independent
product experiments and own-output decoding, derives its finite-code fields from
raw independence and second moments, and handles zero-length segments explicitly.
The two zero-rate endpoint transforms are also available. No positive-rate base
coding theorem or Gaussian-superposition achievability result is inferred.

The conditional additive-shear/CMI layer and forward-cloud variation are
included, as are exact Gibbs/tilted-KL, half-OU rotation and regular-conditional
mean interfaces. The generic entropy identity retains its explicit Haar-density
and output-log premises; the completed standard-Gaussian version now proves
those premises from actual codeword second moments. Its physical conclusion uses
the mathematically sufficient a.e. conditional-kernel formulation, not a false
claim of log integrability at every arbitrary RCD representative. The low-level
forward-cloud optimality theorems retain their explicit hypotheses; the new
`RD.FullForward` proves the stronger original-minimizer package from only
positive width and finite input second moment. It identifies the actual cloud
kernel, output fixed point and atom-mixture optimality by compiled tilt/KL
rigidity, independently reviewed for logic and measure semantics. Scalar and
finite-dimensional vector OU conditional means are now identified with the
smooth Gaussian-mixture score through actual Bayes/RCD disintegration.
Conditional AC and integrable LLR are derived from genuine finite rotated joint
information, not from MGF alone; a scalar Dirac example shows why that
distinction is necessary. The smooth positive finite-relative-Fisher interface
now has a full finite-dimensional proof of finite original KL, using cutoff
moments, global Sobolev exhaustion, a Gaussian product lift for rank one, and
an actual RN/KL entropy argument. The genuine original-source OU score and
I_F=zM, M≤F are proved without adding a finite-KL or source-moment premise.
The ordinary entropy dissipation, entropy integral and Gaussian log-Sobolev
inequalities are now proved in `Analysis.OUFOURTH`. The corrected residual
average and general Fourier Gaussian-mixture smoothness also complete the
arbitrary-source strengthened OU contraction in
`Analysis.OUStrengthenedContraction`; these are analytic components, not the
physical residual reassembly or a capacity theorem.

`RawGaussianZCode` also provides an alternative construction interface omitting
the four redundant Markov/finiteness inputs, with proved conversions to the
existing physical-code and achievable-sequence interfaces. It does not create
positive-rate achievability or remove the main analytic/coding obligations.

`OperationalGeometry` proves that the actual operational region is closed,
convex, downward closed, origin-containing, and pointwise AWGN-bounded. Its
general full-region reduction is explicitly conditional on Gaussian support
achievability and the analytic priced contact dual. `RawV11Bridge` proves that
dual under both the exact and simple physical thresholds.  The direct
`QuantizedPowerDiagonal` construction now supplies genuine Gaussian-support
achievability from common finite books with four exact residual-error limits
and expected-block energy bounds.  `OperationalCapacity` combines these
components: the resulting full-region equalities retain the exact or simple
physical threshold, but no separate achievability premise.

The intermediate joint-estimate layer now proves the source-width MGF/Jensen
and Hölder averages on the actual composition-product law. An auxiliary
independent Gaussian convolution model identifies its `JA` with its `IY` and
proves the weighted source-width bound against its `Ihat`; that forward model
is not the frozen backward-RD joint law. Finite joint-information and output/reference KL
guards and moment hypotheses. Matching that Gaussian model to the physical
Gaussian-Z trials remains separate. The finite-dimensional
Gaussian-mixture density, conditional LLR/KL identity and averaged late-cloud
residual are now proved, retaining genuine finite joint-information and
output/reference KL premises. The physical bridge now discharges those guards
for the Gaussian intermediate model and proves the late-cloud residual from the
actual AWGN output, self-consistency, all-action bound and raw moments.
The V11 archive and `RawV11Bridge` supply the thresholded analytic priced dual
on the actual raw physical code model. `FinalRoot` therefore combines that dual
with an explicitly supplied Gaussian-support achiever; its forward theorems do
not construct that achiever, and its equivalences keep the actual finite-code
quantifier visible. `EndpointLayers` reduces achievability on the closed private
power interval to achievability at every strict-interior private power.
`SelectedPower` proves finite-book centering, exact expected-power bookkeeping,
and simultaneous pairwise-error/energy selection, still using only the existing
conservative pairwise estimate. `ReceiverTwoResidual` identifies both receiver
two error terms with their actual selected-finite-book mixed interference laws.
`SemanticNonvacuity` records the four effective channel rates and verifies that
the old pairwise sufficient test cannot be used at private capacity.
`QuantizedPowerDiagonal` instead uses finite-DMC likelihood-threshold coding
and a coupled power/rate diagonal to prove that strict-interior finite-code
construction and hence full Gaussian support, as described above.

The finite
Gaussian-superposition layer constructs actual codes and own-output nearest
decoders, proves their pairwise error bounds, and assembles an achievable
sequence from vanishing pairwise majorants and convergent rates. The selected
Rademacher ensemble now realizes this conditional assembly at a strictly
positive first limiting rate, with zero second rate and expected block-power
budgets preserved. This is a nonvacuous operational base point, not achievability
of every Gaussian-support point or a capacity theorem.

`InformationApproximation` proves generating-partition KL convergence, finite
input/output mutual-information approximation, and the scalar Gaussian AWGN
information limit. `FiniteDMCPacking` proves actual finite product laws,
wrong-message independence and threshold-packing error bounds with selection
of a deterministic finite book. These establish no information-density LLN,
norm-controlled real input quantization, or capacity-tight code sequence.

`FiniteDMCInformation` proves finite-channel information-density concentration,
deterministic-code selection and exact rate/error limits below the chosen
finite input law's mutual information. `ReceiverTwoConditionalPacking`
transports those finite threshold bounds under measurable output quantization
to exact arbitrary-noise physical errors, with a one-book/two-channel selection
form. `SuperpositionInformation` supplies the Gaussian drawing-ensemble cloud
and private information identities. `ExpectedResidualAssembly` constructs the
actual physical achievable sequence from common books, all four exact residual
error limits, target rates and centered empirical expected energy.
`SemanticInterfaceAudit` shows that a fixed arbitrary decoder is not preserved
by centering and supplies the required translated layered decoders. These
components still do not supply the common strict-interior Gaussian codebooks.

`PhysicalRealQuantization` constructs finite toward-zero real alphabets with
norm and expected-square shrinkage. `DirectionBTransport` proves fixed-joint
information convergence and the finite-DMC/KL adapter, but its compiled
counterexample for `(Q_n X,Q_n(Q_n X+Z))` blocks directly applying that
filtration theorem to the varying post-input channel. `CommonSuperposition*`
constructs one finite cloud/private pair with strict-rate receiver-one error
limits and real-block decoding; receiver-two selection and expected power are
outside that result.

`DirectGaussian*` proves general real-measure likelihood-threshold packing
and strict finite-code AWGN achievability. `DirectPhysicalTransport` identifies
its actual private-residual error on the public block channel at every strict
subcapacity rate. `ResidualGaussian*` gives the four correct pre-selection
ensemble kernels. `PostInputLowerSemicontinuity` establishes the one-sided
finite-channel information property needed to apply finite-DMC achievability,
but proves no full varying-channel information convergence.
`CommonPhysicalAssembly` packages the complete remaining common-code premise
and locks both books and decoders together when centering. It does not assert
that this finite-code premise has been constructed. `CommonFourResidual*`
selects one triple satisfying a common four-residual finite bound, preserving
independent receiver-two context messages and their exact selected-book noise
laws. `ThresholdPowerSelection` handles expected power jointly with likelihood
threshold error and translates the centered decoder.
`CommonFourResidualInformation` and `ResidualQuantizedInformation` prove a
common finite triple at strict rates with all four residual-error sums
vanishing, using the real post-input channels and independent receiver-two
contexts. Their simultaneous power/cost and final operational assembly are
still required.

The remaining capacity boundary is genuine strict-interior Gaussian-support achievability, including its four residual-error limits, common book selection, expected power, and exact rate convergence. The enlarged supplement proves that under the new optimized Sato contact test,
  the operational region equals the Gaussian-superposition region:
  `GaussianZ.EnlargedIntegration.operational_full_region_of_sato_enlarged`.
  It uses actual posterior replicas for first, late and intermediate receivers
  and a two-branch conditional-divergence rotation at the optimal width
  `ell = sqrt((1 + P₁P_star) * P₂)`.  Both the power restriction and contact
  margin are required; bare quadratic-root feasibility is insufficient.
  The Gaussian block-dual equality is `GeneralReference.gaussianOptimality`,
  followed by the raw finite-code priced contact bound and the full operational
  equality.  This is a sufficient regime, not a necessary condition or an
  unrestricted Gaussian–Z capacity claim.
-/
