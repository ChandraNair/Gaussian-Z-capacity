# Enlarged Gaussian–Z contact and operational-region verification

## Scoped result

The enlarged posterior-replica and optimized-rotation converse is integrated
into the public Lean development. It is a **sufficient-regime result**, not a
resolution of the unrestricted Gaussian–Z capacity conjecture or a proof that
the test is necessary.

The Sato-endpoint entry point is:

```lean
GaussianZ.EnlargedIntegration.operational_full_region_of_sato_enlarged
```

It takes only the complete enlarged contact condition at `p.P₁`, supplies
contact propagation, and proves `OperationalRegion p =
gaussianSuperpositionRegion p`.

The direct all-contact entry point is:

```lean
GaussianZ.EnlargedIntegration.operational_full_region_of_allPhysicalContactsEnlarged
```

Its sole geometric domain premise is `AllPhysicalContactsEnlarged p`: enlarged
feasibility for **every** private power in `[0, p.P₁]`. The associated physical
statements are:

```lean
GaussianZ.EnlargedIntegration.operational_eq_GSRegion_of_allPhysicalContactsEnlarged
GaussianZ.EnlargedIntegration.operational_physical_region_of_allPhysicalContactsEnlarged
```

They give the normalized Gaussian hypograph and the physical Gaussian
hypograph. `gaussianSuperpositionRegion_eq_physicalGSRegion_of_allPhysicalContactsEnlarged`
identifies the public time-sharing/downward-closed presentation with the
latter. The Costa and Sato endpoint cuts are explicit, including `v = 0` and
`v = p.P₁`.

The block-code theorem supplying the converse is:

```lean
GaussianZ.RawV11Bridge.rawPricedContactDual_of_allPhysicalContactsEnlarged
```

It uses actual finite-message independent-sender physical codes, natural
logarithms, Costa rescaling, actual receiver errors, and expected total-block
power. Its arbitrary-trial input is proved for every blocklength by
`GaussianZ.V11.GeneralReference.trialUpper` and
`GaussianZ.V11.GeneralReference.gaussianOptimality` in
[GeneralReferenceOptimality.lean](../../../../GaussianZ/GeneralReferenceOptimality.lean).
The direct finite-code achievability input is the existing
`LayeredAchievability.QuantizedPowerDiagonal.gaussianSupportAchievable_quantizedPowerDiagonal`,
not an additional achievability hypothesis or a Gaussian law assigned to a
selected finite codebook.

The strict example `(A,N,Q) = (2,512,2048)` separates the new sufficient scalar
criterion from the old exact fixed-width criterion. It establishes one
generalized feasible contact only. It does not establish the all-contact domain
or an operational capacity point by itself.

## Final public integration

The four accepted integration modules are accessible as:

- [RawPhysicalBlock.lean](../../../../GaussianZ/RawPhysicalBlock.lean)
- [RawPhysicalBlockComplete.lean](../../../../GaussianZ/RawPhysicalBlockComplete.lean)
- [EnlargedOperationalIntegration.lean](../../../../GaussianZ/EnlargedOperationalIntegration.lean)
- [EnlargedOperationalComplete.lean](../../../../GaussianZ/EnlargedOperationalComplete.lean)

They are imported through `GaussianZ.EnlargedOperationalComplete` by the public
aggregate. Their public-qualified imports were compiled before promotion.
Directions A, B and C of Ultramath run `smxigqcag`, using the selected
`moonshotai/kimi-k3.1-pro` model, were accepted after coordinator source reading,
independent compilation and axiom checks. The run ended with three accepted
solutions.

## Fresh isolated source verification

The canonical manifest is
[source-manifest.json](source-manifest.json): **332 sources**, Lean 4.35.0,
compiler `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

The isolated root was:

```text
.scratch/enlarged-isolated-332-final
```

It was populated from exactly those hashed sources and the frozen manuscript;
it contained no `.olean` files at creation. The equivalent invocation is:

```sh
python3 research/gaussian-z-physical-verification/checks/rebuild_public.py \
  --root "$PWD/.scratch/enlarged-isolated-332-final" \
  --log "$PWD/.scratch/enlarged-isolated-332-final/research-logs/public-full-rebuild-332.log"
```

The [full source-rebuild log](public-full-rebuild-332.log) records 332 successful
dependency-ordered builds and ends with:

```text
CANONICAL_SOURCE_REBUILD_OK unique_modules=332 frozen_hash_verified=yes
```

The [build timings](public-full-rebuild-332-timings.tsv) and
[verification summary](verification-summary.txt) are retained. Every public and
isolated file hash was rechecked after the build. There is no failure marker,
unknown-name error, unsolved-goal diagnostic or `sorryAx` dependency in that
source log.

The older 328-module attempt was superseded: its command had copied files to a
scratch root but invoked the builder at the public root, before the new modules
were present. It was stopped and is **not** counted as verification evidence.
The preserved 291-source artifacts are also left unchanged rather than reused
as enlarged evidence.

## Direct and isolated axiom audits

The selected [PublicSmoke.lean](../PublicSmoke.lean) suite contains **850
executable axiom-report commands**; this is not an exhaustive declaration count.
The new integration additions include the raw priced and unpriced duals, exact
finite-code/Fano and Gaussian-contact maximizer results, the operational and
normalized/physical region equalities, both endpoint cuts, old-regime inclusion,
and the strictly separated contact.

Both audits passed on the final source:

- [direct log](public-smoke-850-direct.log) and
  [direct validation](public-smoke-850-direct-validation.txt);
- [isolated log](public-smoke-850-isolated.log) and
  [isolated validation](public-smoke-850-isolated-validation.txt).

The [report parser](../validate_axiom_reports.py) requires exactly 850 reports
and permits only **subsets** of `propext`, `Classical.choice` and `Quot.sound`,
including a legitimate axiom-free report. It rejects unknown names, compilation
errors and `sorryAx`. The isolated log was parsed again independently after the
source build. Its raw compilation reports are complete even though the original
inline validation command rejected a valid `propext`-only report by mistakenly
requiring exactly three axioms for every report. Both final saved validations
pass.

The smoke source also underwent an audit-name repair. It explicitly imports
`GaussianZ.PosteriorTwin` for the actual
`PosteriorReplica.map_jointReplicaLaw_original` and
`PosteriorReplica.map_jointReplicaLaw_replica` declarations, and it uses the
real `V11.normalized_affine_kl_ne_top_iff` rather than a missing unsuffixed name.
The final logs do not include the earlier three unknown-name diagnostics. The
[rebuild driver](../rebuild_public.py) was additionally hardened to fail on Lean
error diagnostics even if the compiler returns status zero.

For reproducible artifact validation, run from the project root:

```sh
python3 research/gaussian-z-physical-verification/checks/enlarged-capacity/verify_enlarged_artifacts.py
```

The successful command output is in [verification-run.log](verification-run.log).

## Scope and what was not established

- There is no `hGauss` premise on the final all-contact operational wrapper.
- Complete contact feasibility requires **both** the power restriction and
  contact margin at each required private power. Bare width feasibility is not
  substituted for it.
- The operational model remains finite-code and expected-total-block-power,
  with ordinary receiver errors and no receiver-two private-message recovery.
- Arbitrary finite-power standard-Borel trials are handled by the explicit
  trial structure; no continuous Gaussian trial is substituted for a finite
  code.
- No unrestricted Gaussian–Z capacity equality, necessary-condition claim, or
  full Han–Kobayashi result is asserted.
- The source `gaussian_z_power_envelope.tex` is unchanged, with SHA-256
  `8f6bf920e1ca4075fd8d6f76c15f76cb84655f5942a3a724d4beda7bb0627b4a`.
  This integration is not a new line-by-line audit of that prose manuscript,
  and does not resolve separate older editorial questions about it.
- The older exact/simple physical-threshold capacity artifacts and their
  frozen source are preserved.
- The pre-existing hand-edited Siege ledger still returns **NOT YET** because
  its integrity check refuses hand-edited history. It was not edited or
  bypassed. Passing Lean builds and axiom reports are not being called Siege
  certification.
