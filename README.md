# Gaussian Z-Interference Channel: Paper and Lean Formalization

This repository contains the manuscript

- `paper/gaussian-z-capacity/GaussianZEnlargedCapacity_HeatFlow.tex`
- `paper/gaussian-z-capacity/GaussianZEnlargedCapacity_HeatFlow.pdf`

together with the complete source-only Lean 4 formalization used for the paper.

## Lean project

The Lean project is self-contained at the repository root:

- `lean-toolchain` pins Lean `4.35.0`.
- `lakefile.lean` and `lake-manifest.json` pin Mathlib to revision
  `56a005855ea17e0b0958f73ec801ae140b0a1679` (and its transitive dependencies).
- `GaussianZ/` contains 366 Lean source modules.
- `gaussian_z.lean`, `v11_archive.lean`, `LayeredAssembly.lean`, and
  `LayeredPower.lean` are the four root aggregate modules.
- `scripts/CheckAxioms.lean` prints the axiom dependencies of the headline
  declarations; `scripts/verify.sh` runs the build and the axiom check.

No compiled `.olean` files are included. Build artifacts are written under
`.lake/`.

### Build

With `elan` and network access to GitHub:

```sh
lake exe cache get    # optional: download precompiled Mathlib artifacts
lake build
lake env lean scripts/CheckAxioms.lean
```

The same sequence is available as:

```sh
./scripts/verify.sh
```

The headline declarations checked by `scripts/CheckAxioms.lean` are:

```lean
GaussianZ.EnlargedIntegration.operational_full_region_of_allPhysicalContactsEnlarged
GaussianZ.RawV11Bridge.rawPricedContactDual_of_allPhysicalContactsEnlarged
GaussianZ.V11.GeneralReference.gaussianOptimality
GaussianZ.ScopeAudit.feasible_of_sato_feasible
GaussianZ.ScopeAudit.fifty_three_lt_of_contact_feasible
contact_rotation_coefficients_le_one
GaussianZ.ITARotationTransport.contact_margin_gates
GaussianZ.ITARotationTransport.contact_margin_strict_gates
GaussianZ.ITALogSobolev.heatProfile_le_two_branch
```

## Verification record

The manuscript's formal-verification appendix points to

- `research/gaussian-z-physical-verification/README.md`
- `research/gaussian-z-physical-verification/checks/enlarged-capacity/enlarged-capacity-verification.md`

The source manifest for the enlarged-capacity audit is
`research/gaussian-z-physical-verification/checks/enlarged-capacity/source-manifest.json`.
That audit covers the 332 core sources; the repository additionally includes the
38 `GaussianZ/Hypercontractivity/` modules used by the heat-flow part of the paper.
The frozen `gaussian_z_power_envelope.tex` and the files under `research/` are
retained as provenance for that audit; the active build configuration is the
Lake project at the repository root.
