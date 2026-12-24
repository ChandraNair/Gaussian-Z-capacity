# Heat-flow and primed-enlargement build record

## Delivered revision

`GaussianZEnlargedCapacity_HeatFlow.pdf` is a **31-page**, one-column,
11-point, letter-size manuscript. It retains the complete proof under the
original condition (4), and adds the weaker sufficient condition (4′), the
physical power line (6′), Lemmas 13′ and 15′, Proposition 16′, both scalar
cases, the implication to the primed full-region and weighted statements, and
the numerical Sato-endpoint comparison. The original margin condition is
unchanged; the rejected branch-only replacement is not used.

The Case 1 positivity argument is written directly in `A,N`, without the
auxiliary ratio `x=N/A`. Case 2 uses the verified polynomial `(5/2)`-power
certificate. No red/blue comparison markup remains.

## Final build

A fresh build from the preserved pre-merge source used:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error \
  -outdir=.scratch/primed-manuscript/build \
  .scratch/primed-manuscript/build/GaussianZEnlargedCapacity_HeatFlow.tex
```

The delivered PDF is byte-for-byte equal to the final scratch output and has
**310,915 bytes** and **31 pages**. Its SHA-256 is

```text
448df403f9ebcf69830e90e11f95d0fd7f37a900e1fccb46975f3cbb4ab70b04
```

The final log has no LaTeX errors, undefined references, multiply defined
labels, duplicate destinations, pdfTeX warnings, overfull boxes, or underfull
boxes. Only the **two pre-existing** PDF-string `hyperref` warnings at the
paper title remain. The older section headings containing `ell` were marked
with `texorpdfstring`, so they introduce no additional metadata warnings.
There are 99 labels and no duplicates. The log is retained as
`checks/HeatFlow.log`.

## Lean verification

All eight directions of `smy169won` and all eight directions of `smy18dn23`
were reviewed and accepted after independent compilation. The final
independent audit checked **194 axiom reports**, all exactly
`[propext, Classical.choice, Quot.sound]`, with no elaboration error or
`sorryAx`. A separate operational composition checked 109 reports, and the
nine-module integration checked 100 reports. All are confined to the same
three standard foundational axioms.

The current package has 393 source modules: 389 under `GaussianZ/` and four
root aggregates. The historical 332-source audit is retained separately; the
current tree includes the 38 Hypercontractivity modules and the 23
primed-integration modules.

The completed operational declarations include

```text
GaussianZ.PrimedIntegration.gaussianOptimality_actual
GaussianZ.PrimedIntegration.operational_full_region_of_sato_primed_actual
GaussianZ.PrimedIntegration.operational_full_region_of_primedPowerLine_actual
GaussianZ.RawV11Bridge.rawPricedContactDual_of_satoPrimed_actual
```

The strict operational instance proves the full-region equality at a channel
that fails the actual old complete condition. No joint-KL, local-comparison,
centered-trial-upper, old-width, old-margin, or old-contact premise remains in
the completed chain.

## Checks not claimed

This record does not claim unrestricted Gaussian–Z capacity or necessity of
either sufficient condition. It records the build and the stated primed
verification only. The other manuscripts in this directory and their existing
build reports are unchanged.
