# Heat-flow and primed-enlargement manuscript

**Authors:** Chandra Nair and Zhaobang Zhu

## Files

- [Heat-flow and primed-enlargement manuscript (PDF)](GaussianZEnlargedCapacity_HeatFlow.pdf)
- [Heat-flow and primed-enlargement LaTeX source](GaussianZEnlargedCapacity_HeatFlow.tex)
- [Build and primed-verification record](checks/HeatFlow-BUILD_REPORT.md)
- [Final build log](checks/HeatFlow.log)
- [Checksum manifest](SHA256SUMS)

The current manuscript is **31 pages**. It retains the original condition (4)
and adds the weaker condition (4′), the physical power line (6′), Lemmas 13′
and 15′, Proposition 16′, and the operational full-region and weighted
conclusions.

Rebuild from this directory with:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error \
  -outdir=../../.scratch/primed-heatflow-build \
  GaussianZEnlargedCapacity_HeatFlow.tex
```

The final log has no unresolved references, duplicate labels/destinations,
overfull boxes, or underfull boxes; only the two pre-existing title
`hyperref` warnings remain. The completed primed Lean composition covers the
operational theorem, not just the scalar tests, and its independent audit
checked 194 standard-only axiom reports.
