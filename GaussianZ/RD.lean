import GaussianZ.RD.KLVariational
import GaussianZ.RD.CloudReference
import GaussianZ.RD.GaussianCloudMGF
import GaussianZ.RD.GaussianAtomVariation
import GaussianZ.RD.ForwardGibbs
import GaussianZ.RD.GaussianNormalization
import GaussianZ.RD.AttainmentCompactness
import GaussianZ.RD.KLAttainment
import GaussianZ.RD.CloudAttainment
import GaussianZ.RD.FullForward
import GaussianZ.RD.BackwardSelfConsistency

/-!
# Gaussian-Z rate–distortion and normalized-cloud interface

This umbrella imports only compatible modules in `GaussianZ/RD/`.  It introduces
no declarations and, in particular, no attainment, all-action, or coding axioms.
Use `GaussianZ.RD.EdgeChecks` for compiled edge-case instantiations and
`GaussianZ.RD.Axioms` for the complete theorem axiom audit.
-/
