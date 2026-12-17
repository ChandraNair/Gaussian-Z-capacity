import GaussianZ.Extensions

/-!
# Namespace-wide axiom audit

This meta audit covers every imported declaration under `GaussianZ.`, including
private declarations and compiler-generated theorem dependencies. It fails on
anything beyond Lean's three standard logical axioms. `AuditAll.lean` provides
an explicit `#print axioms` command for every public theorem and lemma.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc name _ =>
    if name.toString.startsWith "GaussianZ." then acc.push name else acc
  let mut audited : Nat := 0
  let mut customAxioms : Nat := 0
  for name in names.qsort Name.quickLt do
    let axioms ← Lean.collectAxioms name
    let unexpected := axioms.filter fun ax =>
      ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound
    unless unexpected.isEmpty do
      throwError "Unexpected axiom dependency at {name}: {unexpected.toList}"
    match env.find? name with
    | some (.axiomInfo _) => customAxioms := customAxioms + 1
    | _ => pure ()
    audited := audited + 1
  unless customAxioms == 0 do
    throwError "Found {customAxioms} project-specific axiom declarations"
  logInfo m!"GAUSSIAN_Z_EXTENSION_AUDIT_OK declarations={audited} custom_axioms={customAxioms}"
