import Lake
open Lake DSL

package «gaussian-z-capacity» where
  allowNonModules := true

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @
    "56a005855ea17e0b0958f73ec801ae140b0a1679"

@[default_target]
lean_lib GaussianZCapacity where
  globs := #[`GaussianZ.+, `gaussian_z, `v11_archive, `LayeredAssembly, `LayeredPower]
  allowNonModules := true
