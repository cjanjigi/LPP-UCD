import Lake
open Lake DSL

package «VarianceBound» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.38.0-rc2"

@[default_target]
lean_lib «VarianceBound» where
  globs := #[.andSubmodules `VarianceBound]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

/-- The statements that `lake comparator` checks. Their proofs are `sorry`. -/
lean_lib «Challenge» where
  globs := #[.submodules `Challenge]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]
