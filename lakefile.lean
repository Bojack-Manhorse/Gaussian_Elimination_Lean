import Lake
open Lake DSL

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.15.0-rc1"

package «Gaussian»

@[default_target]
lean_lib «Gaussian» where
