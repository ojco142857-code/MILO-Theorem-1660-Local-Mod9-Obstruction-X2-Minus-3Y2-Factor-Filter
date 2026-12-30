import Lake
open Lake DSL

package «Teorema1660FiltroFactorMod9» where
  moreServerArgs := #["-DautoImplicit=false"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema1660FiltroFactorMod9» where
  roots := #[`Teorema1660FiltroFactorMod9, `Teorema1660FiltroFactorMod9Verificado]
