import Lake
open Lake DSL

package «pnp_frontiers» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib «PnpFrontiers» where
  roots := #[`PnpFrontiers]
