import Lake
open Lake DSL

package PP where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩]

-- Mathlib first, at the exact revision CLean's manifest pins (also the statement package's pin).
require "leanprover-community" / "mathlib" @ git "56a005855ea17e0b0958f73ec801ae140b0a1679"

-- CLean (main, 13 Nov 2026).
require Clean from git "https://github.com/Verified-zkEVM/clean.git" @
  "71cd9a32ce2aa35a14115fa6b7a42377c58fb602"

-- The statement the circuits are proved against, a separate Lean package in ./statement.
-- It imports nothing from this package or from CLean.
require PPStatement from "statement"

@[default_target]
lean_lib PP where

