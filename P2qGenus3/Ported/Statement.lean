/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction

/-!
# P2qGenus3.Ported.Statement

Ported verbatim (definition `Jumps` only) from `P2qJumps/Statement.lean` of
`BenFrohman/p2q-jumps-lean` at merge `8ba86d5`, same toolchain (Lean v4.26.0, Mathlib v4.26.0).
The namespace `P2qJumps` is kept so that the ported statements read exactly as in that repository.
-/

namespace P2qJumps

open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Simultaneous totient and divisor-sum jumps of length 12. -/
def Jumps (n : ℕ) : Prop :=
  φ (n + 12) = φ n + 12 ∧ σ 1 (n + 12) = σ 1 n + 12

end P2qJumps
