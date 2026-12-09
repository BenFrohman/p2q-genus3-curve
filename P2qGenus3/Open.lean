/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Tactic
import P2qGenus3.Curve

/-!
# Open statements (named `Prop`s; NOT proved)

The determination of all rational points of `C : y² = 2 F(x)` would need Chabauty–Coleman
methods (or a Mordell–Weil sieve) together with the Mordell–Weil rank of the Jacobian of `C`,
a 3-dimensional abelian variety. None of this is in Lean or Mathlib, and no part of it is
claimed here. The statements below are recorded as definitions only; nothing in this repository
assumes them, and there is no `axiom`.
-/

namespace P2qGenus3

/-- **OPEN.** The affine rational points of `C` are exactly `(−4, ±92)` and `(−12, ±10020)`. -/
def RationalPointsConjecture : Prop :=
  ∀ x y : ℚ, OnCurve x y →
    (x = -4 ∧ (y = 92 ∨ y = -92)) ∨ (x = -12 ∧ (y = 10020 ∨ y = -10020))

/-- **OPEN.** The integer points of `C` are exactly `(−4, ±92)` and `(−12, ±10020)`. -/
def IntegralPointsConjecture : Prop :=
  ∀ x y : ℤ, OnCurve x y →
    (x = -4 ∧ (y = 92 ∨ y = -92)) ∨ (x = -12 ∧ (y = 10020 ∨ y = -10020))

/-- The rational statement implies the integral one (proved; both remain open). -/
theorem integral_of_rational (h : RationalPointsConjecture) : IntegralPointsConjecture := by
  intro x y hxy
  have hq : OnCurve (x : ℚ) (y : ℚ) := by
    unfold OnCurve F at *
    exact_mod_cast hxy
  rcases h _ _ hq with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨by exact_mod_cast h1, Or.inl (by exact_mod_cast h2)⟩
  · exact Or.inl ⟨by exact_mod_cast h1, Or.inr (by exact_mod_cast h2)⟩
  · exact Or.inr ⟨by exact_mod_cast h1, Or.inl (by exact_mod_cast h2)⟩
  · exact Or.inr ⟨by exact_mod_cast h1, Or.inr (by exact_mod_cast h2)⟩

end P2qGenus3
