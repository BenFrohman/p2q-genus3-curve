/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Tactic
import P2qGenus3.Ported.R2ST

/-!
# The genus-3 curve `C : y² = 2 F(x)`

`F` is the octic of the line `r = p + 4` of the `p² q` jump problem
(`P2qJumps.F8` in `BenFrohman/p2q-jumps-lean`, `P2qJumps/R2ST.lean`; paper `p2q-jumps-v1.4.tex`,
Theorem "The line r = p + 4"):

`F(x) = x⁸ + 20x⁷ + 158x⁶ + 685x⁵ + 2064x⁴ + 4836x³ + 7976x² + 5760x − 2808`.

The affine curve is `C : y² = 2 F(x)`. This file proves that `F` has no repeated complex root
(`F_no_repeated_root`), by an explicit Bézout identity `U F + V F' = D` with `D ≠ 0`. A squarefree
polynomial of degree 8 defines a hyperelliptic curve of genus 3; the genus formula itself is
classical and is **not** formalized here.
-/

namespace P2qGenus3

/-- The octic `F(x) = x⁸ + 20x⁷ + 158x⁶ + 685x⁵ + 2064x⁴ + 4836x³ + 7976x² + 5760x − 2808`. -/
def F {R : Type*} [CommRing R] (x : R) : R :=
  x ^ 8 + 20 * x ^ 7 + 158 * x ^ 6 + 685 * x ^ 5 + 2064 * x ^ 4 + 4836 * x ^ 3 + 7976 * x ^ 2
    + 5760 * x - 2808

/-- The formal derivative `F'(x) = 8x⁷ + 140x⁶ + 948x⁵ + 3425x⁴ + 8256x³ + 14508x² + 15952x + 5760`. -/
def Fd {R : Type*} [CommRing R] (x : R) : R :=
  8 * x ^ 7 + 140 * x ^ 6 + 948 * x ^ 5 + 3425 * x ^ 4 + 8256 * x ^ 3 + 14508 * x ^ 2
    + 15952 * x + 5760

/-- `(x, y)` lies on the affine curve `C : y² = 2 F(x)`. -/
def OnCurve {R : Type*} [CommRing R] (x y : R) : Prop :=
  y ^ 2 = 2 * F x

/-- `F` is the octic `P2qJumps.F8` of the `p² q` repository. -/
theorem F_eq_F8 (p : ℤ) : F p = P2qJumps.F8 p := by
  unfold F P2qJumps.F8 <;> ring

/-- First Bézout cofactor (integer coefficients). -/
def U {R : Type*} [CommRing R] (z : R) : R :=
  -3074713405571637911332568 * z ^ 6 - 43314593798986925292231884 * z ^ 5
    - 214079524646780232037435080 * z ^ 4 - 572960850599349910443981815 * z ^ 3
    - 1262771744522028682300345821 * z ^ 2 - 1507364929972100836691127936 * z
    - 1366366018198183121603763505

/-- Second Bézout cofactor (integer coefficients). -/
def V {R : Type*} [CommRing R] (z : R) : R :=
  384339175696454738916571 * z ^ 7 + 6375172164114502508820413 * z ^ 6
    + 38662309646321010518106422 * z ^ 5 + 128960950970701673117777986 * z ^ 4
    + 356098411856694300300631857 * z ^ 3 + 683642545232815846697710062 * z ^ 2
    + 820337367908377131322267517 * z - 68176761389943370449302304

/-- Bézout identity `U F + V F' = D` with `D = 3444057633494424391675386651000`, in every
commutative ring. -/
theorem bezout_identity {R : Type*} [CommRing R] (z : R) :
    U z * F z + V z * Fd z = 3444057633494424391675386651000 := by
  unfold U V F Fd; ring

/-- **`F` is squarefree.** `F` and `F'` have no common complex zero. -/
theorem F_no_repeated_root : ∀ z : ℂ, F z = 0 → Fd z ≠ 0 := by
  intro z h0 h1
  have h := bezout_identity z
  rw [h0, h1] at h
  norm_num at h

end P2qGenus3
