/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Tactic
import P2qGenus3.Curve

/-!
# Kernel certificate: integer points of `C` with `|x| ≤ 10⁴`

The checker infrastructure (`allBelow`, `isqrt`, `notSquareB` and their soundness lemmas) is
ported verbatim from `P2qJumps/Cert/Core.lean` of `BenFrohman/p2q-jumps-lean` (merge `8ba86d5`).
The checker `pointCheck` is new: for every `0 ≤ n < B` it checks that `2 F(n)` is not a square, and
that `2 F(−n)` is not a square unless `n ∈ {4, 12}`. It is evaluated with `decide +kernel` (kernel
reduction only; no `native_decide`, no `Lean.ofReduceBool`). Helper functions only propose
witnesses; every proposal is re-verified by the checker.
-/

namespace P2qGenus3.Cert

/-- `allBelow f n = true` iff `f k = true` for every `k < n`. -/
def allBelow (f : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec true (fun k acc => f k && acc) n

theorem allBelow_spec {f : ℕ → Bool} {n : ℕ} (h : allBelow f n = true) :
    ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    have h' : (f n && allBelow f n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih h'.2 k hk
    · exact h'.1

/-- Newton iteration for the integer square root, with fuel. Untrusted. -/
def isqrtAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x =>
    let y := (x + n / x) / 2
    if y < x then isqrtAux n fuel y else x

/-- Proposed integer square root. -/
def isqrt (n : ℕ) : ℕ := if n < 2 then n else isqrtAux n 256 (2 ^ (Nat.log2 n / 2 + 1))

/-- Checked non-square test: `k^2 < n < (k+1)^2` for the proposed `k`. -/
def notSquareB (n : ℕ) : Bool :=
  let k := isqrt n
  decide (k * k < n) && decide (n < (k + 1) * (k + 1))

theorem notSquareB_spec {n : ℕ} (h : notSquareB n = true) : ∀ m : ℕ, m * m ≠ n := by
  intro m hm
  simp only [notSquareB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  rw [← hm] at h1 h2
  have a := Nat.mul_self_lt_mul_self_iff.1 h1
  have b := Nat.mul_self_lt_mul_self_iff.1 h2
  omega

theorem notSquareB_spec_int {n : ℕ} (h : notSquareB n = true) : ∀ k : ℤ, k ^ 2 ≠ (n : ℤ) := by
  intro k hk
  apply notSquareB_spec h k.natAbs
  have : ((k.natAbs * k.natAbs : ℕ) : ℤ) = (n : ℤ) := by
    rw [Int.natAbs_mul_self, ← hk]; ring
  exact_mod_cast this

/-! ## New: both signs of `x` -/

/-- `F(n) + 2808` for `n ≥ 0`, as a natural number. -/
def posF (n : ℕ) : ℕ :=
  n ^ 8 + 20 * n ^ 7 + 158 * n ^ 6 + 685 * n ^ 5 + 2064 * n ^ 4 + 4836 * n ^ 3 + 7976 * n ^ 2
    + 5760 * n

/-- Even-degree part of `F(−n)` (without the constant). -/
def evenF (n : ℕ) : ℕ := n ^ 8 + 158 * n ^ 6 + 2064 * n ^ 4 + 7976 * n ^ 2

/-- Minus the odd-degree part of `F(−n)`, plus `2808`. -/
def oddF (n : ℕ) : ℕ := 20 * n ^ 7 + 685 * n ^ 5 + 4836 * n ^ 3 + 5760 * n + 2808

lemma F_nat (n : ℕ) : F (n : ℤ) = (posF n : ℤ) - ((2808 : ℕ) : ℤ) := by
  unfold F posF; push_cast <;> ring

lemma F_neg_nat (n : ℕ) : F (-(n : ℤ)) = (evenF n : ℤ) - (oddF n : ℤ) := by
  unfold F evenF oddF; push_cast <;> ring

/-- `2 (a − b)` (over `ℤ`) is not a square: either `a < b`, or `2 (a − b)` is a checked
non-square. -/
def diffNotSqB (a b : ℕ) : Bool := decide (a < b) || notSquareB (2 * (a - b))

theorem diffNotSqB_spec {a b : ℕ} (h : diffNotSqB a b = true) :
    ∀ k : ℤ, k ^ 2 ≠ 2 * ((a : ℤ) - (b : ℤ)) := by
  intro k hk
  rcases lt_or_le a b with hab | hba
  · have : (a : ℤ) < b := by exact_mod_cast hab
    nlinarith [sq_nonneg k]
  · have h2 : notSquareB (2 * (a - b)) = true := by
      simp only [diffNotSqB, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · omega
      · exact h
    apply notSquareB_spec_int h2 k
    have e : ((2 * (a - b) : ℕ) : ℤ) = 2 * ((a : ℤ) - (b : ℤ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hba] <;> norm_num
    rw [hk, e]

/-- Checker for one `n`: `x = n` and (unless `n ∈ {4, 12}`) `x = −n`. -/
def pointB (n : ℕ) : Bool :=
  diffNotSqB (posF n) 2808 && (decide (n = 4) || (decide (n = 12) || diffNotSqB (evenF n) (oddF n)))

/-- Checker for all `n < B`. -/
def pointCheck (B : ℕ) : Bool := allBelow pointB B

theorem pointCheck_sound {B : ℕ} (h : pointCheck B = true) {x : ℤ} (hx : x.natAbs < B)
    (h4 : x ≠ -4) (h12 : x ≠ -12) : ∀ k : ℤ, k ^ 2 ≠ 2 * F x := by
  have hb := allBelow_spec (f := pointB) h x.natAbs hx
  simp only [pointB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
  obtain ⟨hpos, hneg⟩ := hb
  rcases Int.natAbs_eq x with hx' | hx'
  · rw [hx', F_nat]
    exact diffNotSqB_spec hpos
  · rcases hneg with hn | hn | hn
    · exfalso; apply h4; rw [hx', hn] <;> norm_num
    · exfalso; apply h12; rw [hx', hn] <;> norm_num
    · rw [hx', F_neg_nat]
      exact diffNotSqB_spec hn

/-- **Kernel certificate.** `pointCheck 10001 = true`, by kernel reduction. -/
theorem cert_points : pointCheck 10001 = true := by decide +kernel

end P2qGenus3.Cert
