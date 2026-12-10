/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Tactic
import P2qGenus3.Curve
import P2qGenus3.Cert

/-!
# Rational points of `C : y² = 2 F(x)`: denominators and a bounded-height certificate

Everything here is proved outright (no hypothesis, no `axiom`). It does **not** determine all
rational points of `C`; that statement (`P2qGenus3.RationalPointsConjecture`, `Open.lean`) stays
OPEN.

* `rational_point_lift`: if `(x, y)` is a rational point and `x = a / b` in lowest terms
  (`a = x.num`, `b = x.den`), then `c = y b⁴` is an integer with `c² = 2 Fh(a, b)`, where
  `Fh(a, b) = b⁸ F(a / b)` is the homogenised octic.
* `rational_point_den_prime`: every prime `p` dividing the denominator of `x` satisfies
  `p ≡ 1` or `7 (mod 8)`. For `p = 2` this is a contradiction mod 4; for odd `p`, reducing
  `c² = 2 Fh(a, b)` mod `p` gives `c² ≡ 2 a⁸` with `a` a unit, so `2` is a square mod `p`, and
  Mathlib's `ZMod.exists_sq_eq_two_iff` (second supplement to quadratic reciprocity) applies.
* `rational_points_bounded`: every rational point with `den x ≤ 50` and `|num x| ≤ 3000` is one
  of `(−4, ±92)`, `(−12, ±10020)`. The finite part is the kernel certificate `cert_rat`
  (`cert_rat_0` … `cert_rat_5`, `decide +kernel`; no `native_decide`): by the previous item only the denominators
  `1, 7, 17, 23, 31, 41, 47, 49` survive, and for each of them and each coprime numerator the
  checker verifies that `2 Fh(a, b)` is not a perfect square.
-/

namespace P2qGenus3

/-- The homogenised octic `Fh(a, b) = b⁸ F(a / b)`. -/
def Fh (a b : ℤ) : ℤ :=
  a ^ 8 + 20 * a ^ 7 * b + 158 * a ^ 6 * b ^ 2 + 685 * a ^ 5 * b ^ 3 + 2064 * a ^ 4 * b ^ 4
    + 4836 * a ^ 3 * b ^ 5 + 7976 * a ^ 2 * b ^ 6 + 5760 * a * b ^ 7 - 2808 * b ^ 8

theorem Fh_cast (x : ℚ) : ((Fh x.num x.den : ℤ) : ℚ) = (x.den : ℚ) ^ 8 * F x := by
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have key : (x.den : ℚ) ^ 8 * F ((x.num : ℚ) / (x.den : ℚ)) = ((Fh x.num x.den : ℤ) : ℚ) := by
    unfold F Fh
    push_cast
    field_simp
  rw [← key, ← hx]

/-- A rational whose square is an integer is an integer. -/
theorem rat_eq_int_of_sq_eq_int {q : ℚ} {m : ℤ} (h : q ^ 2 = (m : ℚ)) : (q.num : ℚ) = q := by
  have h1 : (q ^ 2).den = 1 := by rw [h]; exact Rat.den_intCast m
  rw [Rat.den_pow] at h1
  have h2 : q.den = 1 := by
    rcases Nat.lt_or_ge q.den 2 with h3 | h3
    · have := q.den_pos; omega
    · nlinarith
  exact Rat.coe_int_num_of_den_eq_one h2

/-- **Lift.** A rational point `(x, y)` gives an integer `c` with `c² = 2 Fh(num x, den x)`. -/
theorem rational_point_lift (x y : ℚ) (h : OnCurve x y) :
    ∃ c : ℤ, c ^ 2 = 2 * Fh x.num x.den := by
  set q : ℚ := y * (x.den : ℚ) ^ 4 with hq
  have hsq : q ^ 2 = ((2 * Fh x.num x.den : ℤ) : ℚ) := by
    unfold OnCurve at h
    push_cast
    rw [Fh_cast, hq]
    calc (y * (x.den : ℚ) ^ 4) ^ 2 = (x.den : ℚ) ^ 8 * y ^ 2 := by ring
      _ = (x.den : ℚ) ^ 8 * (2 * F x) := by rw [h]
      _ = 2 * ((x.den : ℚ) ^ 8 * F x) := by ring
  refine ⟨q.num, ?_⟩
  have e := rat_eq_int_of_sq_eq_int hsq
  have : ((q.num ^ 2 : ℤ) : ℚ) = ((2 * Fh x.num x.den : ℤ) : ℚ) := by
    push_cast; rw [e, hsq]; push_cast; ring
  exact_mod_cast this

/-- `Fh(a, b) = a⁸ + b G(a, b)`. -/
theorem Fh_eq_mul (a b : ℤ) : Fh a b = a ^ 8 + b * (20 * a ^ 7 + 158 * a ^ 6 * b
    + 685 * a ^ 5 * b ^ 2 + 2064 * a ^ 4 * b ^ 3 + 4836 * a ^ 3 * b ^ 4 + 7976 * a ^ 2 * b ^ 5
    + 5760 * a * b ^ 6 - 2808 * b ^ 7) := by
  unfold Fh; ring

/-- The table behind the case `p = 2`: in `ZMod 4`, `v² ≠ 2 u⁸ + 4 w` for odd `u`. -/
theorem mod4_table : ∀ u v w : ZMod 4, (u = 1 ∨ u = 3) → v ^ 2 ≠ 2 * u ^ 8 + 4 * w := by
  decide

/-- If `c² = 2 Fh(a, b)` with `a, b` coprime, then `b` is odd. -/
theorem den_odd_of_lift (a : ℤ) (b : ℕ) (hab : a.natAbs.Coprime b) (c : ℤ)
    (hc : c ^ 2 = 2 * Fh a b) : ¬ 2 ∣ b := by
  rintro ⟨k, rfl⟩
  have ha : ¬ (2 : ℤ) ∣ a := by
    intro h2
    have h2' : 2 ∣ a.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 h2; simpa using this
    have := Nat.dvd_gcd h2' (dvd_mul_right 2 k)
    rw [hab] at this
    omega
  have hodd : a % 4 = 1 ∨ a % 4 = 3 := by omega
  set G : ℤ := 20 * a ^ 7 + 158 * a ^ 6 * ((2 * k : ℕ) : ℤ)
    + 685 * a ^ 5 * ((2 * k : ℕ) : ℤ) ^ 2 + 2064 * a ^ 4 * ((2 * k : ℕ) : ℤ) ^ 3
    + 4836 * a ^ 3 * ((2 * k : ℕ) : ℤ) ^ 4 + 7976 * a ^ 2 * ((2 * k : ℕ) : ℤ) ^ 5
    + 5760 * a * ((2 * k : ℕ) : ℤ) ^ 6 - 2808 * ((2 * k : ℕ) : ℤ) ^ 7 with hG
  have e : c ^ 2 = 2 * a ^ 8 + 4 * ((k : ℤ) * G) := by
    rw [hc, Fh_eq_mul, ← hG]; push_cast; ring
  have hcast : ((c : ZMod 4)) ^ 2 = 2 * (a : ZMod 4) ^ 8 + 4 * (((k : ℤ) * G : ℤ) : ZMod 4) := by
    have := congrArg (fun z : ℤ => (z : ZMod 4)) e
    push_cast at this ⊢
    exact this
  have hu : (a : ZMod 4) = 1 ∨ (a : ZMod 4) = 3 := by
    have em : ((a % 4 : ℤ) : ZMod 4) = (a : ZMod 4) := by exact_mod_cast ZMod.intCast_mod a 4
    rw [← em]
    rcases hodd with h | h <;> rw [h] <;> decide
  exact mod4_table _ _ _ hu hcast

/-- If `c² = 2 Fh(a, b)` with `a, b` coprime, every prime factor of `b` is `≡ ±1 (mod 8)`. -/
theorem den_prime_of_lift (a : ℤ) (b : ℕ) (hab : a.natAbs.Coprime b) (c : ℤ)
    (hc : c ^ 2 = 2 * Fh a b) (p : ℕ) (hp : p.Prime) (hpb : p ∣ b) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact den_odd_of_lift a b hab c hc hpb
  haveI := Fact.mk hp
  have hb0 : ((b : ℕ) : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact hpb
  have ha0 : ((a : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have h1 : p ∣ a.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 h0; simpa using this
    have := Nat.dvd_gcd h1 hpb
    rw [hab] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have hcast := congrArg (fun z : ℤ => (z : ZMod p)) (hc.trans (by rw [Fh_eq_mul]))
  simp only at hcast
  push_cast at hcast
  rw [hb0] at hcast
  have hsq : (2 : ZMod p) = ((c : ZMod p) / (a : ZMod p) ^ 4) * ((c : ZMod p) / (a : ZMod p) ^ 4) := by
    have ha4 : (a : ZMod p) ^ 4 ≠ 0 := pow_ne_zero 4 ha0
    field_simp
    linear_combination -hcast
  exact (ZMod.exists_sq_eq_two_iff hp2).1 ⟨_, hsq⟩

/-- **Denominators of rational points.** If `(x, y)` is a rational point of `C`, every prime
dividing the denominator of `x` is `≡ 1` or `7 (mod 8)`; in particular the denominator is odd. -/
theorem rational_point_den_prime (x y : ℚ) (h : OnCurve x y) (p : ℕ) (hp : p.Prime)
    (hpx : p ∣ x.den) : p % 8 = 1 ∨ p % 8 = 7 := by
  obtain ⟨c, hc⟩ := rational_point_lift x y h
  exact den_prime_of_lift x.num x.den x.reduced c hc p hp hpx

/-! ## Kernel certificate for bounded height -/

namespace Cert

/-- Even-degree part of `Fh(n, b)` (without the constant). -/
def evenH (n b : ℕ) : ℕ := n ^ 8 + 158 * n ^ 6 * b ^ 2 + 2064 * n ^ 4 * b ^ 4 + 7976 * n ^ 2 * b ^ 6

/-- Odd-degree part of `Fh(n, b)`. -/
def oddH (n b : ℕ) : ℕ :=
  20 * n ^ 7 * b + 685 * n ^ 5 * b ^ 3 + 4836 * n ^ 3 * b ^ 5 + 5760 * n * b ^ 7

/-- The constant part `2808 b⁸`. -/
def constH (b : ℕ) : ℕ := 2808 * b ^ 8

lemma Fh_pos_nat (n b : ℕ) :
    Fh (n : ℤ) (b : ℤ) = ((evenH n b + oddH n b : ℕ) : ℤ) - ((constH b : ℕ) : ℤ) := by
  unfold Fh evenH oddH constH; push_cast; ring

lemma Fh_neg_nat (n b : ℕ) :
    Fh (-(n : ℤ)) (b : ℤ) = ((evenH n b : ℕ) : ℤ) - ((oddH n b + constH b : ℕ) : ℤ) := by
  unfold Fh evenH oddH constH; push_cast; ring

/-- Denominators not excluded by `rational_point_den_prime` for the primes `< 50` that are
`≢ ±1 (mod 8)`. -/
def denOK (b : ℕ) : Bool :=
  b % 2 != 0 && b % 3 != 0 && b % 5 != 0 && b % 11 != 0 && b % 13 != 0 && b % 19 != 0 &&
    b % 29 != 0 && b % 37 != 0 && b % 43 != 0

/-- Checker for one numerator size `n` and denominator `b`: skipped if `gcd(n, b) ≠ 1`;
otherwise `2 Fh(n, b)` and (unless `b = 1`, `n ∈ {4, 12}`) `2 Fh(−n, b)` are non-squares. -/
def pointQ (b n : ℕ) : Bool :=
  decide (Nat.gcd n b ≠ 1) ||
    (diffNotSqB (evenH n b + oddH n b) (constH b) &&
      (decide (b = 1 ∧ (n = 4 ∨ n = 12)) || diffNotSqB (evenH n b) (oddH n b + constH b)))

/-- `allFrom f lo len = true` iff `f k = true` for every `lo ≤ k < lo + len`. -/
def allFrom (f : ℕ → Bool) (lo len : ℕ) : Bool := allBelow (fun k => f (lo + k)) len

theorem allFrom_spec {f : ℕ → Bool} {lo len : ℕ} (h : allFrom f lo len = true) :
    ∀ k, lo ≤ k → k < lo + len → f k = true := by
  intro k h1 h2
  have := allBelow_spec h (k - lo) (by omega)
  simpa [Nat.add_sub_cancel' h1] using this

/-- Checker for all denominators `b < B` and numerators `lo ≤ n < lo + len`. -/
def ratCheck (B lo len : ℕ) : Bool :=
  allBelow (fun b => !denOK b || allFrom (pointQ b) lo len) B

theorem ratCheck_sound {B lo len : ℕ} (h : ratCheck B lo len = true) {b n : ℕ} (hb : b < B)
    (hlo : lo ≤ n) (hn : n < lo + len) (hok : denOK b = true) (hg : Nat.gcd n b = 1) :
    (∀ k : ℤ, k ^ 2 ≠ 2 * Fh (n : ℤ) (b : ℤ)) ∧
      (¬ (b = 1 ∧ (n = 4 ∨ n = 12)) → ∀ k : ℤ, k ^ 2 ≠ 2 * Fh (-(n : ℤ)) (b : ℤ)) := by
  have hb' := allBelow_spec h b hb
  simp only [hok, Bool.not_true, Bool.false_or] at hb'
  have hq := allFrom_spec hb' n hlo hn
  simp only [pointQ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq
  rcases hq with hq | ⟨hpos, hneg⟩
  · exact absurd hg hq
  refine ⟨fun k => by rw [Fh_pos_nat]; exact diffNotSqB_spec hpos k, fun hx k => ?_⟩
  rcases hneg with hneg | hneg
  · exact absurd hneg hx
  · rw [Fh_neg_nat]; exact diffNotSqB_spec hneg k

/-! Kernel certificates (`decide +kernel`; no `native_decide`), in six blocks of numerators so
that each kernel evaluation stays small. Together they cover `b ≤ 50`, `0 ≤ n ≤ 3000`. -/

theorem cert_rat_0 : ratCheck 51 0 500 = true := by decide +kernel
theorem cert_rat_1 : ratCheck 51 500 500 = true := by decide +kernel
theorem cert_rat_2 : ratCheck 51 1000 500 = true := by decide +kernel
theorem cert_rat_3 : ratCheck 51 1500 500 = true := by decide +kernel
theorem cert_rat_4 : ratCheck 51 2000 500 = true := by decide +kernel
theorem cert_rat_5 : ratCheck 51 2500 501 = true := by decide +kernel

/-- The six blocks combined: denominators `b ≤ 50`, numerators `n ≤ 3000`. -/
theorem cert_rat {b n : ℕ} (hb : b ≤ 50) (hn : n ≤ 3000) (hok : denOK b = true)
    (hg : Nat.gcd n b = 1) :
    (∀ k : ℤ, k ^ 2 ≠ 2 * Fh (n : ℤ) (b : ℤ)) ∧
      (¬ (b = 1 ∧ (n = 4 ∨ n = 12)) → ∀ k : ℤ, k ^ 2 ≠ 2 * Fh (-(n : ℤ)) (b : ℤ)) := by
  have hb' : b < 51 := by omega
  rcases Nat.lt_or_ge n 500 with h0 | h0
  · exact ratCheck_sound cert_rat_0 hb' (Nat.zero_le n) (by omega) hok hg
  rcases Nat.lt_or_ge n 1000 with h1 | h1
  · exact ratCheck_sound cert_rat_1 hb' h0 (by omega) hok hg
  rcases Nat.lt_or_ge n 1500 with h2 | h2
  · exact ratCheck_sound cert_rat_2 hb' h1 (by omega) hok hg
  rcases Nat.lt_or_ge n 2000 with h3 | h3
  · exact ratCheck_sound cert_rat_3 hb' h2 (by omega) hok hg
  rcases Nat.lt_or_ge n 2500 with h4 | h4
  · exact ratCheck_sound cert_rat_4 hb' h3 (by omega) hok hg
  · exact ratCheck_sound cert_rat_5 hb' h4 (by omega) hok hg

end Cert

/-- **Rational points of bounded height.** Every rational point `(x, y)` of `C` whose `x` has
denominator `≤ 50` and numerator of absolute value `≤ 3000` is one of `(−4, ±92)`, `(−12, ±10020)`. -/
theorem rational_points_bounded (x y : ℚ) (h : OnCurve x y) (hd : x.den ≤ 50)
    (hn : |x.num| ≤ 3000) :
    (x = -4 ∧ (y = 92 ∨ y = -92)) ∨ (x = -12 ∧ (y = 10020 ∨ y = -10020)) := by
  obtain ⟨c, hc⟩ := rational_point_lift x y h
  have hbad : ∀ q : ℕ, q.Prime → q % 8 ≠ 1 → q % 8 ≠ 7 → x.den % q ≠ 0 := by
    intro q hq h1 h7 h0
    rcases rational_point_den_prime x y h q hq (Nat.dvd_of_mod_eq_zero h0) with e | e
    · exact h1 e
    · exact h7 e
  have hok : Cert.denOK x.den = true := by
    have := hbad 2 (by norm_num) (by norm_num) (by norm_num)
    have := hbad 3 (by norm_num) (by norm_num) (by norm_num)
    have := hbad 5 (by norm_num) (by norm_num) (by norm_num)
    have := hbad 11 (by norm_num) (by norm_num) (by norm_num)
    have := hbad 13 (by norm_num) (by norm_num) (by norm_num)
    have := hbad 19 (by norm_num) (by norm_num) (by norm_num)
    have := hbad 29 (by norm_num) (by norm_num) (by norm_num)
    have := hbad 37 (by norm_num) (by norm_num) (by norm_num)
    have := hbad 43 (by norm_num) (by norm_num) (by norm_num)
    simp only [Cert.denOK, bne_iff_ne, ne_eq, Bool.and_eq_true]
    tauto
  have hg : Nat.gcd x.num.natAbs x.den = 1 := x.reduced
  have hA : x.num.natAbs ≤ 3000 := by
    have := abs_le.1 hn
    rcases Int.natAbs_eq x.num with e | e <;> omega
  have hs := Cert.cert_rat hd hA hok hg
  have hden : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  rcases Int.natAbs_eq x.num with e | e
  · exfalso
    rw [e] at hc
    exact hs.1 c hc
  · by_cases hx : x.den = 1 ∧ (x.num.natAbs = 4 ∨ x.num.natAbs = 12)
    · obtain ⟨h1, h4 | h12⟩ := hx
      · have hx4 : x = -4 := by
          rw [hden, h1, e, h4]; norm_num
        left
        refine ⟨hx4, ?_⟩
        unfold OnCurve F at h
        rw [hx4] at h
        have e2 : (y - 92) * (y + 92) = 0 := by linear_combination h
        rcases mul_eq_zero.1 e2 with e3 | e3
        · left; linarith
        · right; linarith
      · have hx12 : x = -12 := by
          rw [hden, h1, e, h12]; norm_num
        right
        refine ⟨hx12, ?_⟩
        unfold OnCurve F at h
        rw [hx12] at h
        have e2 : (y - 10020) * (y + 10020) = 0 := by linear_combination h
        rcases mul_eq_zero.1 e2 with e3 | e3
        · left; linarith
        · right; linarith
    · exfalso
      rw [e] at hc
      exact hs.2 hx c hc

end P2qGenus3
