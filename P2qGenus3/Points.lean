/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Tactic
import P2qGenus3.Curve
import P2qGenus3.Cert

/-!
# Elementary facts about the points of `C : y² = 2 F(x)`

* `points_on_curve`: the four rational points `(−4, ±92)` and `(−12, ±10020)` lie on `C`;
* `two_not_rat_square`: `2` is not the square of a rational number, so the two points at infinity
  of the smooth model (where `(y/x⁴)² = 2`) are not rational;
* `no_integer_point_mod16`: no integer point has `x ≡ 1, 3, 9, 11 (mod 16)`;
* `integer_points_small`: the integer points with `|x| ≤ 10⁴` are exactly the four points above
  (kernel certificate `Cert.cert_points`);
* `no_point_with_divisible_y`: no integer point with `x ≥ 0` has `x + 4 ∣ y`.
-/

namespace P2qGenus3

/-- The four known rational points lie on `C`. -/
theorem points_on_curve :
    OnCurve (-4 : ℚ) 92 ∧ OnCurve (-4 : ℚ) (-92) ∧ OnCurve (-12 : ℚ) 10020 ∧
      OnCurve (-12 : ℚ) (-10020) := by
  unfold OnCurve F; norm_num

/-- `2` is not a rational square. -/
theorem two_not_rat_square : ∀ w : ℚ, w ^ 2 ≠ 2 := by
  intro w hw
  have h : Real.sqrt 2 = ((|w| : ℚ) : ℝ) := by
    rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
    congr 1
    exact_mod_cast hw.symm
  exact irrational_sqrt_two ⟨|w|, h.symm⟩

/-- The table behind the congruence obstruction, in `ZMod 16`. -/
theorem mod16_table : ∀ a b : ZMod 16, (a = 1 ∨ a = 3 ∨ a = 9 ∨ a = 11) → b ^ 2 ≠ 2 * F a := by
  unfold F; decide

/-- **Congruence obstruction.** No integer point of `C` has `x ≡ 1, 3, 9, 11 (mod 16)`. -/
theorem no_integer_point_mod16 (x y : ℤ)
    (hx : x % 16 = 1 ∨ x % 16 = 3 ∨ x % 16 = 9 ∨ x % 16 = 11) : y ^ 2 ≠ 2 * F x := by
  intro h
  have hc : ((y ^ 2 : ℤ) : ZMod 16) = ((2 * F x : ℤ) : ZMod 16) := by rw [h]
  have hF : ((F x : ℤ) : ZMod 16) = F (x : ZMod 16) := by
    unfold F; push_cast <;> ring
  push_cast at hc
  rw [hF] at hc
  have e : ((x % 16 : ℤ) : ZMod 16) = (x : ZMod 16) := by
    exact_mod_cast ZMod.intCast_mod x 16
  have hx' : (x : ZMod 16) = 1 ∨ (x : ZMod 16) = 3 ∨ (x : ZMod 16) = 9 ∨ (x : ZMod 16) = 11 := by
    rw [← e]
    rcases hx with h' | h' | h' | h' <;> rw [h'] <;> decide
  exact mod16_table _ _ hx' hc

/-- **Small integer points (kernel certificate).** For integers `x, y` with `−10⁴ ≤ x ≤ 10⁴`,
`y² = 2 F(x)` holds exactly for `(x, y) ∈ {(−4, ±92), (−12, ±10020)}`. -/
theorem integer_points_small (x y : ℤ) (hlo : -10000 ≤ x) (hhi : x ≤ 10000) :
    y ^ 2 = 2 * F x ↔ (x = -4 ∧ (y = 92 ∨ y = -92)) ∨ (x = -12 ∧ (y = 10020 ∨ y = -10020)) := by
  constructor
  · intro h
    by_cases h4 : x = -4
    · subst h4
      left
      refine ⟨rfl, ?_⟩
      have hv : 2 * F (-4 : ℤ) = 8464 := by unfold F; norm_num
      rw [hv] at h
      have e : (y - 92) * (y + 92) = 0 := by linear_combination h
      rcases mul_eq_zero.1 e with e | e
      · left; linarith
      · right; linarith
    by_cases h12 : x = -12
    · subst h12
      right
      refine ⟨rfl, ?_⟩
      have hv : 2 * F (-12 : ℤ) = 100400400 := by unfold F; norm_num
      rw [hv] at h
      have e : (y - 10020) * (y + 10020) = 0 := by linear_combination h
      rcases mul_eq_zero.1 e with e | e
      · left; linarith
      · right; linarith
    exfalso
    have hn : x.natAbs < 10001 := by
      rcases Int.natAbs_eq x with e | e <;> omega
    exact Cert.pointCheck_sound Cert.cert_points hn h4 h12 y h
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;> unfold F <;> norm_num

/-- The quotient of `2 F(x) − 92²` by `x + 4`. -/
def Q4 (x : ℤ) : ℤ :=
  2 * x ^ 7 + 32 * x ^ 6 + 188 * x ^ 5 + 618 * x ^ 4 + 1656 * x ^ 3 + 3048 * x ^ 2 + 3760 * x - 3520

/-- `2 F(x) = 92² + (x + 4) Q4(x)`; in particular `2 F(−4) = 92²`. -/
theorem twoF_sub_sq92 (x : ℤ) : 2 * F x = 8464 + (x + 4) * Q4 x := by
  unfold F Q4; ring

/-- **No integer point with `x ≥ 0` has `x + 4 ∣ y`.** If `x + 4 ∣ y` then
`(x + 4) ∣ y² − (x + 4) Q4(x) = 92²`, so `x ≤ 8460`, and `integer_points_small` excludes it. -/
theorem no_point_with_divisible_y (x y : ℤ) (hx : 0 ≤ x) (h : y ^ 2 = 2 * F x) :
    ¬ (x + 4) ∣ y := by
  intro hd
  have h1 : (x + 4) ∣ y ^ 2 := dvd_pow hd two_ne_zero
  have e : (8464 : ℤ) = y ^ 2 - (x + 4) * Q4 x := by rw [h, twoF_sub_sq92]; ring
  have h2 : (x + 4) ∣ (8464 : ℤ) := by
    rw [e]; exact dvd_sub h1 (dvd_mul_right _ _)
  have h3 : x + 4 ≤ 8464 := Int.le_of_dvd (by norm_num) h2
  rcases (integer_points_small x y (by omega) (by omega)).1 h with ⟨hx', _⟩ | ⟨hx', _⟩ <;> omega

end P2qGenus3
