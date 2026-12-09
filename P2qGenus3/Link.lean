/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Tactic
import P2qGenus3.Ported.R2ST
import P2qGenus3.Points

/-!
# How `C` arises from the `p² q` jump problem

Let `p ≠ q` be primes, `n = p² q`, `N = n + 12`, and assume both jumps
`φ(N) = φ(n) + 12` and `σ(N) = σ(n) + 12` (`P2qJumps.Jumps (p ^ 2 * q)`). If
`N = r² s t` with pairwise distinct primes `r, s, t ≥ 5`, the ported theorem
`P2qJumps.r2st_reduction` gives `r = p + 4` and `(p+4)² (p+12)² (s−t)² = 2 F(p)`. Hence
`(p, (p+4)(p+12)(s−t))` is an integer point of `C` whose `y` is divisible by `p + 4`
(`r2st_gives_point`). By `no_point_with_divisible_y` there is no such point, so the shape
`N = r² s t` does not occur (`r2st_empty_via_curve`). This is a second proof of
`P2qJumps.r2st_empty` (which instead uses `r ∣ p³ − p² − 12`, hence `p + 4 ∣ 92`).
-/

namespace P2qGenus3

/-- **The `p² q` link.** Every solution of the jumps with `N = r² s t` gives the integer point
`(p, (p+4)(p+12)(s−t))` of `C`, with `r = p + 4` and `p + 4 ∣ y`. -/
theorem r2st_gives_point {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p ≠ q) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hr5 : 5 ≤ r) (hs5 : 5 ≤ s) (ht5 : 5 ≤ t) (hJ : P2qJumps.Jumps (p ^ 2 * q))
    (hN : p ^ 2 * q + 12 = r ^ 2 * s * t) :
    r = p + 4 ∧ OnCurve (p : ℤ) (((p : ℤ) + 4) * ((p : ℤ) + 12) * ((s : ℤ) - t)) ∧
      ((p : ℤ) + 4) ∣ ((p : ℤ) + 4) * ((p : ℤ) + 12) * ((s : ℤ) - t) := by
  obtain ⟨h1, h2⟩ := P2qJumps.r2st_reduction hp hq hr hs ht hpq hrs hrt hst hr5 hs5 ht5 hJ hN
  refine ⟨h1, ?_, ⟨((p : ℤ) + 12) * ((s : ℤ) - t), by ring⟩⟩
  unfold OnCurve
  rw [F_eq_F8, ← h2]
  ring

/-- **The shape `N = r² s t` is empty, via the curve.** -/
theorem r2st_empty_via_curve {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p ≠ q) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hr5 : 5 ≤ r) (hs5 : 5 ≤ s) (ht5 : 5 ≤ t) (hJ : P2qJumps.Jumps (p ^ 2 * q)) :
    p ^ 2 * q + 12 ≠ r ^ 2 * s * t := by
  intro hN
  obtain ⟨-, hpt, hd⟩ := r2st_gives_point hp hq hr hs ht hpq hrs hrt hst hr5 hs5 ht5 hJ hN
  exact no_point_with_divisible_y (p : ℤ) _ (by positivity) hpt hd

end P2qGenus3
