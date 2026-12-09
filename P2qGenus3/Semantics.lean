/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import P2qGenus3.Curve
import P2qGenus3.Points
import P2qGenus3.Link

/-!
# Truth Gate: the semantics lock for `paper/p2q-genus3-curve.tex`

For every theorem or corollary that the paper states with a Lean name there is one lock entry
`<id>`, consisting of

* `paper_claim_<id>`: an independent transcription of what the paper says, written inside the
  `PAPER TRANSCRIPTION` region below in Mathlib vocabulary only (integers, rationals, complex
  numbers, `Nat.Prime`, `Nat.totient`, `ArithmeticFunction.sigma`, divisibility, `Int.ModEq`). It
  never mentions a constant of the development (`P2qGenus3.*`, `P2qJumps.*`), and it is never an
  alias of `formal_claim_<id>`: the octic is written out, the jumps are written out;
* `formal_claim_<id>`: the statement of the Lean theorem, verbatim;
* `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`, proved in both directions
  (never `Iff.rfl`);
* the public theorem `<name>_locked : paper_claim_<id>`, obtained only as
  `(intended_correspondence_<id>).mp` applied to the Lean theorem.

`scripts/verify-lock.sh` checks all of this and pins it by sha256 in `truth-gate.lock.json`.
Never edit this file or the lock to make the gate pass (see `TRUTH_GATE.md`).

Nothing here is conditional: every locked statement is proved outright. The open statements
(`P2qGenus3.RationalPointsConjecture`, `P2qGenus3.IntegralPointsConjecture`) are not locked
theorems and are not assumed anywhere.
-/

namespace P2qGenus3.Semantics

-- BEGIN PAPER TRANSCRIPTION
/-- Theorem `thm:sqfree`: the octic and its derivative (both written out as in the paper) have no
common complex zero.
@paper: paper/p2q-genus3-curve.tex
@sha256: d6694e989ec2b11c7b538272fbc6a50aca737da6a08bb5cbc8d8459a33fa0fd9
@quote: "The polynomial $F$ and its derivative $F'(x)=8x^7+140x^6+948x^5+3425x^4+8256x^3+14508x^2+15952x+5760$ have no common complex zero."
@quote: "F(x)=x^8+20x^7+158x^6+685x^5+2064x^4+4836x^3+7976x^2+5760x-2808" -/
def paper_claim_sqfree : Prop :=
  ∀ z : ℂ,
    z ^ 8 + 20 * z ^ 7 + 158 * z ^ 6 + 685 * z ^ 5 + 2064 * z ^ 4 + 4836 * z ^ 3 + 7976 * z ^ 2
        + 5760 * z - 2808 = 0 →
      8 * z ^ 7 + 140 * z ^ 6 + 948 * z ^ 5 + 3425 * z ^ 4 + 8256 * z ^ 3 + 14508 * z ^ 2
        + 15952 * z + 5760 ≠ 0

/-- Theorem `thm:points`: each of the four listed pairs `(x, y)` of rationals satisfies
`y² = 2 F(x)`.
@paper: paper/p2q-genus3-curve.tex
@sha256: d6694e989ec2b11c7b538272fbc6a50aca737da6a08bb5cbc8d8459a33fa0fd9
@quote: "The points $(-4,92)$, $(-4,-92)$, $(-12,10020)$ and $(-12,-10020)$ lie on $C$."
@quote: "C\colon\quad y^2=2F(x)." -/
def paper_claim_points : Prop :=
  ∀ x y : ℚ, ((x = -4 ∧ (y = 92 ∨ y = -92)) ∨ (x = -12 ∧ (y = 10020 ∨ y = -10020))) →
    y ^ 2 = 2 * (x ^ 8 + 20 * x ^ 7 + 158 * x ^ 6 + 685 * x ^ 5 + 2064 * x ^ 4 + 4836 * x ^ 3
      + 7976 * x ^ 2 + 5760 * x - 2808)

/-- Theorem `thm:infinity`: no rational number squares to `2`.
@paper: paper/p2q-genus3-curve.tex
@sha256: d6694e989ec2b11c7b538272fbc6a50aca737da6a08bb5cbc8d8459a33fa0fd9
@quote: "The number $2$ is not the square of a rational number." -/
def paper_claim_infinity : Prop :=
  ¬ ∃ w : ℚ, w * w = 2

/-- Theorem `thm:mod16`: for integers with `x ≡ 1, 3, 9, 11 (mod 16)`, `y² ≠ 2 F(x)`.
@paper: paper/p2q-genus3-curve.tex
@sha256: d6694e989ec2b11c7b538272fbc6a50aca737da6a08bb5cbc8d8459a33fa0fd9
@quote: "If $x$ and $y$ are integers with $x\equiv 1,3,9$ or $11 \pmod{16}$, then $y^2\ne 2F(x)$." -/
def paper_claim_mod16 : Prop :=
  ∀ x y : ℤ, (x ≡ 1 [ZMOD 16] ∨ x ≡ 3 [ZMOD 16] ∨ x ≡ 9 [ZMOD 16] ∨ x ≡ 11 [ZMOD 16]) →
    y ^ 2 ≠ 2 * (x ^ 8 + 20 * x ^ 7 + 158 * x ^ 6 + 685 * x ^ 5 + 2064 * x ^ 4 + 4836 * x ^ 3
      + 7976 * x ^ 2 + 5760 * x - 2808)

/-- Theorem `thm:small`: for integers with `|x| ≤ 10⁴`, `y² = 2 F(x)` iff `(x, y)` is one of the
four listed pairs.
@paper: paper/p2q-genus3-curve.tex
@sha256: d6694e989ec2b11c7b538272fbc6a50aca737da6a08bb5cbc8d8459a33fa0fd9
@quote: "Let $x$ and $y$ be integers with $|x|\le 10^4$. Then $y^2=2F(x)$ if and only if $(x,y)$ is one of $(-4,92)$, $(-4,-92)$, $(-12,10020)$, $(-12,-10020)$." -/
def paper_claim_small : Prop :=
  ∀ x y : ℤ, |x| ≤ 10 ^ 4 →
    (y ^ 2 = 2 * (x ^ 8 + 20 * x ^ 7 + 158 * x ^ 6 + 685 * x ^ 5 + 2064 * x ^ 4 + 4836 * x ^ 3
        + 7976 * x ^ 2 + 5760 * x - 2808) ↔
      ((x, y) = (-4, 92) ∨ (x, y) = (-4, -92) ∨ (x, y) = (-12, 10020) ∨ (x, y) = (-12, -10020)))

/-- Theorem `thm:divisible`: there are no integers `x ≥ 0`, `y` with `y² = 2 F(x)` and `x + 4 ∣ y`.
@paper: paper/p2q-genus3-curve.tex
@sha256: d6694e989ec2b11c7b538272fbc6a50aca737da6a08bb5cbc8d8459a33fa0fd9
@quote: "There are no integers $x\ge 0$ and $y$ with $y^2=2F(x)$ and $x+4\mid y$." -/
def paper_claim_divisible : Prop :=
  ¬ ∃ x y : ℤ, 0 ≤ x ∧
    y ^ 2 = 2 * (x ^ 8 + 20 * x ^ 7 + 158 * x ^ 6 + 685 * x ^ 5 + 2064 * x ^ 4 + 4836 * x ^ 3
      + 7976 * x ^ 2 + 5760 * x - 2808) ∧ x + 4 ∣ y

/-- Theorem `thm:link`: under the jumps (written out with `Nat.totient` and
`ArithmeticFunction.sigma 1`) and `p² q + 12 = r² s t`, one has `r = p + 4`, and
`y = (p+4)(p+12)(s−t)` satisfies `y² = 2 F(p)` and `p + 4 ∣ y`.
@paper: paper/p2q-genus3-curve.tex
@sha256: d6694e989ec2b11c7b538272fbc6a50aca737da6a08bb5cbc8d8459a33fa0fd9
@quote: "Let $p,q,r,s,t$ be primes with $p\ne q$, with $r,s,t$ pairwise distinct and at least $5$, such that $n=p^2q$ satisfies both jumps and $p^2q+12=r^2st$. Then $r=p+4$, and $y=(p+4)(p+12)(s-t)$ is an integer with $y^2=2F(p)$ and $p+4\mid y$."
@quote: "\varphi(N)=\varphi(n)+12,\qquad \sigma(N)=\sigma(n)+12 ." -/
def paper_claim_link : Prop :=
  ∀ p q r s t : ℕ, p.Prime → q.Prime → r.Prime → s.Prime → t.Prime → p ≠ q →
    r ≠ s → r ≠ t → s ≠ t → 5 ≤ r → 5 ≤ s → 5 ≤ t →
    (Nat.totient (p ^ 2 * q + 12) = Nat.totient (p ^ 2 * q) + 12 ∧
      ArithmeticFunction.sigma 1 (p ^ 2 * q + 12) = ArithmeticFunction.sigma 1 (p ^ 2 * q) + 12) →
    p ^ 2 * q + 12 = r ^ 2 * s * t →
    r = p + 4 ∧ ∃ y : ℤ, y = ((p : ℤ) + 4) * ((p : ℤ) + 12) * ((s : ℤ) - (t : ℤ)) ∧
      y ^ 2 = 2 * ((p : ℤ) ^ 8 + 20 * (p : ℤ) ^ 7 + 158 * (p : ℤ) ^ 6 + 685 * (p : ℤ) ^ 5
        + 2064 * (p : ℤ) ^ 4 + 4836 * (p : ℤ) ^ 3 + 7976 * (p : ℤ) ^ 2 + 5760 * (p : ℤ) - 2808) ∧
      (p : ℤ) + 4 ∣ y

/-- Corollary `cor:viacurve`: there are no primes `p, q, r, s, t` with the stated conditions, both
jumps, and `p² q + 12 = r² s t`.
@paper: paper/p2q-genus3-curve.tex
@sha256: d6694e989ec2b11c7b538272fbc6a50aca737da6a08bb5cbc8d8459a33fa0fd9
@quote: "There are no primes $p,q,r,s,t$ with $p\ne q$, with $r,s,t$ pairwise distinct and at least $5$, such that $n=p^2q$ satisfies both jumps and $p^2q+12=r^2st$."
@quote: "\varphi(N)=\varphi(n)+12,\qquad \sigma(N)=\sigma(n)+12 ." -/
def paper_claim_viacurve : Prop :=
  ¬ ∃ p q r s t : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ t.Prime ∧ p ≠ q ∧
    r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ 5 ≤ r ∧ 5 ≤ s ∧ 5 ≤ t ∧
    (Nat.totient (p ^ 2 * q + 12) = Nat.totient (p ^ 2 * q) + 12 ∧
      ArithmeticFunction.sigma 1 (p ^ 2 * q + 12) = ArithmeticFunction.sigma 1 (p ^ 2 * q) + 12) ∧
    p ^ 2 * q + 12 = r ^ 2 * s * t
-- END PAPER TRANSCRIPTION

/-! ## Formal claims (the Lean statements, verbatim) -/

/-- Statement of `P2qGenus3.F_no_repeated_root`. -/
def formal_claim_sqfree : Prop :=
  ∀ z : ℂ, F z = 0 → Fd z ≠ 0

/-- Statement of `P2qGenus3.points_on_curve`. -/
def formal_claim_points : Prop :=
  OnCurve (-4 : ℚ) 92 ∧ OnCurve (-4 : ℚ) (-92) ∧ OnCurve (-12 : ℚ) 10020 ∧
    OnCurve (-12 : ℚ) (-10020)

/-- Statement of `P2qGenus3.two_not_rat_square`. -/
def formal_claim_infinity : Prop :=
  ∀ w : ℚ, w ^ 2 ≠ 2

/-- Statement of `P2qGenus3.no_integer_point_mod16`. -/
def formal_claim_mod16 : Prop :=
  ∀ x y : ℤ, (x % 16 = 1 ∨ x % 16 = 3 ∨ x % 16 = 9 ∨ x % 16 = 11) → y ^ 2 ≠ 2 * F x

/-- Statement of `P2qGenus3.integer_points_small`. -/
def formal_claim_small : Prop :=
  ∀ x y : ℤ, -10000 ≤ x → x ≤ 10000 →
    (y ^ 2 = 2 * F x ↔ (x = -4 ∧ (y = 92 ∨ y = -92)) ∨ (x = -12 ∧ (y = 10020 ∨ y = -10020)))

/-- Statement of `P2qGenus3.no_point_with_divisible_y`. -/
def formal_claim_divisible : Prop :=
  ∀ x y : ℤ, 0 ≤ x → y ^ 2 = 2 * F x → ¬ (x + 4) ∣ y

/-- Statement of `P2qGenus3.r2st_gives_point`. -/
def formal_claim_link : Prop :=
  ∀ p q r s t : ℕ, p.Prime → q.Prime → r.Prime → s.Prime → t.Prime → p ≠ q →
    r ≠ s → r ≠ t → s ≠ t → 5 ≤ r → 5 ≤ s → 5 ≤ t → P2qJumps.Jumps (p ^ 2 * q) →
    p ^ 2 * q + 12 = r ^ 2 * s * t →
    r = p + 4 ∧ OnCurve (p : ℤ) (((p : ℤ) + 4) * ((p : ℤ) + 12) * ((s : ℤ) - t)) ∧
      ((p : ℤ) + 4) ∣ ((p : ℤ) + 4) * ((p : ℤ) + 12) * ((s : ℤ) - t)

/-- Statement of `P2qGenus3.r2st_empty_via_curve`. -/
def formal_claim_viacurve : Prop :=
  ∀ p q r s t : ℕ, p.Prime → q.Prime → r.Prime → s.Prime → t.Prime → p ≠ q →
    r ≠ s → r ≠ t → s ≠ t → 5 ≤ r → 5 ≤ s → 5 ≤ t → P2qJumps.Jumps (p ^ 2 * q) →
    p ^ 2 * q + 12 ≠ r ^ 2 * s * t

/-! ## Expansion lemmas used by the correspondences -/

theorem F_expand_int (x : ℤ) : F x = x ^ 8 + 20 * x ^ 7 + 158 * x ^ 6 + 685 * x ^ 5
    + 2064 * x ^ 4 + 4836 * x ^ 3 + 7976 * x ^ 2 + 5760 * x - 2808 := by
  unfold F <;> ring

theorem F_expand_rat (x : ℚ) : F x = x ^ 8 + 20 * x ^ 7 + 158 * x ^ 6 + 685 * x ^ 5
    + 2064 * x ^ 4 + 4836 * x ^ 3 + 7976 * x ^ 2 + 5760 * x - 2808 := by
  unfold F <;> ring

theorem F_expand_complex (z : ℂ) : F z = z ^ 8 + 20 * z ^ 7 + 158 * z ^ 6 + 685 * z ^ 5
    + 2064 * z ^ 4 + 4836 * z ^ 3 + 7976 * z ^ 2 + 5760 * z - 2808 := by
  unfold F <;> ring

theorem Fd_expand_complex (z : ℂ) : Fd z = 8 * z ^ 7 + 140 * z ^ 6 + 948 * z ^ 5 + 3425 * z ^ 4
    + 8256 * z ^ 3 + 14508 * z ^ 2 + 15952 * z + 5760 := by
  unfold Fd <;> ring

theorem modEq16_iff (x c : ℤ) (h0 : 0 ≤ c) (h1 : c < 16) : x ≡ c [ZMOD 16] ↔ x % 16 = c := by
  unfold Int.ModEq
  rw [Int.emod_eq_of_lt h0 h1]

/-! ## Correspondences -/

theorem intended_correspondence_sqfree : formal_claim_sqfree ↔ paper_claim_sqfree := by
  unfold formal_claim_sqfree paper_claim_sqfree
  constructor
  · intro h z hz
    rw [← F_expand_complex] at hz
    rw [← Fd_expand_complex]
    exact h z hz
  · intro h z hz
    rw [F_expand_complex] at hz
    rw [Fd_expand_complex]
    exact h z hz

theorem intended_correspondence_points : formal_claim_points ↔ paper_claim_points := by
  have e : ∀ x y : ℚ, OnCurve x y ↔ y ^ 2 = 2 * (x ^ 8 + 20 * x ^ 7 + 158 * x ^ 6 + 685 * x ^ 5
      + 2064 * x ^ 4 + 4836 * x ^ 3 + 7976 * x ^ 2 + 5760 * x - 2808) := by
    intro x y
    unfold OnCurve
    rw [F_expand_rat]
  unfold formal_claim_points paper_claim_points
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ x y (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · exact (e _ _).1 h1
    · exact (e _ _).1 h2
    · exact (e _ _).1 h3
    · exact (e _ _).1 h4
  · intro h
    exact ⟨(e _ _).2 (h (-4) 92 (Or.inl ⟨rfl, Or.inl rfl⟩)),
      (e _ _).2 (h (-4) (-92) (Or.inl ⟨rfl, Or.inr rfl⟩)),
      (e _ _).2 (h (-12) 10020 (Or.inr ⟨rfl, Or.inl rfl⟩)),
      (e _ _).2 (h (-12) (-10020) (Or.inr ⟨rfl, Or.inr rfl⟩))⟩

theorem intended_correspondence_infinity : formal_claim_infinity ↔ paper_claim_infinity := by
  unfold formal_claim_infinity paper_claim_infinity
  constructor
  · rintro h ⟨w, hw⟩
    exact h w (by rw [sq]; exact hw)
  · intro h w hw
    exact h ⟨w, by rw [← sq]; exact hw⟩

theorem intended_correspondence_mod16 : formal_claim_mod16 ↔ paper_claim_mod16 := by
  unfold formal_claim_mod16 paper_claim_mod16
  constructor
  · intro h x y hx
    rw [modEq16_iff x 1 (by norm_num) (by norm_num), modEq16_iff x 3 (by norm_num) (by norm_num),
      modEq16_iff x 9 (by norm_num) (by norm_num), modEq16_iff x 11 (by norm_num) (by norm_num)] at hx
    rw [← F_expand_int]
    exact h x y hx
  · intro h x y hx
    rw [F_expand_int]
    apply h x y
    rw [modEq16_iff x 1 (by norm_num) (by norm_num), modEq16_iff x 3 (by norm_num) (by norm_num),
      modEq16_iff x 9 (by norm_num) (by norm_num), modEq16_iff x 11 (by norm_num) (by norm_num)]
    exact hx

theorem intended_correspondence_small : formal_claim_small ↔ paper_claim_small := by
  have pts : ∀ x y : ℤ, ((x, y) = (-4, 92) ∨ (x, y) = (-4, -92) ∨ (x, y) = (-12, 10020) ∨
      (x, y) = (-12, -10020)) ↔
      ((x = -4 ∧ (y = 92 ∨ y = -92)) ∨ (x = -12 ∧ (y = 10020 ∨ y = -10020))) := by
    intro x y
    simp only [Prod.mk.injEq]
    tauto
  unfold formal_claim_small paper_claim_small
  constructor
  · intro h x y hx
    have hb := abs_le.1 hx
    have h1 : -10000 ≤ x := by linarith [hb.1]
    have h2 : x ≤ 10000 := by linarith [hb.2]
    rw [pts, ← F_expand_int]
    exact h x y h1 h2
  · intro h x y h1 h2
    rw [← pts, F_expand_int]
    exact h x y (abs_le.2 ⟨by linarith, by linarith⟩)

theorem intended_correspondence_divisible : formal_claim_divisible ↔ paper_claim_divisible := by
  unfold formal_claim_divisible paper_claim_divisible
  constructor
  · rintro h ⟨x, y, hx, hy, hd⟩
    rw [← F_expand_int] at hy
    exact h x y hx hy hd
  · intro h x y hx hy hd
    rw [F_expand_int] at hy
    exact h ⟨x, y, hx, hy, hd⟩

theorem intended_correspondence_link : formal_claim_link ↔ paper_claim_link := by
  unfold formal_claim_link paper_claim_link
  constructor
  · intro h p q r s t hp hq hr hs ht hpq hrs hrt hst hr5 hs5 ht5 hJ hN
    obtain ⟨h1, h2, h3⟩ := h p q r s t hp hq hr hs ht hpq hrs hrt hst hr5 hs5 ht5 hJ hN
    unfold OnCurve at h2
    rw [F_expand_int] at h2
    exact ⟨h1, _, rfl, h2, h3⟩
  · intro h p q r s t hp hq hr hs ht hpq hrs hrt hst hr5 hs5 ht5 hJ hN
    obtain ⟨h1, y, hy, h2, h3⟩ := h p q r s t hp hq hr hs ht hpq hrs hrt hst hr5 hs5 ht5 hJ hN
    subst hy
    refine ⟨h1, ?_, h3⟩
    unfold OnCurve
    rw [F_expand_int]
    exact h2

theorem intended_correspondence_viacurve : formal_claim_viacurve ↔ paper_claim_viacurve := by
  unfold formal_claim_viacurve paper_claim_viacurve
  constructor
  · rintro h ⟨p, q, r, s, t, hp, hq, hr, hs, ht, hpq, hrs, hrt, hst, hr5, hs5, ht5, hJ, hN⟩
    exact h p q r s t hp hq hr hs ht hpq hrs hrt hst hr5 hs5 ht5 hJ hN
  · intro h p q r s t hp hq hr hs ht hpq hrs hrt hst hr5 hs5 ht5 hJ hN
    exact h ⟨p, q, r, s, t, hp, hq, hr, hs, ht, hpq, hrs, hrt, hst, hr5, hs5, ht5, hJ, hN⟩

/-! ## Public locked theorems -/

theorem F_no_repeated_root_locked : paper_claim_sqfree :=
  (intended_correspondence_sqfree).mp @P2qGenus3.F_no_repeated_root

theorem points_on_curve_locked : paper_claim_points :=
  (intended_correspondence_points).mp @P2qGenus3.points_on_curve

theorem two_not_rat_square_locked : paper_claim_infinity :=
  (intended_correspondence_infinity).mp @P2qGenus3.two_not_rat_square

theorem no_integer_point_mod16_locked : paper_claim_mod16 :=
  (intended_correspondence_mod16).mp @P2qGenus3.no_integer_point_mod16

theorem integer_points_small_locked : paper_claim_small :=
  (intended_correspondence_small).mp @P2qGenus3.integer_points_small

theorem no_point_with_divisible_y_locked : paper_claim_divisible :=
  (intended_correspondence_divisible).mp @P2qGenus3.no_point_with_divisible_y

theorem r2st_gives_point_locked : paper_claim_link :=
  (intended_correspondence_link).mp @P2qGenus3.r2st_gives_point

theorem r2st_empty_via_curve_locked : paper_claim_viacurve :=
  (intended_correspondence_viacurve).mp @P2qGenus3.r2st_empty_via_curve

end P2qGenus3.Semantics
