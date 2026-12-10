# TRUTH GATE: read this first

Author: Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718). This file is the root instruction for every
person and every automated agent that touches this repository. **Nothing from this repository is published,
released, deposited on Zenodo, cited or claimed unless the `Truth Gate` check is green on the exact commit
being cited.**

## The vacuity trap

A paper states its claim in mathematical English. Lean can check `formal_claim ↔ paper_claim` only once
`paper_claim` is itself written in Lean. If `paper_claim` were defined to be `formal_claim`, or unfolded to
it, or aliased it, `intended_correspondence` would be `Iff.rfl`: it would prove nothing, and the gate would
pass anything. That is forbidden.

## The lock

`P2qGenus3/Semantics.lean` holds, **for every numbered theorem or corollary of `paper/p2q-genus3-curve.tex`
whose header names a Lean declaration** (10 entries):

| id | Lean theorem | what the paper says it is |
| :--- | :--- | :--- |
| `sqfree` | `P2qGenus3.F_no_repeated_root` | `F` and `F'` have no common complex zero (explicit Bézout identity); the genus-3 consequence is classical and **not formalized** |
| `points` | `P2qGenus3.points_on_curve` | `(−4, ±92)`, `(−12, ±10020)` lie on `y² = 2F(x)` |
| `infinity` | `P2qGenus3.two_not_rat_square` | `2` is not a rational square (so the points at infinity are not rational) |
| `mod16` | `P2qGenus3.no_integer_point_mod16` | no integer point with `x ≡ 1, 3, 9, 11 (mod 16)` |
| `small` | `P2qGenus3.integer_points_small` | for `|x| ≤ 10⁴` the integer points are exactly the four above (kernel certificate) |
| `divisible` | `P2qGenus3.no_point_with_divisible_y` | no integer point with `x ≥ 0` and `x + 4 ∣ y` |
| `link` | `P2qGenus3.r2st_gives_point` | a `p²q` solution with `N = r²st` gives `r = p + 4` and an integer point `(p, (p+4)(p+12)(s−t))` with `p + 4 ∣ y` |
| `viacurve` | `P2qGenus3.r2st_empty_via_curve` | the shape `r²st` does not occur (second proof of the known `P2qJumps.r2st_empty`) |
| `den` | `P2qGenus3.rational_point_den_prime` | every prime dividing the denominator of `x` at a rational point is `≡ 1, 7 (mod 8)` |
| `bounded` | `P2qGenus3.rational_points_bounded` | the rational points with `den x ≤ 50`, `|num x| ≤ 3000` are the four above (kernel certificates); **not** the determination of all rational points, which stays OPEN |

Each entry consists of

* `paper_claim_<id>`: an independent transcription of what the paper says. Its doc comment carries the
  quote(s) verbatim from the paper, the paper path and its sha256. It is written in Mathlib vocabulary only
  (integers, rationals, complex numbers, `Nat.Prime`, `Nat.totient`, `ArithmeticFunction.sigma`, `∣`,
  `Int.ModEq`) inside the `PAPER TRANSCRIPTION` region: the octic is written out and the jumps are written
  out. It never mentions a constant of the development (`F`, `OnCurve`, `Jumps`, `P2qGenus3.*`,
  `P2qJumps.*`, …) or `formal_claim`;
* `formal_claim_<id>`: the statement of the Lean theorem;
* `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`, proved in both directions (never
  `Iff.rfl`, `rfl` or `id`);
* the public theorem `<name>_locked : paper_claim_<id>`, obtained only as `(intended_correspondence_<id>).mp`
  of the Lean theorem.

No locked statement is conditional. The open statements `P2qGenus3.RationalPointsConjecture` and
`P2qGenus3.IntegralPointsConjecture` (`P2qGenus3/Open.lean`) are named `Prop`s marked **OPEN**; they are not
theorems, nothing assumes them, and the repository declares no `axiom`.

`truth-gate.lock.json` records the paper sha256, the sha256 of every statement and proof block, the
transcription region and the quotes. Changing a locked statement needs the author's explicit approval and a
new lock (`python3 scripts/make-lock.py`) in the same pull request. Never edit `Semantics.lean` or the lock to
make the gate pass: a mismatch stays red and is reported.

## What `scripts/verify-lock.sh` rejects

* a missing lock or semantics file; a `paper_claim` that mentions the development's constants or
  `formal_claim`, or whose text equals the formal statement's text;
* a correspondence proved by `rfl`/`Iff.rfl`/`Iff.refl`/`id`, or not proved in both directions; a public
  theorem not obtained via `.mp` of the Lean theorem; a Lean theorem that is not in the source;
* a quote that is not verbatim in the paper and in `Semantics.lean`; a paper or hash mismatch;
* a Lean-named theorem/corollary/proposition/lemma of the paper with no lock entry, or a lock entry that the
  paper does not state;
* `sorry`, `admit`, `native_decide` or a custom `axiom` in any tracked `.lean` file; a failed `lake build`;
* any locked theorem or correspondence whose `#print axioms` is not a subset of `propext`,
  `Classical.choice`, `Quot.sound`, or that has `sorryAx`.

There are no skip lists and no swallowed failures (`scripts/check_no_skips.py` guards this).

## Approval status

Every `paper_claim` transcription is **PENDING AUTHOR APPROVAL** until the author signs off
(`truth-gate.lock.json`, field `approval`). The kernel certifies only that the Lean development proves the
locked, independently transcribed statements; it cannot check that a transcription says what the author meant.

## Rule for new theorems

A theorem added to the package and stated in the paper with its Lean name gets its lock entry in the same pull
request (the gate fails otherwise).
