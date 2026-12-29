# p2q-genus3-curve

[![Lean CI](https://github.com/BenFrohman/p2q-genus3-curve/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/BenFrohman/p2q-genus3-curve/actions/workflows/lean.yml)
[![Truth Gate](https://github.com/BenFrohman/p2q-genus3-curve/actions/workflows/truth-gate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/p2q-genus3-curve/actions/workflows/truth-gate.yml)
[![Kernel certificate](https://github.com/BenFrohman/p2q-genus3-curve/actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/p2q-genus3-curve/actions/workflows/kernel-certificate.yml)
[![Paper PDF](https://github.com/BenFrohman/p2q-genus3-curve/actions/workflows/paper.yml/badge.svg?branch=main)](https://github.com/BenFrohman/p2q-genus3-curve/actions/workflows/paper.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE)
[![Paper: CC BY 4.0](https://img.shields.io/badge/Paper-CC%20BY%204.0-lightgrey.svg)](paper/LICENSE)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-a6ce39.svg)](https://orcid.org/0009-0006-7068-3718)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25746952-blue.svg)](https://doi.org/10.5281/zenodo.25746952)

**Benjamin Stanley Frohman**, Independent Researcher, Texas, United States
([ORCID 0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718)).

Lean 4 (Mathlib) formalization and paper on the hyperelliptic curve

    C :  y² = 2 F(x),   F(x) = x⁸ + 20x⁷ + 158x⁶ + 685x⁵ + 2064x⁴ + 4836x³ + 7976x² + 5760x − 2808,

which comes from the line `r = p + 4` of the `p² q` jump problem
([BenFrohman/p2q-jumps-lean](https://github.com/BenFrohman/p2q-jumps-lean), paper concept DOI
[10.5281/zenodo.22713135](https://doi.org/10.5281/zenodo.22713135)). There, if `n = p² q` satisfies
`φ(n+12) = φ(n) + 12` and `σ(n+12) = σ(n) + 12` and `n + 12 = r² s t` (pairwise distinct primes `r, s, t ≥ 5`),
then `r = p + 4` and `(p+4)² (p+12)² (s−t)² = 2 F(p)` (`P2qJumps.r2st_reduction`, `P2qJumps.F8`,
`P2qJumps/R2ST.lean`; `Arith`, `Q_neg_positivity` and `R2ST` are ported into `P2qGenus3/Ported/` with only import paths changed (plus a provenance note in each docstring); `Ported/Statement.lean` contains only the definition `Jumps`).

Toolchain: `leanprover/lean4:v4.26.0`, Mathlib `v4.26.0` (the same as `p2q-jumps-lean`).
Axioms: `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, no `admit`, no `native_decide`, no `axiom`.

## What is proved (kernel-checked)

| Statement | Lean theorem |
|---|---|
| `F` and `F'` have no common complex zero (`F` squarefree), by an explicit Bézout identity | `F_no_repeated_root` |
| `(−4, ±92)` and `(−12, ±10020)` lie on `C` | `points_on_curve` |
| `2` is not a rational square, so the points at infinity of `C` are not rational | `two_not_rat_square` |
| no integer point with `x ≡ 1, 3, 9, 11 (mod 16)` | `no_integer_point_mod16` |
| for `|x| ≤ 10⁴` the integer points are exactly the four above (kernel certificate, `decide +kernel`) | `integer_points_small`, `Cert.cert_points` |
| no integer point with `x ≥ 0` has `x + 4 ∣ y` | `no_point_with_divisible_y` |
| a `p²q` solution with `N = r²st` gives `r = p + 4` and the integer point `(p, (p+4)(p+12)(s−t))`, with `p + 4 ∣ y` | `r2st_gives_point` |
| hence the shape `N = r²st` does not occur (a second proof of the known `P2qJumps.r2st_empty`) | `r2st_empty_via_curve` |
| at a rational point, every prime dividing the denominator of `x` is `≡ 1` or `7 (mod 8)` (so the denominator is odd) | `rational_point_den_prime` |
| the rational points with denominator `≤ 50` and `|numerator| ≤ 3000` are exactly the four above (kernel certificates, `decide +kernel`) | `rational_points_bounded`, `Cert.cert_rat_0` … `Cert.cert_rat_5` |

Each of these is locked by the Truth Gate (`P2qGenus3/Semantics.lean`, `truth-gate.lock.json`, see
[TRUTH_GATE.md](TRUTH_GATE.md)).

## What is open

* **`RationalPointsConjecture` (OPEN):** the affine rational points of `C` are exactly `(−4, ±92)`, `(−12, ±10020)`.
* **`IntegralPointsConjecture` (OPEN):** the same for integer points. (`integral_of_rational` proves that the first implies the second.)

Both are named `Prop`s in `P2qGenus3/Open.lean`; nothing assumes them. A proof would need the Mordell–Weil
rank of the Jacobian of `C` (an abelian threefold) and Chabauty–Coleman methods, none of which is in Lean or
Mathlib. A Python search (`|a| ≤ 1500`, `b ≤ 149` for `x = a/b`) and PARI/GP's `hyperellratpoints` up to
height `10⁵` found no other rational points; that is a heuristic, not a proof.

Exploratory PARI/GP computations (not proofs, not used in Lean; see the paper, Section "What is open"):
the Galois group of `F` is `S₈`, so `J(ℚ)[2] = 0` and `C` has no automorphism over `ℚ` besides the
hyperelliptic involution (no elliptic or genus-2 quotient over `ℚ`); the class of `(−12, 10020) − (−4, 92)` is
not in `2J(ℚ)`, so the Mordell–Weil rank is at least 1; a fake 2-Selmer computation with sampled local images
has dimension 1, suggesting rank 1 or 2 (< genus 3, so Chabauty–Coleman would apply in principle). The upper
bound is not rigorous.

The genus of `C` is 3 because `F` is squarefree of degree 8; the genus formula itself is classical and not
formalized. The curve has no bearing on the question of a polynomial bijection `ℚ × ℚ → ℚ`.

## Layout

* `P2qGenus3/Curve.lean`: `F`, `F'`, the curve, the Bézout identity.
* `P2qGenus3/Cert.lean`: the kernel certificate for `|x| ≤ 10⁴`.
* `P2qGenus3/Points.lean`: points, points at infinity, the mod-16 obstruction, small points, the divisibility lemma.
* `P2qGenus3/Link.lean`: the link with the `p² q` problem.
* `P2qGenus3/RationalPoints.lean`: denominators of rational points and the bounded-height kernel certificate.
* `P2qGenus3/Open.lean`: the open statements (definitions only).
* `P2qGenus3/Semantics.lean`: the Truth Gate lock.
* `P2qGenus3/Ported/`: `Statement` (the definition `Jumps` only), `Arith`, `Q_neg_positivity`, `R2ST` from `p2q-jumps-lean` (merge `8ba86d5`).
* `paper/p2q-genus3-curve.tex`: the paper (built by the `Paper PDF` workflow with Tectonic).

## Build

    lake exe cache get && lake build

CI is authoritative: `Lean CI` (build and standard axioms), `Truth Gate`, `Kernel certificate`
(`#print axioms` of every theorem and an external kernel replay of every module), `Paper PDF`,
`Layout and headers`.

## License and citation

Lean code: [Apache-2.0](LICENSE). Paper: [CC BY 4.0](paper/LICENSE). See [NOTICE](NOTICE) and
[CITATION.cff](CITATION.cff); please cite this repository if you use it.

**Cite this version (v1.0.2):** Benjamin Stanley Frohman, *The genus-3 curve y² = 2F(x) from the line r = p + 4 of the p² q jump problem* (paper and Lean 4 formalization), version 1.0.2, Zenodo, 29 December 2026, DOI [10.5281/zenodo.25746952](https://doi.org/10.5281/zenodo.25746952). Concept DOI (all versions): [10.5281/zenodo.25224127](https://doi.org/10.5281/zenodo.25224127). Source: https://github.com/BenFrohman/p2q-genus3-curve, the merge commit of PR #11 to main, certified by the run recorded in the Zenodo bundle (also cite the exact commit you use).

BibTeX:

```bibtex
@misc{frohman2026genus3curve,
  author       = {Frohman, Benjamin Stanley},
  title        = {The genus-3 curve y^2 = 2F(x) from the line r = p + 4 of the p^2 q jump problem: what Lean checks and what is open},
  year         = {2026},
  month        = dec,
  version      = {1.0.2},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25746952},
  url          = {https://doi.org/10.5281/zenodo.25746952}
}
```

## Archival note

This work is archived on Zenodo at [https://zenodo.org/records/25746952](https://zenodo.org/records/25746952), version 1.0.2 (version DOI [10.5281/zenodo.25746952](https://doi.org/10.5281/zenodo.25746952), concept DOI [10.5281/zenodo.25224127](https://doi.org/10.5281/zenodo.25224127)), 29 December 2026. It is a new version of the earlier v1.0.1 record [25262063](https://zenodo.org/records/25262063) (DOI [10.5281/zenodo.25262063](https://doi.org/10.5281/zenodo.25262063)); v1.0 is record [25224128](https://zenodo.org/records/25224128). The deposited source archive is built from the merge commit of PR #11 to main, certified by the run recorded in the Zenodo bundle, together with the paper, the CI logs and the kernel certificate of that commit. Compared with commit 207cc87, the Lean sources differ only in the ten @sha256 paper-pin lines in doc comments of P2qGenus3/Semantics.lean.
