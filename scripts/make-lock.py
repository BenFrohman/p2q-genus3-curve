#!/usr/bin/env python3
# Author: Benjamin Stanley Frohman
# SPDX-License-Identifier: Apache-2.0
"""Regenerate truth-gate.lock.json from P2qGenus3/Semantics.lean and the paper.

Run only when a locked statement or the paper changes (TRUTH_GATE.md); approval is recorded under the standing rule of 2026-12-15. Never run it
to make a red gate green: a hash mismatch means a statement or the paper changed.
"""
import hashlib, json, re, subprocess, sys

SEM_PATH = "P2qGenus3/Semantics.lean"
PAPER = "paper/p2q-genus3-curve.tex"
# id, Lean theorem (fully qualified), public locked theorem, paper label
ENTRIES = [
    ("sqfree", "P2qGenus3.F_no_repeated_root", "F_no_repeated_root_locked", "thm:sqfree"),
    ("points", "P2qGenus3.points_on_curve", "points_on_curve_locked", "thm:points"),
    ("infinity", "P2qGenus3.two_not_rat_square", "two_not_rat_square_locked", "thm:infinity"),
    ("mod16", "P2qGenus3.no_integer_point_mod16", "no_integer_point_mod16_locked", "thm:mod16"),
    ("small", "P2qGenus3.integer_points_small", "integer_points_small_locked", "thm:small"),
    ("divisible", "P2qGenus3.no_point_with_divisible_y", "no_point_with_divisible_y_locked", "thm:divisible"),
    ("link", "P2qGenus3.r2st_gives_point", "r2st_gives_point_locked", "thm:link"),
    ("viacurve", "P2qGenus3.r2st_empty_via_curve", "r2st_empty_via_curve_locked", "cor:viacurve"),
    ("den", "P2qGenus3.rational_point_den_prime", "rational_point_den_prime_locked", "thm:den"),
    ("bounded", "P2qGenus3.rational_points_bounded", "rational_points_bounded_locked", "thm:bounded"),
]
NOTES = {
    "sqfree": "Proved outright (explicit Bezout identity U F + V F' = D, D = 3444057633494424391675386651000). "
              "The genus-3 consequence is classical and NOT formalized.",
    "points": "Proved outright (norm_num).",
    "infinity": "Proved outright (irrationality of sqrt 2). Paper: hence the points at infinity are not rational.",
    "mod16": "Proved outright (decide in ZMod 16). A congruence condition on integer points, not a local obstruction.",
    "small": "Proved outright; kernel certificate Cert.cert_points (decide +kernel, no native_decide) for |x| <= 10^4.",
    "divisible": "Proved outright: x + 4 | 92^2 = 8464, then the small-points certificate.",
    "link": "Proved outright from the ported P2qJumps.r2st_reduction; the jumps hypothesis is explicit on both sides.",
    "viacurve": "Proved outright: a second proof of the known P2qJumps.r2st_empty, via the curve. Not a new p^2 q case.",
    "den": "Proved outright: c = y b^4 is an integer with c^2 = 2 Fh(a, b); mod 4 excludes p = 2, and for odd p "
           "Mathlib's ZMod.exists_sq_eq_two_iff (second supplement). Does NOT determine the rational points.",
    "bounded": "Proved outright for den(x) <= 50, |num(x)| <= 3000 only; kernel certificates Cert.cert_rat_0..5 "
               "(decide +kernel, no native_decide). NOT the determination of all rational points (still OPEN).",
}
sha = lambda b: hashlib.sha256(b).hexdigest()
sem = open(SEM_PATH, encoding="utf-8").read()


def block(kind, name):
    m = re.search(r"^(%s %s\b.*?)(?=^\S|\Z)" % (kind, re.escape(name)), sem, re.S | re.M)
    if not m:
        sys.exit("missing %s %s" % (kind, name))
    return m.group(1).rstrip() + "\n"


def quotes(i):
    m = re.search(r"/--((?:(?!-/).)*?)-/\s*\ndef paper_claim_%s\b" % i, sem, re.S)
    return re.findall(r'@quote: "(.*)"', m.group(1))


region = re.search(r"-- BEGIN PAPER TRANSCRIPTION\n(.*?)-- END PAPER TRANSCRIPTION", sem, re.S).group(1)
try:
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"]).decode().strip()
except Exception:
    commit = "unknown"
lock = {
    "schema": 2,
    "repo": "BenFrohman/p2q-genus3-curve",
    "toolchain": open("lean-toolchain").read().strip(),
    "semantics": SEM_PATH,
    "generatedAtCommit": commit,
    "approval": {
        "status": "APPROVED UNDER STANDING RULE OF 2026-12-15",
        "approver": "Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718)",
        "rule": "Standing rule of 2026-12-15 (4:44 PM CT): no paper waits on a separate own-words approval; a "
                "paper_claim is recorded as approved once the paper is verified to match the repo's proven Lean "
                "statements.",
        "verifiedAgainst": "09ff7497c4663d0fead455777b479ec7eae9138e (Lean CI, Truth Gate, Kernel certificate all green)",
        "note": "The kernel certifies only that the Lean development inhabits the locked, independently "
                "transcribed statements.",
    },
    "standard_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "paper": {"path": PAPER, "sha256": sha(open(PAPER, "rb").read())},
    "open": {
        "RationalPointsConjecture": "OPEN. Named Prop P2qGenus3.RationalPointsConjecture (Open.lean); not assumed anywhere.",
        "IntegralPointsConjecture": "OPEN. Named Prop P2qGenus3.IntegralPointsConjecture (Open.lean); not assumed anywhere.",
        "note": "Chabauty-Coleman and the Mordell-Weil rank of the Jacobian are not in Lean or Mathlib. "
                "Python search output is a heuristic only.",
    },
    "transcriptionRegionSha256": sha(region.encode()),
    "entries": [],
}
for i, full, pub, label in ENTRIES:
    lock["entries"].append({
        "id": i, "leanTheorem": full, "publicTheorem": "P2qGenus3.Semantics." + pub,
        "paperLabel": label, "status": NOTES[i], "quotes": quotes(i),
        "paperClaimSha256": sha(block("def", "paper_claim_" + i).encode()),
        "formalClaimSha256": sha(block("def", "formal_claim_" + i).encode()),
        "correspondenceSha256": sha(block("theorem", "intended_correspondence_" + i).encode()),
        "publicTheoremSha256": sha(block("theorem", pub).encode()),
    })
with open("truth-gate.lock.json", "w", encoding="utf-8") as f:
    json.dump(lock, f, indent=2, ensure_ascii=False)
    f.write("\n")
print("wrote truth-gate.lock.json with %d entries" % len(lock["entries"]))
