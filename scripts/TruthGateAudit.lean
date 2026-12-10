/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import P2qGenus3.Semantics

/-!
# Truth Gate axiom audit

Run by `scripts/verify-lock.sh` with `lake env lean scripts/TruthGateAudit.lean`. Every locked
public theorem and every intended correspondence must depend only on `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms P2qGenus3.Semantics.F_no_repeated_root_locked
#print axioms P2qGenus3.Semantics.points_on_curve_locked
#print axioms P2qGenus3.Semantics.two_not_rat_square_locked
#print axioms P2qGenus3.Semantics.no_integer_point_mod16_locked
#print axioms P2qGenus3.Semantics.integer_points_small_locked
#print axioms P2qGenus3.Semantics.no_point_with_divisible_y_locked
#print axioms P2qGenus3.Semantics.r2st_gives_point_locked
#print axioms P2qGenus3.Semantics.r2st_empty_via_curve_locked
#print axioms P2qGenus3.Semantics.rational_point_den_prime_locked
#print axioms P2qGenus3.Semantics.rational_points_bounded_locked
#print axioms P2qGenus3.Semantics.intended_correspondence_sqfree
#print axioms P2qGenus3.Semantics.intended_correspondence_points
#print axioms P2qGenus3.Semantics.intended_correspondence_infinity
#print axioms P2qGenus3.Semantics.intended_correspondence_mod16
#print axioms P2qGenus3.Semantics.intended_correspondence_small
#print axioms P2qGenus3.Semantics.intended_correspondence_divisible
#print axioms P2qGenus3.Semantics.intended_correspondence_link
#print axioms P2qGenus3.Semantics.intended_correspondence_viacurve
#print axioms P2qGenus3.Semantics.intended_correspondence_den
#print axioms P2qGenus3.Semantics.intended_correspondence_bounded
