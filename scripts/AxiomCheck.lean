/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import P2qGenus3

/-!
# Standard-axiom check (run by `.github/workflows/lean.yml`)

`#print axioms` for every public theorem of the development. CI fails unless every report is a
subset of `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms P2qGenus3.bezout_identity
#print axioms P2qGenus3.F_no_repeated_root
#print axioms P2qGenus3.points_on_curve
#print axioms P2qGenus3.two_not_rat_square
#print axioms P2qGenus3.mod16_table
#print axioms P2qGenus3.no_integer_point_mod16
#print axioms P2qGenus3.Cert.cert_points
#print axioms P2qGenus3.Cert.pointCheck_sound
#print axioms P2qGenus3.integer_points_small
#print axioms P2qGenus3.twoF_sub_sq92
#print axioms P2qGenus3.no_point_with_divisible_y
#print axioms P2qJumps.r2st_reduction
#print axioms P2qGenus3.r2st_gives_point
#print axioms P2qGenus3.Fh_cast
#print axioms P2qGenus3.rat_eq_int_of_sq_eq_int
#print axioms P2qGenus3.rational_point_lift
#print axioms P2qGenus3.mod4_table
#print axioms P2qGenus3.den_odd_of_lift
#print axioms P2qGenus3.den_prime_of_lift
#print axioms P2qGenus3.rational_point_den_prime
#print axioms P2qGenus3.Cert.ratCheck_sound
#print axioms P2qGenus3.Cert.cert_rat_0
#print axioms P2qGenus3.Cert.cert_rat_1
#print axioms P2qGenus3.Cert.cert_rat_2
#print axioms P2qGenus3.Cert.cert_rat_3
#print axioms P2qGenus3.Cert.cert_rat_4
#print axioms P2qGenus3.Cert.cert_rat_5
#print axioms P2qGenus3.Cert.cert_rat
#print axioms P2qGenus3.rational_points_bounded
#print axioms P2qGenus3.r2st_empty_via_curve
#print axioms P2qGenus3.integral_of_rational
