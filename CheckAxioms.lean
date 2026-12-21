import LonelyRunner
/- Prints the axioms each main result depends on. A result proved without `sorry` lists only
   `propext`, `Classical.choice` and `Quot.sound` (the standard axioms of Lean + Mathlib). -/
#print axioms LonelyRunner.lonelyTime_one_sub
#print axioms LonelyRunner.lonelyTime_one_div_n
#print axioms LonelyRunner.even_speed_bound
#print axioms LonelyRunner.speed_two_bound
#print axioms LonelyRunner.multiple_of_inv_n
#print axioms LonelyRunner.gap_lemma
#print axioms LonelyRunner.extremal_odd
#print axioms LonelyRunner.extremal_even
#print axioms LonelyRunner.lower_bound_odd
#print axioms LonelyRunner.lower_bound_even
#print axioms LonelyRunner.Fodd_gt
#print axioms LonelyRunner.Feven_gt
#print axioms LonelyRunner.speed_two_below_Fodd
#print axioms LonelyRunner.speed_two_below_Feven
#print axioms LonelyRunner.replace2_odd
#print axioms LonelyRunner.replace2_even
