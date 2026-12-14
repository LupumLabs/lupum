import Minerva.Verification.StationAbsorption.FiniteExecution

/- Exact named roots; this does not audit every declaration in mixed imports. -/

/-- info: 'minerva.metis.dot_set.station.StationDots.absorb_loop.body' depends on axioms: [propext] -/
#guard_msgs in
#print axioms minerva.metis.dot_set.station.StationDots.absorb_loop.body

/-- info: 'Station.remove_eq_eraseCounter' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Station.remove_eq_eraseCounter

/-- info: 'Station.absorb_body_normal_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Station.absorb_body_normal_cases
