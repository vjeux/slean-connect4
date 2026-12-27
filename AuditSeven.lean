import Seven

/-!
Run `lake env lean AuditSeven.lean` after `lake build Seven`. It prints which axioms the proof for seven columns and an even number of rows rests on: only the three
standard ones of Lean.
-/

open Connect4

#print axioms first_wins_7_even
#print axioms leaves_7
#print axioms Connect4.Seven.forces_of_winFor
#print axioms C4W7.Stage123Certs.won_side_ge11
#print axioms C4W7.Stage123Certs.won_full_ge14
