import Boards

/-! `lake env lean Audit.lean` prints what the theorems rest on. All of them should say
`[propext, Classical.choice, Quot.sound]`, Lean's three standard axioms, and nothing else. -/

open Connect4

#print axioms exactly_one_outcome
#print axioms board_7x6
#print axioms board_6x4
#print axioms board_6x6
#print axioms board_6x7
#print axioms board_6x8
#print axioms board_8x4
#print axioms board_8x5
#print axioms board_9x4
#print axioms board_4x4
#print axioms board_5x5
#print axioms board_7x3
