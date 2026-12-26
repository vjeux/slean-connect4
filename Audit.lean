import Boards
import Connect4

/-! `lake env lean Audit.lean` prints what the theorems rest on. All of them should say
`[propext, Classical.choice, Quot.sound]`, Lean's three standard axioms, and nothing else. -/

open Connect4

#print axioms exactly_one_outcome
#print axioms draw_up_to_five_columns
#print axioms draw_one_row
#print axioms draw_two_rows
#print axioms second_wins_two_rows
#print axioms two_rows
#print axioms not_firstWins_two_rows
#print axioms Endless.draw_plane
#print axioms Endless.draw_halfPlane
#print axioms Endless.draw_tower
#print axioms not_firstWins_low
#print axioms not_secondWins_low
#print axioms not_firstWins_six_columns
#print axioms not_secondWins_odd
#print axioms secondWins_six_columns
#print axioms firstWins_six_columns
#print axioms six_columns
#print axioms board_6x1
#print axioms board_6x2
#print axioms board_6x3
#print axioms board_6x4
#print axioms board_6x5
#print axioms board_6x6
#print axioms board_6x7
#print axioms board_6x8
#print axioms board_6x9
#print axioms board_6x10
#print axioms board_6x11
#print axioms board_6x12
#print axioms board_7x1
#print axioms board_7x2
#print axioms board_7x3
#print axioms board_7x4
#print axioms board_7x5
#print axioms board_7x6
#print axioms board_8x1
#print axioms board_8x2
#print axioms board_8x3
#print axioms board_8x4
#print axioms board_8x5
#print axioms board_9x1
#print axioms board_9x2
#print axioms board_9x3
#print axioms board_9x4
#print axioms board_10x1
#print axioms board_10x2
#print axioms board_10x3
