import Connect4.Tactic
import Connect4.Low

namespace Connect4

theorem board_12x3 : Draw 12 3 :=
  draw_iff.2 ⟨not_firstWins_low (by decide) (by decide), by connect4 "../strategies/12x3-first-draws.txt"⟩

end Connect4
