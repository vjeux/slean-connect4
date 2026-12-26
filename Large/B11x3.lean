import Connect4.Tactic
import Connect4.Low

namespace Connect4

theorem board_11x3 : Draw 11 3 :=
  draw_iff.2 ⟨by connect4 "../strategies/11x3-second-draws.txt", not_secondWins_low (by decide) (by decide)⟩

end Connect4
