import Connect4.Tactic

namespace Connect4

theorem board_9x3 : Draw 9 3 := by
  connect4 "../strategies/9x3-first-draws.txt" "../strategies/9x3-second-draws.txt"

end Connect4
