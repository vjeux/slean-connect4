import Connect4.Tactic

namespace Connect4

theorem board_6x5 : Draw 6 5 := by
  connect4 "../strategies/6x5-first-draws.txt" "../strategies/6x5-second-draws.txt"

end Connect4
