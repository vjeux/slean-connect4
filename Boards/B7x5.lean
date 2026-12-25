import Connect4.Tactic

namespace Connect4

theorem board_7x5 : Draw 7 5 := by
  connect4 "../strategies/7x5-first-draws.txt" "../strategies/7x5-second-draws.txt"

end Connect4
