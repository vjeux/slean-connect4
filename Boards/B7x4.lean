import Connect4.Tactic

namespace Connect4

theorem board_7x4 : Draw 7 4 := by
  connect4 "../strategies/7x4-first-draws.txt" "../strategies/7x4-second-draws.txt"

end Connect4
