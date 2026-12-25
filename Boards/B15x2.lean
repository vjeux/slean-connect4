import Connect4.Tactic

namespace Connect4

theorem no_second_win_15x2 : ¬SecondWins 15 2 := by
  connect4 "../strategies/15x2-first-draws.txt"

end Connect4
