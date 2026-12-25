import Connect4.Tactic

namespace Connect4

theorem no_second_win_16x2 : ¬SecondWins 16 2 := by
  connect4 "../strategies/16x2-first-draws.txt"

end Connect4
