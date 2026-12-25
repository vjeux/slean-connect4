import Connect4.Tactic

namespace Connect4

theorem no_second_win_14x2 : ¬SecondWins 14 2 := by
  connect4 "../strategies/14x2-first-draws.txt"

end Connect4
