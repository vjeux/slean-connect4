import Connect4.Tactic

namespace Connect4

theorem no_second_win_12x2 : ¬SecondWins 12 2 := by
  connect4 "../strategies/12x2-first-draws.txt"

end Connect4
