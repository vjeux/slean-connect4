import Connect4.Tactic

namespace Connect4

theorem no_second_win_11x2 : ¬SecondWins 11 2 := by
  connect4 "../strategies/11x2-first-draws.txt"

end Connect4
