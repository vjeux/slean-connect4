import Connect4.Tactic

namespace Connect4

theorem no_second_win_13x2 : ¬SecondWins 13 2 := by
  connect4 "../strategies/13x2-first-draws.txt"

end Connect4
