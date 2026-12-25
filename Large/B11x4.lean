import Connect4.Tactic

namespace Connect4

theorem board_11x4 : SecondWins 11 4 := by
  connect4 "../strategies/11x4-second-wins.txt"

end Connect4
