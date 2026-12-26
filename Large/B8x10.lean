import Connect4.Tactic

namespace Connect4

theorem board_8x10 : SecondWins 8 10 := by
  connect4 "../strategies/8x10-second-wins.txt"

end Connect4
