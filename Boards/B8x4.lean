import Connect4.Tactic

namespace Connect4

theorem board_8x4 : SecondWins 8 4 := by
  connect4 "../strategies/8x4-second-wins.txt"

end Connect4
