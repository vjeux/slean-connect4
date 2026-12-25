import Connect4.Tactic

namespace Connect4

theorem board_8x6 : SecondWins 8 6 := by
  connect4 "../strategies/8x6-second-wins.txt"

end Connect4
