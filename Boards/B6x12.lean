import Connect4.Tactic

namespace Connect4

theorem board_6x12 : SecondWins 6 12 := by
  connect4 "../strategies/6x12-second-wins.txt"

end Connect4
