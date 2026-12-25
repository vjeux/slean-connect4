import Connect4.Tactic

namespace Connect4

theorem board_6x8 : SecondWins 6 8 := by
  connect4 "../strategies/6x8-second-wins.txt"

end Connect4
