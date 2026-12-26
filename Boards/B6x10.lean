import Connect4.Tactic

namespace Connect4

theorem board_6x10 : SecondWins 6 10 := by
  connect4 "../strategies/6x10-second-wins.txt"

end Connect4
