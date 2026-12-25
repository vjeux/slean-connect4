import Connect4.Tactic

namespace Connect4

theorem board_17x2 : SecondWins 17 2 := by
  connect4 "../strategies/17x2-second-wins.txt"

end Connect4
