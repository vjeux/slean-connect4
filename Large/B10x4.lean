import Connect4.Tactic

namespace Connect4

theorem board_10x4 : SecondWins 10 4 := by
  connect4 "../strategies/10x4-second-wins.txt"

end Connect4
