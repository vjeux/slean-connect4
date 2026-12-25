import Connect4.Tactic

namespace Connect4

theorem board_9x4 : SecondWins 9 4 := by
  connect4 "../strategies/9x4-second-wins.txt"

end Connect4
