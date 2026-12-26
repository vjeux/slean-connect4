import Connect4.Tactic

namespace Connect4

theorem board_9x6 : SecondWins 9 6 := by
  connect4 "../strategies/9x6-second-wins.txt"

end Connect4
