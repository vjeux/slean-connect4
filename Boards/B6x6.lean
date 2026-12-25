import Connect4.Tactic

namespace Connect4

theorem board_6x6 : SecondWins 6 6 := by
  connect4 "../strategies/6x6-second-wins.txt"

end Connect4
