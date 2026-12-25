import Connect4.Tactic

namespace Connect4

/-- **The board you can buy, seven columns and six rows: the first player wins.** -/
theorem board_7x6 : FirstWins 7 6 := by
  connect4 "../strategies/7x6-first-wins.txt"

end Connect4
