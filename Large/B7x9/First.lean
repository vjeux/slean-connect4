import Connect4.Tactic

namespace Connect4

theorem not_secondWins_7x9 : ¬SecondWins 7 9 := by
  connect4 "../../strategies/7x9-first-draws.txt"

end Connect4
