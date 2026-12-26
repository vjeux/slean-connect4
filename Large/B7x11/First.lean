import Connect4.Tactic

namespace Connect4

theorem not_secondWins_7x11 : ¬SecondWins 7 11 := by
  connect4 "../../strategies/7x11-first-draws.txt"

end Connect4
