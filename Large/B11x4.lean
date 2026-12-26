import Large.B11x4.Part00
import Large.B11x4.Part01
import Large.B11x4.Part02
import Large.B11x4.Part03

namespace Connect4

theorem board_11x4 : SecondWins 11 4 := by connect4_from table_11x4

end Connect4
