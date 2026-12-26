import Large.B10x5.Part00
import Large.B10x5.Part01
import Large.B10x5.Part02
import Large.B10x5.Part03
import Large.B10x5.Part04
import Large.B10x5.Part05
import Large.B10x5.Part06
import Large.B10x5.Part07

namespace Connect4

theorem board_10x5 : FirstWins 10 5 := by connect4_from table_10x5

end Connect4
