import Large.B8x8.Part00
import Large.B8x8.Part01
import Large.B8x8.Part02
import Large.B8x8.Part03
import Large.B8x8.Part04
import Large.B8x8.Part05
import Large.B8x8.Part06
import Large.B8x8.Part07

namespace Connect4

theorem board_8x8 : SecondWins 8 8 := by connect4_from table_8x8

end Connect4
