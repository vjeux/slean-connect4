import Large.B8x11.Part00
import Large.B8x11.Part01
import Large.B8x11.Part02
import Large.B8x11.Part03
import Large.B8x11.Part04
import Large.B8x11.Part05
import Large.B8x11.Part06
import Large.B8x11.Part07

namespace Connect4

theorem board_8x11 : FirstWins 8 11 := by connect4_from table_8x11

end Connect4
