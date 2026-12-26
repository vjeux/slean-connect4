import Large.B7x11.First
import Large.B7x11.Part00
import Large.B7x11.Part01
import Large.B7x11.Part02
import Large.B7x11.Part03
import Large.B7x11.Part04
import Large.B7x11.Part05
import Large.B7x11.Part06
import Large.B7x11.Part07
import Large.B7x11.Part08
import Large.B7x11.Part09
import Large.B7x11.Part10
import Large.B7x11.Part11
import Large.B7x11.Part12
import Large.B7x11.Part13
import Large.B7x11.Part14
import Large.B7x11.Part15
import Large.B7x11.Part16
import Large.B7x11.Part17
import Large.B7x11.Part18
import Large.B7x11.Part19
import Large.B7x11.Part20
import Large.B7x11.Part21
import Large.B7x11.Part22
import Large.B7x11.Part23
import Large.B7x11.Part24
import Large.B7x11.Part25
import Large.B7x11.Part26
import Large.B7x11.Part27
import Large.B7x11.Part28
import Large.B7x11.Part29
import Large.B7x11.Part30
import Large.B7x11.Part31

namespace Connect4

theorem not_firstWins_7x11 : ¬FirstWins 7 11 := by connect4_from table_7x11

theorem board_7x11 : Draw 7 11 := draw_iff.2 ⟨not_firstWins_7x11, not_secondWins_7x11⟩

end Connect4
