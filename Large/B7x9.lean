import Large.B7x9.First
import Large.B7x9.Part00
import Large.B7x9.Part01
import Large.B7x9.Part02
import Large.B7x9.Part03
import Large.B7x9.Part04
import Large.B7x9.Part05
import Large.B7x9.Part06
import Large.B7x9.Part07
import Large.B7x9.Part08
import Large.B7x9.Part09
import Large.B7x9.Part10
import Large.B7x9.Part11
import Large.B7x9.Part12
import Large.B7x9.Part13
import Large.B7x9.Part14
import Large.B7x9.Part15
import Large.B7x9.Part16
import Large.B7x9.Part17
import Large.B7x9.Part18
import Large.B7x9.Part19
import Large.B7x9.Part20
import Large.B7x9.Part21
import Large.B7x9.Part22
import Large.B7x9.Part23
import Large.B7x9.Part24
import Large.B7x9.Part25
import Large.B7x9.Part26
import Large.B7x9.Part27
import Large.B7x9.Part28
import Large.B7x9.Part29
import Large.B7x9.Part30
import Large.B7x9.Part31
import Large.B7x9.Part32
import Large.B7x9.Part33
import Large.B7x9.Part34
import Large.B7x9.Part35
import Large.B7x9.Part36
import Large.B7x9.Part37
import Large.B7x9.Part38
import Large.B7x9.Part39
import Large.B7x9.Part40
import Large.B7x9.Part41
import Large.B7x9.Part42
import Large.B7x9.Part43
import Large.B7x9.Part44
import Large.B7x9.Part45
import Large.B7x9.Part46
import Large.B7x9.Part47

namespace Connect4

theorem not_firstWins_7x9 : ¬FirstWins 7 9 := by connect4_from table_7x9

theorem board_7x9 : Draw 7 9 := draw_iff.2 ⟨not_firstWins_7x9, not_secondWins_7x9⟩

end Connect4
