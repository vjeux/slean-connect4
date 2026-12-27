import Seven.Stack7_2.Part00
import Seven.Stack7_2.Part01
import Seven.Stack7_2.Part02
import Seven.Stack7_2.Part03
import Seven.Stack7_2.Part04
import Seven.Stack7_2.Part05
import Seven.Stack7_2.Part06
import Seven.Stack7_2.Part07
import Seven.Stack7_2.Part08
import Seven.Stack7_2.Part09
import Seven.Stack7_2.Part10
import Seven.Stack7_2.Part11
import Seven.Stack7_2.Part12
import Seven.Stack7_2.Part13
import Seven.Stack7_2.Part14
import Seven.Stack7_2.Part15
import Seven.Stack7_2.Part16
import Seven.Stack7_2.Part17
import Seven.Stack7_2.Part18
import Seven.Stack7_2.Part19
import Seven.Stack7_2.Part20
import Seven.Stack7_2.Part21
import Seven.Stack7_2.Part22
import Seven.Stack7_2.Part23
import Seven.Stack7_2.Part24
import Seven.Stack7_2.Part25
import Seven.Stack7_2.Part26
import Seven.Stack7_2.Part27
import Seven.Stack7_2.Part28
import Seven.Stack7_2.Part29
import Seven.Stack7_2.Part30
import Seven.Stack7_2.Part31

namespace Connect4

connect4_all stack_7_2

/-- **After 7 discs in the middle**, the second player goes to column 2 and the first player to column 5. -/
theorem leave_7_2 {h : Nat} (hh : 14 ≤ h) (he : h % 2 = 0) : ∃ d, ((stack .first 3 7).drop .second 2).Legal 7 h d ∧
    Holds 7 h true .first (((stack .first 3 7).drop .second 2).drop .first d) :=
  holds_low (k := 12) stack_7_2.start stack_7_2.all rfl (by decide) (by decide) (by decide) hh (by omega)

end Connect4
