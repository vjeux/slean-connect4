import Seven.Stack7_0.Part00
import Seven.Stack7_0.Part01
import Seven.Stack7_0.Part02
import Seven.Stack7_0.Part03
import Seven.Stack7_0.Part04
import Seven.Stack7_0.Part05
import Seven.Stack7_0.Part06
import Seven.Stack7_0.Part07
import Seven.Stack7_0.Part08
import Seven.Stack7_0.Part09
import Seven.Stack7_0.Part10
import Seven.Stack7_0.Part11
import Seven.Stack7_0.Part12
import Seven.Stack7_0.Part13
import Seven.Stack7_0.Part14
import Seven.Stack7_0.Part15
import Seven.Stack7_0.Part16
import Seven.Stack7_0.Part17
import Seven.Stack7_0.Part18
import Seven.Stack7_0.Part19
import Seven.Stack7_0.Part20
import Seven.Stack7_0.Part21
import Seven.Stack7_0.Part22
import Seven.Stack7_0.Part23
import Seven.Stack7_0.Part24
import Seven.Stack7_0.Part25
import Seven.Stack7_0.Part26
import Seven.Stack7_0.Part27
import Seven.Stack7_0.Part28
import Seven.Stack7_0.Part29
import Seven.Stack7_0.Part30
import Seven.Stack7_0.Part31

namespace Connect4

connect4_all stack_7_0

/-- **After 7 discs in the middle**, the second player goes to column 0 and the first player to column 4. -/
theorem leave_7_0 {h : Nat} (hh : 14 ≤ h) (he : h % 2 = 0) : ∃ d, ((stack .first 3 7).drop .second 0).Legal 7 h d ∧
    Holds 7 h true .first (((stack .first 3 7).drop .second 0).drop .first d) :=
  holds_low (k := 12) stack_7_0.start stack_7_0.all rfl (by decide) (by decide) (by decide) hh (by omega)

end Connect4
