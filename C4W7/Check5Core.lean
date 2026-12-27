import C4W7.PackTree

/-!
# Ultra-Fast Pure-Kernel `check5` DAG Verifier (`C4W7.Check5Core`) — v3 Streamed Witness Edition

Designed for maximum Lean 4.34.0-rc2 kernel throughput (zero `native_decide`, zero Mathlib):
1. **Zero `blackCells19` / `threeOfFourDir`**: Every poison cell `(c, py[c])`, double-threat
   column `(c1, c2)`, Plan-B threat `(m, y)`, and immediate Black win `d` is verified directly
   by a single `realFourLit (Nat.lor B (bit19 c r))` call.
2. **Single-`canLit` fast path**: Tests `canLit (WP ||| openP) (WV ||| openV) C == false` once
   (covering `WP/WV` AND all 7 `safeCol` checks simultaneously on >90% of states), falling back
   to per-column checks only when needed.
3. **Zero `PTree.get` for current node or payload**: `checkSubtree` walks `stateTree` (175-bit
   packed states) and `proofTree` (variable-bit proof stream per leaf) in lockstep, reserving
   `PTree.get175` exclusively for child lookups (`childIdx < i`).
4. **Zero multi-arm `match` on `Nat`**: Uses direct GMP-accelerated `Nat` primitives throughout.
-/

namespace C4W7.Check5Core

open C4W7.PackTree

/-! ## Section 1: Configuration & DAG Structures -/

structure C5Cfg where
  cap    : Nat
  fixedH : Bool

def C5Cfg.boardH (cfg : C5Cfg) : Nat := if cfg.fixedH then cfg.cap else 17
def C5Cfg.lowH (cfg : C5Cfg) : Nat := if cfg.fixedH then cfg.cap else Nat.add cfg.cap 2

def C5Cfg.valid (cfg : C5Cfg) : Bool :=
  Nat.ble 6 cfg.cap &&
  Nat.beq (Nat.land cfg.cap 1) 0 &&
  if cfg.fixedH then Nat.ble cfg.cap 16 else Nat.ble cfg.cap 12

structure C5Dag where
  cfg        : C5Cfg
  numNodes   : Nat
  chunkLog   : Nat
  stateDepth : Nat
  stateTree  : PTree

/-! ## Section 2: Bitwise Constants & Helpers (Zero Multi-Arm `match` on `Nat`) -/

def mask133 : Nat := nat_lit 0x1fffffffffffffffffffffffffffffffff
def mask42  : Nat := nat_lit 0x3ffffffffff
def mask19  : Nat := nat_lit 0x7ffff
def mask26  : Nat := nat_lit 0x3ffffff
def evenColMask : Nat := nat_lit 0x15555 -- bits 0, 2, 4, ..., 16
def oddColMask  : Nat := nat_lit 0x2AAAA -- bits 1, 3, 5, ..., 17

/-- Fast `boardMask19 H` computed via binary decision (zero 19-arm `Nat.casesOn`). -/
def boardMask19Fast (H : Nat) : Nat :=
  if Nat.beq H 17 then nat_lit 0x7fffcffff9ffff3fffe7fffcffff9ffff
  else if Nat.beq H 12 then nat_lit 0x3ffc07ff80fff01ffe03ffc07ff80fff
  else if Nat.beq H 10 then nat_lit 0xffc01ff803ff007fe00ffc01ff803ff
  else if Nat.beq H 8  then nat_lit 0x3fc007f800ff001fe003fc007f800ff
  else if Nat.beq H 6  then nat_lit 0xfc001f8003f0007e000fc001f8003f
  else if Nat.beq H 14 then nat_lit 0xfffc1fff83fff07ffe0fffc1fff83fff
  else if Nat.beq H 16 then nat_lit 0x3fffc7fff8ffff1fffe3fffc7fff8ffff
  else boardMask19 H

theorem boardMask19Fast_eq (H : Nat) : boardMask19Fast H = boardMask19 H := by
  unfold boardMask19Fast
  cases h17 : Nat.beq H 17
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases h12 : Nat.beq H 12
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h10 : Nat.beq H 10
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h8 : Nat.beq H 8
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases h6 : Nat.beq H 6
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases h14 : Nat.beq H 14
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases h16 : Nat.beq H 16
              · simp only [Bool.false_eq_true, ↓reduceIte]
              · rw [Nat.beq_eq] at h16; subst h16; decide
            · rw [Nat.beq_eq] at h14; subst h14; decide
          · rw [Nat.beq_eq] at h6; subst h6; decide
        · rw [Nat.beq_eq] at h8; subst h8; decide
      · rw [Nat.beq_eq] at h10; subst h10; decide
    · rw [Nat.beq_eq] at h12; subst h12; decide
  · rw [Nat.beq_eq] at h17; subst h17; decide

def rangeMask (lo hi : Nat) : Nat :=
  if Nat.ble hi lo then 0
  else Nat.sub (Nat.shiftLeft 1 hi) (Nat.shiftLeft 1 lo)

def colH (hf c : Nat) : Nat := Nat.land (Nat.shiftRight hf (Nat.mul 6 c)) 15
def colF (hf c : Nat) : Nat := Nat.land (Nat.shiftRight hf (Nat.add (Nat.mul 6 c) 4)) 3

def setColHF (hf c h f : Nat) : Nat :=
  let sh := Nat.mul 6 c
  let clr := Nat.shiftLeft 63 sh
  let kept := Nat.land hf (Nat.xor hf (Nat.land hf clr))
  Nat.lor kept (Nat.shiftLeft (Nat.lor h (Nat.shiftLeft f 4)) sh)

def packState175 (B hf : Nat) : Nat := Nat.lor B (Nat.shiftLeft hf 133)
def stateB (s175 : Nat) : Nat := Nat.land s175 mask133
def stateHF (s175 : Nat) : Nat := Nat.land (Nat.shiftRight s175 133) mask42

def mirrorB19 (B : Nat) : Nat :=
  let c0 := Nat.land B mask19
  let c1 := Nat.land (Nat.shiftRight B 19) mask19
  let c2 := Nat.land (Nat.shiftRight B 38) mask19
  let c3 := Nat.land (Nat.shiftRight B 57) mask19
  let c4 := Nat.land (Nat.shiftRight B 76) mask19
  let c5 := Nat.land (Nat.shiftRight B 95) mask19
  let c6 := Nat.land (Nat.shiftRight B 114) mask19
  Nat.lor (Nat.lor (Nat.lor c6 (Nat.shiftLeft c5 19))
                   (Nat.lor (Nat.shiftLeft c4 38) (Nat.shiftLeft c3 57)))
          (Nat.lor (Nat.lor (Nat.shiftLeft c2 76) (Nat.shiftLeft c1 95))
                   (Nat.shiftLeft c0 114))

def mirrorHF (hf : Nat) : Nat :=
  let c0 := Nat.land hf 63
  let c1 := Nat.land (Nat.shiftRight hf 6) 63
  let c2 := Nat.land (Nat.shiftRight hf 12) 63
  let c3 := Nat.land (Nat.shiftRight hf 18) 63
  let c4 := Nat.land (Nat.shiftRight hf 24) 63
  let c5 := Nat.land (Nat.shiftRight hf 30) 63
  let c6 := Nat.land (Nat.shiftRight hf 36) 63
  Nat.lor (Nat.lor (Nat.lor c6 (Nat.shiftLeft c5 6))
                   (Nat.lor (Nat.shiftLeft c4 12) (Nat.shiftLeft c3 18)))
          (Nat.lor (Nat.lor (Nat.shiftLeft c2 24) (Nat.shiftLeft c1 30))
                   (Nat.shiftLeft c0 36))

def mirrorState175 (s175 : Nat) : Nat :=
  packState175 (mirrorB19 (stateB s175)) (mirrorHF (stateHF s175))

def isOddN (x : Nat) : Bool := Nat.beq (Nat.land x 1) 1
def isLive5 (f : Nat) : Bool := Nat.beq f 0 || Nat.beq f 3
def isSealed5 (cap h f : Nat) : Bool := !(Nat.beq f 0) || Nat.ble cap h

def colValid5 (cfg : C5Cfg) (h f : Nat) : Bool :=
  if cfg.fixedH && Nat.beq f 1 then
    Nat.beq h cfg.cap
  else
    let maxH := if cfg.fixedH then cfg.cap else Nat.add cfg.cap 1
    Nat.ble h maxH &&
    if Nat.beq f 1 || Nat.beq f 2 then isOddN h else true

/-- Verify an explicit poison row witness `py` (`0` = no poison; `py > 0` = Black 4-in-a-row at
    `(c, py)` with `h < py < lowH`, `(py - h)` odd, column live). -/
def poisonValid (cfg : C5Cfg) (B c h f py : Nat) : Bool :=
  if Nat.beq py 0 then true
  else
    isLive5 f &&
    Nat.ble (Nat.add h 1) py &&
    Nat.ble (Nat.add py 1) cfg.lowH &&
    !(Nat.beq (Nat.land py 1) (Nat.land h 1)) &&
    realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) py)))

/-- Bit-mask (shifted to column `c`) of rows White may own above `h` in column `c`,
    given verified poison row `py` (`0` = none). -/
def ownCol19Y (cfg : C5Cfg) (c h f py : Nat) : Nat :=
  let boardH := cfg.boardH
  let colMask :=
    if Nat.beq f 2 then
      rangeMask h (if cfg.fixedH then Nat.sub cfg.cap 1 else 17)
    else if cfg.fixedH && Nat.beq f 1 then
      0
    else
      let lim := if Nat.beq py 0 then boardH else if Nat.ble boardH py then boardH else py
      let par := if isOddN h then oddColMask else evenColMask
      let p0 := Nat.land par (rangeMask h lim)
      if cfg.fixedH && isLive5 f && isOddN h then
        Nat.land p0 (Nat.sub (Nat.shiftLeft 1 (Nat.sub cfg.cap 1)) 1)
      else p0
  Nat.shiftLeft colMask (Nat.mul 19 c)

def flipOwnCol19 (cfg : C5Cfg) (c h : Nat) : Nat :=
  let top := if cfg.fixedH then Nat.sub cfg.cap 1 else 17
  Nat.shiftLeft (rangeMask h top) (Nat.mul 19 c)

def nextCellCol19 (boardH c h : Nat) : Nat :=
  if Nat.ble boardH h then 0 else Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) h)

/-! ## Section 3: `tempo` and `plan` Leaf Verifiers -/

def tempoGetU (U0 U1 U2 U3 U4 U5 U6 f : Nat) : Nat :=
  if Nat.ble f 3 then
    if Nat.ble f 1 then (if Nat.beq f 0 then U0 else U1)
    else (if Nat.beq f 2 then U2 else U3)
  else
    if Nat.beq f 4 then U4 else if Nat.beq f 5 then U5 else U6

def tempoTryF (U0 U1 U2 U3 U4 U5 U6 C : Nat)
    (recCall : Nat → Nat → Nat → Nat → Bool) (rest bo P V : Nat) : Nat → Bool
  | 0 => false
  | f + 1 =>
      let bitF := Nat.shiftLeft 1 f
      let okHere :=
        if !(Nat.beq (Nat.land (Nat.lor rest bo) bitF) 0) then
          let Q := Nat.lor P (tempoGetU U0 U1 U2 U3 U4 U5 U6 f)
          !(flatLit Q C) &&
          recCall
            (Nat.sub rest (Nat.land rest bitF))
            (Nat.sub bo (Nat.land bo bitF)) Q V
        else false
      okHere || tempoTryF U0 U1 U2 U3 U4 U5 U6 C recCall rest bo P V f

def tempoCheckW (cfg : C5Cfg) (hf U0 U1 U2 U3 U4 U5 U6 C : Nat)
    (recCall : Nat → Nat → Nat → Nat → Bool) (both bo P0 V0 : Nat) : Nat → Bool
  | 0 => true
  | w + 1 =>
      let bitW := Nat.shiftLeft 1 w
      if !(Nat.beq (Nat.land both bitW) 0) then
        let rest := Nat.sub both bitW
        let hw := colH hf w
        let isOdd := isOddN hw
        let P :=
          if cfg.fixedH && isOdd then
            Nat.lor P0 (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 w) (Nat.sub cfg.cap 1)))
          else P0
        let V :=
          if cfg.fixedH && isOdd && Nat.beq hw (Nat.sub cfg.cap 1) then
            Nat.lor V0 (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 w) (Nat.sub cfg.cap 1)))
          else V0
        if canLit P V C then false
        else tempoTryF U0 U1 U2 U3 U4 U5 U6 C recCall rest bo P V 7 &&
             tempoCheckW cfg hf U0 U1 U2 U3 U4 U5 U6 C recCall both bo P0 V0 w
      else tempoCheckW cfg hf U0 U1 U2 U3 U4 U5 U6 C recCall both bo P0 V0 w

def tempoCheck (cfg : C5Cfg) (hf U0 U1 U2 U3 U4 U5 U6 C : Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | 0, both, _, _, _ => Nat.beq both 0
  | fuel + 1, both, bo, P0, V0 =>
      if Nat.beq both 0 then true
      else tempoCheckW cfg hf U0 U1 U2 U3 U4 U5 U6 C
        (tempoCheck cfg hf U0 U1 U2 U3 U4 U5 U6 C fuel) both bo P0 V0 7

def checkPlan5 (cfg : C5Cfg) (B W hf C : Nat)
    (h0 h1 h2 h3 h4 h5 h6 f0 f1 f2 f3 f4 f5 f6 : Nat)
    (py0 py1 py2 py3 py4 py5 py6 : Nat)
    (ow0 ow1 ow2 ow3 ow4 ow5 ow6 : Nat) (planBits : Nat) : Bool :=
  let mode := Nat.land planBits 1
  let m := Nat.land (Nat.shiftRight planBits 1) 7
  let y := Nat.land (Nat.shiftRight planBits 4) 15
  if Nat.ble 7 m then false
  else
    let boardH := cfg.boardH
    let U0 := flipOwnCol19 cfg 0 h0; let U1 := flipOwnCol19 cfg 1 h1
    let U2 := flipOwnCol19 cfg 2 h2; let U3 := flipOwnCol19 cfg 3 h3
    let U4 := flipOwnCol19 cfg 4 h4; let U5 := flipOwnCol19 cfg 5 h5
    let U6 := flipOwnCol19 cfg 6 h6
    let mkOdd (c h f : Nat) : Nat := if isLive5 f && isOddN h then Nat.shiftLeft 1 c else 0
    let mkFrz (c h f py : Nat) : Nat :=
      if isLive5 f && isOddN h && !(Nat.beq py 0) then Nat.shiftLeft 1 c else 0
    let odd := Nat.add (Nat.add (Nat.add (mkOdd 0 h0 f0) (mkOdd 1 h1 f1))
                                (Nat.add (mkOdd 2 h2 f2) (mkOdd 3 h3 f3)))
                       (Nat.add (Nat.add (mkOdd 4 h4 f4) (mkOdd 5 h5 f5)) (mkOdd 6 h6 f6))
    let frz := Nat.add (Nat.add (Nat.add (mkFrz 0 h0 f0 py0) (mkFrz 1 h1 f1 py1))
                                (Nat.add (mkFrz 2 h2 f2 py2) (mkFrz 3 h3 f3 py3)))
                       (Nat.add (Nat.add (mkFrz 4 h4 f4 py4) (mkFrz 5 h5 f5 py5)) (mkFrz 6 h6 f6 py6))
    let bothBase := Nat.sub odd frz
    if Nat.beq mode 0 then
      let bitM := Nat.shiftLeft 1 m
      if Nat.beq (Nat.land frz bitM) 0 then false
      else
        let P := Nat.lor W (Nat.lor (Nat.lor (Nat.lor ow0 ow1) (Nat.lor ow2 ow3))
                                    (Nat.lor (Nat.lor ow4 ow5) ow6))
        let V := Nat.lor W (Nat.lor (Nat.lor (Nat.lor (Nat.land ow0 (nextCellCol19 boardH 0 h0))
                                                     (Nat.land ow1 (nextCellCol19 boardH 1 h1)))
                                            (Nat.lor (Nat.land ow2 (nextCellCol19 boardH 2 h2))
                                                     (Nat.land ow3 (nextCellCol19 boardH 3 h3))))
                                    (Nat.lor (Nat.lor (Nat.land ow4 (nextCellCol19 boardH 4 h4))
                                                      (Nat.land ow5 (nextCellCol19 boardH 5 h5)))
                                             (Nat.land ow6 (nextCellCol19 boardH 6 h6))))
        !(canLit P V C) &&
        tempoCheck cfg hf U0 U1 U2 U3 U4 U5 U6 C 4 bothBase (Nat.sub frz bitM) P V
    else
      let hm := colH hf m
      let fm := colF hf m
      if !(Nat.beq fm 0) || Nat.ble cfg.cap hm || isOddN hm ||
         Nat.ble y (Nat.add hm 1) || Nat.ble cfg.lowH y || isOddN y ||
         !(realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 m) y)))) then false
      else
        let shM := Nat.mul 19 m
        let mineCol := Nat.lor (Nat.land evenColMask (rangeMask hm (Nat.sub y 1)))
                               (Nat.shiftLeft 1 (Nat.sub y 1))
        let mine := Nat.shiftLeft mineCol shM
        let Um := Nat.shiftLeft (rangeMask hm y) shM
        let pickOw (c ow : Nat) : Nat := if Nat.beq c m then 0 else ow
        let pickV (c ow h : Nat) : Nat := if Nat.beq c m then 0 else Nat.land ow (nextCellCol19 boardH c h)
        let Q := Nat.lor (Nat.lor W mine)
                   (Nat.lor (Nat.lor (Nat.lor (pickOw 0 ow0) (pickOw 1 ow1))
                                     (Nat.lor (pickOw 2 ow2) (pickOw 3 ow3)))
                            (Nat.lor (Nat.lor (pickOw 4 ow4) (pickOw 5 ow5)) (pickOw 6 ow6)))
        let vM := Nat.land mine (Nat.lor (Nat.shiftLeft 1 (Nat.add shM hm))
                                         (Nat.shiftLeft 1 (Nat.add shM (Nat.add hm 1))))
        let VV := Nat.lor (Nat.lor W vM)
                    (Nat.lor (Nat.lor (Nat.lor (pickV 0 ow0 h0) (pickV 1 ow1 h1))
                                      (Nat.lor (pickV 2 ow2 h2) (pickV 3 ow3 h3)))
                             (Nat.lor (Nat.lor (pickV 4 ow4 h4) (pickV 5 ow5 h5)) (pickV 6 ow6 h6)))
        let bitYm1 := Nat.shiftLeft 1 (Nat.add shM (Nat.sub y 1))
        let C2 := Nat.sub C (Nat.land C bitYm1)
        if canLit Q VV C2 then false
        else
          let U0' := if Nat.beq m 0 then Um else U0
          let U1' := if Nat.beq m 1 then Um else U1
          let U2' := if Nat.beq m 2 then Um else U2
          let U3' := if Nat.beq m 3 then Um else U3
          let U4' := if Nat.beq m 4 then Um else U4
          let U5' := if Nat.beq m 5 then Um else U5
          let U6' := if Nat.beq m 6 then Um else U6
          tempoCheck cfg hf U0' U1' U2' U3' U4' U5' U6' C2 4
            (Nat.lor bothBase (Nat.shiftLeft 1 m)) frz Q VV

/-! ## Section 4: Streamed Node Transition & Step Verifier -/

def applySealMask (hf m : Nat) : Option Nat :=
  if Nat.beq m 0 then some hf
  else
    let rec go (c cur rem : Nat) : Option Nat :=
      match c with
      | 0 => some cur
      | c' + 1 =>
          if Nat.beq (Nat.land rem 1) 1 then
            let idx := Nat.sub 6 c'
            if Nat.beq (colF cur idx) 0 then
              go c' (setColHF cur idx (colH cur idx) 3) (Nat.shiftRight rem 1)
            else none
          else go c' cur (Nat.shiftRight rem 1)
    go 7 hf m

/-- Process column `c` for an internal node, advancing proof stream `ps` iff column `c` has
    a legal action not skipped by symmetry. Returns `some (hadAct, ps')` on success, `none` on failure. -/
def stepActionCol (dag : C5Dag) (i B hf : Nat) (sym : Bool) (c h f py ps : Nat) :
    Option (Bool × Nat) :=
  let cfg := dag.cfg
  let openAct := !(isSealed5 cfg.cap h f)
  let closeAct :=
    !openAct && isLive5 f && isOddN h &&
    Nat.beq py 0 && !(cfg.fixedH && Nat.ble cfg.cap h)
  if !openAct && !closeAct then
    some (false, ps)
  else if sym && Nat.ble 4 c then
    some (true, ps)
  else
    let tB :=
      if openAct then B
      else if cfg.fixedH then
        Nat.lor B (Nat.shiftLeft (Nat.land evenColMask (rangeMask h cfg.cap)) (Nat.mul 19 c))
      else B
    let tHF :=
      if openAct then setColHF hf c (Nat.add h 1) f
      else if cfg.fixedH then setColHF hf c cfg.cap 1
      else setColHF hf c h 1
    let fresh :=
      if openAct && !cfg.fixedH && Nat.beq (Nat.add h 1) cfg.cap then c else 7
    let r := Nat.land ps 15
    let ps1 := Nat.shiftRight ps 4
    let isOpenT (d : Nat) : Bool :=
      let hd := colH tHF d
      Nat.beq (colF tHF d) 0 && (Nat.ble (Nat.add hd 1) cfg.cap || Nat.beq d fresh)
    if Nat.beq r 15 then
      let d := Nat.land ps1 7
      let hd := colH tHF d
      if Nat.ble (Nat.add d 1) 7 && isOpenT d && Nat.ble (Nat.add hd 1) cfg.lowH &&
         realFourLit (Nat.lor tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) hd))) then
        some (true, Nat.shiftRight ps1 3)
      else none
    else if Nat.ble 14 r then
      none
    else
      let sealM := Nat.land ps1 127
      let mir := Nat.beq (Nat.land (Nat.shiftRight ps1 7) 1) 1
      let childIdx := Nat.land (Nat.shiftRight ps1 8) mask26
      let ps2 := Nat.shiftRight ps1 34
      let replyRes : Option (Nat × Nat) :=
        if Nat.ble (Nat.add r 1) 7 then
          if isOpenT r then
            let hr := colH tHF r
            some (Nat.lor tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 r) hr)),
                  setColHF tHF r (Nat.add hr 1) 0)
          else none
        else
          let d := Nat.sub r 7
          let hd := colH tHF d
          let fd := colF tHF d
          if !isOpenT d && isLive5 fd && isOddN hd && isSealed5 cfg.cap hd fd &&
             !(cfg.fixedH && Nat.ble cfg.cap hd) then
            some (tB, setColHF tHF d hd 2)
          else none
      match replyRes with
      | none => none
      | some (rB, rHF) =>
          match applySealMask rHF sealM with
          | none => none
          | some sHF =>
              let exp175 := packState175 rB sHF
              let expMatch := if mir then mirrorState175 exp175 else exp175
              let got175 := PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree childIdx
              if Nat.ble (Nat.add childIdx 1) i && Nat.beq got175 expMatch then
                some (true, ps2)
              else none

/-- Verify ONE state `(i, s175)` against proof stream `ps`; returns `some ps'` on success. -/
def check5Step (dag : C5Dag) (i s175 ps : Nat) : Option Nat :=
  let cfg := dag.cfg
  let boardH := cfg.boardH
  let B := Nat.land s175 mask133
  let hf := Nat.land (Nat.shiftRight s175 133) mask42
  let h0 := Nat.land hf 15; let f0 := Nat.land (Nat.shiftRight hf 4) 3
  let h1 := Nat.land (Nat.shiftRight hf 6) 15; let f1 := Nat.land (Nat.shiftRight hf 10) 3
  let h2 := Nat.land (Nat.shiftRight hf 12) 15; let f2 := Nat.land (Nat.shiftRight hf 16) 3
  let h3 := Nat.land (Nat.shiftRight hf 18) 15; let f3 := Nat.land (Nat.shiftRight hf 22) 3
  let h4 := Nat.land (Nat.shiftRight hf 24) 15; let f4 := Nat.land (Nat.shiftRight hf 28) 3
  let h5 := Nat.land (Nat.shiftRight hf 30) 15; let f5 := Nat.land (Nat.shiftRight hf 34) 3
  let h6 := Nat.land (Nat.shiftRight hf 36) 15; let f6 := Nat.land (Nat.shiftRight hf 40) 3
  let occ :=
    Nat.lor (Nat.lor (Nat.lor (Nat.sub (Nat.shiftLeft 1 h0) 1)
                              (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 h1) 1) 19))
                     (Nat.lor (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 h2) 1) 38)
                              (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 h3) 1) 57)))
            (Nat.lor (Nat.lor (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 h4) 1) 76)
                              (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 h5) 1) 95))
                     (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 h6) 1) 114))
  if !(Nat.beq (Nat.land B occ) B &&
       colValid5 cfg h0 f0 && colValid5 cfg h1 f1 && colValid5 cfg h2 f2 &&
       colValid5 cfg h3 f3 && colValid5 cfg h4 f4 && colValid5 cfg h5 f5 &&
       colValid5 cfg h6 f6) then none
  else if realFourLit B then none
  else
    let W := Nat.xor occ B
    let tag := Nat.land ps 3
    let symBit := Nat.beq (Nat.land (Nat.shiftRight ps 2) 1) 1
    let hasPy := Nat.beq (Nat.land (Nat.shiftRight ps 3) 1) 1
    let psA := Nat.shiftRight ps 4
    let py0 := if hasPy then Nat.land psA 15 else 0
    let py1 := if hasPy then Nat.land (Nat.shiftRight psA 4) 15 else 0
    let py2 := if hasPy then Nat.land (Nat.shiftRight psA 8) 15 else 0
    let py3 := if hasPy then Nat.land (Nat.shiftRight psA 12) 15 else 0
    let py4 := if hasPy then Nat.land (Nat.shiftRight psA 16) 15 else 0
    let py5 := if hasPy then Nat.land (Nat.shiftRight psA 20) 15 else 0
    let py6 := if hasPy then Nat.land (Nat.shiftRight psA 24) 15 else 0
    let psB := if hasPy then Nat.shiftRight psA 28 else psA
    if hasPy && !(poisonValid cfg B 0 h0 f0 py0 && poisonValid cfg B 1 h1 f1 py1 &&
                  poisonValid cfg B 2 h2 f2 py2 && poisonValid cfg B 3 h3 f3 py3 &&
                  poisonValid cfg B 4 h4 f4 py4 && poisonValid cfg B 5 h5 f5 py5 &&
                  poisonValid cfg B 6 h6 f6 py6) then none
    else
      let bmBoard := boardMask19Fast boardH
      let covAbove :=
        Nat.lor (Nat.lor (Nat.lor (rangeMask (Nat.add h0 1) boardH)
                                  (Nat.shiftLeft (rangeMask (Nat.add h1 1) boardH) 19))
                         (Nat.lor (Nat.shiftLeft (rangeMask (Nat.add h2 1) boardH) 38)
                                  (Nat.shiftLeft (rangeMask (Nat.add h3 1) boardH) 57)))
                (Nat.lor (Nat.lor (Nat.shiftLeft (rangeMask (Nat.add h4 1) boardH) 76)
                                  (Nat.shiftLeft (rangeMask (Nat.add h5 1) boardH) 95))
                         (Nat.shiftLeft (rangeMask (Nat.add h6 1) boardH) 114))
      let C := Nat.lor (Nat.land (Nat.shiftLeft B 1) bmBoard) covAbove
      let isPlan := Nat.beq tag 1
      if isPlan then
        let ow0 := ownCol19Y cfg 0 h0 f0 py0; let ow1 := ownCol19Y cfg 1 h1 f1 py1
        let ow2 := ownCol19Y cfg 2 h2 f2 py2; let ow3 := ownCol19Y cfg 3 h3 f3 py3
        let ow4 := ownCol19Y cfg 4 h4 f4 py4; let ow5 := ownCol19Y cfg 5 h5 f5 py5
        let ow6 := ownCol19Y cfg 6 h6 f6 py6
        let planBits := Nat.land psB 255
        if checkPlan5 cfg B W hf C h0 h1 h2 h3 h4 h5 h6 f0 f1 f2 f3 f4 f5 f6
             py0 py1 py2 py3 py4 py5 py6 ow0 ow1 ow2 ow3 ow4 ow5 ow6 planBits then
          some (Nat.shiftRight psB 8)
        else none
      else
      let s0 := isSealed5 cfg.cap h0 f0; let s1 := isSealed5 cfg.cap h1 f1
      let s2 := isSealed5 cfg.cap h2 f2; let s3 := isSealed5 cfg.cap h3 f3
      let s4 := isSealed5 cfg.cap h4 f4; let s5 := isSealed5 cfg.cap h5 f5
      let s6 := isSealed5 cfg.cap h6 f6
      let swp0 := if s0 then ownCol19Y cfg 0 h0 f0 py0 else 0
      let swp1 := if s1 then ownCol19Y cfg 1 h1 f1 py1 else 0
      let swp2 := if s2 then ownCol19Y cfg 2 h2 f2 py2 else 0
      let swp3 := if s3 then ownCol19Y cfg 3 h3 f3 py3 else 0
      let swp4 := if s4 then ownCol19Y cfg 4 h4 f4 py4 else 0
      let swp5 := if s5 then ownCol19Y cfg 5 h5 f5 py5 else 0
      let swp6 := if s6 then ownCol19Y cfg 6 h6 f6 py6 else 0
      let WP := Nat.lor W
        (Nat.lor (Nat.lor (Nat.lor swp0 swp1) (Nat.lor swp2 swp3))
                 (Nat.lor (Nat.lor swp4 swp5) swp6))
      let swv (se : Bool) (ow c h : Nat) : Nat :=
        if se then Nat.land ow (nextCellCol19 boardH c h) else 0
      let WV := Nat.lor W
        (Nat.lor (Nat.lor (Nat.lor (swv s0 swp0 0 h0) (swv s1 swp1 1 h1))
                          (Nat.lor (swv s2 swp2 2 h2) (swv s3 swp3 3 h3)))
                 (Nat.lor (Nat.lor (swv s4 swp4 4 h4) (swv s5 swp5 5 h5)) (swv s6 swp6 6 h6)))
      -- Fast single-canLit check for WP/WV + all 7 safeCol checks at once!
      let top := Nat.sub cfg.cap 1
      let colExtraP (se : Bool) (c h f py : Nat) : Nat :=
        if !se then Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) h)
        else if cfg.fixedH && isLive5 f && isOddN h && Nat.ble (Nat.add h 1) cfg.cap && Nat.beq py 0 then
          Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) top)
        else 0
      let colExtraV (se : Bool) (c h f py : Nat) : Nat :=
        if !se then Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) h)
        else if cfg.fixedH && isLive5 f && isOddN h && Nat.beq h top && Nat.beq py 0 then
          Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) top)
        else 0
      let exP := Nat.lor (Nat.lor (Nat.lor (colExtraP s0 0 h0 f0 py0) (colExtraP s1 1 h1 f1 py1))
                                  (Nat.lor (colExtraP s2 2 h2 f2 py2) (colExtraP s3 3 h3 f3 py3)))
                         (Nat.lor (Nat.lor (colExtraP s4 4 h4 f4 py4) (colExtraP s5 5 h5 f5 py5))
                                  (colExtraP s6 6 h6 f6 py6))
      let exV := Nat.lor (Nat.lor (Nat.lor (colExtraV s0 0 h0 f0 py0) (colExtraV s1 1 h1 f1 py1))
                                  (Nat.lor (colExtraV s2 2 h2 f2 py2) (colExtraV s3 3 h3 f3 py3)))
                         (Nat.lor (Nat.lor (colExtraV s4 4 h4 f4 py4) (colExtraV s5 5 h5 f5 py5))
                                  (colExtraV s6 6 h6 f6 py6))
      let safeAll :=
        if !(canLit (Nat.lor WP exP) (Nat.lor WV exV) C) then true
        else if canLit WP WV C then false
        else
          let safe1 (se : Bool) (c h f py : Nat) : Bool :=
            let xp := colExtraP se c h f py
            if Nat.beq xp 0 then true
            else !(canLit (Nat.lor WP xp) (Nat.lor WV (colExtraV se c h f py)) C)
          safe1 s0 0 h0 f0 py0 && safe1 s1 1 h1 f1 py1 && safe1 s2 2 h2 f2 py2 &&
          safe1 s3 3 h3 f3 py3 && safe1 s4 4 h4 f4 py4 && safe1 s5 5 h5 f5 py5 &&
          safe1 s6 6 h6 f6 py6
      if !safeAll then none
      else if Nat.beq tag 0 then
        let c1 := Nat.land psB 7
        let c2 := Nat.land (Nat.shiftRight psB 3) 7
        let hc1 := colH hf c1; let fc1 := colF hf c1
        let hc2 := colH hf c2; let fc2 := colF hf c2
        if Nat.ble (Nat.add c1 1) 7 && Nat.ble (Nat.add c2 1) 7 && !(Nat.beq c1 c2) &&
           !(isSealed5 cfg.cap hc1 fc1) && !(isSealed5 cfg.cap hc2 fc2) &&
           realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c1) hc1))) &&
           realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c2) hc2))) then
          some (Nat.shiftRight psB 6)
        else none
      else if Nat.beq tag 2 then
        if symBit && !(Nat.beq s175 (mirrorState175 s175)) then none
        else
          match stepActionCol dag i B hf symBit 0 h0 f0 py0 psB with
          | none => none
          | some (a0, p1) =>
          match stepActionCol dag i B hf symBit 1 h1 f1 py1 p1 with
          | none => none
          | some (a1, p2) =>
          match stepActionCol dag i B hf symBit 2 h2 f2 py2 p2 with
          | none => none
          | some (a2, p3) =>
          match stepActionCol dag i B hf symBit 3 h3 f3 py3 p3 with
          | none => none
          | some (a3, p4) =>
          match stepActionCol dag i B hf symBit 4 h4 f4 py4 p4 with
          | none => none
          | some (a4, p5) =>
          match stepActionCol dag i B hf symBit 5 h5 f5 py5 p5 with
          | none => none
          | some (a5, p6) =>
          match stepActionCol dag i B hf symBit 6 h6 f6 py6 p6 with
          | none => none
          | some (a6, p7) =>
          if a0 || a1 || a2 || a3 || a4 || a5 || a6 then some p7 else none
      else none

/-! ## Section 5: Lockstep `stateTree` + `proofTree` Subtree Verifier -/

def checkLeafStream (dag : C5Dag) (i : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | rem + 1, sChunk, pStream =>
      if Nat.ble dag.numNodes i then true
      else
        match check5Step dag i (Nat.land sChunk mask175) pStream with
        | none => false
        | some pNext =>
            checkLeafStream dag (Nat.add i 1) rem (Nat.shiftRight sChunk 175) pNext

def checkSubtree (dag : C5Dag) : Nat → Nat → PTree → PTree → Bool
  | _, _, .empty, .empty => true
  | 0, leafIdx, .leaf sChunk, .leaf pStream =>
      checkLeafStream dag (Nat.shiftLeft leafIdx dag.chunkLog) (Nat.shiftLeft 1 dag.chunkLog) sChunk pStream
  | d + 1, pref, .node sl sr, .node pl pr =>
      checkSubtree dag d (Nat.mul 2 pref) sl pl &&
      checkSubtree dag d (Nat.add (Nat.mul 2 pref) 1) sr pr
  | _, _, _, _ => false

theorem checkSubtree_node {dag : C5Dag} {d pref : Nat} {sl sr pl pr : PTree}
    (hl : checkSubtree dag d (Nat.mul 2 pref) sl pl = true)
    (hr : checkSubtree dag d (Nat.add (Nat.mul 2 pref) 1) sr pr = true) :
    checkSubtree dag (d + 1) pref (.node sl sr) (.node pl pr) = true := by
  unfold checkSubtree; rw [hl, hr]; rfl

theorem checkSubtree_empty {dag : C5Dag} {d pref : Nat} :
    checkSubtree dag d pref .empty .empty = true := by
  cases d <;> rfl

def check5All (dag : C5Dag) (proofTree : PTree) : Bool :=
  dag.cfg.valid &&
  Nat.ble 1 dag.numNodes &&
  checkSubtree dag dag.stateDepth 0 dag.stateTree proofTree

end C4W7.Check5Core
