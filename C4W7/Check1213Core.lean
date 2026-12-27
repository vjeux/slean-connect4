import C4W7.Check5Core
import C4W7.Check78Core

/-!
# Pure-Kernel `check12` & `check13` DAG Verifiers (`C4W7.Check1213Core`)

Implements Stage 2 (`check12`: `C4EB` / `C4ED`) and Stage 3 (`check13`: `C4EF`):
1. **`Check12` (`C4EB` / `C4ED`)**:
   - Repeatable block below (`R = 6`, rows `R..R+3`), unknown even height `H ≥ LOW = CAP + 2`
     above (`CAP = 14`, `LOW = 16`, `T = 18`).
   - 196-bit packed state encoding identical to `C4W7.Check78Core`.
   - Centre-pair reply code `30` (upstream `250`): computes `lowered196(s)` in pure bitwise `Nat`
     and verifies `O(1)` explicit witnesses `(idxA, mirA)` in THIS Stage-2 DAG (`idxA < numNodes`,
     sound by outer induction on `H - n`) AND `(tabB, idxB, mirB)` in Stage-1 `B` tables
     (`List StateTable196`) using seal-monotonic `covers196`.
2. **`Check13` (`C4EF`)**:
   - Exact `check5` (`cap = 12, fixedH = false, FILL = 12, LOW = 14, BOARD = 17`) in 175-bit
     packed state encoding.
   - Centre-pair reply code `14` (upstream `250`): computes `inBlockModel13(s) : Option Nat`
     (196-bit block-model state) in pure bitwise `Nat`, and verifies `O(1)` explicit witnesses
     `(tabA, idxA, mirA)` in Stage-2 `A` tables AND `(tabB, idxB, mirB)` in Stage-1 `B` tables
     via `covers196`.
-/

namespace C4W7.Check1213Core

open C4W7.PackTree C4W7.Check78Core
open C4W7.Check5Core (colH colF setColHF packState175 stateB stateHF mirrorState175
  isLive5 isSealed5 nextCellCol19 applySealMask boardMask19Fast mask42)

/-! ## Part I: Stage 2 — `Check12` (`C4EB` / `C4ED`) -/

structure C12Cfg where
  cap : Nat
  R   : Nat

def C12Cfg.low (cfg : C12Cfg) : Nat := Nat.add cfg.cap 2

def C12Cfg.valid (cfg : C12Cfg) : Bool :=
  Nat.beq (Nat.land cfg.cap 1) 0 &&
  Nat.ble cfg.cap 14 &&
  Nat.beq (Nat.land cfg.R 1) 0 &&
  Nat.ble 2 cfg.R &&
  Nat.ble (Nat.add cfg.R 5) cfg.cap

structure C12Dag where
  cfg        : C12Cfg
  numNodes   : Nat
  chunkLog   : Nat
  stateDepth : Nat
  stateTree  : PTree
  bTables    : List StateTable196

def C12Dag.toTable196 (dag : C12Dag) : StateTable196 :=
  { numNodes := dag.numNodes, chunkLog := dag.chunkLog,
    stateDepth := dag.stateDepth, stateTree := dag.stateTree }

def C12Cfg.asC78 (cfg : C12Cfg) : C78Cfg :=
  { T := 18, R := cfg.R, hasFreeInBlock := false }

def inBlock12 (R B c h f m : Nat) : Bool :=
  if !(Nat.beq f 0) then false
  else if Nat.beq h R then true
  else if Nat.beq h (Nat.add R 1) then !(Nat.beq m 0) || hasBit19 B c R
  else false

def answered12 (cfg : C12Cfg) (B c h f m : Nat) : Bool :=
  !(Nat.beq f 0) || Nat.ble cfg.cap h || inBlock12 cfg.R B c h f m

def colValid12 (cfg : C12Cfg) (B c h f m : Nat) : Bool :=
  let R := cfg.R
  Nat.ble h (Nat.add cfg.cap 1) &&
  Nat.ble m 1 &&
  (if !(Nat.beq m 0) then Nat.ble (Nat.add R 1) h else true) &&
  (if Nat.beq f 1 then Nat.ble cfg.cap h else true) &&
  (if Nat.beq f 2 then isOddN h else true) &&
  (if Nat.beq f 0 && Nat.ble (Nat.add R 2) h && Nat.ble h (Nat.add R 4) then false else true) &&
  (if Nat.beq f 0 && Nat.beq h (Nat.add R 1) then !(Nat.beq m 0) || hasBit19 B c R else true)

/-- Exact bitwise `lowered(s)` for `check12` centre pair (`R = 6, CAP = 14, T = 18`). -/
def loweredCol12 (cfg : C12Cfg) (B hfm c : Nat) : Option (Nat × Nat × Nat × Nat) :=
  let R := cfg.R
  let A := Nat.add R 4
  let h := colH9 hfm c
  let f := colF9 hfm c
  let m := colM9 hfm c
  let bc := Nat.land (Nat.shiftRight B (Nat.mul 19 c)) mask19
  if !(Nat.beq f 1) && Nat.ble h (Nat.add R 1) then
    some (bc, h, f, m)
  else if Nat.ble (Nat.add h 1) (Nat.add A 2) then
    none
  else
    let onBlack := Nat.ble (Nat.add R 1) h && (!(Nat.beq m 0) || Nat.beq (Nat.land (Nat.shiftRight bc R) 1) 1)
    let bA := Nat.land (Nat.shiftRight bc A) 1
    let bA1 := Nat.land (Nat.shiftRight bc (Nat.add A 1)) 1
    let patOk := if onBlack then Nat.beq bA 1 && Nat.beq bA1 0 else Nat.beq bA 0 && Nat.beq bA1 1
    if !patOk then none
    else
      let lowPart := Nat.land bc (Nat.sub (Nat.shiftLeft 1 A) 1)
      let h2 := Nat.sub h 2
      if Nat.beq f 1 then
        let h' := if Nat.ble cfg.cap h2 then h2 else cfg.cap
        let fromOld := Nat.land (Nat.shiftRight bc 2) (rangeMask A h2)
        let fromFill := Nat.land evenColMask (rangeMask h2 h')
        some (Nat.lor (Nat.lor lowPart fromOld) fromFill, h', 1, m)
      else
        let okA2 :=
          if onBlack then
            Nat.ble (Nat.add A 3) h && Nat.beq (Nat.land (Nat.shiftRight bc (Nat.add A 2)) 1) 1
          else true
        if !okA2 then none
        else
          let f' := if Nat.ble cfg.cap h && Nat.beq f 0 then 3 else f
          let stopH := if onBlack then Nat.add A 1 else A
          if Nat.beq h2 stopH then
            let h' := if onBlack then Nat.add R 1 else R
            let bc' := Nat.land bc (Nat.sub (Nat.shiftLeft 1 h') 1)
            some (bc', h', f', m)
          else
            let fromOld := Nat.land (Nat.shiftRight bc 2) (rangeMask A h2)
            some (Nat.lor lowPart fromOld, h2, f', m)

def lowered196 (cfg : C12Cfg) (B hfm : Nat) : Option Nat :=
  -- The centre itself must continue the pattern of the block (rows R, R+4, R+6 Black, row R+5 White);
  -- it does whenever the centre is untouched since the start.  113 = bits 0,4,5,6; 81 = bits 0,4,6.
  if !(Nat.beq (colF9 hfm 3) 0) || !(Nat.beq (colH9 hfm 3) (Nat.add cfg.R 7)) || !(Nat.beq (colM9 hfm 3) 0) ||
     !(Nat.beq (Nat.land (Nat.shiftRight B (Nat.add 57 cfg.R)) 113) 81) then none
  else
    match loweredCol12 cfg B hfm 0 with
    | none => none
    | some (b0, h0, f0, m0) =>
    match loweredCol12 cfg B hfm 1 with
    | none => none
    | some (b1, h1, f1, m1) =>
    match loweredCol12 cfg B hfm 2 with
    | none => none
    | some (b2, h2, f2, m2) =>
    match loweredCol12 cfg B hfm 4 with
    | none => none
    | some (b4, h4, f4, m4) =>
    match loweredCol12 cfg B hfm 5 with
    | none => none
    | some (b5, h5, f5, m5) =>
    match loweredCol12 cfg B hfm 6 with
    | none => none
    | some (b6, h6, f6, m6) =>
      let b3 := Nat.land (Nat.shiftRight B 57) mask19
      let h3 := colH9 hfm 3; let f3 := colF9 hfm 3; let m3 := colM9 hfm 3
      let newB :=
        Nat.lor (Nat.lor (Nat.lor b0 (Nat.shiftLeft b1 19))
                         (Nat.lor (Nat.shiftLeft b2 38) (Nat.shiftLeft b3 57)))
                (Nat.lor (Nat.lor (Nat.shiftLeft b4 76) (Nat.shiftLeft b5 95))
                         (Nat.shiftLeft b6 114))
      let pack9 (h f m : Nat) : Nat := Nat.lor h (Nat.lor (Nat.shiftLeft f 5) (Nat.shiftLeft m 7))
      let newHFM :=
        Nat.lor (Nat.lor (Nat.lor (pack9 h0 f0 m0) (Nat.shiftLeft (pack9 h1 f1 m1) 9))
                         (Nat.lor (Nat.shiftLeft (pack9 h2 f2 m2) 18) (Nat.shiftLeft (pack9 h3 f3 m3) 27)))
                (Nat.lor (Nat.lor (Nat.shiftLeft (pack9 h4 f4 m4) 36) (Nat.shiftLeft (pack9 h5 f5 m5) 45))
                         (Nat.shiftLeft (pack9 h6 f6 m6) 54))
      some (packState196 newB newHFM)

/-- Verify a single Black winning cell `(c, r)` in `check12` (`r < LOW = CAP + 2`, `T = 18`). -/
def verifyBlackCell12 (cfg : C12Cfg) (B hfm : Nat) (anyMix : Bool)
    (needNow : Bool) (c r ps : Nat) : Option (Nat × Nat) :=
  let R := cfg.R
  let h := colH9 hfm c
  let m := colM9 hfm c
  let inMixBlk := !(Nat.beq m 0) && Nat.ble R r && Nat.ble (Nat.add r 1) (Nat.add R 4)
  if Nat.ble cfg.low r || Nat.ble (Nat.add r 1) h || inMixBlk then none
  else
    let c78 := cfg.asC78
    let src := if needNow then Nat.land ps 3 else Nat.land ps 15
    let ps1 := if needNow then Nat.shiftRight ps 2 else Nat.shiftRight ps 4
    let p := Nat.add (Nat.mul 19 c) r
    if Nat.beq src 0 then
      if realFourLit (Nat.lor B (Nat.shiftLeft 1 p)) then some (0, ps1) else none
    else
      let dir := Nat.land ps1 3
      let off := Nat.land (Nat.shiftRight ps1 2) 3
      let ps2 := Nat.shiftRight ps1 4
      if Nat.beq src 1 then
        if Nat.ble (Nat.add r 1) (Nat.add R 4) &&
           checkAt3 (buildBLow c78 B hfm) p dir off then some (1, ps2)
        else none
      else if Nat.beq src 2 then
        let okRow := !needNow || Nat.ble (Nat.add r 1) R || Nat.ble (Nat.add R 4) r
        if anyMix && okRow &&
           checkAt3 (buildBUp c78 B 0 hfm) p dir off then some (2, ps2)
        else none
      else if !needNow && anyMix && Nat.ble 3 src && Nat.ble src 9 then
        let mc := Nat.sub src 3
        if Nat.beq (colM9 hfm mc) 1 && Nat.ble R r && Nat.ble (Nat.add r 1) (Nat.add R 4) &&
           checkAt3 (buildBMid c78 B hfm mc) p dir off then some (src, ps2)
        else none
      else none

def fastPoisonValid12 (cfg : C12Cfg) (B c h f m py : Nat) : Bool :=
  if Nat.beq py 0 then true
  else
    let R := cfg.R
    let inMixBlk := !(Nat.beq m 0) && Nat.ble R py && Nat.ble (Nat.add py 1) (Nat.add R 4)
    if !live78 18 h f || Nat.ble py h || Nat.ble cfg.low py ||
       Nat.beq (Nat.land py 1) (Nat.land h 1) || inMixBlk then false
    else
      let bit := Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) py)
      if Nat.ble (Nat.add py 1) (Nat.add R 4) then
        realFourLit (Nat.lor (Nat.land B (rowsMask19 0 (Nat.add R 4))) bit)
      else
        realFourLit (Nat.lor B bit)

def readExtPoisonCol12 (cfg : C12Cfg) (B hfm : Nat) (anyMix : Bool)
    (c h f m ps : Nat) : Option (Nat × Nat × Nat) :=
  let py := Nat.land ps 31
  let ps1 := Nat.shiftRight ps 5
  if Nat.beq py 0 then some (0, 0, ps1)
  else
    if !live78 18 h f || Nat.ble py h || Nat.ble cfg.low py ||
       Nat.beq (Nat.land py 1) (Nat.land h 1) then none
    else
      match verifyBlackCell12 cfg B hfm anyMix false c py ps1 with
      | none => none
      | some (src, ps2) =>
          let R4 := Nat.add cfg.R 4
          if Nat.ble R4 py then some (py, py, ps2)
          else if Nat.beq src 1 then some (py, py, ps2)
          else
            let pyL := Nat.land ps2 31
            let ps3 := Nat.shiftRight ps2 5
            if Nat.beq pyL 0 then some (py, 0, ps3)
            else
              let inMixBlk := !(Nat.beq m 0) && Nat.ble cfg.R pyL && Nat.ble (Nat.add pyL 1) R4
              if Nat.ble pyL h || Nat.ble R4 pyL ||
                 Nat.beq (Nat.land pyL 1) (Nat.land h 1) || inMixBlk then none
              else
                let srcL := Nat.land ps3 1
                let ps4 := Nat.shiftRight ps3 1
                let pL := Nat.add (Nat.mul 19 c) pyL
                if Nat.beq srcL 0 then
                  if realFourLit (Nat.lor (Nat.land B (rowsMask19 0 R4)) (Nat.shiftLeft 1 pL)) then
                    some (py, pyL, ps4)
                  else none
                else
                  let dirL := Nat.land ps4 3
                  let offL := Nat.land (Nat.shiftRight ps4 2) 3
                  if checkAt3 (buildBLow cfg.asC78 B hfm) pL dirL offL then
                    some (py, pyL, Nat.shiftRight ps4 4)
                  else none

def ownCol12 (R c h f m : Nat) (inBlk : Bool) (pyAll pyLow : Nat) (final : Bool) : Nat :=
  let R4 := Nat.add R 4
  let colMask :=
    if Nat.beq f 1 then Nat.land oddColMask (rangeMask h 18)
    else if Nat.beq f 2 then rangeMask h 18
    else
      let any := if Nat.beq pyAll 0 then 99 else pyAll
      let low := if Nat.ble R4 any then any else if Nat.beq pyLow 0 then 99 else pyLow
      let par := if isOddN h then oddColMask else evenColMask
      let p0 := Nat.land par (rangeMask h (minNat low R4))
      let p1 :=
        if Nat.ble R4 any && (final || !inBlk) then
          Nat.lor p0 (Nat.land par (rangeMask h (minNat any 18)))
        else p0
      if !(Nat.beq m 0) then Nat.lor p1 (rangeMask h R4) else p1
  Nat.shiftLeft colMask (Nat.mul 19 c)

def nextCell12 (R c h m : Nat) : Nat :=
  if Nat.ble 18 h || (!(Nat.beq m 0) && Nat.ble (Nat.add h 1) (Nat.add R 4)) then 0
  else Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) h)

def tempoTryF12 (c78 : C78Cfg) (U0 U1 U2 U3 U4 U5 U6 C Rw : Nat)
    (recCall : Nat → Nat → Nat → Nat → Nat → Bool) (rest bo P V E : Nat) : Nat → Bool
  | 0 => false
  | f + 1 =>
      let bitF := Nat.shiftLeft 1 f
      let okHere :=
        if !(Nat.beq (Nat.land (Nat.lor rest bo) bitF) 0) then
          forceN (Nat.lor P (tempoGetU U0 U1 U2 U3 U4 U5 U6 f)) fun Q =>
          forceN (tempoE78 Rw E f) fun E' =>
          !(flatLit Q C || canUpperExtra78 c78 Q E' C) &&
          recCall
            (Nat.sub rest (Nat.land rest bitF))
            (Nat.sub bo (Nat.land bo bitF)) Q V E'
        else false
      okHere || tempoTryF12 c78 U0 U1 U2 U3 U4 U5 U6 C Rw recCall rest bo P V E f

def tempoCheckW12 (c78 : C78Cfg) (U0 U1 U2 U3 U4 U5 U6 C Rw : Nat)
    (recCall : Nat → Nat → Nat → Nat → Nat → Bool) (both bo P0 V0 E : Nat) : Nat → Bool
  | 0 => true
  | w + 1 =>
      let bitW := Nat.shiftLeft 1 w
      if !(Nat.beq (Nat.land both bitW) 0) then
        let rest := Nat.sub both bitW
        if canLit P0 V0 C || canUpperExtra78 c78 P0 E C then false
        else tempoTryF12 c78 U0 U1 U2 U3 U4 U5 U6 C Rw recCall rest bo P0 V0 E 7 &&
             tempoCheckW12 c78 U0 U1 U2 U3 U4 U5 U6 C Rw recCall both bo P0 V0 E w
      else tempoCheckW12 c78 U0 U1 U2 U3 U4 U5 U6 C Rw recCall both bo P0 V0 E w

def tempoCheck12 (c78 : C78Cfg) (U0 U1 U2 U3 U4 U5 U6 C Rw : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, both, _, _, _, _ => Nat.beq both 0
  | fuel + 1, both, bo, P0, V0, E =>
      if Nat.beq both 0 then true
      else tempoCheckW12 c78 U0 U1 U2 U3 U4 U5 U6 C Rw
        (tempoCheck12 c78 U0 U1 U2 U3 U4 U5 U6 C Rw fuel) both bo P0 V0 E 7

def checkPlan12 (cfg : C12Cfg) (B W X hfm C : Nat) (anyMix : Bool)
    (h0 h1 h2 h3 h4 h5 h6 f0 f1 f2 f3 f4 f5 f6 m0 m1 m2 m3 m4 m5 m6 : Nat)
    (ib0 ib1 ib2 ib3 ib4 ib5 ib6 : Bool)
    (pa0 pa1 pa2 pa3 pa4 pa5 pa6 pl0 pl1 pl2 pl3 pl4 pl5 pl6 ps : Nat) : Option Nat :=
  let mode := Nat.land ps 1
  let m := Nat.land (Nat.shiftRight ps 1) 7
  let ps1 := Nat.shiftRight ps 4
  if Nat.ble 7 m then none
  else
    let R := cfg.R
    forceN (ownCol12 R 0 h0 f0 m0 ib0 pa0 pl0 true) fun ow0 =>
    forceN (ownCol12 R 1 h1 f1 m1 ib1 pa1 pl1 true) fun ow1 =>
    forceN (ownCol12 R 2 h2 f2 m2 ib2 pa2 pl2 true) fun ow2 =>
    forceN (ownCol12 R 3 h3 f3 m3 ib3 pa3 pl3 true) fun ow3 =>
    forceN (ownCol12 R 4 h4 f4 m4 ib4 pa4 pl4 true) fun ow4 =>
    forceN (ownCol12 R 5 h5 f5 m5 ib5 pa5 pl5 true) fun ow5 =>
    forceN (ownCol12 R 6 h6 f6 m6 ib6 pa6 pl6 true) fun ow6 =>
    let U0 := Nat.shiftLeft (rangeMask h0 18) 0
    let U1 := Nat.shiftLeft (rangeMask h1 18) 19
    let U2 := Nat.shiftLeft (rangeMask h2 18) 38
    let U3 := Nat.shiftLeft (rangeMask h3 18) 57
    let U4 := Nat.shiftLeft (rangeMask h4 18) 76
    let U5 := Nat.shiftLeft (rangeMask h5 18) 95
    let U6 := Nat.shiftLeft (rangeMask h6 18) 114
    let mkOdd (c h f : Nat) : Nat := if live78 18 h f && isOddN h then Nat.shiftLeft 1 c else 0
    let mkFrz (c h f pa : Nat) : Nat :=
      if live78 18 h f && isOddN h && !(Nat.beq pa 0) then Nat.shiftLeft 1 c else 0
    let odd := Nat.add (Nat.add (Nat.add (mkOdd 0 h0 f0) (mkOdd 1 h1 f1))
                                (Nat.add (mkOdd 2 h2 f2) (mkOdd 3 h3 f3)))
                       (Nat.add (Nat.add (mkOdd 4 h4 f4) (mkOdd 5 h5 f5)) (mkOdd 6 h6 f6))
    let frz := Nat.add (Nat.add (Nat.add (mkFrz 0 h0 f0 pa0) (mkFrz 1 h1 f1 pa1))
                                (Nat.add (mkFrz 2 h2 f2 pa2) (mkFrz 3 h3 f3 pa3)))
                       (Nat.add (Nat.add (mkFrz 4 h4 f4 pa4) (mkFrz 5 h5 f5 pa5)) (mkFrz 6 h6 f6 pa6))
    let bothBase := Nat.sub odd frz
    forceN (Nat.lor W X) fun WX =>
    if Nat.beq mode 0 then
      let bitM := Nat.shiftLeft 1 m
      if Nat.beq (Nat.land frz bitM) 0 then none
      else
        forceN (Nat.lor WX (Nat.lor (Nat.lor (Nat.lor ow0 ow1) (Nat.lor ow2 ow3))
                                    (Nat.lor (Nat.lor ow4 ow5) ow6))) fun P =>
        forceN (Nat.lor W
          (Nat.lor (Nat.lor (Nat.lor (Nat.land ow0 (nextCell12 R 0 h0 m0))
                                     (Nat.land ow1 (nextCell12 R 1 h1 m1)))
                            (Nat.lor (Nat.land ow2 (nextCell12 R 2 h2 m2))
                                     (Nat.land ow3 (nextCell12 R 3 h3 m3))))
                   (Nat.lor (Nat.lor (Nat.land ow4 (nextCell12 R 4 h4 m4))
                                     (Nat.land ow5 (nextCell12 R 5 h5 m5)))
                            (Nat.land ow6 (nextCell12 R 6 h6 m6))))) fun V =>
        if !(canLit P V C) &&
           tempoCheck12 cfg.asC78 U0 U1 U2 U3 U4 U5 U6 C 0 4 bothBase (Nat.sub frz bitM) P V 0 then
          some ps1
        else none
    else
      let y := Nat.land ps1 31
      let ps2 := Nat.shiftRight ps1 5
      let hm := colH9 hfm m
      let fm := colF9 hfm m
      let mm := colM9 hfm m
      let R4 := Nat.add R 4
      if answered12 cfg B m hm fm mm || isOddN hm ||
         Nat.ble y (Nat.add hm 1) || Nat.ble cfg.low y || isOddN y ||
         (Nat.ble R y && Nat.ble (Nat.add y 1) R4) then none
      else
        match verifyBlackCell12 cfg B hfm anyMix true m y ps2 with
        | none => none
        | some (_, ps3) =>
            let shM := Nat.mul 19 m
            let mineCol := Nat.lor (Nat.land evenColMask (rangeMask hm (Nat.sub y 1)))
                                   (Nat.shiftLeft 1 (Nat.sub y 1))
            forceN (Nat.shiftLeft mineCol shM) fun mine =>
            let Um := Nat.shiftLeft (rangeMask hm y) shM
            let pickOw (c ow : Nat) : Nat := if Nat.beq c m then 0 else ow
            let pickV (c ow h mc : Nat) : Nat :=
              if Nat.beq c m then 0 else Nat.land ow (nextCell12 R c h mc)
            forceN (Nat.lor (Nat.lor WX mine)
                       (Nat.lor (Nat.lor (Nat.lor (pickOw 0 ow0) (pickOw 1 ow1))
                                         (Nat.lor (pickOw 2 ow2) (pickOw 3 ow3)))
                                (Nat.lor (Nat.lor (pickOw 4 ow4) (pickOw 5 ow5)) (pickOw 6 ow6)))) fun Q =>
            let vM := Nat.land mine (Nat.lor (Nat.shiftLeft 1 (Nat.add shM hm))
                                             (Nat.shiftLeft 1 (Nat.add shM (Nat.add hm 1))))
            forceN (Nat.lor (Nat.lor W vM)
                        (Nat.lor (Nat.lor (Nat.lor (pickV 0 ow0 h0 m0) (pickV 1 ow1 h1 m1))
                                          (Nat.lor (pickV 2 ow2 h2 m2) (pickV 3 ow3 h3 m3)))
                                 (Nat.lor (Nat.lor (pickV 4 ow4 h4 m4) (pickV 5 ow5 h5 m5))
                                          (pickV 6 ow6 h6 m6)))) fun VV =>
            let bitYm1 := Nat.shiftLeft 1 (Nat.add shM (Nat.sub y 1))
            forceN (Nat.sub C (Nat.land C bitYm1)) fun C2 =>
            -- Winning cell in the first row above the block (see `Check78Core.checkPlan78`).
            let hot := Nat.beq y R4
            forceN (if hot then rowRAll78 R B hfm m else 0) fun Rw =>
            forceN (if hot then rowRFlipped78 R B hfm m else 0) fun E0 =>
            if canLit Q VV C2 || canUpperExtra78 cfg.asC78 Q E0 C2 then none
            else
              let U0' := if Nat.beq m 0 then Um else U0
              let U1' := if Nat.beq m 1 then Um else U1
              let U2' := if Nat.beq m 2 then Um else U2
              let U3' := if Nat.beq m 3 then Um else U3
              let U4' := if Nat.beq m 4 then Um else U4
              let U5' := if Nat.beq m 5 then Um else U5
              let U6' := if Nat.beq m 6 then Um else U6
              if tempoCheck12 cfg.asC78 U0' U1' U2' U3' U4' U5' U6' C2 Rw 4
                   (Nat.lor bothBase (Nat.shiftLeft 1 m)) frz Q VV E0 then
                some ps3
              else none

def checkChild12 (dag : C12Dag) (limit childB childHFM ps : Nat) : Option Nat :=
  forceN ps fun ps =>
  forceN childB fun childB =>
  forceN childHFM fun childHFM =>
  let mir := Nat.beq (Nat.land ps 1) 1
  forceN (Nat.land (Nat.shiftRight ps 1) mask26) fun childIdx =>
  forceN (Nat.shiftRight ps 27) fun psNext =>
  let exp196 := packState196 childB childHFM
  let expMatch := if mir then mirrorState196 exp196 else exp196
  let got196 := PTree.get196 dag.chunkLog dag.stateDepth dag.stateTree childIdx
  if Nat.ble (Nat.add childIdx 1) limit && Nat.beq got196 expMatch then some psNext
  else none

/-- Check that `tables[tabIdx][nodeIdx]` (optionally mirrored) covers `tgt196` via `covers196`. -/
def checkTableCovers196 (tables : List StateTable196) (tabIdx nodeIdx : Nat) (mir : Bool)
    (tgt196 : Nat) : Bool :=
  match getTable196 tables tabIdx with
  | none => false
  | some tab =>
      if Nat.ble tab.numNodes nodeIdx then false
      else
        let got := PTree.get196 tab.chunkLog tab.stateDepth tab.stateTree nodeIdx
        let sup := if mir then mirrorState196 got else got
        covers196 sup tgt196

def checkReply12 (dag : C12Dag) (limit : Nat) (bChanged : Bool) (origB origHFM : Nat) (isOpenC3 : Bool)
    (tB tHFM fresh ps : Nat) : Option Nat :=
  forceN ps fun ps =>
  forceN tB fun tB =>
  forceN tHFM fun tHFM =>
  let cfg := dag.cfg
  let R := cfg.R
  if bChanged && realFourLit tB then none
  else
    let isOpenT (d : Nat) : Bool :=
      let hd := colH9 tHFM d
      let fd := colF9 tHFM d
      let md := colM9 tHFM d
      Nat.beq fd 0 && (Nat.ble (Nat.add hd 1) cfg.cap || Nat.beq d fresh) &&
      (!inBlock12 R tB d hd fd md || Nat.beq d fresh)
    forceN (Nat.land ps 31) fun r =>
    forceN (Nat.shiftRight ps 5) fun ps1 =>
    if Nat.beq r 31 then
      let d := Nat.land ps1 7
      let ps2 := Nat.shiftRight ps1 3
      if Nat.ble 7 d || !isOpenT d then none
      else
        let hd := colH9 tHFM d
        match verifyBlackCell12 cfg tB tHFM (anyMixInHFM tHFM) true d hd ps2 with
        | none => none
        | some (_, ps3) => some ps3
    else if Nat.beq r 30 then
      -- Centre pair (upstream code 250): must be openAct in col 3; witness (idxA, mirA) + (tabB, idxB, mirB)
      if !isOpenC3 then none
      else
        match lowered196 cfg origB origHFM with
        | none => none
        | some low196 =>
            let mirA := Nat.beq (Nat.land ps1 1) 1
            let idxA := Nat.land (Nat.shiftRight ps1 1) mask26
            forceN (Nat.shiftRight ps1 27) fun ps2 =>
            let tabB := Nat.land ps2 15
            let mirB := Nat.beq (Nat.land (Nat.shiftRight ps2 4) 1) 1
            let idxB := Nat.land (Nat.shiftRight ps2 5) mask26
            forceN (Nat.shiftRight ps2 31) fun ps3 =>
            if Nat.ble dag.numNodes idxA then none
            else
              let gotA := PTree.get196 dag.chunkLog dag.stateDepth dag.stateTree idxA
              let supA := if mirA then mirrorState196 gotA else gotA
              if covers196 supA low196 &&
                 checkTableCovers196 dag.bTables tabB idxB mirB low196 then
                some ps3
              else none
    else
      forceN (Nat.land ps1 127) fun sealM =>
      forceN (Nat.shiftRight ps1 7) fun ps2 =>
      if Nat.ble (Nat.add r 1) 7 then
        if !isOpenT r then none
        else
          let hr := colH9 tHFM r
          let rB := Nat.lor tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 r) hr))
          let rHFM := setColHFM tHFM r (Nat.add hr 1) 0 (colM9 tHFM r)
          match applySealMask9 rHFM sealM with
          | none => none
          | some sHFM => checkChild12 dag limit rB sHFM ps2
      else if Nat.ble (Nat.add r 1) 14 then
        let d := Nat.sub r 7
        let hd := colH9 tHFM d
        let fd := colF9 tHFM d
        let md := colM9 tHFM d
        if isOpenT d || !live78 18 hd fd || !isOddN hd ||
           !(Nat.beq fd 3 || (Nat.beq fd 0 && Nat.ble cfg.cap hd) || inBlock12 R tB d hd fd md) then none
        else
          let rHFM := setColHFM tHFM d hd 2 md
          match applySealMask9 rHFM sealM with
          | none => none
          | some sHFM => checkChild12 dag limit tB sHFM ps2
      else if Nat.ble (Nat.add r 1) 21 then
        let d := Nat.sub r 14
        let hd := colH9 tHFM d
        let fd := colF9 tHFM d
        let md := colM9 tHFM d
        if isOpenT d || !inBlock12 R tB d hd fd md || !(Nat.beq hd R) || !(Nat.beq md 0) then none
        else
          match applySealMask9 tHFM sealM with
          | none => none
          | some baseHFM =>
              let fd' := colF9 baseHFM d
              let p1B := Nat.lor tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) R))
              let p1H := setColHFM baseHFM d (Nat.add R 1) fd' 0
              let psA :=
                if realFourLit p1B then some ps2
                else checkChild12 dag limit p1B p1H ps2
              match psA with
              | none => none
              | some ps3 =>
                  let (cB, cH) := climbCol19 R tB baseHFM d (Nat.add R 3)
                  let p2B := Nat.lor cB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) (Nat.add R 4)))
                  let p2H := setColHFM cH d (Nat.add R 5) fd' 0
                  let psB :=
                    if realFourLit p2B then some ps3
                    else checkChild12 dag limit p2B p2H ps3
                  match psB with
                  | none => none
                  | some ps4 =>
                      let p3H := setColHFM baseHFM d (Nat.add R 1) fd' 1
                      checkChild12 dag limit tB p3H ps4
      else none

def stepActionCol12 (dag : C12Dag) (i B hfm : Nat) (sym : Bool)
    (c h f m : Nat) (ans inBlk : Bool) (pyAll ps : Nat) : Option (Bool × Nat) :=
  let cfg := dag.cfg
  let R := cfg.R
  let openAct := !ans
  let closeAct :=
    ans && (Nat.beq f 3 || (Nat.beq f 0 && Nat.ble cfg.cap h)) && isOddN h && Nat.beq pyAll 0
  let leaveAct := ans && !closeAct && canLeave78 R h pyAll inBlk
  if !openAct && !closeAct && !leaveAct then some (false, ps)
  else if sym && Nat.ble 4 c then some (true, ps)
  else
    let (tB, tHFM, fresh) :=
      if openAct then
        let h1 := Nat.add h 1
        (B, setColHFM hfm c h1 f m, if Nat.beq h1 R || Nat.beq h1 cfg.cap then c else 7)
      else if closeAct then
        let (cB, cH) :=
          if Nat.ble (Nat.add h 1) cfg.cap then climbCol19 R B hfm c (Nat.sub cfg.cap 1)
          else (B, hfm)
        (cB, setColHFM cH c (colH9 cH c) 1 m, 7)
      else
        let tgt := leaveTarget78 R h
        let (cB, cH) := climbCol19 R B hfm c tgt
        (cB, cH, if Nat.beq (Nat.add tgt 1) cfg.cap then c else 7)
    let isOpenC3 := openAct && Nat.beq c 3
    match checkReply12 dag i (!openAct) B hfm isOpenC3 tB tHFM fresh ps with
    | none => none
    | some psNext => some (true, psNext)

def check12Step (dag : C12Dag) (i s196 ps : Nat) : Option Nat :=
  let cfg := dag.cfg
  let R := cfg.R
  forceN (Nat.land s196 mask133) fun B =>
  forceN (Nat.land (Nat.shiftRight s196 133) mask63) fun hfm =>
  let h0 := Nat.land hfm 31; let f0 := Nat.land (Nat.shiftRight hfm 5) 3; let m0 := Nat.land (Nat.shiftRight hfm 7) 3
  let h1 := Nat.land (Nat.shiftRight hfm 9) 31; let f1 := Nat.land (Nat.shiftRight hfm 14) 3; let m1 := Nat.land (Nat.shiftRight hfm 16) 3
  let h2 := Nat.land (Nat.shiftRight hfm 18) 31; let f2 := Nat.land (Nat.shiftRight hfm 23) 3; let m2 := Nat.land (Nat.shiftRight hfm 25) 3
  let h3 := Nat.land (Nat.shiftRight hfm 27) 31; let f3 := Nat.land (Nat.shiftRight hfm 32) 3; let m3 := Nat.land (Nat.shiftRight hfm 34) 3
  let h4 := Nat.land (Nat.shiftRight hfm 36) 31; let f4 := Nat.land (Nat.shiftRight hfm 41) 3; let m4 := Nat.land (Nat.shiftRight hfm 43) 3
  let h5 := Nat.land (Nat.shiftRight hfm 45) 31; let f5 := Nat.land (Nat.shiftRight hfm 50) 3; let m5 := Nat.land (Nat.shiftRight hfm 52) 3
  let h6 := Nat.land (Nat.shiftRight hfm 54) 31; let f6 := Nat.land (Nat.shiftRight hfm 59) 3; let m6 := Nat.land (Nat.shiftRight hfm 61) 3
  forceN (
    Nat.lor (Nat.lor (Nat.lor (Nat.sub (Nat.shiftLeft 1 h0) 1)
                              (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 h1) 1) 19))
                     (Nat.lor (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 h2) 1) 38)
                              (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 h3) 1) 57)))
            (Nat.lor (Nat.lor (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 h4) 1) 76)
                              (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 h5) 1) 95))
                     (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 h6) 1) 114))) fun occ =>
  forceN (computeX19 R h0 h1 h2 h3 h4 h5 h6 m0 m1 m2 m3 m4 m5 m6) fun X =>
  if !(Nat.beq (Nat.land B occ) B && Nat.beq (Nat.land B X) 0 &&
       colValid12 cfg B 0 h0 f0 m0 && colValid12 cfg B 1 h1 f1 m1 &&
       colValid12 cfg B 2 h2 f2 m2 && colValid12 cfg B 3 h3 f3 m3 &&
       colValid12 cfg B 4 h4 f4 m4 && colValid12 cfg B 5 h5 f5 m5 &&
       colValid12 cfg B 6 h6 f6 m6) then none
  else if realFourLit B then none
  else
    forceN (Nat.xor (Nat.xor occ B) X) fun W =>
    let anyMix := !(Nat.beq X 0)
    let tag := Nat.land ps 3
    let symBit := Nat.beq (Nat.land (Nat.shiftRight ps 2) 1) 1
    let hasPy := Nat.beq (Nat.land (Nat.shiftRight ps 3) 1) 1
    let hasExtPy := Nat.beq (Nat.land (Nat.shiftRight ps 4) 1) 1
    forceN (Nat.shiftRight ps 5) fun psA =>
    let poisons : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat ×
                          Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
      if !hasPy then some (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, psA)
      else if !hasExtPy then
        let p0 := Nat.land psA 31
        let p1 := Nat.land (Nat.shiftRight psA 5) 31
        let p2 := Nat.land (Nat.shiftRight psA 10) 31
        let p3 := Nat.land (Nat.shiftRight psA 15) 31
        let p4 := Nat.land (Nat.shiftRight psA 20) 31
        let p5 := Nat.land (Nat.shiftRight psA 25) 31
        let p6 := Nat.land (Nat.shiftRight psA 30) 31
        if fastPoisonValid12 cfg B 0 h0 f0 m0 p0 &&
           fastPoisonValid12 cfg B 1 h1 f1 m1 p1 &&
           fastPoisonValid12 cfg B 2 h2 f2 m2 p2 &&
           fastPoisonValid12 cfg B 3 h3 f3 m3 p3 &&
           fastPoisonValid12 cfg B 4 h4 f4 m4 p4 &&
           fastPoisonValid12 cfg B 5 h5 f5 m5 p5 &&
           fastPoisonValid12 cfg B 6 h6 f6 m6 p6 then
          forceN (Nat.shiftRight psA 35) fun psNext =>
          some (p0, p1, p2, p3, p4, p5, p6, p0, p1, p2, p3, p4, p5, p6, psNext)
        else none
      else
        match readExtPoisonCol12 cfg B hfm anyMix 0 h0 f0 m0 psA with
        | none => none | some (pa0, pl0, q1) =>
        match readExtPoisonCol12 cfg B hfm anyMix 1 h1 f1 m1 q1 with
        | none => none | some (pa1, pl1, q2) =>
        match readExtPoisonCol12 cfg B hfm anyMix 2 h2 f2 m2 q2 with
        | none => none | some (pa2, pl2, q3) =>
        match readExtPoisonCol12 cfg B hfm anyMix 3 h3 f3 m3 q3 with
        | none => none | some (pa3, pl3, q4) =>
        match readExtPoisonCol12 cfg B hfm anyMix 4 h4 f4 m4 q4 with
        | none => none | some (pa4, pl4, q5) =>
        match readExtPoisonCol12 cfg B hfm anyMix 5 h5 f5 m5 q5 with
        | none => none | some (pa5, pl5, q6) =>
        match readExtPoisonCol12 cfg B hfm anyMix 6 h6 f6 m6 q6 with
        | none => none | some (pa6, pl6, q7) =>
        some (pa0, pa1, pa2, pa3, pa4, pa5, pa6, pl0, pl1, pl2, pl3, pl4, pl5, pl6, q7)
    match poisons with
    | none => none
    | some (pa0, pa1, pa2, pa3, pa4, pa5, pa6, pl0, pl1, pl2, pl3, pl4, pl5, pl6, psB) =>
        let bmT := rowsMask19 0 18
        let covAbove :=
          Nat.lor (Nat.lor (Nat.lor (rangeMask (Nat.add h0 1) 18)
                                    (Nat.shiftLeft (rangeMask (Nat.add h1 1) 18) 19))
                           (Nat.lor (Nat.shiftLeft (rangeMask (Nat.add h2 1) 18) 38)
                                    (Nat.shiftLeft (rangeMask (Nat.add h3 1) 18) 57)))
                  (Nat.lor (Nat.lor (Nat.shiftLeft (rangeMask (Nat.add h4 1) 18) 76)
                                    (Nat.shiftLeft (rangeMask (Nat.add h5 1) 18) 95))
                           (Nat.shiftLeft (rangeMask (Nat.add h6 1) 18) 114))
        let covMix :=
          if !anyMix then 0
          else
            let rm := rangeMask (Nat.add R 1) (Nat.add R 4)
            let cm (c m : Nat) : Nat := if Nat.beq m 0 then 0 else Nat.shiftLeft rm (Nat.mul 19 c)
            Nat.lor (Nat.lor (Nat.lor (cm 0 m0) (cm 1 m1)) (Nat.lor (cm 2 m2) (cm 3 m3)))
                    (Nat.lor (Nat.lor (cm 4 m4) (cm 5 m5)) (cm 6 m6))
        forceN (Nat.lor (Nat.land (Nat.shiftLeft B 1) bmT) (Nat.lor covAbove covMix)) fun C =>
        let ib0 := inBlock12 R B 0 h0 f0 m0; let ib1 := inBlock12 R B 1 h1 f1 m1
        let ib2 := inBlock12 R B 2 h2 f2 m2; let ib3 := inBlock12 R B 3 h3 f3 m3
        let ib4 := inBlock12 R B 4 h4 f4 m4; let ib5 := inBlock12 R B 5 h5 f5 m5
        let ib6 := inBlock12 R B 6 h6 f6 m6
        if Nat.beq tag 1 then
          checkPlan12 cfg B W X hfm C anyMix
            h0 h1 h2 h3 h4 h5 h6 f0 f1 f2 f3 f4 f5 f6 m0 m1 m2 m3 m4 m5 m6
            ib0 ib1 ib2 ib3 ib4 ib5 ib6
            pa0 pa1 pa2 pa3 pa4 pa5 pa6 pl0 pl1 pl2 pl3 pl4 pl5 pl6 psB
        else
          let a0 := !(Nat.beq f0 0) || Nat.ble cfg.cap h0 || ib0
          let a1 := !(Nat.beq f1 0) || Nat.ble cfg.cap h1 || ib1
          let a2 := !(Nat.beq f2 0) || Nat.ble cfg.cap h2 || ib2
          let a3 := !(Nat.beq f3 0) || Nat.ble cfg.cap h3 || ib3
          let a4 := !(Nat.beq f4 0) || Nat.ble cfg.cap h4 || ib4
          let a5 := !(Nat.beq f5 0) || Nat.ble cfg.cap h5 || ib5
          let a6 := !(Nat.beq f6 0) || Nat.ble cfg.cap h6 || ib6
          forceN (if a0 then ownCol12 R 0 h0 f0 m0 ib0 pa0 pl0 false else 0) fun ow0 =>
          forceN (if a1 then ownCol12 R 1 h1 f1 m1 ib1 pa1 pl1 false else 0) fun ow1 =>
          forceN (if a2 then ownCol12 R 2 h2 f2 m2 ib2 pa2 pl2 false else 0) fun ow2 =>
          forceN (if a3 then ownCol12 R 3 h3 f3 m3 ib3 pa3 pl3 false else 0) fun ow3 =>
          forceN (if a4 then ownCol12 R 4 h4 f4 m4 ib4 pa4 pl4 false else 0) fun ow4 =>
          forceN (if a5 then ownCol12 R 5 h5 f5 m5 ib5 pa5 pl5 false else 0) fun ow5 =>
          forceN (if a6 then ownCol12 R 6 h6 f6 m6 ib6 pa6 pl6 false else 0) fun ow6 =>
          forceN (Nat.lor (Nat.lor W X)
            (Nat.lor (Nat.lor (Nat.lor ow0 ow1) (Nat.lor ow2 ow3))
                     (Nat.lor (Nat.lor ow4 ow5) ow6))) fun WP =>
          let swv (ans : Bool) (ow c h m : Nat) : Nat :=
            if ans then Nat.land ow (nextCell12 R c h m) else 0
          forceN (Nat.lor W
            (Nat.lor (Nat.lor (Nat.lor (swv a0 ow0 0 h0 m0) (swv a1 ow1 1 h1 m1))
                              (Nat.lor (swv a2 ow2 2 h2 m2) (swv a3 ow3 3 h3 m3)))
                     (Nat.lor (Nat.lor (swv a4 ow4 4 h4 m4) (swv a5 ow5 5 h5 m5))
                              (swv a6 ow6 6 h6 m6)))) fun WV =>
          let colExtraP (ans ib : Bool) (c h pa : Nat) : Nat :=
            if !ans then Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) h)
            else if canLeave78 R h pa ib then
              Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (leaveTarget78 R h))
            else 0
          let colExtraV (ans : Bool) (c h : Nat) : Nat :=
            if !ans then Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) h) else 0
          let exP := Nat.lor (Nat.lor (Nat.lor (colExtraP a0 ib0 0 h0 pa0) (colExtraP a1 ib1 1 h1 pa1))
                                      (Nat.lor (colExtraP a2 ib2 2 h2 pa2) (colExtraP a3 ib3 3 h3 pa3)))
                             (Nat.lor (Nat.lor (colExtraP a4 ib4 4 h4 pa4) (colExtraP a5 ib5 5 h5 pa5))
                                      (colExtraP a6 ib6 6 h6 pa6))
          let exV := Nat.lor (Nat.lor (Nat.lor (colExtraV a0 0 h0) (colExtraV a1 1 h1))
                                      (Nat.lor (colExtraV a2 2 h2) (colExtraV a3 3 h3)))
                             (Nat.lor (Nat.lor (colExtraV a4 4 h4) (colExtraV a5 5 h5))
                                      (colExtraV a6 6 h6))
          let safeAll :=
            forceN (Nat.lor WP exP) fun wpe =>
            forceN (Nat.lor WV exV) fun wve =>
            if !(canLit wpe wve C) then true
            else if canLit WP WV C then false
            else
              let safe1 (ans ib : Bool) (c h pa : Nat) : Bool :=
                let xp := colExtraP ans ib c h pa
                if Nat.beq xp 0 then true
                else
                  forceN (Nat.lor WP xp) fun wxp =>
                  forceN (Nat.lor WV (colExtraV ans c h)) fun wxv =>
                  !(canLit wxp wxv C)
              safe1 a0 ib0 0 h0 pa0 && safe1 a1 ib1 1 h1 pa1 &&
              safe1 a2 ib2 2 h2 pa2 && safe1 a3 ib3 3 h3 pa3 &&
              safe1 a4 ib4 4 h4 pa4 && safe1 a5 ib5 5 h5 pa5 &&
              safe1 a6 ib6 6 h6 pa6
          if !safeAll then none
          else if Nat.beq tag 0 then
            let c1 := Nat.land psB 7
            let ps1 := Nat.shiftRight psB 3
            if Nat.ble 7 c1 then none
            else
              let hc1 := colH9 hfm c1; let fc1 := colF9 hfm c1; let mc1 := colM9 hfm c1
              if answered12 cfg B c1 hc1 fc1 mc1 then none
              else
                match verifyBlackCell12 cfg B hfm anyMix true c1 hc1 ps1 with
                | none => none
                | some (_, ps2) =>
                    let c2 := Nat.land ps2 7
                    let ps3 := Nat.shiftRight ps2 3
                    if Nat.ble 7 c2 || Nat.beq c1 c2 then none
                    else
                      let hc2 := colH9 hfm c2; let fc2 := colF9 hfm c2; let mc2 := colM9 hfm c2
                      if answered12 cfg B c2 hc2 fc2 mc2 then none
                      else
                        match verifyBlackCell12 cfg B hfm anyMix true c2 hc2 ps3 with
                        | none => none
                        | some (_, ps4) => some ps4
          else if Nat.beq tag 2 then
            if symBit && !(Nat.beq s196 (mirrorState196 s196)) then none
            else
              match stepActionCol12 dag i B hfm symBit 0 h0 f0 m0 a0 ib0 pa0 psB with
              | none => none | some (ok0, p1) =>
              match stepActionCol12 dag i B hfm symBit 1 h1 f1 m1 a1 ib1 pa1 p1 with
              | none => none | some (ok1, p2) =>
              match stepActionCol12 dag i B hfm symBit 2 h2 f2 m2 a2 ib2 pa2 p2 with
              | none => none | some (ok2, p3) =>
              match stepActionCol12 dag i B hfm symBit 3 h3 f3 m3 a3 ib3 pa3 p3 with
              | none => none | some (ok3, p4) =>
              match stepActionCol12 dag i B hfm symBit 4 h4 f4 m4 a4 ib4 pa4 p4 with
              | none => none | some (ok4, p5) =>
              match stepActionCol12 dag i B hfm symBit 5 h5 f5 m5 a5 ib5 pa5 p5 with
              | none => none | some (ok5, p6) =>
              match stepActionCol12 dag i B hfm symBit 6 h6 f6 m6 a6 ib6 pa6 p6 with
              | none => none | some (ok6, p7) =>
              if ok0 || ok1 || ok2 || ok3 || ok4 || ok5 || ok6 then some p7 else none
          else none

def checkLeafStream12 (dag : C12Dag) (i : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | rem + 1, sChunk, pStream =>
      if Nat.ble dag.numNodes i then true
      else
        forceN (Nat.land sChunk mask196) fun s196 =>
        forceN pStream fun ps =>
        match check12Step dag i s196 ps with
        | none => false
        | some pNext =>
            forceN (Nat.shiftRight sChunk 196) fun sRest =>
            checkLeafStream12 dag (Nat.add i 1) rem sRest pNext

def checkSubtree12 (dag : C12Dag) : Nat → Nat → PTree → PTree → Bool
  | _, _, .empty, .empty => true
  | 0, leafIdx, .leaf sChunk, .leaf pStream =>
      checkLeafStream12 dag (Nat.shiftLeft leafIdx dag.chunkLog) (Nat.shiftLeft 1 dag.chunkLog) sChunk pStream
  | d + 1, pref, .node sl sr, .node pl pr =>
      checkSubtree12 dag d (Nat.mul 2 pref) sl pl &&
      checkSubtree12 dag d (Nat.add (Nat.mul 2 pref) 1) sr pr
  | _, _, _, _ => false

theorem checkSubtree12_node {dag : C12Dag} {d pref : Nat} {sl sr pl pr : PTree}
    (hl : checkSubtree12 dag d (Nat.mul 2 pref) sl pl = true)
    (hr : checkSubtree12 dag d (Nat.add (Nat.mul 2 pref) 1) sr pr = true) :
    checkSubtree12 dag (d + 1) pref (.node sl sr) (.node pl pr) = true := by
  unfold checkSubtree12; rw [hl, hr]; rfl

theorem checkSubtree12_empty {dag : C12Dag} {d pref : Nat} :
    checkSubtree12 dag d pref .empty .empty = true := by
  cases d <;> rfl

def check12All (dag : C12Dag) (proofTree : PTree) : Bool :=
  dag.cfg.valid &&
  Nat.ble 1 dag.numNodes &&
  checkSubtree12 dag dag.stateDepth 0 dag.stateTree proofTree

def checkOnlyRoot12 (dag : C12Dag) (root196 wm ps : Nat) : Bool :=
  let cfg := dag.cfg
  if Nat.ble 7 wm then false
  else
    let B := state196B root196
    let hfm := state196HFM root196
    let h := colH9 hfm wm
    let f := colF9 hfm wm
    let m := colM9 hfm wm
    if answered12 cfg B wm h f m then false
    else
      let h1 := Nat.add h 1
      let tHFM := setColHFM hfm wm h1 f m
      let fresh := if Nat.beq h1 cfg.R || Nat.beq h1 cfg.cap then wm else 7
      match checkReply12 dag dag.numNodes true B hfm (Nat.beq wm 3) B tHFM fresh ps with
      | some _ => true
      | none => false

def checkRoots12 (dag : C12Dag) : List (Nat × Nat × Bool) → Bool
  | [] => true
  | (exp196, idx, mir) :: rest =>
      let got := PTree.get196 dag.chunkLog dag.stateDepth dag.stateTree idx
      let expM := if mir then mirrorState196 exp196 else exp196
      Nat.ble (Nat.add idx 1) dag.numNodes &&
      Nat.beq got expM &&
      checkRoots12 dag rest

/-! ## Part II: Stage 3 — `Check13` (`C4EF`, `cap = 12, FILL = 12, LOW = 14, BOARD = 17`) -/

structure C13Dag where
  numNodes   : Nat
  chunkLog   : Nat
  stateDepth : Nat
  stateTree  : PTree
  aTables    : List StateTable196
  bTables    : List StateTable196

def colValid13 (h f : Nat) : Bool :=
  if Nat.beq f 1 then Nat.beq h 12 || Nat.beq h 13
  else Nat.ble h 13 && (if Nat.beq f 2 then isOddN h else true)

def poisonValid13 (B c h f py : Nat) : Bool :=
  if Nat.beq py 0 then true
  else
    isLive5 f &&
    Nat.ble (Nat.add h 1) py &&
    Nat.ble (Nat.add py 1) 14 &&
    !(Nat.beq (Nat.land py 1) (Nat.land h 1)) &&
    realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) py)))

def ownCol13 (c h f py : Nat) : Nat :=
  let colMask :=
    if Nat.beq f 2 then Check5Core.rangeMask h 17
    else if Nat.beq f 1 then nat_lit 0xA000 -- rows 13, 15 (FILL = 12)
    else
      let lim := if Nat.beq py 0 then 17 else minNat 17 py
      let par := if isOddN h then Check5Core.oddColMask else Check5Core.evenColMask
      Nat.land par (Check5Core.rangeMask h lim)
  Nat.shiftLeft colMask (Nat.mul 19 c)

/-- Pure bitwise `inBlockModel(s)` translating a 175-bit `check13` state (`h[3] = 11`, `f[3] = 0`)
    into its 196-bit `check12` block-model target state (`h[3] = 13`, `B[3] = 0x1555`). -/
def inBlockModelCol13 (B hf c : Nat) : Option (Nat × Nat × Nat × Nat) :=
  let h := colH hf c
  let f := colF hf c
  let bc := Nat.land (Nat.shiftRight B (Nat.mul 19 c)) Check78Core.mask19
  let low := Nat.land bc 63
  let upLen := if Nat.ble 6 h then Nat.sub h 6 else 0
  let up := Nat.shiftRight bc 6
  if Nat.beq f 1 then
    let up4 := Nat.land up 15
    if Nat.ble 4 upLen && (Nat.beq up4 10 || Nat.beq up4 5) then
      let b' := if Nat.ble h 12 then Nat.lor bc (Nat.shiftLeft 1 12) else bc
      some (b', 14, 1, 0)
    else none
  else if Nat.beq upLen 0 then
    some (low, h, f, 0)
  else if (Nat.beq upLen 1 && Nat.beq up 1) ||
          (Nat.beq upLen 3 && Nat.beq up 5) ||
          (Nat.beq upLen 5 && Nat.beq up 21) then
    some (Nat.lor low (Nat.shiftLeft 1 6), 7, f, 0)
  else if (Nat.beq upLen 2 && Nat.beq up 2) ||
          (Nat.beq upLen 4 && Nat.beq up 10) then
    some (low, 6, f, 0)
  else if (Nat.beq upLen 3 && Nat.beq up 6) ||
          (Nat.beq upLen 5 && Nat.beq up 22) then
    some (low, 7, f, 1)
  else if Nat.beq h 11 && Nat.beq (Nat.land up 15) 10 then
    some (bc, 11, f, 0)
  else if Nat.ble 12 h then
    let f' := if Nat.beq f 0 then 3 else f
    if Nat.beq (Nat.land up 15) 10 || Nat.beq (Nat.land up 63) 21 then
      some (bc, h, f', 0)
    else if Nat.beq (Nat.land up 63) 22 then
      -- clear rows 6..9 (bits 6..9 = 0x3C0) because they become X (`mix = 1`)
      let clr := nat_lit 0x3C0
      some (Nat.sub bc (Nat.land bc clr), h, f', 1)
    else none
  else none

def inBlockModel13 (B hf : Nat) : Option Nat :=
  let b3 := Nat.land (Nat.shiftRight B 57) Check78Core.mask19
  if !(Nat.beq (colF hf 3) 0) || !(Nat.beq (colH hf 3) 11) || !(Nat.beq b3 (nat_lit 0x555)) then none
  else
    match inBlockModelCol13 B hf 0 with
    | none => none
    | some (b0, h0, f0, m0) =>
    match inBlockModelCol13 B hf 1 with
    | none => none
    | some (b1, h1, f1, m1) =>
    match inBlockModelCol13 B hf 2 with
    | none => none
    | some (b2, h2, f2, m2) =>
    match inBlockModelCol13 B hf 4 with
    | none => none
    | some (b4, h4, f4, m4) =>
    match inBlockModelCol13 B hf 5 with
    | none => none
    | some (b5, h5, f5, m5) =>
    match inBlockModelCol13 B hf 6 with
    | none => none
    | some (b6, h6, f6, m6) =>
      let newB :=
        Nat.lor (Nat.lor (Nat.lor b0 (Nat.shiftLeft b1 19))
                         (Nat.lor (Nat.shiftLeft b2 38) (Nat.shiftLeft (nat_lit 0x1555) 57)))
                (Nat.lor (Nat.lor (Nat.shiftLeft b4 76) (Nat.shiftLeft b5 95))
                         (Nat.shiftLeft b6 114))
      let pack9 (h f m : Nat) : Nat := Nat.lor h (Nat.lor (Nat.shiftLeft f 5) (Nat.shiftLeft m 7))
      let newHFM :=
        Nat.lor (Nat.lor (Nat.lor (pack9 h0 f0 m0) (Nat.shiftLeft (pack9 h1 f1 m1) 9))
                         (Nat.lor (Nat.shiftLeft (pack9 h2 f2 m2) 18) (Nat.shiftLeft (pack9 13 0 0) 27)))
                (Nat.lor (Nat.lor (Nat.shiftLeft (pack9 h4 f4 m4) 36) (Nat.shiftLeft (pack9 h5 f5 m5) 45))
                         (Nat.shiftLeft (pack9 h6 f6 m6) 54))
      some (packState196 newB newHFM)

/-- Dummy block parameters: `check13` has no block, the extra-row test is never used (`Rw = E = 0`). -/
def cfg13A : C78Cfg := { T := 18, R := 6, hasFreeInBlock := false }

def checkPlan13 (B W hf C : Nat)
    (h0 h1 h2 h3 h4 h5 h6 f0 f1 f2 f3 f4 f5 f6 : Nat)
    (py0 py1 py2 py3 py4 py5 py6 : Nat)
    (ow0 ow1 ow2 ow3 ow4 ow5 ow6 : Nat) (planBits : Nat) : Bool :=
  let mode := Nat.land planBits 1
  let m := Nat.land (Nat.shiftRight planBits 1) 7
  let y := Nat.land (Nat.shiftRight planBits 4) 15
  if Nat.ble 7 m then false
  else
    let U0 := Nat.shiftLeft (Check5Core.rangeMask h0 17) 0
    let U1 := Nat.shiftLeft (Check5Core.rangeMask h1 17) 19
    let U2 := Nat.shiftLeft (Check5Core.rangeMask h2 17) 38
    let U3 := Nat.shiftLeft (Check5Core.rangeMask h3 17) 57
    let U4 := Nat.shiftLeft (Check5Core.rangeMask h4 17) 76
    let U5 := Nat.shiftLeft (Check5Core.rangeMask h5 17) 95
    let U6 := Nat.shiftLeft (Check5Core.rangeMask h6 17) 114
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
        let V := Nat.lor W
          (Nat.lor (Nat.lor (Nat.lor (Nat.land ow0 (nextCellCol19 17 0 h0))
                                     (Nat.land ow1 (nextCellCol19 17 1 h1)))
                            (Nat.lor (Nat.land ow2 (nextCellCol19 17 2 h2))
                                     (Nat.land ow3 (nextCellCol19 17 3 h3))))
                   (Nat.lor (Nat.lor (Nat.land ow4 (nextCellCol19 17 4 h4))
                                     (Nat.land ow5 (nextCellCol19 17 5 h5)))
                            (Nat.land ow6 (nextCellCol19 17 6 h6))))
        !(canLit P V C) &&
        tempoCheck12 cfg13A U0 U1 U2 U3 U4 U5 U6 C 0 4 bothBase (Nat.sub frz bitM) P V 0
    else
      let hm := colH hf m
      let fm := colF hf m
      if !(Nat.beq fm 0) || Nat.ble 12 hm || isOddN hm ||
         Nat.ble y (Nat.add hm 1) || Nat.ble 14 y || isOddN y ||
         !(realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 m) y)))) then false
      else
        let shM := Nat.mul 19 m
        let mineCol := Nat.lor (Nat.land Check5Core.evenColMask (Check5Core.rangeMask hm (Nat.sub y 1)))
                               (Nat.shiftLeft 1 (Nat.sub y 1))
        let mine := Nat.shiftLeft mineCol shM
        let Um := Nat.shiftLeft (Check5Core.rangeMask hm y) shM
        let pickOw (c ow : Nat) : Nat := if Nat.beq c m then 0 else ow
        let pickV (c ow h : Nat) : Nat :=
          if Nat.beq c m then 0 else Nat.land ow (nextCellCol19 17 c h)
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
          tempoCheck12 cfg13A U0' U1' U2' U3' U4' U5' U6' C2 0 4
            (Nat.lor bothBase (Nat.shiftLeft 1 m)) frz Q VV 0

def checkReply13 (dag : C13Dag) (limit origB origHF : Nat) (isOpenC3 : Bool)
    (tB tHF fresh ps : Nat) : Option Nat :=
  forceN ps fun ps =>
  forceN tB fun tB =>
  forceN tHF fun tHF =>
  forceN (Nat.land ps 15) fun r =>
  forceN (Nat.shiftRight ps 4) fun ps1 =>
  let isOpenT (d : Nat) : Bool :=
    let hd := colH tHF d
    Nat.beq (colF tHF d) 0 && (Nat.ble (Nat.add hd 1) 12 || Nat.beq d fresh)
  if Nat.beq r 15 then
    let d := Nat.land ps1 7
    let hd := colH tHF d
    if Nat.ble (Nat.add d 1) 7 && isOpenT d && Nat.ble (Nat.add hd 1) 14 &&
       realFourLit (Nat.lor tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) hd))) then
      some (Nat.shiftRight ps1 3)
    else none
  else if Nat.beq r 14 then
    -- Centre pair (upstream code 250): must be openAct in col 3; witness (tabA, mirA, idxA) + (tabB, mirB, idxB)
    if !isOpenC3 then none
    else
      match inBlockModel13 origB origHF with
      | none => none
      | some tgt196 =>
          let tabA := Nat.land ps1 15
          let mirA := Nat.beq (Nat.land (Nat.shiftRight ps1 4) 1) 1
          let idxA := Nat.land (Nat.shiftRight ps1 5) Check78Core.mask26
          let ps2 := Nat.shiftRight ps1 31
          let tabB := Nat.land ps2 15
          let mirB := Nat.beq (Nat.land (Nat.shiftRight ps2 4) 1) 1
          let idxB := Nat.land (Nat.shiftRight ps2 5) Check78Core.mask26
          let ps3 := Nat.shiftRight ps2 31
          if checkTableCovers196 dag.aTables tabA idxA mirA tgt196 &&
             checkTableCovers196 dag.bTables tabB idxB mirB tgt196 then
            some ps3
          else none
  else
    forceN (Nat.land ps1 127) fun sealM =>
    let mir := Nat.beq (Nat.land (Nat.shiftRight ps1 7) 1) 1
    forceN (Nat.land (Nat.shiftRight ps1 8) Check78Core.mask26) fun childIdx =>
    forceN (Nat.shiftRight ps1 34) fun ps2 =>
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
        if !isOpenT d && isLive5 fd && isOddN hd && isSealed5 12 hd fd then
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
            if Nat.ble (Nat.add childIdx 1) limit && Nat.beq got175 expMatch then
              some ps2
            else none

def stepActionCol13 (dag : C13Dag) (i B hf : Nat) (sym : Bool) (c h f py ps : Nat) :
    Option (Bool × Nat) :=
  let openAct := !(isSealed5 12 h f)
  let closeAct := !openAct && isLive5 f && isOddN h && Nat.beq py 0
  if !openAct && !closeAct then some (false, ps)
  else if sym && Nat.ble 4 c then some (true, ps)
  else
    let tB :=
      if openAct then B
      else Nat.lor B (Nat.shiftLeft (Nat.land Check5Core.evenColMask (Check5Core.rangeMask h 12)) (Nat.mul 19 c))
    let tHF :=
      if openAct then setColHF hf c (Nat.add h 1) f
      else setColHF hf c (if Nat.ble (Nat.add h 1) 12 then 12 else h) 1
    let fresh := if openAct && Nat.beq (Nat.add h 1) 12 then c else 7
    match checkReply13 dag i B hf (openAct && Nat.beq c 3) tB tHF fresh ps with
    | none => none
    | some psNext => some (true, psNext)

def check13Step (dag : C13Dag) (i s175 ps : Nat) : Option Nat :=
  forceN (Nat.land s175 Check5Core.mask133) fun B =>
  forceN (Nat.land (Nat.shiftRight s175 133) Check5Core.mask42) fun hf =>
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
       colValid13 h0 f0 && colValid13 h1 f1 && colValid13 h2 f2 &&
       colValid13 h3 f3 && colValid13 h4 f4 && colValid13 h5 f5 &&
       colValid13 h6 f6) then none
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
    if hasPy && !(poisonValid13 B 0 h0 f0 py0 && poisonValid13 B 1 h1 f1 py1 &&
                  poisonValid13 B 2 h2 f2 py2 && poisonValid13 B 3 h3 f3 py3 &&
                  poisonValid13 B 4 h4 f4 py4 && poisonValid13 B 5 h5 f5 py5 &&
                  poisonValid13 B 6 h6 f6 py6) then none
    else
      let bmBoard := boardMask19Fast 17
      let covAbove :=
        Nat.lor (Nat.lor (Nat.lor (Check5Core.rangeMask (Nat.add h0 1) 17)
                                  (Nat.shiftLeft (Check5Core.rangeMask (Nat.add h1 1) 17) 19))
                         (Nat.lor (Nat.shiftLeft (Check5Core.rangeMask (Nat.add h2 1) 17) 38)
                                  (Nat.shiftLeft (Check5Core.rangeMask (Nat.add h3 1) 17) 57)))
                (Nat.lor (Nat.lor (Nat.shiftLeft (Check5Core.rangeMask (Nat.add h4 1) 17) 76)
                                  (Nat.shiftLeft (Check5Core.rangeMask (Nat.add h5 1) 17) 95))
                         (Nat.shiftLeft (Check5Core.rangeMask (Nat.add h6 1) 17) 114))
      forceN (Nat.lor (Nat.land (Nat.shiftLeft B 1) bmBoard) covAbove) fun C =>
      if Nat.beq tag 1 then
        let ow0 := ownCol13 0 h0 f0 py0; let ow1 := ownCol13 1 h1 f1 py1
        let ow2 := ownCol13 2 h2 f2 py2; let ow3 := ownCol13 3 h3 f3 py3
        let ow4 := ownCol13 4 h4 f4 py4; let ow5 := ownCol13 5 h5 f5 py5
        let ow6 := ownCol13 6 h6 f6 py6
        let planBits := Nat.land psB 255
        if checkPlan13 B W hf C h0 h1 h2 h3 h4 h5 h6 f0 f1 f2 f3 f4 f5 f6
             py0 py1 py2 py3 py4 py5 py6 ow0 ow1 ow2 ow3 ow4 ow5 ow6 planBits then
          some (Nat.shiftRight psB 8)
        else none
      else
        let s0 := isSealed5 12 h0 f0; let s1 := isSealed5 12 h1 f1
        let s2 := isSealed5 12 h2 f2; let s3 := isSealed5 12 h3 f3
        let s4 := isSealed5 12 h4 f4; let s5 := isSealed5 12 h5 f5
        let s6 := isSealed5 12 h6 f6
        let swp0 := if s0 then ownCol13 0 h0 f0 py0 else 0
        let swp1 := if s1 then ownCol13 1 h1 f1 py1 else 0
        let swp2 := if s2 then ownCol13 2 h2 f2 py2 else 0
        let swp3 := if s3 then ownCol13 3 h3 f3 py3 else 0
        let swp4 := if s4 then ownCol13 4 h4 f4 py4 else 0
        let swp5 := if s5 then ownCol13 5 h5 f5 py5 else 0
        let swp6 := if s6 then ownCol13 6 h6 f6 py6 else 0
        let WP := Nat.lor W
          (Nat.lor (Nat.lor (Nat.lor swp0 swp1) (Nat.lor swp2 swp3))
                   (Nat.lor (Nat.lor swp4 swp5) swp6))
        let swv (se : Bool) (ow c h : Nat) : Nat :=
          if se then Nat.land ow (nextCellCol19 17 c h) else 0
        let WV := Nat.lor W
          (Nat.lor (Nat.lor (Nat.lor (swv s0 swp0 0 h0) (swv s1 swp1 1 h1))
                            (Nat.lor (swv s2 swp2 2 h2) (swv s3 swp3 3 h3)))
                   (Nat.lor (Nat.lor (swv s4 swp4 4 h4) (swv s5 swp5 5 h5))
                            (swv s6 swp6 6 h6)))
        let colExtra (se : Bool) (c h : Nat) : Nat :=
          if !se then Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) h) else 0
        let ex := Nat.lor (Nat.lor (Nat.lor (colExtra s0 0 h0) (colExtra s1 1 h1))
                                   (Nat.lor (colExtra s2 2 h2) (colExtra s3 3 h3)))
                          (Nat.lor (Nat.lor (colExtra s4 4 h4) (colExtra s5 5 h5))
                                   (colExtra s6 6 h6))
        let safeAll :=
          if !(canLit (Nat.lor WP ex) (Nat.lor WV ex) C) then true
          else if canLit WP WV C then false
          else
            let safe1 (se : Bool) (c h : Nat) : Bool :=
              if se then true
              else
                let xp := Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) h)
                !(canLit (Nat.lor WP xp) (Nat.lor WV xp) C)
            safe1 s0 0 h0 && safe1 s1 1 h1 && safe1 s2 2 h2 &&
            safe1 s3 3 h3 && safe1 s4 4 h4 && safe1 s5 5 h5 &&
            safe1 s6 6 h6
        if !safeAll then none
        else if Nat.beq tag 0 then
          let c1 := Nat.land psB 7
          let c2 := Nat.land (Nat.shiftRight psB 3) 7
          let hc1 := colH hf c1; let fc1 := colF hf c1
          let hc2 := colH hf c2; let fc2 := colF hf c2
          if Nat.ble (Nat.add c1 1) 7 && Nat.ble (Nat.add c2 1) 7 && !(Nat.beq c1 c2) &&
             !(isSealed5 12 hc1 fc1) && !(isSealed5 12 hc2 fc2) &&
             realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c1) hc1))) &&
             realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c2) hc2))) then
            some (Nat.shiftRight psB 6)
          else none
        else if Nat.beq tag 2 then
          if symBit && !(Nat.beq s175 (mirrorState175 s175)) then none
          else
            match stepActionCol13 dag i B hf symBit 0 h0 f0 py0 psB with
            | none => none | some (a0, p1) =>
            match stepActionCol13 dag i B hf symBit 1 h1 f1 py1 p1 with
            | none => none | some (a1, p2) =>
            match stepActionCol13 dag i B hf symBit 2 h2 f2 py2 p2 with
            | none => none | some (a2, p3) =>
            match stepActionCol13 dag i B hf symBit 3 h3 f3 py3 p3 with
            | none => none | some (a3, p4) =>
            match stepActionCol13 dag i B hf symBit 4 h4 f4 py4 p4 with
            | none => none | some (a4, p5) =>
            match stepActionCol13 dag i B hf symBit 5 h5 f5 py5 p5 with
            | none => none | some (a5, p6) =>
            match stepActionCol13 dag i B hf symBit 6 h6 f6 py6 p6 with
            | none => none | some (a6, p7) =>
            if a0 || a1 || a2 || a3 || a4 || a5 || a6 then some p7 else none
        else none

def checkLeafStream13 (dag : C13Dag) (i : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | rem + 1, sChunk, pStream =>
      if Nat.ble dag.numNodes i then true
      else
        forceN (Nat.land sChunk mask175) fun s175 =>
        forceN pStream fun ps =>
        match check13Step dag i s175 ps with
        | none => false
        | some pNext =>
            forceN (Nat.shiftRight sChunk 175) fun sRest =>
            checkLeafStream13 dag (Nat.add i 1) rem sRest pNext

def checkSubtree13 (dag : C13Dag) : Nat → Nat → PTree → PTree → Bool
  | _, _, .empty, .empty => true
  | 0, leafIdx, .leaf sChunk, .leaf pStream =>
      checkLeafStream13 dag (Nat.shiftLeft leafIdx dag.chunkLog) (Nat.shiftLeft 1 dag.chunkLog) sChunk pStream
  | d + 1, pref, .node sl sr, .node pl pr =>
      checkSubtree13 dag d (Nat.mul 2 pref) sl pl &&
      checkSubtree13 dag d (Nat.add (Nat.mul 2 pref) 1) sr pr
  | _, _, _, _ => false

theorem checkSubtree13_node {dag : C13Dag} {d pref : Nat} {sl sr pl pr : PTree}
    (hl : checkSubtree13 dag d (Nat.mul 2 pref) sl pl = true)
    (hr : checkSubtree13 dag d (Nat.add (Nat.mul 2 pref) 1) sr pr = true) :
    checkSubtree13 dag (d + 1) pref (.node sl sr) (.node pl pr) = true := by
  unfold checkSubtree13; rw [hl, hr]; rfl

theorem checkSubtree13_empty {dag : C13Dag} {d pref : Nat} :
    checkSubtree13 dag d pref .empty .empty = true := by
  cases d <;> rfl

def check13All (dag : C13Dag) (proofTree : PTree) : Bool :=
  Nat.ble 1 dag.numNodes &&
  checkSubtree13 dag dag.stateDepth 0 dag.stateTree proofTree

def checkOnlyRoot13 (dag : C13Dag) (root175 wm ps : Nat) : Bool :=
  if Nat.ble 7 wm then false
  else
    let B := stateB root175
    let hf := stateHF root175
    let h := colH hf wm
    let f := colF hf wm
    if isSealed5 12 h f then false
    else
      let h1 := Nat.add h 1
      let tHF := setColHF hf wm h1 f
      let fresh := if Nat.beq h1 12 then wm else 7
      match checkReply13 dag dag.numNodes B hf (Nat.beq wm 3) B tHF fresh ps with
      | some _ => true
      | none => false

end C4W7.Check1213Core
