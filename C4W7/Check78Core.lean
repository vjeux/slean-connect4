import C4W7.PackTree

/-!
# Ultra-Fast Pure-Kernel `check7` / `check8` DAG Verifier (`C4W7.Check78Core`)

Unified pure-kernel verifier for Stage 1 repeatable-block certificates:
- `C4E6` / `C4EC` (`check7`, `hasFreeInBlock = false`)
- `C4E7` (`check8`, `hasFreeInBlock = true`, supporting `mix ∈ {0, 1, 2, 3}`, `twoBlack`,
  `earlyMask`, `canUpperExtra`, and free-move-in-block reply codes `21..27`)

Design highlights (following Lean 4.34.0-rc2 kernel speed laws):
1. **Compact 196-bit packed state** (`133` bits `B` in 19-bit/col stride + `7 × 9 = 63` bits
   `(h : 5b, f : 2b, mix : 2b)`). Unknown mask `X` is uniquely determined by `(h, mix)`
   (`rows R .. min(h, R+4)-1` whenever `mix > 0`), eliminating any separate 133-bit `X` field.
2. **Zero `completes` / `blackCells` loops**: Every Black winning cell (poison `py_all`,
   `py_low`, double-threat `(c1, c2)`, Plan-B `(m, y)`, immediate win `d`) is verified directly
   by either a single `realFourLit` (when `src = 0`, i.e., `B_now` / `B & lower`) or an `O(1)`
   3-bit line witness `checkAt3` (when `src ≠ 0`, i.e., `B_low`, `B_up`, `B_mid[mc]`).
3. **Single-`canLit` fast path** covering `WP/WV` and all 7 per-column safety checks at once,
   and skipping `safeAll` on `plan` leaves.
4. **Lockstep `checkSubtree78`** streaming `stateTree` + variable-bit `proofTree`, reserving
   `PTree.get196` exclusively for child lookups (`childIdx < i`).
-/

namespace C4W7.Check78Core

open C4W7.PackTree

/-! ## Section 1: Configuration, 196-Bit State & Table Structures -/

structure C78Cfg where
  T              : Nat
  R              : Nat
  hasFreeInBlock : Bool

def C78Cfg.valid (cfg : C78Cfg) : Bool :=
  Nat.beq (Nat.land cfg.T 1) 0 &&
  Nat.ble cfg.T 18 &&
  Nat.beq (Nat.land cfg.R 1) 0 &&
  Nat.ble 2 cfg.R &&
  Nat.ble (Nat.add cfg.R 5) cfg.T

/-- Lightweight handle to a verified 196-bit state table (shared by Stage 1, 2, and 3). -/
structure StateTable196 where
  numNodes   : Nat
  chunkLog   : Nat
  stateDepth : Nat
  stateTree  : PTree

structure C78Dag where
  cfg        : C78Cfg
  numNodes   : Nat
  chunkLog   : Nat
  stateDepth : Nat
  stateTree  : PTree

def C78Dag.toTable196 (dag : C78Dag) : StateTable196 :=
  { numNodes := dag.numNodes, chunkLog := dag.chunkLog,
    stateDepth := dag.stateDepth, stateTree := dag.stateTree }

/-! ## Section 2: Bitwise Constants & 196-Bit Packing Helpers -/

def mask133 : Nat := nat_lit 0x1fffffffffffffffffffffffffffffffff
def mask63  : Nat := nat_lit 0x7fffffffffffffff
def mask196 : Nat := nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffff
def mask19  : Nat := nat_lit 0x7ffff
def mask26  : Nat := nat_lit 0x3ffffff
def evenColMask : Nat := nat_lit 0x15555 -- bits 0, 2, 4, ..., 16
def oddColMask  : Nat := nat_lit 0x2AAAA -- bits 1, 3, 5, ..., 17

/-- Force a `Nat` thunk to a reduced kernel literal before binding it into a continuation
    (converts CBN re-evaluation into O(1) CBV sharing inside Lean 4's kernel). -/
@[inline] def forceN {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (Nat.add n 1)

theorem forceN_eq {α : Type} (x : Nat) (k : Nat → α) : forceN x k = k x := by
  cases x <;> rfl

/-- Fast `PTree` lookup for 196-bit packed states (`chunkLog` recs/leaf), zero `Nat.pow`. -/
def PTree.get196 (chunkLog depth : Nat) (t : PTree) (idx : Nat) : Nat :=
  forceN idx fun idx =>
  let slotMask := Nat.sub (Nat.shiftLeft 1 chunkLog) 1
  forceN (Nat.shiftRight idx chunkLog) fun leafIdx =>
  forceN (Nat.land idx slotMask) fun slot =>
  let rec go : Nat → Nat → PTree → Nat
    | 0, _, .leaf chunk => Nat.land (Nat.shiftRight chunk (Nat.mul 196 slot)) mask196
    | d + 1, bit, .node l r =>
        if Nat.beq (Nat.land leafIdx bit) 0 then go d (Nat.shiftRight bit 1) l
        else go d (Nat.shiftRight bit 1) r
    | _, _, _ => 0
  go depth (Nat.shiftLeft 1 (Nat.sub depth 1)) t

def getTable196 : List StateTable196 → Nat → Option StateTable196
  | [], _ => none
  | t :: ts, k => if Nat.beq k 0 then some t else getTable196 ts (Nat.sub k 1)

def rangeMask (lo hi : Nat) : Nat :=
  if Nat.ble hi lo then 0
  else Nat.sub (Nat.shiftLeft 1 hi) (Nat.shiftLeft 1 lo)

def minNat (a b : Nat) : Nat := if Nat.ble a b then a else b
def isOddN (x : Nat) : Bool := Nat.beq (Nat.land x 1) 1

/-- All cells in rows `[lo, hi)` across all 7 columns (`19`-bit stride), with fast literals
    for the standard Stage-1/2 `(T, R)` values `(14, 6)` and `(18, 6)`. -/
def rowsMask19 (lo hi : Nat) : Nat :=
  if Nat.beq lo 0 && Nat.beq hi 14 then nat_lit 0xfffc1fff83fff07ffe0fffc1fff83fff
  else if Nat.beq lo 0 && Nat.beq hi 18 then nat_lit 0xffffdffffbffff7fffeffffdffffbffff
  else if Nat.beq lo 0 && Nat.beq hi 10 then nat_lit 0xffc01ff803ff007fe00ffc01ff803ff
  else if Nat.beq lo 6 && Nat.beq hi 10 then nat_lit 0xf0001e0003c00078000f0001e0003c0
  else if Nat.beq lo 6 && Nat.beq hi 14 then nat_lit 0xff001fe003fc007f800ff001fe003fc0
  else if Nat.beq lo 7 && Nat.beq hi 14 then nat_lit 0xfe001fc003f8007f000fe001fc003f80
  else if Nat.beq lo 7 && Nat.beq hi 18 then nat_lit 0xffe01ffc03ff807ff00ffe01ffc03ff80
  else
    let cm := rangeMask lo hi
    Nat.lor (Nat.lor (Nat.lor cm (Nat.shiftLeft cm 19))
                     (Nat.lor (Nat.shiftLeft cm 38) (Nat.shiftLeft cm 57)))
            (Nat.lor (Nat.lor (Nat.shiftLeft cm 76) (Nat.shiftLeft cm 95))
                     (Nat.shiftLeft cm 114))

def colH9 (hfm c : Nat) : Nat := Nat.land (Nat.shiftRight hfm (Nat.mul 9 c)) 31
def colF9 (hfm c : Nat) : Nat := Nat.land (Nat.shiftRight hfm (Nat.add (Nat.mul 9 c) 5)) 3
def colM9 (hfm c : Nat) : Nat := Nat.land (Nat.shiftRight hfm (Nat.add (Nat.mul 9 c) 7)) 3

def setColHFM (hfm c h f m : Nat) : Nat :=
  let sh := Nat.mul 9 c
  let clr := Nat.shiftLeft 511 sh
  let kept := Nat.land hfm (Nat.xor hfm (Nat.land hfm clr))
  let v := Nat.lor h (Nat.lor (Nat.shiftLeft f 5) (Nat.shiftLeft m 7))
  Nat.lor kept (Nat.shiftLeft v sh)

def packState196 (B hfm : Nat) : Nat := Nat.lor B (Nat.shiftLeft hfm 133)
def state196B (s196 : Nat) : Nat := Nat.land s196 mask133
def state196HFM (s196 : Nat) : Nat := Nat.land (Nat.shiftRight s196 133) mask63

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

def mirrorHFM (hfm : Nat) : Nat :=
  let c0 := Nat.land hfm 511
  let c1 := Nat.land (Nat.shiftRight hfm 9) 511
  let c2 := Nat.land (Nat.shiftRight hfm 18) 511
  let c3 := Nat.land (Nat.shiftRight hfm 27) 511
  let c4 := Nat.land (Nat.shiftRight hfm 36) 511
  let c5 := Nat.land (Nat.shiftRight hfm 45) 511
  let c6 := Nat.land (Nat.shiftRight hfm 54) 511
  Nat.lor (Nat.lor (Nat.lor c6 (Nat.shiftLeft c5 9))
                   (Nat.lor (Nat.shiftLeft c4 18) (Nat.shiftLeft c3 27)))
          (Nat.lor (Nat.lor (Nat.shiftLeft c2 36) (Nat.shiftLeft c1 45))
                   (Nat.shiftLeft c0 54))

def mirrorState196 (s196 : Nat) : Nat :=
  packState196 (mirrorB19 (state196B s196)) (mirrorHFM (state196HFM s196))

/-- Seal-monotonic coverage test: `sup196` covers `tgt196` iff `B`, `h`, `mix` are identical
    in every column, and in every column `sup.f == tgt.f` OR (`sup.f == SEALED (3)` and
    `tgt.f == OPEN (0)`). -/
def colCovers196 (supHFM tgtHFM c : Nat) : Bool :=
  let sh := Nat.mul 9 c
  let sv := Nat.land (Nat.shiftRight supHFM sh) 511
  let tv := Nat.land (Nat.shiftRight tgtHFM sh) 511
  if Nat.beq sv tv then true
  else
    let sf := Nat.land (Nat.shiftRight sv 5) 3
    let tf := Nat.land (Nat.shiftRight tv 5) 3
    Nat.beq sf 3 && Nat.beq tf 0 && Nat.beq (Nat.xor sv tv) 96

def covers196 (sup196 tgt196 : Nat) : Bool :=
  if Nat.beq sup196 tgt196 then true
  else
    Nat.beq (state196B sup196) (state196B tgt196) &&
    let sh := state196HFM sup196
    let th := state196HFM tgt196
    colCovers196 sh th 0 && colCovers196 sh th 1 && colCovers196 sh th 2 &&
    colCovers196 sh th 3 && colCovers196 sh th 4 && colCovers196 sh th 5 &&
    colCovers196 sh th 6

/-- `O(1)` 3-of-4 completion verifier at cell `p = 19 * c + r` along direction `dir ∈ 0..3`
    (`1, 19, 20, 18`) and offset `off ∈ 0..3`, immune to pre-existing 4-in-a-rows elsewhere in `M`. -/
def checkAt3 (M p dir off : Nat) : Bool :=
  let d :=
    if Nat.beq dir 0 then 1
    else if Nat.beq dir 1 then 19
    else if Nat.beq dir 2 then 20
    else 18
  let offD := Nat.mul off d
  if Nat.ble offD p then
    let q := Nat.sub p offD
    let full4 := Nat.lor (Nat.lor (Nat.shiftLeft 1 q) (Nat.shiftLeft 1 (Nat.add q d)))
                         (Nat.lor (Nat.shiftLeft 1 (Nat.add q (Nat.mul 2 d)))
                                  (Nat.shiftLeft 1 (Nat.add q (Nat.mul 3 d))))
    let mask3 := Nat.xor full4 (Nat.shiftLeft 1 p)
    Nat.beq (Nat.land M mask3) mask3
  else false

/-! ## Section 3: Repeatable-Block Predicates & Auxiliary Black Masks -/

def hasBit19 (m c r : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight m (Nat.add (Nat.mul 19 c) r)) 1) 1

def twoBlackCol (B R c : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight B (Nat.add (Nat.mul 19 c) R)) 3) 3

def xColMask19 (R c h m : Nat) : Nat :=
  if Nat.beq m 0 then 0
  else Nat.shiftLeft (rangeMask R (minNat h (Nat.add R 4))) (Nat.mul 19 c)

def computeX19 (R h0 h1 h2 h3 h4 h5 h6 m0 m1 m2 m3 m4 m5 m6 : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.lor (xColMask19 R 0 h0 m0) (xColMask19 R 1 h1 m1))
                   (Nat.lor (xColMask19 R 2 h2 m2) (xColMask19 R 3 h3 m3)))
          (Nat.lor (Nat.lor (xColMask19 R 4 h4 m4) (xColMask19 R 5 h5 m5))
                   (xColMask19 R 6 h6 m6))

def computeEarly19 (cfg : C78Cfg) (B h0 h1 h2 h3 h4 h5 h6 : Nat) : Nat :=
  if !cfg.hasFreeInBlock then 0
  else
    let R := cfg.R
    let R1 := Nat.add R 1
    let R2 := Nat.add R 2
    let e (c h : Nat) : Nat :=
      if Nat.beq h R2 && twoBlackCol B R c then Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) R1) else 0
    Nat.lor (Nat.lor (Nat.lor (e 0 h0) (e 1 h1)) (Nat.lor (e 2 h2) (e 3 h3)))
            (Nat.lor (Nat.lor (e 4 h4) (e 5 h5)) (e 6 h6))

def computeTbW19 (cfg : C78Cfg) (B : Nat) : Nat :=
  if !cfg.hasFreeInBlock then 0
  else
    let R := cfg.R
    let w (c : Nat) : Nat :=
      if twoBlackCol B R c then Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) R) else 0
    Nat.lor (Nat.lor (Nat.lor (w 0) (w 1)) (Nat.lor (w 2) (w 3)))
            (Nat.lor (Nat.lor (w 4) (w 5)) (w 6))

def realFourState78 (cfg : C78Cfg) (B early : Nat) : Bool :=
  if Nat.beq early 0 then realFourLit B
  else
    let lowerM := rowsMask19 0 (Nat.add cfg.R 4)
    realFourLit (Nat.land B lowerM) || realFourLit (Nat.xor B early)

/-- `tbW` holds the extra White cells of row `R`: the `twoBlack` columns (check8) and, while a plan whose
    winning cell lies in row `R+4` is running, the columns flipped inside the block above a Black stone. -/
def canUpperExtra78 (cfg : C78Cfg) (P tbW C : Nat) : Bool :=
  if Nat.beq tbW 0 then false
  else
    let upM := rowsMask19 cfg.R cfg.T
    flatLit (Nat.land (Nat.lor P tbW) upM) (Nat.land (Nat.lor C tbW) upM)

def can78 (cfg : C78Cfg) (P V C tbW : Nat) : Bool :=
  forceN P fun P => forceN V fun V => forceN C fun C =>
  canLit P V C || canUpperExtra78 cfg P tbW C

def inBlock78 (cfg : C78Cfg) (B c h f m : Nat) : Bool :=
  if !(Nat.beq f 0) then false
  else
    let R := cfg.R
    if Nat.beq h R then true
    else if Nat.beq h (Nat.add R 1) then
      !(Nat.beq m 0) || hasBit19 B c R
    else if cfg.hasFreeInBlock && Nat.beq h (Nat.add R 2) then
      !(Nat.beq m 0) || twoBlackCol B R c
    else false

def answered78 (cfg : C78Cfg) (B c h f m : Nat) : Bool :=
  !(Nat.beq f 0) || Nat.ble cfg.T h || inBlock78 cfg B c h f m

def live78 (T h f : Nat) : Bool :=
  (Nat.beq f 0 || Nat.beq f 3) && Nat.ble (Nat.add h 1) T

def colValid78 (cfg : C78Cfg) (B c h f m : Nat) : Bool :=
  let T := cfg.T
  let R := cfg.R
  Nat.ble h T &&
  (if cfg.hasFreeInBlock then true else Nat.ble m 1) &&
  (if !(Nat.beq m 0) then Nat.ble (Nat.add R 1) h else true) &&
  (if Nat.ble 2 m then Nat.ble (Nat.add R 2) h else true) &&
  (if Nat.beq f 1 then Nat.beq h T else true) &&
  (if Nat.beq f 2 then isOddN h else true) &&
  (if Nat.beq f 0 && Nat.ble (Nat.add R 2) h && Nat.ble h (Nat.add R 4) then
     inBlock78 cfg B c h f m
   else true) &&
  (if Nat.beq f 0 && Nat.beq h (Nat.add R 1) then
     !(Nat.beq m 0) || hasBit19 B c R
   else true)

/-- Auxiliary Black bitboards for `mix` / `early` cell witnesses (built lazily only when needed). -/
def buildBLow (cfg : C78Cfg) (B hfm : Nat) : Nat :=
  let R := cfg.R
  let lowerM := rowsMask19 0 (Nat.add R 4)
  let addCol (c : Nat) : Nat :=
    let m := colM9 hfm c
    if Nat.beq m 0 then 0
    else if Nat.beq m 2 then
      Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) R))
              (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (Nat.add R 2)))
    else Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (Nat.add R 1))
  Nat.lor (Nat.land B lowerM)
    (Nat.lor (Nat.lor (Nat.lor (addCol 0) (addCol 1)) (Nat.lor (addCol 2) (addCol 3)))
             (Nat.lor (Nat.lor (addCol 4) (addCol 5)) (addCol 6)))

def buildBUp (cfg : C78Cfg) (B early hfm : Nat) : Nat :=
  let R := cfg.R
  let R5 := Nat.add R 5
  let up1M := rowsMask19 (Nat.add R 1) cfg.T
  let addCol (c : Nat) : Nat :=
    let h := colH9 hfm c
    let m := colM9 hfm c
    if Nat.ble R5 h && !(Nat.beq m 0) then
      let row := if Nat.beq m 1 then Nat.add R 2 else Nat.add R 3
      Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) row)
    else 0
  Nat.lor (Nat.land (Nat.xor B early) up1M)
    (Nat.lor (Nat.lor (Nat.lor (addCol 0) (addCol 1)) (Nat.lor (addCol 2) (addCol 3)))
             (Nat.lor (Nat.lor (addCol 4) (addCol 5)) (addCol 6)))

def buildBMid (cfg : C78Cfg) (B hfm mc : Nat) : Nat :=
  let R := cfg.R
  let R5 := Nat.add R 5
  let blkCol := rangeMask R (Nat.add R 4)
  let passCol (c : Nat) : Nat :=
    if Nat.ble R5 (colH9 hfm c) then
      let cm :=
        if cfg.hasFreeInBlock && twoBlackCol B R c then
          Nat.sub blkCol (Nat.shiftLeft 1 R)
        else blkCol
      Nat.shiftLeft cm (Nat.mul 19 c)
    else 0
  let passed :=
    Nat.lor (Nat.lor (Nat.lor (passCol 0) (passCol 1)) (Nat.lor (passCol 2) (passCol 3)))
            (Nat.lor (Nat.lor (passCol 4) (passCol 5)) (passCol 6))
  let shMc := Nat.mul 19 mc
  let extra :=
    if Nat.beq (colM9 hfm mc) 2 then
      Nat.lor (Nat.shiftLeft 1 (Nat.add shMc (Nat.add R 2)))
              (Nat.shiftLeft 1 (Nat.add shMc (Nat.add R 3)))
    else Nat.shiftLeft 1 (Nat.add shMc (Nat.add R 2))
  Nat.lor (Nat.land B passed) extra

/-- Verify a single Black winning cell `(c, r)` from proof stream `ps`.
    - `needNow`: if `true`, cell must belong to `k.now` (forbids `B_mid`, and for `B_up` requires `r ∉ R..R+3`).
    - Reads `src` (2 bits if `needNow` else 4 bits); if `src ≠ 0`, also reads `(dir : 2b, off : 2b)`.
    Returns `some (src, ps')` on success. -/
def verifyBlackCell78 (cfg : C78Cfg) (B early hfm : Nat) (anyMixOrEarly : Bool)
    (needNow : Bool) (c r ps : Nat) : Option (Nat × Nat) :=
  let R := cfg.R
  let h := colH9 hfm c
  let m := colM9 hfm c
  let inMixBlk := !(Nat.beq m 0) && Nat.ble R r && Nat.ble (Nat.add r 1) (Nat.add R 4)
  if Nat.ble cfg.T r || Nat.ble (Nat.add r 1) h || inMixBlk then none
  else
    let src := if needNow then Nat.land ps 3 else Nat.land ps 15
    let ps1 := if needNow then Nat.shiftRight ps 2 else Nat.shiftRight ps 4
    let p := Nat.add (Nat.mul 19 c) r
    if Nat.beq src 0 then
      if realFourLit (Nat.lor (Nat.xor B early) (Nat.shiftLeft 1 p)) then some (0, ps1)
      else none
    else
      let dir := Nat.land ps1 3
      let off := Nat.land (Nat.shiftRight ps1 2) 3
      let ps2 := Nat.shiftRight ps1 4
      if Nat.beq src 1 then
        if Nat.ble (Nat.add r 1) (Nat.add R 4) &&
           checkAt3 (buildBLow cfg B hfm) p dir off then some (1, ps2)
        else none
      else if Nat.beq src 2 then
        let okRow := !needNow || Nat.ble (Nat.add r 1) R || Nat.ble (Nat.add R 4) r
        if anyMixOrEarly && okRow &&
           checkAt3 (buildBUp cfg B early hfm) p dir off then some (2, ps2)
        else none
      else if !needNow && anyMixOrEarly && Nat.ble 3 src && Nat.ble src 9 then
        let mc := Nat.sub src 3
        let mmc := colM9 hfm mc
        let okMc := Nat.beq mmc 1 || (cfg.hasFreeInBlock && Nat.beq mmc 2)
        if okMc && Nat.ble R r && Nat.ble (Nat.add r 1) (Nat.add R 4) &&
           checkAt3 (buildBMid cfg B hfm mc) p dir off then some (src, ps2)
        else none
      else none

/-- Fast-path poison validation when `hasExtPy = false`: `py` is in `B_now`, and if `py < R+4`
    it is ALSO in `B & lowerMask` (so `pyLow = py`). -/
def fastPoisonValid78 (cfg : C78Cfg) (B early c h f m py : Nat) : Bool :=
  if Nat.beq py 0 then true
  else
    let R := cfg.R
    let inMixBlk := !(Nat.beq m 0) && Nat.ble R py && Nat.ble (Nat.add py 1) (Nat.add R 4)
    if !live78 cfg.T h f || Nat.ble py h || Nat.ble cfg.T py ||
       Nat.beq (Nat.land py 1) (Nat.land h 1) || inMixBlk then false
    else
      let bit := Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) py)
      if Nat.ble (Nat.add py 1) (Nat.add R 4) then
        realFourLit (Nat.lor (Nat.land B (rowsMask19 0 (Nat.add R 4))) bit)
      else
        realFourLit (Nat.lor (Nat.xor B early) bit)

/-- General poison decoder for column `c` when `hasExtPy = true`.
    Returns `some (pyAll, pyLow, ps')`. -/
def readExtPoisonCol78 (cfg : C78Cfg) (B early hfm : Nat) (anyMixOrEarly : Bool)
    (c h f m ps : Nat) : Option (Nat × Nat × Nat) :=
  let py := Nat.land ps 31
  let ps1 := Nat.shiftRight ps 5
  if Nat.beq py 0 then some (0, 0, ps1)
  else
    if !live78 cfg.T h f || Nat.ble py h || Nat.ble cfg.T py ||
       Nat.beq (Nat.land py 1) (Nat.land h 1) then none
    else
      match verifyBlackCell78 cfg B early hfm anyMixOrEarly false c py ps1 with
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
                  if checkAt3 (buildBLow cfg B hfm) pL dirL offL then
                    some (py, pyL, Nat.shiftRight ps4 4)
                  else none

/-! ## Section 4: `own`, `nextCell`, `canLeave`, `tempo`, and `plan` -/

def ownCol78 (cfg : C78Cfg) (c h f m : Nat) (inBlk : Bool) (pyAll pyLow : Nat) (final : Bool) : Nat :=
  let T := cfg.T
  let R4 := Nat.add cfg.R 4
  let colMask :=
    if Nat.beq f 1 then 0
    else if Nat.beq f 2 then rangeMask h (Nat.sub T 1)
    else
      let any := if Nat.beq pyAll 0 then 99 else pyAll
      let low := if Nat.ble R4 any then any else if Nat.beq pyLow 0 then 99 else pyLow
      let par := if isOddN h then oddColMask else evenColMask
      let p0 := Nat.land par (rangeMask h (minNat low R4))
      let p1 :=
        if Nat.ble R4 any && (final || !inBlk) then
          Nat.lor p0 (Nat.land par (rangeMask h (minNat any T)))
        else p0
      let p2 :=
        if live78 T h f && isOddN h then
          let topBit := Nat.shiftLeft 1 (Nat.sub T 1)
          Nat.sub p1 (Nat.land p1 topBit)
        else p1
      if !(Nat.beq m 0) then Nat.lor p2 (rangeMask h R4) else p2
  Nat.shiftLeft colMask (Nat.mul 19 c)

def nextCell78 (cfg : C78Cfg) (c h m : Nat) : Nat :=
  if Nat.ble cfg.T h || (!(Nat.beq m 0) && Nat.ble (Nat.add h 1) (Nat.add cfg.R 4)) then 0
  else Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) h)

def leaveTarget78 (R h : Nat) : Nat :=
  if Nat.beq h (Nat.add R 1) then Nat.add R 5 else Nat.add R 4

def canLeave78 (R h pyAll : Nat) (inBlk : Bool) : Bool :=
  if !inBlk then false
  else
    let tgt := leaveTarget78 R h
    Nat.beq pyAll 0 || Nat.ble tgt pyAll

def tempoGetU (U0 U1 U2 U3 U4 U5 U6 f : Nat) : Nat :=
  if Nat.ble f 3 then
    if Nat.ble f 1 then (if Nat.beq f 0 then U0 else U1)
    else (if Nat.beq f 2 then U2 else U3)
  else
    if Nat.beq f 4 then U4 else if Nat.beq f 5 then U5 else U6

/-- Extra row-`R` cells in force after column `f` has been flipped (`Rw = 0`: none can appear). -/
def tempoE78 (Rw E f : Nat) : Nat :=
  if Nat.beq Rw 0 then E
  else Nat.lor E (Nat.land Rw (Nat.shiftLeft mask19 (Nat.mul 19 f)))

def tempoTryF78 (cfg : C78Cfg) (U0 U1 U2 U3 U4 U5 U6 C Rw : Nat)
    (recCall : Nat → Nat → Nat → Nat → Nat → Bool) (rest bo P V E : Nat) : Nat → Bool
  | 0 => false
  | f + 1 =>
      let bitF := Nat.shiftLeft 1 f
      let okHere :=
        if !(Nat.beq (Nat.land (Nat.lor rest bo) bitF) 0) then
          forceN (Nat.lor P (tempoGetU U0 U1 U2 U3 U4 U5 U6 f)) fun Q =>
          forceN (tempoE78 Rw E f) fun E' =>
          !(flatLit Q C || canUpperExtra78 cfg Q E' C) &&
          recCall
            (Nat.sub rest (Nat.land rest bitF))
            (Nat.sub bo (Nat.land bo bitF)) Q V E'
        else false
      okHere || tempoTryF78 cfg U0 U1 U2 U3 U4 U5 U6 C Rw recCall rest bo P V E f

def tempoCheckW78 (cfg : C78Cfg) (hfm U0 U1 U2 U3 U4 U5 U6 C Rw : Nat)
    (recCall : Nat → Nat → Nat → Nat → Nat → Bool) (both bo P0 V0 E : Nat) : Nat → Bool
  | 0 => true
  | w + 1 =>
      let bitW := Nat.shiftLeft 1 w
      if !(Nat.beq (Nat.land both bitW) 0) then
        let rest := Nat.sub both bitW
        let hw := colH9 hfm w
        let top := Nat.sub cfg.T 1
        let topBit := Nat.shiftLeft 1 (Nat.add (Nat.mul 19 w) top)
        let P := if isOddN hw then Nat.lor P0 topBit else P0
        let V := if isOddN hw && Nat.beq hw top then Nat.lor V0 topBit else V0
        if can78 cfg P V C E then false
        else tempoTryF78 cfg U0 U1 U2 U3 U4 U5 U6 C Rw recCall rest bo P V E 7 &&
             tempoCheckW78 cfg hfm U0 U1 U2 U3 U4 U5 U6 C Rw recCall both bo P0 V0 E w
      else tempoCheckW78 cfg hfm U0 U1 U2 U3 U4 U5 U6 C Rw recCall both bo P0 V0 E w

def tempoCheck78 (cfg : C78Cfg) (hfm U0 U1 U2 U3 U4 U5 U6 C Rw : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, both, _, _, _, _ => Nat.beq both 0
  | fuel + 1, both, bo, P0, V0, E =>
      if Nat.beq both 0 then true
      else tempoCheckW78 cfg hfm U0 U1 U2 U3 U4 U5 U6 C Rw
        (tempoCheck78 cfg hfm U0 U1 U2 U3 U4 U5 U6 C Rw fuel) both bo P0 V0 E 7

/-- Row-`R` cell of a column (`≠ m`) that stands on a Black stone in the first row of the block (`h = R+1`).
    Once such a column is flipped, White may own row `R + 2k` there. -/
def rowRCol78 (R B hfm m c : Nat) : Nat :=
  if !(Nat.beq c m) && Nat.beq (colH9 hfm c) (Nat.add R 1) && hasBit19 B c R then
    Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) R)
  else 0

/-- The same cell when the column is flipped already. -/
def rowRNow78 (R B hfm m c : Nat) : Nat :=
  if Nat.beq (colF9 hfm c) 2 then rowRCol78 R B hfm m c else 0

def rowRAll78 (R B hfm m : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.lor (rowRCol78 R B hfm m 0) (rowRCol78 R B hfm m 1))
                   (Nat.lor (rowRCol78 R B hfm m 2) (rowRCol78 R B hfm m 3)))
          (Nat.lor (Nat.lor (rowRCol78 R B hfm m 4) (rowRCol78 R B hfm m 5)) (rowRCol78 R B hfm m 6))

def rowRFlipped78 (R B hfm m : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.lor (rowRNow78 R B hfm m 0) (rowRNow78 R B hfm m 1))
                   (Nat.lor (rowRNow78 R B hfm m 2) (rowRNow78 R B hfm m 3)))
          (Nat.lor (Nat.lor (rowRNow78 R B hfm m 4) (rowRNow78 R B hfm m 5)) (rowRNow78 R B hfm m 6))

def checkPlan78 (cfg : C78Cfg) (B W X early hfm C tbW : Nat) (anyMixOrEarly : Bool)
    (h0 h1 h2 h3 h4 h5 h6 f0 f1 f2 f3 f4 f5 f6 m0 m1 m2 m3 m4 m5 m6 : Nat)
    (ib0 ib1 ib2 ib3 ib4 ib5 ib6 : Bool)
    (pa0 pa1 pa2 pa3 pa4 pa5 pa6 pl0 pl1 pl2 pl3 pl4 pl5 pl6 ps : Nat) : Option Nat :=
  let mode := Nat.land ps 1
  let m := Nat.land (Nat.shiftRight ps 1) 7
  let ps1 := Nat.shiftRight ps 4
  if Nat.ble 7 m then none
  else
    let T := cfg.T
    let Tm1 := Nat.sub T 1
    let ow0 := ownCol78 cfg 0 h0 f0 m0 ib0 pa0 pl0 true
    let ow1 := ownCol78 cfg 1 h1 f1 m1 ib1 pa1 pl1 true
    let ow2 := ownCol78 cfg 2 h2 f2 m2 ib2 pa2 pl2 true
    let ow3 := ownCol78 cfg 3 h3 f3 m3 ib3 pa3 pl3 true
    let ow4 := ownCol78 cfg 4 h4 f4 m4 ib4 pa4 pl4 true
    let ow5 := ownCol78 cfg 5 h5 f5 m5 ib5 pa5 pl5 true
    let ow6 := ownCol78 cfg 6 h6 f6 m6 ib6 pa6 pl6 true
    forceN ow0 fun ow0 => forceN ow1 fun ow1 => forceN ow2 fun ow2 =>
    forceN ow3 fun ow3 => forceN ow4 fun ow4 => forceN ow5 fun ow5 => forceN ow6 fun ow6 =>
    let U0 := Nat.shiftLeft (rangeMask h0 Tm1) 0
    let U1 := Nat.shiftLeft (rangeMask h1 Tm1) 19
    let U2 := Nat.shiftLeft (rangeMask h2 Tm1) 38
    let U3 := Nat.shiftLeft (rangeMask h3 Tm1) 57
    let U4 := Nat.shiftLeft (rangeMask h4 Tm1) 76
    let U5 := Nat.shiftLeft (rangeMask h5 Tm1) 95
    let U6 := Nat.shiftLeft (rangeMask h6 Tm1) 114
    let mkOdd (c h f : Nat) : Nat := if live78 T h f && isOddN h then Nat.shiftLeft 1 c else 0
    let mkFrz (c h f pa : Nat) : Nat :=
      if live78 T h f && isOddN h && !(Nat.beq pa 0) then Nat.shiftLeft 1 c else 0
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
          (Nat.lor (Nat.lor (Nat.lor (Nat.land ow0 (nextCell78 cfg 0 h0 m0))
                                     (Nat.land ow1 (nextCell78 cfg 1 h1 m1)))
                            (Nat.lor (Nat.land ow2 (nextCell78 cfg 2 h2 m2))
                                     (Nat.land ow3 (nextCell78 cfg 3 h3 m3))))
                   (Nat.lor (Nat.lor (Nat.land ow4 (nextCell78 cfg 4 h4 m4))
                                     (Nat.land ow5 (nextCell78 cfg 5 h5 m5)))
                            (Nat.land ow6 (nextCell78 cfg 6 h6 m6))))) fun V =>
        if !(can78 cfg P V C tbW) &&
           tempoCheck78 cfg hfm U0 U1 U2 U3 U4 U5 U6 C 0 4 bothBase (Nat.sub frz bitM) P V tbW then
          some ps1
        else none
    else
      let y := Nat.land ps1 31
      let ps2 := Nat.shiftRight ps1 5
      let hm := colH9 hfm m
      let fm := colF9 hfm m
      let mm := colM9 hfm m
      let R := cfg.R
      let R4 := Nat.add R 4
      if answered78 cfg B m hm fm mm || isOddN hm ||
         Nat.ble y (Nat.add hm 1) || Nat.ble T y || isOddN y ||
         (Nat.ble R y && Nat.ble (Nat.add y 1) R4) then none
      else
        match verifyBlackCell78 cfg B early hfm anyMixOrEarly true m y ps2 with
        | none => none
        | some (_, ps3) =>
            let shM := Nat.mul 19 m
            let mineCol := Nat.lor (Nat.land evenColMask (rangeMask hm (Nat.sub y 1)))
                                   (Nat.shiftLeft 1 (Nat.sub y 1))
            forceN (Nat.shiftLeft mineCol shM) fun mine =>
            let Um := Nat.shiftLeft (rangeMask hm y) shM
            let pickOw (c ow : Nat) : Nat := if Nat.beq c m then 0 else ow
            let pickV (c ow h mc : Nat) : Nat :=
              if Nat.beq c m then 0 else Nat.land ow (nextCell78 cfg c h mc)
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
            -- Winning cell in the first row above the block: White's last stone there may stand on a White stone,
            -- so lines that lie inside the block and end in it are checked with the extra row-`R` cells too.
            let hot := Nat.beq y R4
            forceN (if hot then rowRAll78 R B hfm m else 0) fun Rw =>
            forceN (if hot then Nat.lor tbW (rowRFlipped78 R B hfm m) else tbW) fun E0 =>
            if can78 cfg Q VV C2 E0 then none
            else
              let U0' := if Nat.beq m 0 then Um else U0
              let U1' := if Nat.beq m 1 then Um else U1
              let U2' := if Nat.beq m 2 then Um else U2
              let U3' := if Nat.beq m 3 then Um else U3
              let U4' := if Nat.beq m 4 then Um else U4
              let U5' := if Nat.beq m 5 then Um else U5
              let U6' := if Nat.beq m 6 then Um else U6
              if tempoCheck78 cfg hfm U0' U1' U2' U3' U4' U5' U6' C2 Rw 4
                   (Nat.lor bothBase (Nat.shiftLeft 1 m)) frz Q VV E0 then
                some ps3
              else none

/-! ## Section 5: Transitions (`climb`, `seal`, `late`, `free_`) & Step Verifier -/

def climbCol19 (R B hfm c last : Nat) : Nat × Nat :=
  let h := colH9 hfm c
  let f := colF9 hfm c
  let m := colM9 hfm c
  if Nat.ble (Nat.add last 1) h then (B, hfm)
  else
    let parMask := if isOddN h then evenColMask else oddColMask
    let span := rangeMask h (Nat.add last 1)
    let spanEff :=
      if Nat.beq m 0 then span
      else
        let blk := rangeMask R (Nat.add R 4)
        Nat.sub span (Nat.land span blk)
    let addB := Nat.shiftLeft (Nat.land parMask spanEff) (Nat.mul 19 c)
    (Nat.lor B addB, setColHFM hfm c (Nat.add last 1) f m)

def applySealMask9 (hfm mask : Nat) : Option Nat :=
  if Nat.beq mask 0 then some hfm
  else
    let rec go (c cur rem : Nat) : Option Nat :=
      match c with
      | 0 => some cur
      | c' + 1 =>
          if Nat.beq (Nat.land rem 1) 1 then
            let idx := Nat.sub 6 c'
            if Nat.beq (colF9 cur idx) 0 then
              go c' (setColHFM cur idx (colH9 cur idx) 3 (colM9 cur idx)) (Nat.shiftRight rem 1)
            else none
          else go c' cur (Nat.shiftRight rem 1)
    go 7 hfm mask

def checkChild196 (dag : C78Dag) (limit : Nat) (childB childHFM ps : Nat) : Option Nat :=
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

def realFourOfState78 (cfg : C78Cfg) (B hfm : Nat) : Bool :=
  let early := computeEarly19 cfg B (colH9 hfm 0) (colH9 hfm 1) (colH9 hfm 2)
                                    (colH9 hfm 3) (colH9 hfm 4) (colH9 hfm 5) (colH9 hfm 6)
  realFourState78 cfg B early

def anyMixInHFM (hfm : Nat) : Bool :=
  !(Nat.beq (colM9 hfm 0) 0) || !(Nat.beq (colM9 hfm 1) 0) || !(Nat.beq (colM9 hfm 2) 0) ||
  !(Nat.beq (colM9 hfm 3) 0) || !(Nat.beq (colM9 hfm 4) 0) || !(Nat.beq (colM9 hfm 5) 0) ||
  !(Nat.beq (colM9 hfm 6) 0)

/-- Verify Black's reply after White has executed action `(kind, c)` producing `(tB, tHFM, fresh)`.
    When `bChanged = false` (White open drop), `tB = B` and `tEarly = early` already passed
    `!realFourState78`, avoiding a redundant `realFourLit` scan on every open action. -/
def checkReply78 (dag : C78Dag) (limit : Nat) (bChanged : Bool) (earlyIn tB tHFM fresh ps : Nat) : Option Nat :=
  forceN ps fun ps =>
  forceN tB fun tB =>
  forceN tHFM fun tHFM =>
  let cfg := dag.cfg
  let T := cfg.T
  let R := cfg.R
  let tEarly :=
    if !bChanged then earlyIn
    else computeEarly19 cfg tB (colH9 tHFM 0) (colH9 tHFM 1) (colH9 tHFM 2)
                               (colH9 tHFM 3) (colH9 tHFM 4) (colH9 tHFM 5) (colH9 tHFM 6)
  if bChanged && realFourState78 cfg tB tEarly then none
  else
    let isOpenT (d : Nat) : Bool :=
      let hd := colH9 tHFM d
      let fd := colF9 tHFM d
      let md := colM9 tHFM d
      Nat.beq fd 0 && Nat.ble (Nat.add hd 1) T &&
      (!inBlock78 cfg tB d hd fd md || Nat.beq d fresh)
    forceN (Nat.land ps 31) fun r =>
    forceN (Nat.shiftRight ps 5) fun ps1 =>
    if Nat.beq r 31 then
      let d := Nat.land ps1 7
      let ps2 := Nat.shiftRight ps1 3
      if Nat.ble 7 d || !isOpenT d then none
      else
        let hd := colH9 tHFM d
        let anyT := anyMixInHFM tHFM || !(Nat.beq tEarly 0)
        match verifyBlackCell78 cfg tB tEarly tHFM anyT true d hd ps2 with
        | none => none
        | some (_, ps3) => some ps3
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
          | some sHFM => checkChild196 dag limit rB sHFM ps2
      else if Nat.ble (Nat.add r 1) 14 then
        let d := Nat.sub r 7
        let hd := colH9 tHFM d
        let fd := colF9 tHFM d
        let md := colM9 tHFM d
        if isOpenT d || !live78 T hd fd || !isOddN hd ||
           !(Nat.beq fd 3 || inBlock78 cfg tB d hd fd md) then none
        else
          let rHFM := setColHFM tHFM d hd 2 md
          match applySealMask9 rHFM sealM with
          | none => none
          | some sHFM => checkChild196 dag limit tB sHFM ps2
      else if Nat.ble (Nat.add r 1) 21 then
        let d := Nat.sub r 14
        let hd := colH9 tHFM d
        let fd := colF9 tHFM d
        let md := colM9 tHFM d
        if isOpenT d || !inBlock78 cfg tB d hd fd md || !(Nat.beq hd R) ||
           !(Nat.beq md 0) then none
        else
          match applySealMask9 tHFM sealM with
          | none => none
          | some baseHFM =>
              let fd' := colF9 baseHFM d
              -- Case 1: Black stone at row R
              let p1B := Nat.lor tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) R))
              let p1H := setColHFM baseHFM d (Nat.add R 1) fd' 0
              let psA :=
                if realFourOfState78 cfg p1B p1H then some ps2
                else checkChild196 dag limit p1B p1H ps2
              match psA with
              | none => none
              | some ps3 =>
                  -- Case 2: climb to R+3 then Black at R+4
                  let (cB, cH) := climbCol19 R tB baseHFM d (Nat.add R 3)
                  let p2B := Nat.lor cB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) (Nat.add R 4)))
                  let p2H := setColHFM cH d (Nat.add R 5) fd' 0
                  let psB :=
                    if realFourOfState78 cfg p2B p2H then some ps3
                    else checkChild196 dag limit p2B p2H ps3
                  match psB with
                  | none => none
                  | some ps4 =>
                      -- Case 3: strictly inside the block (mix = 1, h = R+1)
                      let p3H := setColHFM baseHFM d (Nat.add R 1) fd' 1
                      checkChild196 dag limit tB p3H ps4
      else if cfg.hasFreeInBlock && Nat.ble (Nat.add r 1) 28 then
        let d := Nat.sub r 21
        let hd := colH9 tHFM d
        let fd := colF9 tHFM d
        let md := colM9 tHFM d
        if isOpenT d || !inBlock78 cfg tB d hd fd md || !(Nat.beq hd (Nat.add R 1)) then none
        else
          match applySealMask9 tHFM sealM with
          | none => none
          | some baseHFM =>
              let fd' := colF9 baseHFM d
              -- Case 1 (only if mix == 0): Black at row R+1 (twoBlack!)
              let psA :=
                if !(Nat.beq md 0) then some ps2
                else
                  let p1B := Nat.lor tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) (Nat.add R 1)))
                  let p1H := setColHFM baseHFM d (Nat.add R 2) fd' 0
                  if realFourOfState78 cfg p1B p1H then some ps2
                  else checkChild196 dag limit p1B p1H ps2
              match psA with
              | none => none
              | some ps3 =>
                  -- Case 2: climb to R+4 then Black at R+5
                  let (cB, cH) := climbCol19 R tB baseHFM d (Nat.add R 4)
                  let p2B := Nat.lor cB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) (Nat.add R 5)))
                  let p2H := setColHFM cH d (Nat.add R 6) fd' md
                  let psB :=
                    if realFourOfState78 cfg p2B p2H then some ps3
                    else checkChild196 dag limit p2B p2H ps3
                  match psB with
                  | none => none
                  | some ps4 =>
                      -- Case 3: strictly inside block (clear B at R, h = R+2, mix |= 2)
                      let bitR := Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) R)
                      let p3B := Nat.sub tB (Nat.land tB bitR)
                      let p3H := setColHFM baseHFM d (Nat.add R 2) fd' (Nat.lor md 2)
                      checkChild196 dag limit p3B p3H ps4
      else none

/-- Process column `c` for an internal node (`only == 255`). -/
def stepActionCol78 (dag : C78Dag) (i B early hfm : Nat) (sym : Bool)
    (c h f m : Nat) (ans inBlk : Bool) (pyAll ps : Nat) : Option (Bool × Nat) :=
  let cfg := dag.cfg
  let T := cfg.T
  let R := cfg.R
  let openAct := !ans
  let closeAct := ans && Nat.beq f 3 && live78 T h f && isOddN h && Nat.beq pyAll 0
  let leaveAct := ans && !closeAct && canLeave78 R h pyAll inBlk
  if !openAct && !closeAct && !leaveAct then some (false, ps)
  else if sym && Nat.ble 4 c then some (true, ps)
  else
    let (tB, tHFM, fresh) :=
      if openAct then
        let h1 := Nat.add h 1
        (B, setColHFM hfm c h1 f m, if Nat.beq h1 R then c else 7)
      else if closeAct then
        let (cB, cH) := climbCol19 R B hfm c (Nat.sub T 1)
        (cB, setColHFM cH c T 1 m, 7)
      else
        let tgt := leaveTarget78 R h
        let (cB, cH) := climbCol19 R B hfm c tgt
        (cB, cH, 7)
    match checkReply78 dag i (!openAct) early tB tHFM fresh ps with
    | none => none
    | some psNext => some (true, psNext)

/-- Verify ONE state `(i, s196)` against proof stream `ps`; returns `some ps'` on success. -/
def check78Step (dag : C78Dag) (i s196 ps : Nat) : Option Nat :=
  let cfg := dag.cfg
  let T := cfg.T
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
       colValid78 cfg B 0 h0 f0 m0 && colValid78 cfg B 1 h1 f1 m1 &&
       colValid78 cfg B 2 h2 f2 m2 && colValid78 cfg B 3 h3 f3 m3 &&
       colValid78 cfg B 4 h4 f4 m4 && colValid78 cfg B 5 h5 f5 m5 &&
       colValid78 cfg B 6 h6 f6 m6) then none
  else
    forceN (computeEarly19 cfg B h0 h1 h2 h3 h4 h5 h6) fun early =>
    if realFourState78 cfg B early then none
    else
      forceN (Nat.xor (Nat.xor occ B) X) fun W =>
      let anyMixOrEarly := !(Nat.beq X 0) || !(Nat.beq early 0)
      forceN (computeTbW19 cfg B) fun tbW =>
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
          if fastPoisonValid78 cfg B early 0 h0 f0 m0 p0 &&
             fastPoisonValid78 cfg B early 1 h1 f1 m1 p1 &&
             fastPoisonValid78 cfg B early 2 h2 f2 m2 p2 &&
             fastPoisonValid78 cfg B early 3 h3 f3 m3 p3 &&
             fastPoisonValid78 cfg B early 4 h4 f4 m4 p4 &&
             fastPoisonValid78 cfg B early 5 h5 f5 m5 p5 &&
             fastPoisonValid78 cfg B early 6 h6 f6 m6 p6 then
            forceN (Nat.shiftRight psA 35) fun psNext =>
            some (p0, p1, p2, p3, p4, p5, p6, p0, p1, p2, p3, p4, p5, p6, psNext)
          else none
        else
          match readExtPoisonCol78 cfg B early hfm anyMixOrEarly 0 h0 f0 m0 psA with
          | none => none | some (pa0, pl0, q1) =>
          match readExtPoisonCol78 cfg B early hfm anyMixOrEarly 1 h1 f1 m1 q1 with
          | none => none | some (pa1, pl1, q2) =>
          match readExtPoisonCol78 cfg B early hfm anyMixOrEarly 2 h2 f2 m2 q2 with
          | none => none | some (pa2, pl2, q3) =>
          match readExtPoisonCol78 cfg B early hfm anyMixOrEarly 3 h3 f3 m3 q3 with
          | none => none | some (pa3, pl3, q4) =>
          match readExtPoisonCol78 cfg B early hfm anyMixOrEarly 4 h4 f4 m4 q4 with
          | none => none | some (pa4, pl4, q5) =>
          match readExtPoisonCol78 cfg B early hfm anyMixOrEarly 5 h5 f5 m5 q5 with
          | none => none | some (pa5, pl5, q6) =>
          match readExtPoisonCol78 cfg B early hfm anyMixOrEarly 6 h6 f6 m6 q6 with
          | none => none | some (pa6, pl6, q7) =>
          some (pa0, pa1, pa2, pa3, pa4, pa5, pa6, pl0, pl1, pl2, pl3, pl4, pl5, pl6, q7)
      match poisons with
      | none => none
      | some (pa0, pa1, pa2, pa3, pa4, pa5, pa6, pl0, pl1, pl2, pl3, pl4, pl5, pl6, psB) =>
          let bmT := rowsMask19 0 T
          let covAbove :=
            Nat.lor (Nat.lor (Nat.lor (rangeMask (Nat.add h0 1) T)
                                      (Nat.shiftLeft (rangeMask (Nat.add h1 1) T) 19))
                             (Nat.lor (Nat.shiftLeft (rangeMask (Nat.add h2 1) T) 38)
                                      (Nat.shiftLeft (rangeMask (Nat.add h3 1) T) 57)))
                    (Nat.lor (Nat.lor (Nat.shiftLeft (rangeMask (Nat.add h4 1) T) 76)
                                      (Nat.shiftLeft (rangeMask (Nat.add h5 1) T) 95))
                             (Nat.shiftLeft (rangeMask (Nat.add h6 1) T) 114))
          let covMix :=
            if Nat.beq X 0 then 0
            else
              let rm := rangeMask (Nat.add R 1) (Nat.add R 4)
              let cm (c m : Nat) : Nat := if Nat.beq m 0 then 0 else Nat.shiftLeft rm (Nat.mul 19 c)
              Nat.lor (Nat.lor (Nat.lor (cm 0 m0) (cm 1 m1)) (Nat.lor (cm 2 m2) (cm 3 m3)))
                      (Nat.lor (Nat.lor (cm 4 m4) (cm 5 m5)) (cm 6 m6))
          forceN (Nat.lor (Nat.land (Nat.shiftLeft B 1) bmT) (Nat.lor covAbove covMix)) fun C =>
          let ib0 := inBlock78 cfg B 0 h0 f0 m0; let ib1 := inBlock78 cfg B 1 h1 f1 m1
          let ib2 := inBlock78 cfg B 2 h2 f2 m2; let ib3 := inBlock78 cfg B 3 h3 f3 m3
          let ib4 := inBlock78 cfg B 4 h4 f4 m4; let ib5 := inBlock78 cfg B 5 h5 f5 m5
          let ib6 := inBlock78 cfg B 6 h6 f6 m6
          if Nat.beq tag 1 then
            checkPlan78 cfg B W X early hfm C tbW anyMixOrEarly
              h0 h1 h2 h3 h4 h5 h6 f0 f1 f2 f3 f4 f5 f6 m0 m1 m2 m3 m4 m5 m6
              ib0 ib1 ib2 ib3 ib4 ib5 ib6
              pa0 pa1 pa2 pa3 pa4 pa5 pa6 pl0 pl1 pl2 pl3 pl4 pl5 pl6 psB
          else
            let a0 := !(Nat.beq f0 0) || Nat.ble T h0 || ib0
            let a1 := !(Nat.beq f1 0) || Nat.ble T h1 || ib1
            let a2 := !(Nat.beq f2 0) || Nat.ble T h2 || ib2
            let a3 := !(Nat.beq f3 0) || Nat.ble T h3 || ib3
            let a4 := !(Nat.beq f4 0) || Nat.ble T h4 || ib4
            let a5 := !(Nat.beq f5 0) || Nat.ble T h5 || ib5
            let a6 := !(Nat.beq f6 0) || Nat.ble T h6 || ib6
            forceN (if a0 then ownCol78 cfg 0 h0 f0 m0 ib0 pa0 pl0 false else 0) fun ow0 =>
            forceN (if a1 then ownCol78 cfg 1 h1 f1 m1 ib1 pa1 pl1 false else 0) fun ow1 =>
            forceN (if a2 then ownCol78 cfg 2 h2 f2 m2 ib2 pa2 pl2 false else 0) fun ow2 =>
            forceN (if a3 then ownCol78 cfg 3 h3 f3 m3 ib3 pa3 pl3 false else 0) fun ow3 =>
            forceN (if a4 then ownCol78 cfg 4 h4 f4 m4 ib4 pa4 pl4 false else 0) fun ow4 =>
            forceN (if a5 then ownCol78 cfg 5 h5 f5 m5 ib5 pa5 pl5 false else 0) fun ow5 =>
            forceN (if a6 then ownCol78 cfg 6 h6 f6 m6 ib6 pa6 pl6 false else 0) fun ow6 =>
            forceN (Nat.lor (Nat.lor W X)
              (Nat.lor (Nat.lor (Nat.lor ow0 ow1) (Nat.lor ow2 ow3))
                       (Nat.lor (Nat.lor ow4 ow5) ow6))) fun WP =>
            let swv (ans : Bool) (ow c h m : Nat) : Nat :=
              if ans then Nat.land ow (nextCell78 cfg c h m) else 0
            forceN (Nat.lor W
              (Nat.lor (Nat.lor (Nat.lor (swv a0 ow0 0 h0 m0) (swv a1 ow1 1 h1 m1))
                                (Nat.lor (swv a2 ow2 2 h2 m2) (swv a3 ow3 3 h3 m3)))
                       (Nat.lor (Nat.lor (swv a4 ow4 4 h4 m4) (swv a5 ow5 5 h5 m5))
                                (swv a6 ow6 6 h6 m6)))) fun WV =>
            let top := Nat.sub T 1
            let colExtraP (ans ib : Bool) (c h f pa : Nat) : Nat :=
              if !ans then Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) h)
              else if canLeave78 R h pa ib then
                Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (leaveTarget78 R h))
              else if Nat.beq f 3 && live78 T h f && isOddN h && Nat.beq pa 0 then
                Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) top)
              else 0
            let colExtraV (ans : Bool) (c h f pa : Nat) : Nat :=
              if !ans then Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) h)
              else if Nat.beq f 3 && live78 T h f && isOddN h && Nat.beq h top && Nat.beq pa 0 then
                Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) top)
              else 0
            let exP := Nat.lor (Nat.lor (Nat.lor (colExtraP a0 ib0 0 h0 f0 pa0) (colExtraP a1 ib1 1 h1 f1 pa1))
                                        (Nat.lor (colExtraP a2 ib2 2 h2 f2 pa2) (colExtraP a3 ib3 3 h3 f3 pa3)))
                               (Nat.lor (Nat.lor (colExtraP a4 ib4 4 h4 f4 pa4) (colExtraP a5 ib5 5 h5 f5 pa5))
                                        (colExtraP a6 ib6 6 h6 f6 pa6))
            let exV := Nat.lor (Nat.lor (Nat.lor (colExtraV a0 0 h0 f0 pa0) (colExtraV a1 1 h1 f1 pa1))
                                        (Nat.lor (colExtraV a2 2 h2 f2 pa2) (colExtraV a3 3 h3 f3 pa3)))
                               (Nat.lor (Nat.lor (colExtraV a4 4 h4 f4 pa4) (colExtraV a5 5 h5 f5 pa5))
                                        (colExtraV a6 6 h6 f6 pa6))
            let safeAll :=
              if !(can78 cfg (Nat.lor WP exP) (Nat.lor WV exV) C tbW) then true
              else if can78 cfg WP WV C tbW then false
              else
                let safe1 (ans ib : Bool) (c h f pa : Nat) : Bool :=
                  let xp := colExtraP ans ib c h f pa
                  if Nat.beq xp 0 then true
                  else !(can78 cfg (Nat.lor WP xp) (Nat.lor WV (colExtraV ans c h f pa)) C tbW)
                safe1 a0 ib0 0 h0 f0 pa0 && safe1 a1 ib1 1 h1 f1 pa1 &&
                safe1 a2 ib2 2 h2 f2 pa2 && safe1 a3 ib3 3 h3 f3 pa3 &&
                safe1 a4 ib4 4 h4 f4 pa4 && safe1 a5 ib5 5 h5 f5 pa5 &&
                safe1 a6 ib6 6 h6 f6 pa6
            if !safeAll then none
            else if Nat.beq tag 0 then
              let c1 := Nat.land psB 7
              let ps1 := Nat.shiftRight psB 3
              if Nat.ble 7 c1 then none
              else
                let hc1 := colH9 hfm c1; let fc1 := colF9 hfm c1; let mc1 := colM9 hfm c1
                if answered78 cfg B c1 hc1 fc1 mc1 then none
                else
                  match verifyBlackCell78 cfg B early hfm anyMixOrEarly true c1 hc1 ps1 with
                  | none => none
                  | some (_, ps2) =>
                      let c2 := Nat.land ps2 7
                      let ps3 := Nat.shiftRight ps2 3
                      if Nat.ble 7 c2 || Nat.beq c1 c2 then none
                      else
                        let hc2 := colH9 hfm c2; let fc2 := colF9 hfm c2; let mc2 := colM9 hfm c2
                        if answered78 cfg B c2 hc2 fc2 mc2 then none
                        else
                          match verifyBlackCell78 cfg B early hfm anyMixOrEarly true c2 hc2 ps3 with
                          | none => none
                          | some (_, ps4) => some ps4
            else if Nat.beq tag 2 then
              if symBit && !(Nat.beq s196 (mirrorState196 s196)) then none
              else
                match stepActionCol78 dag i B early hfm symBit 0 h0 f0 m0 a0 ib0 pa0 psB with
                | none => none | some (ok0, p1) =>
                match stepActionCol78 dag i B early hfm symBit 1 h1 f1 m1 a1 ib1 pa1 p1 with
                | none => none | some (ok1, p2) =>
                match stepActionCol78 dag i B early hfm symBit 2 h2 f2 m2 a2 ib2 pa2 p2 with
                | none => none | some (ok2, p3) =>
                match stepActionCol78 dag i B early hfm symBit 3 h3 f3 m3 a3 ib3 pa3 p3 with
                | none => none | some (ok3, p4) =>
                match stepActionCol78 dag i B early hfm symBit 4 h4 f4 m4 a4 ib4 pa4 p4 with
                | none => none | some (ok4, p5) =>
                match stepActionCol78 dag i B early hfm symBit 5 h5 f5 m5 a5 ib5 pa5 p5 with
                | none => none | some (ok5, p6) =>
                match stepActionCol78 dag i B early hfm symBit 6 h6 f6 m6 a6 ib6 pa6 p6 with
                | none => none | some (ok6, p7) =>
                if ok0 || ok1 || ok2 || ok3 || ok4 || ok5 || ok6 then some p7 else none
            else none

/-! ## Section 6: Lockstep Subtree Verifier & Root Checkers -/

def checkLeafStream78 (dag : C78Dag) (i : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | rem + 1, sChunk, pStream =>
      if Nat.ble dag.numNodes i then true
      else
        forceN (Nat.land sChunk mask196) fun s196 =>
        forceN pStream fun ps =>
        match check78Step dag i s196 ps with
        | none => false
        | some pNext =>
            forceN (Nat.shiftRight sChunk 196) fun sRest =>
            checkLeafStream78 dag (Nat.add i 1) rem sRest pNext

def checkSubtree78 (dag : C78Dag) : Nat → Nat → PTree → PTree → Bool
  | _, _, .empty, .empty => true
  | 0, leafIdx, .leaf sChunk, .leaf pStream =>
      checkLeafStream78 dag (Nat.shiftLeft leafIdx dag.chunkLog) (Nat.shiftLeft 1 dag.chunkLog) sChunk pStream
  | d + 1, pref, .node sl sr, .node pl pr =>
      checkSubtree78 dag d (Nat.mul 2 pref) sl pl &&
      checkSubtree78 dag d (Nat.add (Nat.mul 2 pref) 1) sr pr
  | _, _, _, _ => false

theorem checkSubtree78_node {dag : C78Dag} {d pref : Nat} {sl sr pl pr : PTree}
    (hl : checkSubtree78 dag d (Nat.mul 2 pref) sl pl = true)
    (hr : checkSubtree78 dag d (Nat.add (Nat.mul 2 pref) 1) sr pr = true) :
    checkSubtree78 dag (d + 1) pref (.node sl sr) (.node pl pr) = true := by
  unfold checkSubtree78; rw [hl, hr]; rfl

theorem checkSubtree78_empty {dag : C78Dag} {d pref : Nat} :
    checkSubtree78 dag d pref .empty .empty = true := by
  cases d <;> rfl

def check78All (dag : C78Dag) (proofTree : PTree) : Bool :=
  dag.cfg.valid &&
  Nat.ble 1 dag.numNodes &&
  checkSubtree78 dag dag.stateDepth 0 dag.stateTree proofTree

/-- Check a single-White-action root (`wm < 7` open drop) whose Black reply lands in `dag.stateTree`.
    Note that `root196` itself is NOT inserted into `dag.stateTree` (enforcing the Stage-1
    `only == 255` sanitization rule by construction). -/
def checkOnlyRoot78 (dag : C78Dag) (root196 wm ps : Nat) : Bool :=
  let cfg := dag.cfg
  if Nat.ble 7 wm then false
  else
    let B := state196B root196
    let hfm := state196HFM root196
    let h := colH9 hfm wm
    let f := colF9 hfm wm
    let m := colM9 hfm wm
    if answered78 cfg B wm h f m then false
    else
      let h1 := Nat.add h 1
      let tHFM := setColHFM hfm wm h1 f m
      let fresh := if Nat.beq h1 cfg.R then wm else 7
      match checkReply78 dag dag.numNodes true 0 B tHFM fresh ps with
      | some _ => true
      | none => false

/-- Verify a list of `(expectedState196, nodeIdx, mirrored)` root claims against `dag.stateTree`. -/
def checkRoots78 (dag : C78Dag) : List (Nat × Nat × Bool) → Bool
  | [] => true
  | (exp196, idx, mir) :: rest =>
      let got := PTree.get196 dag.chunkLog dag.stateDepth dag.stateTree idx
      let expM := if mir then mirrorState196 exp196 else exp196
      Nat.ble (Nat.add idx 1) dag.numNodes &&
      Nat.beq got expM &&
      checkRoots78 dag rest

end C4W7.Check78Core
