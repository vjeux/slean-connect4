import C4W7.Block.Br12a

/-!
# 接 `check12`（二）：`check12Step` 的函数式写法 (`C4W7.Block.Br12b`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

def ibF12 (cfg : C12Cfg) (B x c : Nat) : Bool := inBlock12 cfg.R B c (colH9 x c) (colF9 x c) (colM9 x c)
def ansF12 (cfg : C12Cfg) (B x c : Nat) : Bool := !(Nat.beq (colF9 x c) 0) || Nat.ble cfg.cap (colH9 x c) || ibF12 cfg B x c

def validF12 (cfg : C12Cfg) (B x : Nat) : Bool :=
  Nat.beq (Nat.land B (occF (colH9 x))) B && Nat.beq (Nat.land B (xF cfg.R (colH9 x) (colM9 x))) 0 &&
    colValid12 cfg B 0 (colH9 x 0) (colF9 x 0) (colM9 x 0) && colValid12 cfg B 1 (colH9 x 1) (colF9 x 1) (colM9 x 1) &&
    colValid12 cfg B 2 (colH9 x 2) (colF9 x 2) (colM9 x 2) && colValid12 cfg B 3 (colH9 x 3) (colF9 x 3) (colM9 x 3) &&
    colValid12 cfg B 4 (colH9 x 4) (colF9 x 4) (colM9 x 4) && colValid12 cfg B 5 (colH9 x 5) (colF9 x 5) (colM9 x 5) &&
    colValid12 cfg B 6 (colH9 x 6) (colF9 x 6) (colM9 x 6)

def poisF12 (cfg : C12Cfg) (B x : Nat) (am : Bool) (ps : Nat) : Option Pois :=
  let h := colH9 x
  let f := colF9 x
  let m := colM9 x
  let psA := Nat.shiftRight ps 5
  if !(Nat.beq (Nat.land (Nat.shiftRight ps 3) 1) 1) then some (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, psA)
  else if !(Nat.beq (Nat.land (Nat.shiftRight ps 4) 1) 1) then
    let p := fun c => Nat.land (Nat.shiftRight psA (Nat.mul 5 c)) 31
    if and7 fun c => fastPoisonValid12 cfg B c (h c) (f c) (m c) (p c) then
      some (p 0, p 1, p 2, p 3, p 4, p 5, p 6, p 0, p 1, p 2, p 3, p 4, p 5, p 6, Nat.shiftRight psA 35)
    else none
  else
    match readExtPoisonCol12 cfg B x am 0 (h 0) (f 0) (m 0) psA with
    | none => none | some (pa0, pl0, q1) =>
    match readExtPoisonCol12 cfg B x am 1 (h 1) (f 1) (m 1) q1 with
    | none => none | some (pa1, pl1, q2) =>
    match readExtPoisonCol12 cfg B x am 2 (h 2) (f 2) (m 2) q2 with
    | none => none | some (pa2, pl2, q3) =>
    match readExtPoisonCol12 cfg B x am 3 (h 3) (f 3) (m 3) q3 with
    | none => none | some (pa3, pl3, q4) =>
    match readExtPoisonCol12 cfg B x am 4 (h 4) (f 4) (m 4) q4 with
    | none => none | some (pa4, pl4, q5) =>
    match readExtPoisonCol12 cfg B x am 5 (h 5) (f 5) (m 5) q5 with
    | none => none | some (pa5, pl5, q6) =>
    match readExtPoisonCol12 cfg B x am 6 (h 6) (f 6) (m 6) q6 with
    | none => none | some (pa6, pl6, q7) =>
    some (pa0, pa1, pa2, pa3, pa4, pa5, pa6, pl0, pl1, pl2, pl3, pl4, pl5, pl6, q7)

def owF12 (cfg : C12Cfg) (B x : Nat) (pa pl : Nat → Nat) (c : Nat) : Nat :=
  if ansF12 cfg B x c then ownCol12 cfg.R c (colH9 x c) (colF9 x c) (colM9 x c) (ibF12 cfg B x c) (pa c) (pl c) false else 0

def wpF12 (cfg : C12Cfg) (B x : Nat) (pa pl : Nat → Nat) : Nat :=
  Nat.lor (Nat.lor (wF cfg.R B (colH9 x) (colM9 x)) (xF cfg.R (colH9 x) (colM9 x))) (or7 (owF12 cfg B x pa pl))

def wvF12 (cfg : C12Cfg) (B x : Nat) (pa pl : Nat → Nat) : Nat :=
  Nat.lor (wF cfg.R B (colH9 x) (colM9 x)) (or7 fun c =>
    if ansF12 cfg B x c then Nat.land (owF12 cfg B x pa pl c) (nextCell12 cfg.R c (colH9 x c) (colM9 x c)) else 0)

def exPF12 (cfg : C12Cfg) (B x : Nat) (pa : Nat → Nat) (c : Nat) : Nat :=
  if !(ansF12 cfg B x c) then Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (colH9 x c))
  else if canLeave78 cfg.R (colH9 x c) (pa c) (ibF12 cfg B x c) then
    Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (leaveTarget78 cfg.R (colH9 x c)))
  else 0

def exVF12 (cfg : C12Cfg) (B x : Nat) (c : Nat) : Nat :=
  if !(ansF12 cfg B x c) then Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (colH9 x c)) else 0

def safeF12 (WP WV C : Nat) (exP exV : Nat → Nat) : Bool :=
  if !(canLit (Nat.lor WP (or7 exP)) (Nat.lor WV (or7 exV)) C) then true
  else if canLit WP WV C then false
  else and7 fun c => if Nat.beq (exP c) 0 then true else !(canLit (Nat.lor WP (exP c)) (Nat.lor WV (exV c)) C)

def dblF12 (cfg : C12Cfg) (B x : Nat) (am : Bool) (psB : Nat) : Option Nat :=
  let c1 := Nat.land psB 7
  let ps1 := Nat.shiftRight psB 3
  if Nat.ble 7 c1 then none
  else
    if answered12 cfg B c1 (colH9 x c1) (colF9 x c1) (colM9 x c1) then none
    else
      match verifyBlackCell12 cfg B x am true c1 (colH9 x c1) ps1 with
      | none => none
      | some (_, ps2) =>
          let c2 := Nat.land ps2 7
          let ps3 := Nat.shiftRight ps2 3
          if Nat.ble 7 c2 || Nat.beq c1 c2 then none
          else
            if answered12 cfg B c2 (colH9 x c2) (colF9 x c2) (colM9 x c2) then none
            else
              match verifyBlackCell12 cfg B x am true c2 (colH9 x c2) ps3 with
              | none => none
              | some (_, ps4) => some ps4

def actsF12 (dag : C12Dag) (i B x : Nat) (sym : Bool) (pa : Nat → Nat) (psB : Nat) : Option Nat :=
  let st := fun c p => stepActionCol12 dag i B x sym c (colH9 x c) (colF9 x c) (colM9 x c)
    (ansF12 dag.cfg B x c) (ibF12 dag.cfg B x c) (pa c) p
  match st 0 psB with
  | none => none | some (ok0, p1) =>
  match st 1 p1 with
  | none => none | some (ok1, p2) =>
  match st 2 p2 with
  | none => none | some (ok2, p3) =>
  match st 3 p3 with
  | none => none | some (ok3, p4) =>
  match st 4 p4 with
  | none => none | some (ok4, p5) =>
  match st 5 p5 with
  | none => none | some (ok5, p6) =>
  match st 6 p6 with
  | none => none | some (ok6, p7) =>
  if ok0 || ok1 || ok2 || ok3 || ok4 || ok5 || ok6 then some p7 else none

def tailF12 (dag : C12Dag) (i s196 B x ps : Nat) (X : Nat) (am : Bool) (pa pl : Nat → Nat) (psB : Nat) : Option Nat :=
  let cfg := dag.cfg
  let tag := Nat.land ps 3
  let sym := Nat.beq (Nat.land (Nat.shiftRight ps 2) 1) 1
  let C := covF 18 cfg.R B (colH9 x) (colM9 x) (!am)
  if Nat.beq tag 1 then
    checkPlan12 cfg B (wF cfg.R B (colH9 x) (colM9 x)) X x C am
      (colH9 x 0) (colH9 x 1) (colH9 x 2) (colH9 x 3) (colH9 x 4) (colH9 x 5) (colH9 x 6)
      (colF9 x 0) (colF9 x 1) (colF9 x 2) (colF9 x 3) (colF9 x 4) (colF9 x 5) (colF9 x 6)
      (colM9 x 0) (colM9 x 1) (colM9 x 2) (colM9 x 3) (colM9 x 4) (colM9 x 5) (colM9 x 6)
      (ibF12 cfg B x 0) (ibF12 cfg B x 1) (ibF12 cfg B x 2) (ibF12 cfg B x 3) (ibF12 cfg B x 4) (ibF12 cfg B x 5) (ibF12 cfg B x 6)
      (pa 0) (pa 1) (pa 2) (pa 3) (pa 4) (pa 5) (pa 6) (pl 0) (pl 1) (pl 2) (pl 3) (pl 4) (pl 5) (pl 6) psB
  else if !(safeF12 (wpF12 cfg B x pa pl) (wvF12 cfg B x pa pl) C (exPF12 cfg B x pa) (exVF12 cfg B x)) then none
  else if Nat.beq tag 0 then dblF12 cfg B x am psB
  else if Nat.beq tag 2 then
    if sym && !(Nat.beq s196 (mirrorState196 s196)) then none
    else actsF12 dag i B x sym pa psB
  else none

def stepF12 (dag : C12Dag) (i s196 B x ps : Nat) : Option Nat :=
  let cfg := dag.cfg
  let X := xF cfg.R (colH9 x) (colM9 x)
  if !(validF12 cfg B x) then none
  else if realFourLit B then none
  else
    let am := !(Nat.beq X 0)
    match poisF12 cfg B x am ps with
    | none => none
    | some (pa0, pa1, pa2, pa3, pa4, pa5, pa6, pl0, pl1, pl2, pl3, pl4, pl5, pl6, psB) =>
      tailF12 dag i s196 B x ps X am (vec7 pa0 pa1 pa2 pa3 pa4 pa5 pa6) (vec7 pl0 pl1 pl2 pl3 pl4 pl5 pl6) psB


theorem step_eq12 (dag : C12Dag) (i s196 ps : Nat) :
    check12Step dag i s196 ps = stepF12 dag i s196 (Nat.land s196 mask133) (Nat.land (Nat.shiftRight s196 133) mask63) ps := by
  unfold check12Step
  simp only [forceN_eq]
  rfl

end C4W7.Block
