import C4W7.Block.Br78a

/-!
# 接检查器（二）：`check78Step` 的函数式写法 (`C4W7.Block.Br78b`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core

def occF (h : Nat → Nat) : Nat := or7 fun c => Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (h c)) 1) (Nat.mul 19 c)
def xF (R : Nat) (h m : Nat → Nat) : Nat := or7 fun c => xColMask19 R c (h c) (m c)
def wF (R B : Nat) (h m : Nat → Nat) : Nat := Nat.xor (Nat.xor (occF h) B) (xF R h m)

def ibF (cfg : C78Cfg) (B x c : Nat) : Bool := inBlock78 cfg B c (colH9 x c) (colF9 x c) (colM9 x c)
def ansF (cfg : C78Cfg) (B x c : Nat) : Bool := !(Nat.beq (colF9 x c) 0) || Nat.ble cfg.T (colH9 x c) || ibF cfg B x c

def validF (cfg : C78Cfg) (B x : Nat) : Bool :=
  Nat.beq (Nat.land B (occF (colH9 x))) B && Nat.beq (Nat.land B (xF cfg.R (colH9 x) (colM9 x))) 0 &&
    colValid78 cfg B 0 (colH9 x 0) (colF9 x 0) (colM9 x 0) && colValid78 cfg B 1 (colH9 x 1) (colF9 x 1) (colM9 x 1) &&
    colValid78 cfg B 2 (colH9 x 2) (colF9 x 2) (colM9 x 2) && colValid78 cfg B 3 (colH9 x 3) (colF9 x 3) (colM9 x 3) &&
    colValid78 cfg B 4 (colH9 x 4) (colF9 x 4) (colM9 x 4) && colValid78 cfg B 5 (colH9 x 5) (colF9 x 5) (colM9 x 5) &&
    colValid78 cfg B 6 (colH9 x 6) (colF9 x 6) (colM9 x 6)

def covF (T R B : Nat) (h m : Nat → Nat) (mx : Bool) : Nat :=
  Nat.lor (Nat.land (Nat.shiftLeft B 1) (rowsMask19 0 T))
    (Nat.lor (or7 fun c => Nat.shiftLeft (rangeMask (Nat.add (h c) 1) T) (Nat.mul 19 c))
      (if mx then 0 else or7 fun c => if Nat.beq (m c) 0 then 0 else
        Nat.shiftLeft (rangeMask (Nat.add R 1) (Nat.add R 4)) (Nat.mul 19 c)))

/-- 七个数当函数用。 -/
def vec7 (a0 a1 a2 a3 a4 a5 a6 : Nat) (c : Nat) : Nat :=
  match c with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | _ => a6

abbrev Pois := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

def poisF (cfg : C78Cfg) (B x : Nat) (early : Nat) (am : Bool) (ps : Nat) : Option Pois :=
  let h := colH9 x
  let f := colF9 x
  let m := colM9 x
  let psA := Nat.shiftRight ps 5
  if !(Nat.beq (Nat.land (Nat.shiftRight ps 3) 1) 1) then some (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, psA)
  else if !(Nat.beq (Nat.land (Nat.shiftRight ps 4) 1) 1) then
    let p := fun c => Nat.land (Nat.shiftRight psA (Nat.mul 5 c)) 31
    if and7 fun c => fastPoisonValid78 cfg B early c (h c) (f c) (m c) (p c) then
      some (p 0, p 1, p 2, p 3, p 4, p 5, p 6, p 0, p 1, p 2, p 3, p 4, p 5, p 6, Nat.shiftRight psA 35)
    else none
  else
    match readExtPoisonCol78 cfg B early x am 0 (h 0) (f 0) (m 0) psA with
    | none => none | some (pa0, pl0, q1) =>
    match readExtPoisonCol78 cfg B early x am 1 (h 1) (f 1) (m 1) q1 with
    | none => none | some (pa1, pl1, q2) =>
    match readExtPoisonCol78 cfg B early x am 2 (h 2) (f 2) (m 2) q2 with
    | none => none | some (pa2, pl2, q3) =>
    match readExtPoisonCol78 cfg B early x am 3 (h 3) (f 3) (m 3) q3 with
    | none => none | some (pa3, pl3, q4) =>
    match readExtPoisonCol78 cfg B early x am 4 (h 4) (f 4) (m 4) q4 with
    | none => none | some (pa4, pl4, q5) =>
    match readExtPoisonCol78 cfg B early x am 5 (h 5) (f 5) (m 5) q5 with
    | none => none | some (pa5, pl5, q6) =>
    match readExtPoisonCol78 cfg B early x am 6 (h 6) (f 6) (m 6) q6 with
    | none => none | some (pa6, pl6, q7) =>
    some (pa0, pa1, pa2, pa3, pa4, pa5, pa6, pl0, pl1, pl2, pl3, pl4, pl5, pl6, q7)

def owF (cfg : C78Cfg) (B x : Nat) (pa pl : Nat → Nat) (c : Nat) : Nat :=
  if ansF cfg B x c then ownCol78 cfg c (colH9 x c) (colF9 x c) (colM9 x c) (ibF cfg B x c) (pa c) (pl c) false else 0

def wpF (cfg : C78Cfg) (B x : Nat) (pa pl : Nat → Nat) : Nat :=
  Nat.lor (Nat.lor (wF cfg.R B (colH9 x) (colM9 x)) (xF cfg.R (colH9 x) (colM9 x))) (or7 (owF cfg B x pa pl))

def wvF (cfg : C78Cfg) (B x : Nat) (pa pl : Nat → Nat) : Nat :=
  Nat.lor (wF cfg.R B (colH9 x) (colM9 x)) (or7 fun c =>
    if ansF cfg B x c then Nat.land (owF cfg B x pa pl c) (nextCell78 cfg c (colH9 x c) (colM9 x c)) else 0)

def exPF (cfg : C78Cfg) (B x : Nat) (pa : Nat → Nat) (c : Nat) : Nat :=
  if !(ansF cfg B x c) then Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (colH9 x c))
  else if canLeave78 cfg.R (colH9 x c) (pa c) (ibF cfg B x c) then
    Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (leaveTarget78 cfg.R (colH9 x c)))
  else if Nat.beq (colF9 x c) 3 && live78 cfg.T (colH9 x c) (colF9 x c) && isOddN (colH9 x c) && Nat.beq (pa c) 0 then
    Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (Nat.sub cfg.T 1))
  else 0

def exVF (cfg : C78Cfg) (B x : Nat) (pa : Nat → Nat) (c : Nat) : Nat :=
  if !(ansF cfg B x c) then Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (colH9 x c))
  else if Nat.beq (colF9 x c) 3 && live78 cfg.T (colH9 x c) (colF9 x c) && isOddN (colH9 x c) && Nat.beq (colH9 x c) (Nat.sub cfg.T 1) &&
      Nat.beq (pa c) 0 then
    Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) (Nat.sub cfg.T 1))
  else 0

def safeF (cfg : C78Cfg) (WP WV C E : Nat) (exP exV : Nat → Nat) : Bool :=
  if !(can78 cfg (Nat.lor WP (or7 exP)) (Nat.lor WV (or7 exV)) C E) then true
  else if can78 cfg WP WV C E then false
  else and7 fun c => if Nat.beq (exP c) 0 then true else !(can78 cfg (Nat.lor WP (exP c)) (Nat.lor WV (exV c)) C E)

def dblF (cfg : C78Cfg) (B x : Nat) (early : Nat) (am : Bool) (psB : Nat) : Option Nat :=
  let c1 := Nat.land psB 7
  let ps1 := Nat.shiftRight psB 3
  if Nat.ble 7 c1 then none
  else
    if answered78 cfg B c1 (colH9 x c1) (colF9 x c1) (colM9 x c1) then none
    else
      match verifyBlackCell78 cfg B early x am true c1 (colH9 x c1) ps1 with
      | none => none
      | some (_, ps2) =>
          let c2 := Nat.land ps2 7
          let ps3 := Nat.shiftRight ps2 3
          if Nat.ble 7 c2 || Nat.beq c1 c2 then none
          else
            if answered78 cfg B c2 (colH9 x c2) (colF9 x c2) (colM9 x c2) then none
            else
              match verifyBlackCell78 cfg B early x am true c2 (colH9 x c2) ps3 with
              | none => none
              | some (_, ps4) => some ps4

def actsF (dag : C78Dag) (i B x early : Nat) (sym : Bool) (pa : Nat → Nat) (psB : Nat) : Option Nat :=
  let st := fun c p => stepActionCol78 dag i B early x sym c (colH9 x c) (colF9 x c) (colM9 x c)
    (ansF dag.cfg B x c) (ibF dag.cfg B x c) (pa c) p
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

def tailF (dag : C78Dag) (i s196 B x ps : Nat) (early X : Nat) (am : Bool) (pa pl : Nat → Nat) (psB : Nat) : Option Nat :=
  let cfg := dag.cfg
  let tag := Nat.land ps 3
  let sym := Nat.beq (Nat.land (Nat.shiftRight ps 2) 1) 1
  let C := covF cfg.T cfg.R B (colH9 x) (colM9 x) (Nat.beq X 0)
  let E := computeTbW19 cfg B
  if Nat.beq tag 1 then
    checkPlan78 cfg B (wF cfg.R B (colH9 x) (colM9 x)) X early x C E am
      (colH9 x 0) (colH9 x 1) (colH9 x 2) (colH9 x 3) (colH9 x 4) (colH9 x 5) (colH9 x 6)
      (colF9 x 0) (colF9 x 1) (colF9 x 2) (colF9 x 3) (colF9 x 4) (colF9 x 5) (colF9 x 6)
      (colM9 x 0) (colM9 x 1) (colM9 x 2) (colM9 x 3) (colM9 x 4) (colM9 x 5) (colM9 x 6)
      (ibF cfg B x 0) (ibF cfg B x 1) (ibF cfg B x 2) (ibF cfg B x 3) (ibF cfg B x 4) (ibF cfg B x 5) (ibF cfg B x 6)
      (pa 0) (pa 1) (pa 2) (pa 3) (pa 4) (pa 5) (pa 6) (pl 0) (pl 1) (pl 2) (pl 3) (pl 4) (pl 5) (pl 6) psB
  else if !(safeF cfg (wpF cfg B x pa pl) (wvF cfg B x pa pl) C E (exPF cfg B x pa) (exVF cfg B x pa)) then none
  else if Nat.beq tag 0 then dblF cfg B x early am psB
  else if Nat.beq tag 2 then
    if sym && !(Nat.beq s196 (mirrorState196 s196)) then none
    else actsF dag i B x early sym pa psB
  else none

def stepF (dag : C78Dag) (i s196 B x ps : Nat) : Option Nat :=
  let cfg := dag.cfg
  let X := xF cfg.R (colH9 x) (colM9 x)
  if !(validF cfg B x) then none
  else
    let early := earlyF cfg B (colH9 x)
    if realFourState78 cfg B early then none
    else
      let am := !(Nat.beq X 0) || !(Nat.beq early 0)
      match poisF cfg B x early am ps with
      | none => none
      | some (pa0, pa1, pa2, pa3, pa4, pa5, pa6, pl0, pl1, pl2, pl3, pl4, pl5, pl6, psB) =>
        tailF dag i s196 B x ps early X am (vec7 pa0 pa1 pa2 pa3 pa4 pa5 pa6) (vec7 pl0 pl1 pl2 pl3 pl4 pl5 pl6) psB

theorem step_eq (dag : C78Dag) (i s196 ps : Nat) :
    check78Step dag i s196 ps = stepF dag i s196 (Nat.land s196 mask133) (Nat.land (Nat.shiftRight s196 133) mask63) ps := by
  unfold check78Step
  simp only [forceN_eq]
  rfl

end C4W7.Block
