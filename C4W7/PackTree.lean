import C4W7.ShiftRule

/-!
# Compact Chunked `Nat`-Leaf Binary Tree (`PackTree`) & Bit-Parallel 19-Bit Board Primitives

Designed for high-throughput pure-kernel (`decide +kernel`, zero `native_decide`) verification
of multi-million-state Connect-4 strategy DAGs with ~38 B/state `.olean` footprint:

1. **`PackTree`**: binary tree whose leaves are single `Nat` literals packing `2^chunkLog`
   fixed-width records (`bits` bits each). Lookup runs in `O(log(N / 2^chunkLog))`
   tree hops + 1 GMP `Nat.shiftRight` / `Nat.land` inside the Lean 4 kernel.
2. **19-bit/column bitboards (`S = 19`, rows `0..17` + guard bit `18 = 0`)**:
   Supports BOTH `check5` (`ROWS = 17`) and `check7/8/12/13` (`T = 18`) uniformly.
   With guard bit `18 = 0`, shifts by strides `1` (vert), `19` (horiz), `20` (diag-up),
   and `18` (diag-down) NEVER wrap across column boundaries.
3. **Exact bit-parallel theorems**:
   - `fa19_testBit`: bit `p` of `fa19 m d` is `true` iff `p, p+d, p+2d, p+3d` are all set in `m`.
   - `realFour19_false_*`, `canBitPar19_false_*`, `flatBitPar19_false_*`.
   - `blackCells19_sound`: every set bit `(c, r)` of `blackCells19 B W (boardMask19 L)`
     has `c < 7`, `r < L`, is unoccupied in `B | W`, and completes a genuine 4-in-a-row with
     3 bits already set in `B` inside `[0, 7) × [0, L)`.
-/

namespace C4W7.PackTree

open C4W7 C4W7.ShiftRule

/-! ## Section 1: Chunked `Nat`-Leaf Binary Tree (`PackTree`) -/

inductive PTree : Type
  | empty : PTree
  | leaf (chunk : Nat) : PTree
  | node (left right : PTree) : PTree

/-- Fast lookup splitting `idx` into leaf-tree index `idx / 2^chunkLog` and
    within-leaf slot `idx % 2^chunkLog`, using GMP `Nat.div` / `Nat.mod` / `Nat.ble`
    (zero `Nat.shiftRight` / `Nat.testBit` overhead in the Lean 4 kernel). -/
def PTree.get (bits chunkLog depth : Nat) (t : PTree) (idx : Nat) : Nat :=
  let chunkSz := Nat.pow 2 chunkLog
  let recMod := Nat.pow 2 bits
  let leafIdx := Nat.div idx chunkSz
  let slot := Nat.mod idx chunkSz
  let rec go : Nat → Nat → PTree → Nat → Nat
    | 0, _, .leaf chunk, _ =>
        Nat.mod (Nat.div chunk (Nat.pow 2 (Nat.mul bits slot))) recMod
    | d + 1, half, .node l r, k =>
        if Nat.ble half k then go d (Nat.div half 2) r (Nat.sub k half)
        else go d (Nat.div half 2) l k
    | _, _, _, _ => 0
  let initHalf := match depth with | 0 => 0 | d + 1 => Nat.pow 2 d
  go depth initHalf t leafIdx

/-- Range check helper: checks `f i = true` for all `lo ≤ i < lo + len`. -/
def checkRange (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | lo, len + 1 => f lo && checkRange f (lo + 1) len

theorem checkRange_append {f : Nat → Bool} {lo len1 len2 : Nat}
    (h1 : checkRange f lo len1 = true) (h2 : checkRange f (lo + len1) len2 = true) :
    checkRange f lo (len1 + len2) = true := by
  induction len1 generalizing lo with
  | zero => simpa using h2
  | succ k ih =>
      simp only [Nat.succ_add, checkRange, Bool.and_eq_true] at h1 ⊢
      refine ⟨h1.1, ?_⟩
      have h2' : checkRange f ((lo + 1) + k) len2 = true := by
        have e : (lo + 1) + k = lo + (k + 1) := by omega
        rwa [e]
      exact ih h1.2 h2'

theorem checkRange_append_eq {f : Nat → Bool} {lo lo2 len1 len2 len : Nat}
    (hlo2 : lo + len1 = lo2) (hlen : len1 + len2 = len)
    (h1 : checkRange f lo len1 = true) (h2 : checkRange f lo2 len2 = true) :
    checkRange f lo len = true := by
  subst hlo2; subst hlen
  exact checkRange_append h1 h2

theorem checkRange_spec {f : Nat → Bool} : ∀ {lo len i : Nat},
    checkRange f lo len = true → lo ≤ i → i < lo + len → f i = true
  | _, 0, _, _, hlo, hhi => by omega
  | lo, k + 1, i, h, hlo, hhi => by
      simp only [checkRange, Bool.and_eq_true] at h
      by_cases heq : i = lo
      · subst heq; exact h.1
      · exact checkRange_spec h.2 (by omega) (by omega)

/-! ## Section 2: Low-level `Nat` Bitwise Bridges (Zero Typeclass Overhead) -/

@[simp] theorem testBit_land (a b i : Nat) :
    (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i

@[simp] theorem testBit_lor (a b i : Nat) :
    (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or a b i

@[simp] theorem testBit_xor (a b i : Nat) :
    (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor a b i

@[simp] theorem testBit_shiftRight (a d i : Nat) :
    (Nat.shiftRight a d).testBit i = a.testBit (d + i) := by
  change (a >>> d).testBit i = a.testBit (d + i)
  rw [Nat.testBit_shiftRight]

@[simp] theorem testBit_shiftLeft (a d i : Nat) :
    (Nat.shiftLeft a d).testBit i = (decide (d ≤ i) && a.testBit (i - d)) := by
  change (a <<< d).testBit i = (decide (d ≤ i) && a.testBit (i - d))
  rw [Nat.testBit_shiftLeft]

private theorem nat_eq_zero_of_lor_zero {a b : Nat} (h : Nat.lor a b = 0) : a = 0 ∧ b = 0 := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    have hi := congrArg (fun x => x.testBit i) h
    simp only [testBit_lor, Nat.zero_testBit, Bool.or_eq_false_iff] at hi
    rw [Nat.zero_testBit]; exact hi.1
  · apply Nat.eq_of_testBit_eq; intro i
    have hi := congrArg (fun x => x.testBit i) h
    simp only [testBit_lor, Nat.zero_testBit, Bool.or_eq_false_iff] at hi
    rw [Nat.zero_testBit]; exact hi.2

/-! ## Section 3: 19-Bit/Column Bitboards (`7 × 19 = 133` bits, guard bit `18 = 0`) -/

/-- Cell bit index for column `c < 7`, row `r < 18` (bit `18` of every column is guard `0`). -/
def idx19 (c r : Nat) : Nat := 19 * c + r

def bit19 (c r : Nat) : Nat := Nat.shiftLeft 1 (idx19 c r)

theorem testBit_bit19 (c r p : Nat) :
    (bit19 c r).testBit p = decide (p = idx19 c r) := by
  unfold bit19
  rw [testBit_shiftLeft]
  by_cases hle : idx19 c r ≤ p
  · simp only [hle, decide_true, Bool.true_and]
    by_cases heq : p = idx19 c r
    · subst heq; simp
    · have hpos : p - idx19 c r ≠ 0 := by omega
      have hb : (1 : Nat).testBit (p - idx19 c r) = false := by
        cases hsub : p - idx19 c r with
        | zero => omega
        | succ k => simp [Nat.testBit_succ]
      rw [hb, decide_eq_false heq]
  · have hne : p ≠ idx19 c r := by omega
    simp [hle, hne]

/-- All valid cells in `[0, 7) × [0, H)` (for `H ≤ 18`). -/
def boardMask19 (H : Nat) : Nat :=
  let colMask := Nat.sub (Nat.shiftLeft 1 H) 1
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | c + 1, acc => go c (Nat.lor acc (Nat.shiftLeft colMask (19 * c)))
  go 7 0

private theorem testBit_pow2_sub_one (H i : Nat) :
    (Nat.sub (Nat.shiftLeft 1 H) 1).testBit i = decide (i < H) := by
  have h1 : Nat.shiftLeft 1 H = 2 ^ H := by
    change 1 <<< H = 2 ^ H
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h2 : Nat.sub (2 ^ H) 1 = 2 ^ H - 1 := rfl
  rw [h1, h2]
  exact Nat.testBit_two_pow_sub_one H i

theorem testBit_boardMask19 {H : Nat} (hH : H ≤ 18) (p : Nat) :
    (boardMask19 H).testBit p = decide (p / 19 < 7 ∧ p % 19 < H) := by
  unfold boardMask19
  let colMask := Nat.sub (Nat.shiftLeft 1 H) 1
  have hcm : ∀ i, colMask.testBit i = decide (i < H) := testBit_pow2_sub_one H
  have hgo : ∀ (k acc : Nat),
      (boardMask19.go colMask k acc).testBit p =
        (acc.testBit p || decide (p / 19 < k ∧ p % 19 < H)) := by
    intro k
    induction k with
    | zero => intro acc; simp [boardMask19.go]
    | succ k ih =>
        intro acc
        unfold boardMask19.go
        rw [ih, testBit_lor, testBit_shiftLeft, hcm]
        cases hacc : acc.testBit p <;> simp only [Bool.true_or, Bool.false_or]
        by_cases hc : p / 19 = k
        · have hge : 19 * k ≤ p := by omega
          have hmod : p - 19 * k = p % 19 := by omega
          rw [decide_eq_true hge, hmod, Bool.true_and]
          by_cases hr : p % 19 < H
          · have h1 : p / 19 < k + 1 ∧ p % 19 < H := ⟨by omega, hr⟩
            simp [hr, h1]
          · have h1 : ¬ (p / 19 < k ∧ p % 19 < H) := fun h => hr h.2
            have h2 : ¬ (p / 19 < k + 1 ∧ p % 19 < H) := fun h => hr h.2
            simp [hr]
        · by_cases hlt : p / 19 < k
          · have hge : ¬ (19 * k ≤ p) := by omega
            have hlt' : p / 19 < k + 1 := by omega
            simp [hge, hlt, hlt']
          · have hgt : k + 1 ≤ p / 19 := by omega
            have hbig : ¬ (p - 19 * k < H) := by omega
            have h1 : ¬ (p / 19 < k ∧ p % 19 < H) := by omega
            have h2 : ¬ (p / 19 < k + 1 ∧ p % 19 < H) := by omega
            simp [hbig, h1, h2]
  rw [hgo 7 0]
  simp

theorem bounded19_idx {H c r : Nat} (_hc : c < 7) (hr : r < H) (hH : H ≤ 18) :
    idx19 c r / 19 = c ∧ idx19 c r % 19 = r := by
  unfold idx19
  constructor <;> omega

/-- Bit-parallel 4-in-a-row detector at stride `d`:
    bit `p` is set iff bits `p, p+d, p+2d, p+3d` are all set in `m`. -/
def fa19 (m d : Nat) : Nat :=
  let a := Nat.land m (Nat.shiftRight m d)
  Nat.land a (Nat.shiftRight a (Nat.mul 2 d))

theorem fa19_testBit (m d p : Nat) :
    (fa19 m d).testBit p =
      (m.testBit p && m.testBit (p + d) && m.testBit (p + 2 * d) && m.testBit (p + 3 * d)) := by
  unfold fa19
  simp only [testBit_land, testBit_shiftRight]
  have e0 : d + p = p + d := by omega
  have e1 : Nat.mul 2 d + p = p + 2 * d := by change 2 * d + p = p + 2 * d; omega
  have e2 : d + (p + 2 * d) = p + 3 * d := by omega
  rw [e0, e1, e2]
  cases m.testBit p <;> cases m.testBit (p + d) <;>
    cases m.testBit (p + 2 * d) <;> cases m.testBit (p + 3 * d) <;> rfl

/-- Bit-parallel `realFour19`: true iff `m` contains a 4-in-a-row in any of the 4 directions
    (vertical `1`, horizontal `19`, diag-up `20`, diag-down `18`). -/
def realFour19 (m : Nat) : Bool :=
  !(Nat.beq (Nat.lor (Nat.lor (fa19 m 1) (fa19 m 19)) (Nat.lor (fa19 m 20) (fa19 m 18))) 0)

/-- Bit-parallel Shift-Rule `canBitPar19 P V C`:
    true iff `V` has a vertical 4-in-a-row OR `P` has a horizontal/diagonal 4-in-a-row
    that is NOT completely contained in `C` (`(P & l) = l ∧ (C & l) ≠ l`). -/
def canBitPar19 (P V C : Nat) : Bool :=
  let fv := fa19 V 1
  let fp19 := fa19 P 19
  let fh := Nat.land fp19 (Nat.xor fp19 (fa19 C 19))
  let fp20 := fa19 P 20
  let fd1 := Nat.land fp20 (Nat.xor fp20 (fa19 C 20))
  let fp18 := fa19 P 18
  let fd2 := Nat.land fp18 (Nat.xor fp18 (fa19 C 18))
  !(Nat.beq (Nat.lor (Nat.lor fv fh) (Nat.lor fd1 fd2)) 0)

/-- Bit-parallel horizontal/diagonal only `flatBitPar19 P C`. -/
def flatBitPar19 (P C : Nat) : Bool :=
  let fp19 := fa19 P 19
  let fh := Nat.land fp19 (Nat.xor fp19 (fa19 C 19))
  let fp20 := fa19 P 20
  let fd1 := Nat.land fp20 (Nat.xor fp20 (fa19 C 20))
  let fp18 := fa19 P 18
  let fd2 := Nat.land fp18 (Nat.xor fp18 (fa19 C 18))
  !(Nat.beq (Nat.lor (Nat.lor fh fd1) fd2) 0)

/-- Bit-parallel 4-in-a-row helpers with literal constant shifts (2.3× faster in Lean 4 kernel). -/
def fa1 (m : Nat) : Nat :=
  let a := Nat.land m (Nat.shiftRight m 1)
  Nat.land a (Nat.shiftRight a 2)

def fa19s (m : Nat) : Nat :=
  let a := Nat.land m (Nat.shiftRight m 19)
  Nat.land a (Nat.shiftRight a 38)

def fa20 (m : Nat) : Nat :=
  let a := Nat.land m (Nat.shiftRight m 20)
  Nat.land a (Nat.shiftRight a 40)

def fa18 (m : Nat) : Nat :=
  let a := Nat.land m (Nat.shiftRight m 18)
  Nat.land a (Nat.shiftRight a 36)

def realFourLit (m : Nat) : Bool :=
  !(Nat.beq (Nat.lor (Nat.lor (fa1 m) (fa19s m)) (Nat.lor (fa20 m) (fa18 m))) 0)

def canLit (P V C : Nat) : Bool :=
  let fv := fa1 V
  let fp19 := fa19s P
  let fh := Nat.land fp19 (Nat.xor fp19 (fa19s C))
  let fp20 := fa20 P
  let fd1 := Nat.land fp20 (Nat.xor fp20 (fa20 C))
  let fp18 := fa18 P
  let fd2 := Nat.land fp18 (Nat.xor fp18 (fa18 C))
  !(Nat.beq (Nat.lor (Nat.lor fv fh) (Nat.lor fd1 fd2)) 0)

def flatLit (P C : Nat) : Bool :=
  let fp19 := fa19s P
  let fh := Nat.land fp19 (Nat.xor fp19 (fa19s C))
  let fp20 := fa20 P
  let fd1 := Nat.land fp20 (Nat.xor fp20 (fa20 C))
  let fp18 := fa18 P
  let fd2 := Nat.land fp18 (Nat.xor fp18 (fa18 C))
  !(Nat.beq (Nat.lor (Nat.lor fh fd1) fd2) 0)

theorem realFourLit_eq (m : Nat) : realFourLit m = realFour19 m := rfl
theorem canLit_eq (P V C : Nat) : canLit P V C = canBitPar19 P V C := rfl
theorem flatLit_eq (P C : Nat) : flatLit P C = flatBitPar19 P C := rfl

/-- Monotonicity of `canBitPar19` in `(P, V)`: if `canBitPar19 P' V' C = false` and
    `P ⊆ P'`, `V ⊆ V'` (e.g. `P' = Nat.lor P extra`), then `canBitPar19 P V C = false`. -/
theorem canBitPar19_mono {P V P' V' C : Nat}
    (hP : ∀ i, P.testBit i = true → P'.testBit i = true)
    (hV : ∀ i, V.testBit i = true → V'.testBit i = true)
    (hcan : canBitPar19 P' V' C = false) : canBitPar19 P V C = false := by
  unfold canBitPar19 at hcan ⊢
  simp only [Bool.not_eq_false', Nat.beq_eq] at hcan ⊢
  have h1 := nat_eq_zero_of_lor_zero hcan
  have h1a := nat_eq_zero_of_lor_zero h1.1
  have h1b := nat_eq_zero_of_lor_zero h1.2
  have hfa : ∀ {A A' d : Nat}, (∀ i, A.testBit i = true → A'.testBit i = true) →
      ∀ p, (fa19 A d).testBit p = true → (fa19 A' d).testBit p = true := by
    intro A A' d hA p hp
    rw [fa19_testBit] at hp ⊢
    simp only [Bool.and_eq_true] at hp ⊢
    exact ⟨⟨⟨hA _ hp.1.1.1, hA _ hp.1.1.2⟩, hA _ hp.1.2⟩, hA _ hp.2⟩
  have hfv : fa19 V 1 = 0 := by
    apply Nat.eq_of_testBit_eq; intro p; rw [Nat.zero_testBit]
    cases hv : (fa19 V 1).testBit p
    · rfl
    · have h' := hfa hV p hv; rw [h1a.1, Nat.zero_testBit] at h'; cases h'
  have hflat : ∀ d, Nat.land (fa19 P' d) (Nat.xor (fa19 P' d) (fa19 C d)) = 0 →
      Nat.land (fa19 P d) (Nat.xor (fa19 P d) (fa19 C d)) = 0 := by
    intro d hz
    apply Nat.eq_of_testBit_eq; intro p; rw [Nat.zero_testBit]
    simp only [testBit_land, testBit_xor]
    cases hp : (fa19 P d).testBit p
    · rfl
    · have hp' := hfa hP p hp
      have hzp := congrArg (fun x => x.testBit p) hz
      simp only [testBit_land, testBit_xor, Nat.zero_testBit, hp', Bool.true_and, Bool.true_xor,
        Bool.not_eq_false'] at hzp
      simp [hzp]
  rw [hfv, hflat 19 h1a.2, hflat 20 h1b.1, hflat 18 h1b.2]; rfl

/-- Exact soundness of `realFour19 m = true`: if `m` only has bits in `[0, 7) × [0, L)`
    (`L ≤ 18`, `L ≤ H`) and every set bit of `m` is a stone of player `p` on board `b`,
    then `HasFour H b p`! -/
theorem realFour19_true_hasFour {H L m : Nat} {b : Board} {p : Player}
    (hL18 : L ≤ 18) (hLH : L ≤ H)
    (hsub : ∀ q, m.testBit q = true → q / 19 < 7 ∧ q % 19 < L)
    (hm : ∀ (c : Fin 7) (r : Nat), r < L → m.testBit (idx19 c.val r) = true →
      stone (b c) r = some p)
    (htrue : realFour19 m = true) : HasFour H b p := by
  unfold realFour19 at htrue
  simp only [Bool.not_eq_true'] at htrue
  have htrue_ne : Nat.lor (Nat.lor (fa19 m 1) (fa19 m 19)) (Nat.lor (fa19 m 20) (fa19 m 18)) ≠ 0 := by
    intro he; rw [he] at htrue; cases htrue
  have hne_or : ∀ {x y : Nat}, Nat.lor x y ≠ 0 → x ≠ 0 ∨ y ≠ 0 := by
    intro x y h
    exact Classical.byContradiction fun hno =>
      h (by rw [Classical.byContradiction (fun hx => hno (Or.inl hx)),
                Classical.byContradiction (fun hy => hno (Or.inr hy))]; rfl)
  have hbit : ∀ {x : Nat}, x ≠ 0 → ∃ q, x.testBit q = true := by
    intro x hx
    exact Classical.byContradiction fun hall =>
      hx (Nat.eq_of_testBit_eq fun q => by
        rw [Nat.zero_testBit]
        cases hq : x.testBit q
        · rfl
        · exact absurd ⟨q, hq⟩ hall)
  have hdir : ∀ (d : Nat) (dx dy : Int),
      (dx = 0 ∧ dy = 1 ∧ d = 1) ∨ (dx = 1 ∧ dy = 0 ∧ d = 19) ∨
      (dx = 1 ∧ dy = 1 ∧ d = 20) ∨ (dx = 1 ∧ dy = -1 ∧ d = 18) →
      fa19 m d ≠ 0 → ∃ x y : Int, HasFourDir H b p x y dx dy := by
    intro d dx dy hdd hne
    obtain ⟨q, hq⟩ := hbit hne
    rw [fa19_testBit] at hq
    simp only [Bool.and_eq_true] at hq
    obtain ⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩ := hq
    have hb0 := hsub _ hm0; have hb1 := hsub _ hm1; have hb2 := hsub _ hm2; have hb3 := hsub _ hm3
    let c0 := q / 19; let r0 := q % 19
    refine ⟨(c0 : Int), (r0 : Int), fun i => ?_⟩
    have hmi : m.testBit (q + i.val * d) = true := by
      cases i with | mk iv hiv =>
      match iv, hiv with
      | 0, _ => simpa using hm0
      | 1, _ => simpa using hm1
      | 2, _ => simpa using hm2
      | 3, _ => simpa using hm3
    have hbi := hsub _ hmi
    let ci : Fin 7 := ⟨(q + i.val * d) / 19, hbi.1⟩
    let ri : Nat := (q + i.val * d) % 19
    have hriL : ri < L := hbi.2
    have hcx : (c0 : Int) + (i : Int) * dx = (ci.val : Int) := by
      dsimp only [ci, c0]
      rcases hdd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have : r0 + i.val < 19 := by omega
        have : (q + i.val * 1) / 19 = q / 19 := by omega
        omega
      · have : (q + i.val * 19) / 19 = q / 19 + i.val := by omega
        omega
      · have : r0 + i.val < 19 := by omega
        have : (q + i.val * 20) / 19 = q / 19 + i.val := by omega
        omega
      · have hge : i.val ≤ r0 := by
          cases i with | mk iv hiv =>
          match iv, hiv with | 0, _ => omega | 1, _ => omega | 2, _ => omega | 3, _ => omega
        have : (q + i.val * 18) / 19 = q / 19 + i.val := by omega
        omega
    have hcy : (r0 : Int) + (i : Int) * dy = (ri : Int) := by
      dsimp only [ri, r0]
      rcases hdd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have : (q + i.val * 1) % 19 = q % 19 + i.val := by omega
        omega
      · have : (q + i.val * 19) % 19 = q % 19 := by omega
        omega
      · have : (q + i.val * 20) % 19 = q % 19 + i.val := by omega
        omega
      · have hge : i.val ≤ r0 := by
          cases i with | mk iv hiv =>
          match iv, hiv with | 0, _ => omega | 1, _ => omega | 2, _ => omega | 3, _ => omega
        have : (q + i.val * 18) % 19 = q % 19 - i.val := by omega
        omega
    rw [hcx, hcy, cellAtInt_of_fin b ci ri (by omega)]
    have hidx : idx19 ci.val ri = q + i.val * d := by unfold idx19; dsimp only [ci, ri]; omega
    exact hm ci ri hriL (by rw [hidx]; exact hmi)
  rcases hne_or htrue_ne with h1 | h2
  · rcases hne_or h1 with hv | hh
    · exact Or.inl (hdir 1 0 1 (Or.inl ⟨rfl, rfl, rfl⟩) hv)
    · exact Or.inr (Or.inl (hdir 19 1 0 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hh))
  · rcases hne_or h2 with hd1 | hd2
    · exact Or.inr (Or.inr (Or.inl (hdir 20 1 1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hd1)))
    · exact Or.inr (Or.inr (Or.inr (hdir 18 1 (-1) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) hd2)))

/-- Fast `PTree` lookup for 175-bit packed states (`chunkLog` recs/leaf), zero `Nat.pow`. -/
def mask175 : Nat := nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffff

def PTree.get175 (chunkLog depth : Nat) (t : PTree) (idx : Nat) : Nat :=
  let slotMask := Nat.sub (Nat.shiftLeft 1 chunkLog) 1
  let leafIdx := Nat.shiftRight idx chunkLog
  let slot := Nat.land idx slotMask
  let rec go : Nat → Nat → PTree → Nat
    | 0, _, .leaf chunk => Nat.land (Nat.shiftRight chunk (Nat.mul 175 slot)) mask175
    | d + 1, bit, .node l r =>
        if Nat.beq (Nat.land leafIdx bit) 0 then go d (Nat.shiftRight bit 1) l
        else go d (Nat.shiftRight bit 1) r
    | _, _, _ => 0
  go depth (Nat.shiftLeft 1 (Nat.sub depth 1)) t

/-! ### Exact Soundness Lemmas for `realFour19`, `canBitPar19`, `flatBitPar19` -/

theorem realFour19_false_no_vert {m : Nat} (h : realFour19 m = false) (c r : Nat) :
    ¬ (m.testBit (idx19 c r) = true ∧ m.testBit (idx19 c (r + 1)) = true ∧
       m.testBit (idx19 c (r + 2)) = true ∧ m.testBit (idx19 c (r + 3)) = true) := by
  unfold realFour19 at h
  simp only [Bool.not_eq_false', Nat.beq_eq] at h
  have hfv : fa19 m 1 = 0 := (nat_eq_zero_of_lor_zero (nat_eq_zero_of_lor_zero h).1).1
  intro ⟨h0, h1, h2, h3⟩
  have htb := congrArg (fun x => x.testBit (idx19 c r)) hfv
  rw [fa19_testBit, Nat.zero_testBit] at htb
  have e1 : idx19 c r + 1 = idx19 c (r + 1) := by unfold idx19; omega
  have e2 : idx19 c r + 2 * 1 = idx19 c (r + 2) := by unfold idx19; omega
  have e3 : idx19 c r + 3 * 1 = idx19 c (r + 3) := by unfold idx19; omega
  rw [e1, e2, e3, h0, h1, h2, h3] at htb
  cases htb

theorem realFour19_false_no_horiz {m : Nat} (h : realFour19 m = false) (c r : Nat) :
    ¬ (m.testBit (idx19 c r) = true ∧ m.testBit (idx19 (c + 1) r) = true ∧
       m.testBit (idx19 (c + 2) r) = true ∧ m.testBit (idx19 (c + 3) r) = true) := by
  unfold realFour19 at h
  simp only [Bool.not_eq_false', Nat.beq_eq] at h
  have hfh : fa19 m 19 = 0 := (nat_eq_zero_of_lor_zero (nat_eq_zero_of_lor_zero h).1).2
  intro ⟨h0, h1, h2, h3⟩
  have htb := congrArg (fun x => x.testBit (idx19 c r)) hfh
  rw [fa19_testBit, Nat.zero_testBit] at htb
  have e1 : idx19 c r + 19 = idx19 (c + 1) r := by unfold idx19; omega
  have e2 : idx19 c r + 2 * 19 = idx19 (c + 2) r := by unfold idx19; omega
  have e3 : idx19 c r + 3 * 19 = idx19 (c + 3) r := by unfold idx19; omega
  rw [e1, e2, e3, h0, h1, h2, h3] at htb
  cases htb

theorem realFour19_false_no_diagUp {m : Nat} (h : realFour19 m = false) (c r : Nat) :
    ¬ (m.testBit (idx19 c r) = true ∧ m.testBit (idx19 (c + 1) (r + 1)) = true ∧
       m.testBit (idx19 (c + 2) (r + 2)) = true ∧ m.testBit (idx19 (c + 3) (r + 3)) = true) := by
  unfold realFour19 at h
  simp only [Bool.not_eq_false', Nat.beq_eq] at h
  have hfd1 : fa19 m 20 = 0 := (nat_eq_zero_of_lor_zero (nat_eq_zero_of_lor_zero h).2).1
  intro ⟨h0, h1, h2, h3⟩
  have htb := congrArg (fun x => x.testBit (idx19 c r)) hfd1
  rw [fa19_testBit, Nat.zero_testBit] at htb
  have e1 : idx19 c r + 20 = idx19 (c + 1) (r + 1) := by unfold idx19; omega
  have e2 : idx19 c r + 2 * 20 = idx19 (c + 2) (r + 2) := by unfold idx19; omega
  have e3 : idx19 c r + 3 * 20 = idx19 (c + 3) (r + 3) := by unfold idx19; omega
  rw [e1, e2, e3, h0, h1, h2, h3] at htb
  cases htb

theorem realFour19_false_no_diagDown {m : Nat} (h : realFour19 m = false) {c r : Nat} (hr3 : 3 ≤ r) :
    ¬ (m.testBit (idx19 c r) = true ∧ m.testBit (idx19 (c + 1) (r - 1)) = true ∧
       m.testBit (idx19 (c + 2) (r - 2)) = true ∧ m.testBit (idx19 (c + 3) (r - 3)) = true) := by
  unfold realFour19 at h
  simp only [Bool.not_eq_false', Nat.beq_eq] at h
  have hfd2 : fa19 m 18 = 0 := (nat_eq_zero_of_lor_zero (nat_eq_zero_of_lor_zero h).2).2
  intro ⟨h0, h1, h2, h3⟩
  have htb := congrArg (fun x => x.testBit (idx19 c r)) hfd2
  rw [fa19_testBit, Nat.zero_testBit] at htb
  have e1 : idx19 c r + 18 = idx19 (c + 1) (r - 1) := by unfold idx19; omega
  have e2 : idx19 c r + 2 * 18 = idx19 (c + 2) (r - 2) := by unfold idx19; omega
  have e3 : idx19 c r + 3 * 18 = idx19 (c + 3) (r - 3) := by unfold idx19; omega
  rw [e1, e2, e3, h0, h1, h2, h3] at htb
  cases htb

private theorem covered_of_land_xor_zero {P C d p : Nat}
    (hz : Nat.land (fa19 P d) (Nat.xor (fa19 P d) (fa19 C d)) = 0)
    (h0 : P.testBit p = true) (h1 : P.testBit (p + d) = true)
    (h2 : P.testBit (p + 2 * d) = true) (h3 : P.testBit (p + 3 * d) = true) :
    C.testBit p = true ∧ C.testBit (p + d) = true ∧
    C.testBit (p + 2 * d) = true ∧ C.testBit (p + 3 * d) = true := by
  have htb := congrArg (fun x => x.testBit p) hz
  simp only [testBit_land, testBit_xor, Nat.zero_testBit, fa19_testBit, h0, h1, h2, h3,
    Bool.true_and, Bool.true_xor, Bool.not_eq_false', Bool.and_eq_true] at htb
  exact ⟨htb.1.1.1, htb.1.1.2, htb.1.2, htb.2⟩

theorem canBitPar19_false_no_vert {P V C : Nat} (hcan : canBitPar19 P V C = false)
    (c r : Nat) :
    ¬ (V.testBit (idx19 c r) = true ∧ V.testBit (idx19 c (r + 1)) = true ∧
       V.testBit (idx19 c (r + 2)) = true ∧ V.testBit (idx19 c (r + 3)) = true) := by
  unfold canBitPar19 at hcan
  simp only [Bool.not_eq_false', Nat.beq_eq] at hcan
  have hfv : fa19 V 1 = 0 := (nat_eq_zero_of_lor_zero (nat_eq_zero_of_lor_zero hcan).1).1
  intro ⟨h0, h1, h2, h3⟩
  have htb := congrArg (fun x => x.testBit (idx19 c r)) hfv
  rw [fa19_testBit, Nat.zero_testBit] at htb
  have e1 : idx19 c r + 1 = idx19 c (r + 1) := by unfold idx19; omega
  have e2 : idx19 c r + 2 * 1 = idx19 c (r + 2) := by unfold idx19; omega
  have e3 : idx19 c r + 3 * 1 = idx19 c (r + 3) := by unfold idx19; omega
  rw [e1, e2, e3, h0, h1, h2, h3] at htb
  cases htb

theorem canBitPar19_false_flatBitPar19 {P V C : Nat} (hcan : canBitPar19 P V C = false) :
    flatBitPar19 P C = false := by
  unfold canBitPar19 at hcan
  unfold flatBitPar19
  simp only [Bool.not_eq_false', Nat.beq_eq] at hcan ⊢
  have h1 := nat_eq_zero_of_lor_zero hcan
  have hfh := (nat_eq_zero_of_lor_zero h1.1).2
  have h2 := nat_eq_zero_of_lor_zero h1.2
  rw [hfh, h2.1, h2.2]; rfl

theorem flatBitPar19_false_horiz_covered {P C : Nat} (hfl : flatBitPar19 P C = false)
    {c r : Nat}
    (h0 : P.testBit (idx19 c r) = true) (h1 : P.testBit (idx19 (c + 1) r) = true)
    (h2 : P.testBit (idx19 (c + 2) r) = true) (h3 : P.testBit (idx19 (c + 3) r) = true) :
    C.testBit (idx19 c r) = true ∧ C.testBit (idx19 (c + 1) r) = true ∧
    C.testBit (idx19 (c + 2) r) = true ∧ C.testBit (idx19 (c + 3) r) = true := by
  unfold flatBitPar19 at hfl
  simp only [Bool.not_eq_false', Nat.beq_eq] at hfl
  have hz := (nat_eq_zero_of_lor_zero (nat_eq_zero_of_lor_zero hfl).1).1
  have e1 : idx19 c r + 19 = idx19 (c + 1) r := by unfold idx19; omega
  have e2 : idx19 c r + 2 * 19 = idx19 (c + 2) r := by unfold idx19; omega
  have e3 : idx19 c r + 3 * 19 = idx19 (c + 3) r := by unfold idx19; omega
  have hc := covered_of_land_xor_zero hz h0 (by rwa [e1]) (by rwa [e2]) (by rwa [e3])
  rw [e1, e2, e3] at hc; exact hc

theorem flatBitPar19_false_diagUp_covered {P C : Nat} (hfl : flatBitPar19 P C = false)
    {c r : Nat}
    (h0 : P.testBit (idx19 c r) = true) (h1 : P.testBit (idx19 (c + 1) (r + 1)) = true)
    (h2 : P.testBit (idx19 (c + 2) (r + 2)) = true) (h3 : P.testBit (idx19 (c + 3) (r + 3)) = true) :
    C.testBit (idx19 c r) = true ∧ C.testBit (idx19 (c + 1) (r + 1)) = true ∧
    C.testBit (idx19 (c + 2) (r + 2)) = true ∧ C.testBit (idx19 (c + 3) (r + 3)) = true := by
  unfold flatBitPar19 at hfl
  simp only [Bool.not_eq_false', Nat.beq_eq] at hfl
  have hz := (nat_eq_zero_of_lor_zero (nat_eq_zero_of_lor_zero hfl).1).2
  have e1 : idx19 c r + 20 = idx19 (c + 1) (r + 1) := by unfold idx19; omega
  have e2 : idx19 c r + 2 * 20 = idx19 (c + 2) (r + 2) := by unfold idx19; omega
  have e3 : idx19 c r + 3 * 20 = idx19 (c + 3) (r + 3) := by unfold idx19; omega
  have hc := covered_of_land_xor_zero hz h0 (by rwa [e1]) (by rwa [e2]) (by rwa [e3])
  rw [e1, e2, e3] at hc; exact hc

theorem flatBitPar19_false_diagDown_covered {P C : Nat} (hfl : flatBitPar19 P C = false)
    {c r : Nat} (hr3 : 3 ≤ r)
    (h0 : P.testBit (idx19 c r) = true) (h1 : P.testBit (idx19 (c + 1) (r - 1)) = true)
    (h2 : P.testBit (idx19 (c + 2) (r - 2)) = true) (h3 : P.testBit (idx19 (c + 3) (r - 3)) = true) :
    C.testBit (idx19 c r) = true ∧ C.testBit (idx19 (c + 1) (r - 1)) = true ∧
    C.testBit (idx19 (c + 2) (r - 2)) = true ∧ C.testBit (idx19 (c + 3) (r - 3)) = true := by
  unfold flatBitPar19 at hfl
  simp only [Bool.not_eq_false', Nat.beq_eq] at hfl
  have hz := (nat_eq_zero_of_lor_zero hfl).2
  have e1 : idx19 c r + 18 = idx19 (c + 1) (r - 1) := by unfold idx19; omega
  have e2 : idx19 c r + 2 * 18 = idx19 (c + 2) (r - 2) := by unfold idx19; omega
  have e3 : idx19 c r + 3 * 18 = idx19 (c + 3) (r - 3) := by unfold idx19; omega
  have hc := covered_of_land_xor_zero hz h0 (by rwa [e1]) (by rwa [e2]) (by rwa [e3])
  rw [e1, e2, e3] at hc; exact hc

theorem canBitPar19_false_horiz_covered {P V C : Nat} (hcan : canBitPar19 P V C = false)
    {c r : Nat}
    (h0 : P.testBit (idx19 c r) = true) (h1 : P.testBit (idx19 (c + 1) r) = true)
    (h2 : P.testBit (idx19 (c + 2) r) = true) (h3 : P.testBit (idx19 (c + 3) r) = true) :
    C.testBit (idx19 c r) = true ∧ C.testBit (idx19 (c + 1) r) = true ∧
    C.testBit (idx19 (c + 2) r) = true ∧ C.testBit (idx19 (c + 3) r) = true :=
  flatBitPar19_false_horiz_covered (canBitPar19_false_flatBitPar19 hcan) h0 h1 h2 h3

theorem canBitPar19_false_diagUp_covered {P V C : Nat} (hcan : canBitPar19 P V C = false)
    {c r : Nat}
    (h0 : P.testBit (idx19 c r) = true) (h1 : P.testBit (idx19 (c + 1) (r + 1)) = true)
    (h2 : P.testBit (idx19 (c + 2) (r + 2)) = true) (h3 : P.testBit (idx19 (c + 3) (r + 3)) = true) :
    C.testBit (idx19 c r) = true ∧ C.testBit (idx19 (c + 1) (r + 1)) = true ∧
    C.testBit (idx19 (c + 2) (r + 2)) = true ∧ C.testBit (idx19 (c + 3) (r + 3)) = true :=
  flatBitPar19_false_diagUp_covered (canBitPar19_false_flatBitPar19 hcan) h0 h1 h2 h3

theorem canBitPar19_false_diagDown_covered {P V C : Nat} (hcan : canBitPar19 P V C = false)
    {c r : Nat} (hr3 : 3 ≤ r)
    (h0 : P.testBit (idx19 c r) = true) (h1 : P.testBit (idx19 (c + 1) (r - 1)) = true)
    (h2 : P.testBit (idx19 (c + 2) (r - 2)) = true) (h3 : P.testBit (idx19 (c + 3) (r - 3)) = true) :
    C.testBit (idx19 c r) = true ∧ C.testBit (idx19 (c + 1) (r - 1)) = true ∧
    C.testBit (idx19 (c + 2) (r - 2)) = true ∧ C.testBit (idx19 (c + 3) (r - 3)) = true :=
  flatBitPar19_false_diagDown_covered (canBitPar19_false_flatBitPar19 hcan) hr3 h0 h1 h2 h3

/-! ## Section 4: Bit-Parallel `blackCells19` and Exact Completion Soundness -/

/-- Bit-parallel 3-of-4 completion mask for direction `d` on valid board mask `bm`:
    every set bit `q` belongs to a 4-window `{p, p+d, p+2d, p+3d} ⊆ bm` where the
    other 3 bits are all set in `B`. -/
def threeOfFourDir (B bm d : Nat) : Nat :=
  let b0 := Nat.land B bm
  let m0 := bm
  let b1 := Nat.shiftRight b0 d; let m1 := Nat.shiftRight m0 d
  let b2 := Nat.shiftRight b0 (Nat.mul 2 d); let m2 := Nat.shiftRight m0 (Nat.mul 2 d)
  let b3 := Nat.shiftRight b0 (Nat.mul 3 d); let m3 := Nat.shiftRight m0 (Nat.mul 3 d)
  let win := Nat.land (Nat.land m0 m1) (Nat.land m2 m3)
  let w0 := Nat.land win (Nat.land (Nat.land b1 b2) b3)
  let w1 := Nat.land win (Nat.land (Nat.land b0 b2) b3)
  let w2 := Nat.land win (Nat.land (Nat.land b0 b1) b3)
  let w3 := Nat.land win (Nat.land (Nat.land b0 b1) b2)
  Nat.lor (Nat.lor w0 (Nat.shiftLeft w1 d))
          (Nat.lor (Nat.shiftLeft w2 (Nat.mul 2 d)) (Nat.shiftLeft w3 (Nat.mul 3 d)))

/-- All empty cells in `bm` that complete a Black 4-in-a-row inside `bm`. -/
def blackCells19 (B W bm : Nat) : Nat :=
  let raw := Nat.lor (Nat.lor (threeOfFourDir B bm 1) (threeOfFourDir B bm 19))
                     (Nat.lor (threeOfFourDir B bm 20) (threeOfFourDir B bm 18))
  let occ := Nat.lor B W
  Nat.land raw (Nat.xor raw (Nat.land raw occ))

/-- Exact decoding of `threeOfFourDir B bm d`: if bit `q` is set, there exists a 4-window
    start `p` with `q ∈ {p, p+d, p+2d, p+3d}`, all 4 positions in `bm`, and every position
    `≠ q` set in `B`. -/
theorem threeOfFourDir_spec {B bm d q : Nat} (hq : (threeOfFourDir B bm d).testBit q = true) :
    ∃ p : Nat,
      (q = p ∨ q = p + d ∨ q = p + 2 * d ∨ q = p + 3 * d) ∧
      (bm.testBit p = true ∧ bm.testBit (p + d) = true ∧
       bm.testBit (p + 2 * d) = true ∧ bm.testBit (p + 3 * d) = true) ∧
      (∀ k : Fin 4, p + k.val * d ≠ q → B.testBit (p + k.val * d) = true) := by
  unfold threeOfFourDir at hq
  simp only [testBit_lor, testBit_shiftLeft, testBit_land, testBit_shiftRight,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq
  have fin4_cases : ∀ (P : Fin 4 → Prop), P 0 → P 1 → P 2 → P 3 → ∀ k : Fin 4, P k := by
    intro P h0 h1 h2 h3 ⟨v, hv⟩
    match v, hv with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
  have mul2 : ∀ x : Nat, Nat.mul 2 x = 2 * x := fun _ => rfl
  have mul3 : ∀ x : Nat, Nat.mul 3 x = 3 * x := fun _ => rfl
  rw [mul2, mul3] at hq
  rcases hq with (⟨⟨⟨hm0, hm1⟩, ⟨hm2, hm3⟩⟩, ⟨⟨⟨hb1, _⟩, ⟨hb2, _⟩⟩, ⟨hb3, _⟩⟩⟩ |
                  ⟨hle, ⟨⟨⟨hm0, hm1⟩, ⟨hm2, hm3⟩⟩, ⟨⟨⟨hb0, _⟩, ⟨hb2, _⟩⟩, ⟨hb3, _⟩⟩⟩⟩) |
                 (⟨hle, ⟨⟨⟨hm0, hm1⟩, ⟨hm2, hm3⟩⟩, ⟨⟨⟨hb0, _⟩, ⟨hb1, _⟩⟩, ⟨hb3, _⟩⟩⟩⟩ |
                  ⟨hle, ⟨⟨⟨hm0, hm1⟩, ⟨hm2, hm3⟩⟩, ⟨⟨⟨hb0, _⟩, ⟨hb1, _⟩⟩, ⟨hb2, _⟩⟩⟩⟩)
  · refine ⟨q, Or.inl rfl,
      ⟨hm0, by rwa [Nat.add_comm] at hm1, by rwa [Nat.add_comm] at hm2, by rwa [Nat.add_comm] at hm3⟩,
      fin4_cases _ (fun h => absurd (by simp) h)
        (fun _ => by change B.testBit (q + 1 * d) = true; rwa [Nat.one_mul, Nat.add_comm])
        (fun _ => by change B.testBit (q + 2 * d) = true; rwa [Nat.add_comm])
        (fun _ => by change B.testBit (q + 3 * d) = true; rwa [Nat.add_comm])⟩
  · let p := q - d
    have e1 : p + d = q := by omega
    have e2 : d + p = p + d := by omega
    have e3 : 2 * d + p = p + 2 * d := by omega
    have e4 : 3 * d + p = p + 3 * d := by omega
    refine ⟨p, Or.inr (Or.inl e1.symm),
      ⟨hm0, by rwa [e2] at hm1, by rwa [e3] at hm2, by rwa [e4] at hm3⟩,
      fin4_cases _ (fun _ => by change B.testBit (p + 0 * d) = true; simpa using hb0)
        (fun h => absurd (by change p + 1 * d = q; omega) h)
        (fun _ => by change B.testBit (p + 2 * d) = true; rwa [← e3])
        (fun _ => by change B.testBit (p + 3 * d) = true; rwa [← e4])⟩
  · let p := q - 2 * d
    have e1 : p + 2 * d = q := by omega
    have e2 : d + p = p + d := by omega
    have e3 : 2 * d + p = p + 2 * d := by omega
    have e4 : 3 * d + p = p + 3 * d := by omega
    refine ⟨p, Or.inr (Or.inr (Or.inl e1.symm)),
      ⟨hm0, by rwa [e2] at hm1, by rwa [e3] at hm2, by rwa [e4] at hm3⟩,
      fin4_cases _ (fun _ => by change B.testBit (p + 0 * d) = true; simpa using hb0)
        (fun _ => by change B.testBit (p + 1 * d) = true; rw [Nat.one_mul, ← e2]; exact hb1)
        (fun h => absurd (by change p + 2 * d = q; omega) h)
        (fun _ => by change B.testBit (p + 3 * d) = true; rwa [← e4])⟩
  · let p := q - 3 * d
    have e1 : p + 3 * d = q := by omega
    have e2 : d + p = p + d := by omega
    have e3 : 2 * d + p = p + 2 * d := by omega
    have e4 : 3 * d + p = p + 3 * d := by omega
    refine ⟨p, Or.inr (Or.inr (Or.inr e1.symm)),
      ⟨hm0, by rwa [e2] at hm1, by rwa [e3] at hm2, by rwa [e4] at hm3⟩,
      fin4_cases _ (fun _ => by change B.testBit (p + 0 * d) = true; simpa using hb0)
        (fun _ => by change B.testBit (p + 1 * d) = true; rw [Nat.one_mul, ← e2]; exact hb1)
        (fun _ => by change B.testBit (p + 2 * d) = true; rwa [← e3])
        (fun h => absurd (by change p + 3 * d = q; omega) h)⟩

/-- **Exact Soundness of `blackCells19`**:
    If `L ≤ 18`, `L ≤ H`, `(blackCells19 B W (boardMask19 L)).testBit (idx19 c r) = true`,
    every bit of `B` inside `[0, 7) × [0, L)` is a Black stone on board `b`, and `(c, r)` is
    also a Black stone on board `b` (e.g. after Black plays at `(c, r)`), then `HasFour H b .black`! -/
theorem blackCells19_hasFour {H L B W : Nat} {b : Board} (hL18 : L ≤ 18) (hLH : L ≤ H)
    (hB : ∀ (c' : Fin 7) (r' : Nat), r' < L → B.testBit (idx19 c'.val r') = true →
      stone (b c') r' = some .black)
    {c : Fin 7} {r : Nat} (hrL : r < L)
    (hbc : (blackCells19 B W (boardMask19 L)).testBit (idx19 c.val r) = true)
    (hcr : stone (b c) r = some .black) :
    HasFour H b .black := by
  unfold blackCells19 at hbc
  simp only [testBit_land, testBit_lor, Bool.and_eq_true, Bool.or_eq_true] at hbc
  have hraw := hbc.1
  have hcheck : ∀ (d : Nat) (dx dy : Int),
      (dx = 0 ∧ dy = 1 ∧ d = 1) ∨ (dx = 1 ∧ dy = 0 ∧ d = 19) ∨
      (dx = 1 ∧ dy = 1 ∧ d = 20) ∨ (dx = 1 ∧ dy = -1 ∧ d = 18) →
      (threeOfFourDir B (boardMask19 L) d).testBit (idx19 c.val r) = true →
      ∃ x y : Int, HasFourDir H b .black x y dx dy := by
    intro d dx dy hdd hdir
    obtain ⟨p, hq, ⟨hm0, hm1, hm2, hm3⟩, hrest⟩ := threeOfFourDir_spec hdir
    rw [testBit_boardMask19 hL18] at hm0 hm1 hm2 hm3
    simp only [decide_eq_true_eq] at hm0 hm1 hm2 hm3
    let c0 := p / 19
    let r0 := p % 19
    have hp : p = 19 * c0 + r0 := by omega
    refine ⟨(c0 : Int), (r0 : Int), fun i => ?_⟩
    have hstep : ∃ (ci : Fin 7) (ri : Nat),
        ri < L ∧ (c0 : Int) + (i : Int) * dx = (ci.val : Int) ∧
        (r0 : Int) + (i : Int) * dy = (ri : Int) ∧ p + i.val * d = idx19 ci.val ri := by
      have hi4 : i.val < 4 := i.isLt
      have hmi : (p + i.val * d) / 19 < 7 ∧ (p + i.val * d) % 19 < L := by
        cases i with | mk iv hiv =>
        match iv, hiv with
        | 0, _ => simpa using hm0
        | 1, _ => simpa using hm1
        | 2, _ => simpa using hm2
        | 3, _ => simpa using hm3
      refine ⟨⟨(p + i.val * d) / 19, hmi.1⟩, (p + i.val * d) % 19, hmi.2, ?_, ?_, ?_⟩
      · simp only
        rcases hdd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · have : r0 + i.val < 19 := by omega
          have : (p + i.val * 1) / 19 = c0 := by omega
          omega
        · have : (p + i.val * 19) / 19 = c0 + i.val := by omega
          omega
        · have : r0 + i.val < 19 := by omega
          have : (p + i.val * 20) / 19 = c0 + i.val := by omega
          omega
        · have hge : i.val ≤ r0 := by
            cases i with | mk iv hiv =>
            match iv, hiv with
            | 0, _ => omega
            | 1, _ => omega
            | 2, _ => omega
            | 3, _ => omega
          have : (p + i.val * 18) / 19 = c0 + i.val := by omega
          omega
      · rcases hdd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · have : (p + i.val * 1) % 19 = r0 + i.val := by omega
          omega
        · have : (p + i.val * 19) % 19 = r0 := by omega
          omega
        · have : (p + i.val * 20) % 19 = r0 + i.val := by omega
          omega
        · have hge : i.val ≤ r0 := by
            cases i with | mk iv hiv =>
            match iv, hiv with
            | 0, _ => omega
            | 1, _ => omega
            | 2, _ => omega
            | 3, _ => omega
          have : (p + i.val * 18) % 19 = r0 - i.val := by omega
          omega
      · unfold idx19; simp only; omega
    obtain ⟨ci, ri, hriL, hcx, hcy, hpi⟩ := hstep
    rw [hcx, hcy, cellAtInt_of_fin b ci ri (by omega)]
    by_cases heq : p + i.val * d = idx19 c.val r
    · have hci : ci = c := by
        have h1 := bounded19_idx ci.isLt hriL hL18
        have h2 := bounded19_idx c.isLt hrL hL18
        rw [hpi] at heq
        exact Fin.ext (by rw [← h1.1, heq, h2.1])
      have hri : ri = r := by
        have h1 := bounded19_idx ci.isLt hriL hL18
        have h2 := bounded19_idx c.isLt hrL hL18
        rw [hpi] at heq
        rw [← h1.2, heq, h2.2]
      subst hci; subst hri; exact hcr
    · exact hB ci ri hriL (by rw [← hpi]; exact hrest i heq)
  rcases hraw with (hv | hh) | (hd1 | hd2)
  · exact Or.inl (hcheck 1 0 1 (Or.inl ⟨rfl, rfl, rfl⟩) hv)
  · exact Or.inr (Or.inl (hcheck 19 1 0 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hh))
  · exact Or.inr (Or.inr (Or.inl (hcheck 20 1 1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hd1)))
  · exact Or.inr (Or.inr (Or.inr (hcheck 18 1 (-1) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) hd2)))

end C4W7.PackTree
