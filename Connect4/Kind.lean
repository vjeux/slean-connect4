import Connect4.Paving
import Connect4.Safe

/-!
# Endless boards: tables for strips

A table says what to do in the lowest rows of a strip, at most three of them. Its positions are numbers, with four
bits for each column. After each disc of the opponent it leads to another position of the table: by a disc in the
same strip, or by waiting.

A line of the opponent can lie in two strips. So each strip has *guards*: sets of cells that the opponent never
gets completely. Every line on the board has to contain one.
-/

namespace Connect4.Endless

/-! ## Search trees -/

inductive Tree where
  | leaf
  | node (l : Tree) (x : Nat) (r : Tree)

def Tree.has (k : Nat) : Tree → Bool
  | leaf => false
  | node l x r => bif Nat.beq k x then true else bif Nat.blt k x then l.has k else r.has k

def Tree.all (f : Nat → Bool) : Tree → Bool
  | leaf => true
  | node l x r => f x && l.all f && r.all f

theorem Tree.of_all {f : Nat → Bool} {k : Nat} : ∀ {t : Tree}, t.all f = true → t.has k = true → f k = true
  | leaf, _, h => by simp [Tree.has] at h
  | node l x r, ha, h => by
    simp only [Tree.all, Bool.and_eq_true] at ha
    simp only [Tree.has] at h
    cases e : Nat.beq k x with
    | true => rw [Nat.eq_of_beq_eq_true e]; exact ha.1.1
    | false =>
      rw [e] at h
      cases e' : Nat.blt k x with
      | true => rw [e'] at h; exact Tree.of_all ha.1.2 h
      | false => rw [e'] at h; exact Tree.of_all ha.2 h

/-- The tree for the first `n` numbers of a sorted list, and the rest of the list. -/
def Tree.build : Nat → Nat → List Nat → Tree × List Nat
  | 0, _, l => (leaf, l)
  | _, 0, l => (leaf, l)
  | fuel + 1, n, l =>
    match build fuel (n / 2) l with
    | (t, []) => (t, [])
    | (t, x :: l) =>
      let r := build fuel (n - n / 2 - 1) l
      (node t x r.1, r.2)

/-! ## Tables -/

/-- A kind of strip, and a table for it. -/
structure Kind where
  /-- the number of columns -/
  columns : Nat
  /-- the number of rows with a table -/
  rows : Nat
  /-- the guards, as pairs of a column and a row -/
  guards : List (List (Nat × Nat))
  /-- the positions -/
  positions : List Nat

namespace Kind

variable (K : Kind)

/-- The four bits of column `i`. -/
def digit (k i : Nat) : Nat := k / 16 ^ i % 16

/-- The opponent has broken no guard. -/
def guarded (k : Nat) : Bool := K.guards.all fun g => !(g.all fun x => claim (digit k x.1) x.2)

/-- Whatever the opponent does in this position, no guard is broken, and there's an answer. A disc in the third row
is answered on top. -/
def answered (wait : Bool) (has : Nat → Bool) (k : Nat) : Bool :=
  K.guarded k && (List.range K.columns).all fun i =>
    let v := digit k i
    let k' := k + (v + 1) * 16 ^ i
    2 ^ K.rows ≤ v || (K.guarded k' && ((4 ≤ v && has k') || (v < 4 && ((wait && has k') ||
      (List.range K.columns).any fun j => digit k' j < 2 ^ K.rows && has (k' + digit k' j * 16 ^ j)))))

/-- The empty position. -/
def start : Nat → Nat
  | 0 => 0
  | n + 1 => start n + 16 ^ n

def tree : Tree := (Tree.build 11 K.positions.length K.positions).1

/-- The whole check. -/
def check (wait : Bool) : Bool :=
  K.rows ≤ 3 && K.tree.all (K.answered wait fun k => K.tree.has k) && K.tree.has (start K.columns)

/-- `p` can start in column `i`. -/
def opens (i : Nat) : Bool := i < K.columns && 0 < K.rows && K.tree.has (start K.columns + 16 ^ i)

/-! ## A strip and its number -/

/-- The number for the lowest rows of the columns `0` to `n - 1`. -/
def key (p : Player) (s : Connect4.Board) : Nat → Nat
  | 0 => 0
  | n + 1 => key p s n + code p (s n) * 16 ^ n

theorem key_lt (p : Player) (s : Connect4.Board) : ∀ n, key p s n < 16 ^ n
  | 0 => by simp [key]
  | n + 1 => by
    have h := key_lt p s n
    have h' := code_lt_16 p (s n)
    have : (code p (s n) + 1) * 16 ^ n ≤ 16 * 16 ^ n := Nat.mul_le_mul_right _ h'
    rw [key, Nat.pow_succ, Nat.mul_comm (16 ^ n)]
    rw [Nat.add_mul] at this
    omega

theorem digit_key (p : Player) (s : Connect4.Board) {i : Nat} : ∀ {n}, i < n → digit (key p s n) i = code p (s i)
  | n + 1, h => by
    have hlt := key_lt p s n
    have hc := code_lt_16 p (s n)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
    · have ih := digit_key p s h
      unfold digit at *
      have e : 16 ^ n = 16 ^ i * (16 * 16 ^ (n - i - 1)) := by
        rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]
        congr 1
        omega
      rw [key, e, Nat.mul_left_comm, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)),
        show code p (s n) * (16 * 16 ^ (n - i - 1)) = 16 * (code p (s n) * 16 ^ (n - i - 1)) from
          Nat.mul_left_comm .., Nat.add_mul_mod_self_left]
      exact ih
    · unfold digit
      rw [key, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hlt, Nat.zero_add,
        Nat.mod_eq_of_lt hc]

theorem key_drop {p q : Player} {s : Connect4.Board} {i d : Nat} (hd : code p (s i ++ [q]) = code p (s i) + d) :
    ∀ {n}, i < n → key p (s.drop q i) n = key p s n + d * 16 ^ i
  | n + 1, h => by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
    · rw [key, key, key_drop hd h, Connect4.Board.drop_ne _ _ (by omega)]
      omega
    · have e : ∀ m, m ≤ i → key p (s.drop q i) m = key p s m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih => rw [key, key, ih (by omega), Connect4.Board.drop_ne _ _ (by omega)]
      rw [key, key, e i (Nat.le_refl i), Connect4.Board.drop_same, hd, Nat.add_mul]
      omega

theorem key_empty (p : Player) : ∀ n, key p .empty n = start n
  | 0 => rfl
  | n + 1 => by rw [key, key_empty p n, start, Connect4.Board.empty]; simp [code]

/-! ## Taking care of a strip -/

/-- After a move of the opponent: the number tells what they have, and no guard is broken. -/
structure Fine (p : Player) (s : Connect4.Board) : Prop where
  above : ∀ i, i < K.columns → Above p (s i)
  guard : K.guarded (key p s K.columns) = true

/-- Before a move of the opponent: the position is in the table, too, and the next cell above the third row is one
of theirs. -/
structure Ok (height : Option Nat) (p : Player) (s : Connect4.Board) : Prop where
  above : ∀ i, i < K.columns → Above p (s i)
  next : ∀ i, i < K.columns → Next height p (s i)
  known : K.tree.has (key p s K.columns) = true

variable {K}

theorem Ok.fine {wait : Bool} {height : Option Nat} {p : Player} {s : Connect4.Board}
    (hK : K.check wait = true) (h : K.Ok height p s) : K.Fine p s := by
  simp only [check, Bool.and_eq_true] at hK
  have := Tree.of_all hK.1.2 h.known
  simp only [answered, Bool.and_eq_true] at this
  exact ⟨h.above, this.1⟩

theorem all_drop {P : List Player → Prop} {s : Connect4.Board} {q : Player} {i n : Nat}
    (h : ∀ i, i < n → P (s i)) (hi : P (s i ++ [q])) : ∀ j, j < n → P (s.drop q i j) := by
  intro j hj
  by_cases e : j = i
  · subst e; rw [Connect4.Board.drop_same]; exact hi
  · rw [Connect4.Board.drop_ne _ _ e]; exact h j hj

/-- **A table that passes the check takes care of a strip.** If the board has a top, then it's in the rows with a
table, or the player can wait. -/
theorem Ok.step {wait : Bool} {height : Option Nat} {p : Player} {s : Connect4.Board} {i : Nat}
    (hK : K.check wait = true) (hrows : K.rows = 3 ∨ height = some K.rows)
    (htop : K.rows = 3 → wait = true ∨ height = none) (hhigh : ∀ h, height = some h → K.rows ≤ h)
    (h : K.Ok height p s) (hi : i < K.columns) (hroom : HasRoom height (s i)) :
    K.Fine p (s.drop p.other i) ∧ ((wait = true ∧ K.Ok height p (s.drop p.other i)) ∨
      ∃ j, j < K.columns ∧ HasRoom height (s.drop p.other i j) ∧
        K.Ok height p ((s.drop p.other i).drop p j)) := by
  have hk := hK
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hk
  have hr3 : K.rows ≤ 3 := hk.1.1
  have hans := Tree.of_all hk.1.2 h.known
  simp only [answered, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hans
  have habove : ∀ j, j < K.columns → Above p (s.drop p.other i j) :=
    all_drop h.above (above_theirs (h.above i hi) (h.next i hi) hroom)
  -- the answer on top, above the rows with a table
  have top : 2 ≤ (s i).length → HasRoom height (s i ++ [p.other]) →
      K.tree.has (key p (s.drop p.other i) K.columns) = true → 3 ≤ (s i ++ [p.other]).length →
      ∃ j, j < K.columns ∧ HasRoom height (s.drop p.other i j) ∧
        K.Ok height p ((s.drop p.other i).drop p j) := by
    intro h2 hr hkn h3
    refine ⟨i, hi, by rw [Connect4.Board.drop_same]; exact hr, ?_, ?_, ?_⟩
    · refine all_drop habove ?_
      rw [Connect4.Board.drop_same]
      exact above_ours (above_theirs (h.above i hi) (h.next i hi) hroom)
    · intro j hj
      by_cases e : j = i
      · subst e
        rw [Connect4.Board.drop_same, Connect4.Board.drop_same]
        exact next_top h2 (h.next j hj) hroom
      · rw [Connect4.Board.drop_ne _ _ e, Connect4.Board.drop_ne _ _ e]
        exact h.next j hj
    · have hc : code p (s.drop p.other i i ++ [p]) = code p (s.drop p.other i i) + 0 := by
        rw [Connect4.Board.drop_same, code_append_high h3, Nat.add_zero]
      rw [key_drop hc hi, Nat.zero_mul]
      exact hkn
  -- waiting, if the column is full
  have full : ¬HasRoom height (s i ++ [p.other]) →
      K.tree.has (key p (s.drop p.other i) K.columns) = true → K.Ok height p (s.drop p.other i) := by
    intro hf hkn
    refine ⟨habove, fun j hj => ?_, hkn⟩
    by_cases e : j = i
    · subst e
      rw [Connect4.Board.drop_same]
      exact fun _ hr => (hf hr).elim
    · rw [Connect4.Board.drop_ne _ _ e]
      exact h.next j hj
  have hwait : ¬HasRoom height (s i ++ [p.other]) → K.rows = 3 → wait = true := fun hf h3 =>
    (htop h3).resolve_right fun e => hf fun h' hh => by simp [e] at hh
  rcases Nat.lt_or_ge (s i).length 3 with hlen | hlen
  · -- one of the lowest rows
    have hin : (s i).length < K.rows := by
      rcases hrows with e | e
      · omega
      · exact hroom _ e
    have hv : code p (s i) < 2 ^ K.rows := (code_lt hr3).2 hin
    have hkey : key p (s.drop p.other i) K.columns = key p s K.columns + (code p (s i) + 1) * 16 ^ i :=
      key_drop (by rw [code_append_low hlen, bitOf_other]; omega) hi
    have hd := hans.2 i hi
    rw [digit_key p s hi] at hd
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
    have hd := hd.resolve_left (by omega)
    simp only [Bool.and_eq_true] at hd
    rw [← hkey] at hd
    obtain ⟨hg, hd⟩ := hd
    refine ⟨⟨habove, hg⟩, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hd
    rcases hd with ⟨h4, hkn⟩ | ⟨h4, hd⟩
    · -- the third row: the answer goes on top
      have hl2 : 2 ≤ (s i).length := Nat.le_of_not_lt fun hlt => by
        have := (code_lt (p := p) (n := 2) (by omega)).2 hlt
        omega
      by_cases hr : HasRoom height (s i ++ [p.other])
      · exact .inr (top hl2 hr hkn (by simp; omega))
      · exact .inl ⟨hwait hr (by omega), full hr hkn⟩
    · have hl1 : (s i).length < 2 := (code_lt (p := p) (n := 2) (by omega)).1 h4
      have hnext : ∀ j, j < K.columns → Next height p (s.drop p.other i j) :=
        all_drop h.next fun h3 _ => by simp at h3; omega
      rcases hd with ⟨hw, hkn⟩ | ⟨j, hj, hjv, hkn⟩
      · -- waiting
        exact .inl ⟨hw, habove, hnext, hkn⟩
      · -- an answer in one of the lowest rows
        rw [digit_key _ _ hj] at hjv hkn
        have hlj := (code_lt hr3).1 hjv
        refine .inr ⟨j, hj, fun h' hh => Nat.lt_of_lt_of_le hlj (hhigh h' hh), ?_, ?_, ?_⟩
        · exact all_drop habove (above_ours (habove j hj))
        · exact all_drop hnext (next_ours (by omega))
        · have hc : code p (s.drop p.other i j ++ [p]) =
              code p (s.drop p.other i j) + code p (s.drop p.other i j) := by
            rw [code_append_low (by omega), bitOf_self]
            omega
          rw [key_drop hc hj]
          exact hkn
  · -- higher up
    have h3 : K.rows = 3 := hrows.resolve_right fun e => by have := hroom _ e; omega
    have hkey : key p (s.drop p.other i) K.columns = key p s K.columns := by
      rw [key_drop (d := 0) (by rw [code_append_high hlen]; rfl) hi, Nat.zero_mul, Nat.add_zero]
    have hkn : K.tree.has (key p (s.drop p.other i) K.columns) = true := by rw [hkey]; exact h.known
    refine ⟨⟨habove, by rw [hkey]; exact hans.1⟩, ?_⟩
    by_cases hr : HasRoom height (s i ++ [p.other])
    · exact .inr (top (by omega) hr hkn (by simp; omega))
    · exact .inl ⟨hwait hr h3, full hr hkn⟩

/-! ## Starting a strip -/

theorem Ok.empty {wait : Bool} {height : Option Nat} {p : Player} (hK : K.check wait = true) :
    K.Ok height p .empty := by
  simp only [check, Bool.and_eq_true] at hK
  exact ⟨fun _ _ => above_low (Nat.zero_le _), fun _ _ h => absurd h (by simp [Connect4.Board.empty]),
    by rw [key_empty]; exact hK.2⟩

theorem Ok.opening {height : Option Nat} {p : Player} {i : Nat} (hi : K.opens i = true) :
    i < K.columns ∧ K.Ok height p (Connect4.Board.empty.drop p i) := by
  simp only [opens, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨⟨hi, _⟩, hk⟩ := hi
  refine ⟨hi, ?_, ?_, ?_⟩
  · exact all_drop (fun _ _ => above_low (Nat.zero_le _)) (above_low (by simp [Connect4.Board.empty]))
  · exact all_drop (fun _ _ h => absurd h (by simp [Connect4.Board.empty]))
      (fun h => absurd h (by simp [Connect4.Board.empty]))
  · rw [key_drop (d := 1) (by simp [Connect4.Board.empty, code]) hi, key_empty, Nat.one_mul]
    exact hk

/-! ## Lines -/

theorem low_cases (r : Nat) : (r < 4 ∧ low r = r) ∨ (4 ≤ r ∧ low r = 2 + r % 2) := by
  unfold low
  split <;> omega

theorem low_row (s : Slope) (r j : Nat) (hj : j < 4) : low (s.row (low r) j) = low (s.row r j) := by
  have h1 := low_cases r
  have h2 := low_cases (s.row (low r) j)
  have h3 := low_cases (s.row r j)
  cases s <;> simp only [Slope.row] at * <;> omega

/-- Is this guard in the line that starts in row `r` and `a` columns to the right of the strip next to it, or
of the strip itself if `d = 0`? -/
def inLine (n d : Nat) (s : Slope) (r a : Nat) (g : List (Nat × Nat)) : Bool :=
  g.all fun x => x.1 < n && (List.range 4).any fun j => a + j == d + x.1 && low (s.row r j) == x.2

/-- Does every line that starts in strip `A` contain a guard of `A`, or of the strip `B` on the right? If there
are only one or two rows, then only for lines on the board. -/
def covers (A B : Kind) : Bool :=
  [Slope.flat, .up, .down].all fun s => (List.range 4).all fun r => (List.range A.columns).all fun a =>
    (A.rows < 3 && !(List.range 4).all fun j => s.row r j < A.rows) || A.columns + B.columns < a + 4 ||
    A.guards.any (inLine A.columns 0 s r a) || B.guards.any (inLine B.columns A.columns s r a)

end Kind

/-! ## The whole board -/

/-- A way to cut the board into strips of these kinds, from left to right. -/
structure Layout (f : Field) (K : Int → Kind) (wait : Bool) extends Cut f where
  columns : ∀ k, width k = (K k).columns
  /-- A strip is on the board completely or not at all. -/
  whole : ∀ k i j, i < width k → j < width k → f.column (start k + i) → f.column (start k + j)
  next : ∀ c, f.column c → start (strip c + 1) = start (strip c) + width (strip c)
  near : ∀ c, f.column c → f.column (c + 3) →
    c + 3 < start (strip c) + width (strip c) + width (strip c + 1)
  check : ∀ k, (K k).check wait = true
  covers : ∀ c, f.column c → (K (strip c)).covers (K (strip c + 1)) = true
  rows : ∀ k, (K k).rows = 3 ∨ f.height = some (K k).rows
  top : wait = true ∨ f.height = none
  high : ∀ k h, f.height = some h → (K k).rows ≤ h
  room : HasRoom f.height []
  fresh : wait = true → ∀ N : Int, ∃ (k : Int) (i : Nat), N ≤ start k ∧
    f.column (start k + i) ∧ (K k).opens i = true
  opening : ∃ (k : Int) (i : Nat), f.column (start k + i) ∧ (K k).opens i = true

variable {f : Field} {K : Int → Kind} {wait : Bool}

/-- A guard is broken if the opponent has all its cells. -/
theorem not_fine {A : Kind} {p : Player} {s : Connect4.Board} {g : List (Nat × Nat)} (hg : g ∈ A.guards)
    (h : ∀ x, x ∈ g → x.1 < A.columns ∧ ∃ r, low r = x.2 ∧ s.Has p.other x.1 r) : ¬A.Fine p s := by
  intro hf
  have := hf.guard
  simp only [Kind.guarded, List.all_eq_true, Bool.not_eq_true'] at this
  have := this g hg
  rw [← Bool.not_eq_true, List.all_eq_true] at this
  refine this fun x hx => ?_
  obtain ⟨h1, r, h2, h3⟩ := h x hx
  rw [Kind.digit_key _ _ h1, ← h2]
  exact claim_of_disc (hf.above _ h1) h3

theorem Layout.lines (t : Layout f K wait) {p : Player} {b : Board}
    (hf : ∀ k, (K k).Fine p (t.part b k)) (hb : Inside f b) : ¬b.Four p.other := by
  have hcol : ∀ c r, b.Has p.other c r → f.column c := fun c r h => hb.column c fun e => by
    simp [Board.Has, e] at h
  -- the columns of the board, seen from a strip
  have hpart : ∀ k (x : Nat), x < (K k).columns → t.part b k x = b (t.start k + x) := by
    intro k x hx
    unfold Cut.part
    rw [t.columns, ite_eq_left hx]
  have key : ∀ (s : Slope) (c : Int) (r : Nat), (∀ i : Nat, i < 4 → b.Has p.other (c + i) (s.row r i)) → False := by
    intro s c r h
    have h0 := hcol _ _ (h 0 (by omega))
    have h3 := hcol _ _ (h 3 (by omega))
    simp only [Int.natCast_zero, Int.add_zero] at h0
    have hin := t.inside c h0
    have hnear := t.near c h0 h3
    have hnext := t.next c h0
    have hcov := t.covers c h0
    have hw := t.columns (t.strip c)
    have hw' := t.columns (t.strip c + 1)
    obtain ⟨a, ha⟩ : ∃ a : Nat, c = t.start (t.strip c) + a := ⟨(c - t.start (t.strip c)).toNat, by omega⟩
    simp only [Kind.covers, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at hcov
    have hlow : low r < 4 := by unfold low; split <;> omega
    rcases hcov s (by cases s <;> simp) (low r) hlow a (by omega) with ((hc | hc) | ⟨g, hg, hc⟩) | ⟨g, hg, hc⟩
    · -- a line above the top
      obtain ⟨hr, hc⟩ := hc
      have htop := (t.rows (t.strip c)).resolve_left (by omega)
      rw [← Bool.not_eq_true, List.all_eq_true] at hc
      refine hc fun j hj => ?_
      simp only [List.mem_range] at hj
      have hlt : ∀ j : Nat, j < 4 → s.row r j < (K (t.strip c)).rows := fun j hj => by
        have := (List.getElem?_eq_some_iff.1 (h j hj)).1
        exact Nat.lt_of_lt_of_le this (hb.top _ _ htop)
      have : low r = r := by
        have h0 := hlt 0 (by omega)
        have h3 := hlt 3 (by omega)
        unfold low
        rw [ite_eq_left]
        cases s <;> simp only [Slope.row] at h0 h3 <;> omega
      rw [this]
      exact decide_eq_true (hlt j hj)
    · -- a line that leaves the board
      omega
    · -- a guard in the same strip
      refine not_fine hg (fun x hx => ?_) (hf (t.strip c))
      simp only [Kind.inLine, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.mem_range, beq_iff_eq] at hc
      obtain ⟨h1, j, hj, h2, h3⟩ := hc x hx
      refine ⟨h1, s.row r j, by rw [← h3, Kind.low_row _ _ _ hj], ?_⟩
      have := h j hj
      unfold Connect4.Board.Has
      rw [hpart _ _ h1, show t.start (t.strip c) + (x.1 : Int) = c + (j : Int) by omega]
      exact this
    · -- a guard in the next strip
      refine not_fine hg (fun x hx => ?_) (hf (t.strip c + 1))
      simp only [Kind.inLine, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.mem_range, beq_iff_eq] at hc
      obtain ⟨h1, j, hj, h2, h3⟩ := hc x hx
      refine ⟨h1, s.row r j, by rw [← h3, Kind.low_row _ _ _ hj], ?_⟩
      have := h j hj
      unfold Connect4.Board.Has
      rw [hpart _ _ h1, show t.start (t.strip c + 1) + (x.1 : Int) = c + (j : Int) by omega]
      exact this
  rintro ⟨c, r, h | h | h | h⟩
  · exact key .flat c r h
  · -- on top of each other
    have h0 := hcol c _ (h 0 (by omega))
    have hin := t.inside c h0
    have hlt := t.place_lt h0
    have ha := (hf (t.strip c)).above (t.place c) (by rw [← t.columns]; exact hlt)
    rw [t.part_place _ h0] at ha
    exact claim_apart (claim_of_disc ha (h 2 (by omega))) (claim_of_disc ha (h 3 (by omega)))
  · exact key .up c r h
  · exact key .down c r h

/-- **A board that can be cut into strips like this is a draw.** -/
theorem Layout.draw (t : Layout f K wait) : Draw f := by
  refine draw_of_care (t := t.toCut) (wait := wait = true) (fun p k => (K k).Ok f.height p)
    (fun p k => (K k).Fine p) (fun p => ?_) (fun p k => Kind.Ok.empty (t.check k)) ?_
  · refine { step := fun k s i hs hi hc hr => ?_, fine := fun k s h => h.fine (t.check k),
             lines := fun b hb hin => t.lines hb hin, fresh := fun hw N => ?_ }
    · have hi' : i < (K k).columns := by rw [← t.columns]; exact hi
      obtain ⟨h1, h2⟩ := hs.step (t.check k) (t.rows k) (fun _ => t.top) (t.high k) hi' hr
      refine ⟨h1, h2.imp id ?_⟩
      rintro ⟨j, hj, h3, h4⟩
      have hj' : j < t.width k := by rw [t.columns]; exact hj
      exact ⟨j, hj', t.whole k i j hi hj' hc, h3, h4⟩
    · obtain ⟨k, i, h1, h2, h3⟩ := t.fresh hw N
      obtain ⟨h4, h5⟩ := Kind.Ok.opening (height := f.height) (p := p) h3
      exact ⟨k, i, h1, by rw [t.columns]; exact h4, h2, t.room, h5⟩
  · obtain ⟨k, i, h2, h3⟩ := t.opening
    obtain ⟨h4, h5⟩ := Kind.Ok.opening (height := f.height) (p := .first) h3
    exact ⟨k, i, by rw [t.columns]; exact h4, h2, t.room, h5⟩

end Connect4.Endless
