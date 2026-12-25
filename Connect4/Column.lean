import Connect4.Endless
import Connect4.Plan

/-!
# Endless boards: one column

The three lowest discs of a column are written down as a number: a `1`, and then a bit for each disc from the
bottom up, `1` for the opponent's. Above the third row the player answers every disc on top, so there it's known
who gets which cell.
-/

namespace Connect4.Endless

/-- The bit of a disc. -/
def bitOf (p q : Player) : Nat := if q = p then 0 else 1

/-- The number for the three lowest discs of a column. -/
def code (p : Player) : List Player → Nat
  | [] => 1
  | [a] => 2 + bitOf p a
  | [a, b] => 4 + 2 * bitOf p a + bitOf p b
  | a :: b :: c :: _ => 8 + 4 * bitOf p a + 2 * bitOf p b + bitOf p c

/-- Can the opponent have the cell in row `r` of a column with this number, now or later? Row 2 also stands for all
the even rows above it, and row 3 for all the odd ones. -/
def claim (v r : Nat) : Bool :=
  match r with
  | 0 => v == 3 || v / 2 == 3 || v / 4 == 3
  | 1 => v == 5 || v == 7 || (8 ≤ v && v / 2 % 2 == 1)
  | 2 => 8 ≤ v && v % 2 == 1
  | _ => 8 ≤ v && v % 2 == 0

/-- The row that stands for row `r`. -/
def low (r : Nat) : Nat := if r < 4 then r else 2 + r % 2

/-- Is there an empty cell in a column with these discs? -/
def HasRoom (height : Option Nat) (l : List Player) : Prop := ∀ h, height = some h → l.length < h

/-- Above the third row, the opponent has only what the number says. -/
def Above (p : Player) (l : List Player) : Prop :=
  ∀ r, 3 ≤ r → l[r]? = some p.other → claim (code p l) (low r) = true

/-- The next cell above the third row is one of the opponent's. -/
def Next (height : Option Nat) (p : Player) (l : List Player) : Prop :=
  3 ≤ l.length → HasRoom height l → claim (code p l) (low l.length) = true

theorem bitOf_le (p q : Player) : bitOf p q ≤ 1 := by unfold bitOf; split <;> omega
@[simp] theorem bitOf_self (p : Player) : bitOf p p = 0 := by simp [bitOf]
@[simp] theorem bitOf_other (p : Player) : bitOf p p.other = 1 := by cases p <;> rfl

theorem code_lt_16 (p : Player) (l : List Player) : code p l < 16 := by
  match l with
  | [] => simp [code]
  | [a] => have := bitOf_le p a; simp only [code]; omega
  | [a, b] => have := bitOf_le p a; have := bitOf_le p b; simp only [code]; omega
  | a :: b :: c :: _ =>
    have := bitOf_le p a; have := bitOf_le p b; have := bitOf_le p c; simp only [code]; omega

theorem code_lt {p : Player} {l : List Player} {n : Nat} (hn : n ≤ 3) : code p l < 2 ^ n ↔ l.length < n := by
  match l with
  | [] =>
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp [code]
  | [a] =>
    have := bitOf_le p a
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp only [code, List.length_cons, List.length_nil]; omega
  | [a, b] =>
    have := bitOf_le p a; have := bitOf_le p b
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp only [code, List.length_cons, List.length_nil]; omega
  | a :: b :: c :: l =>
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp only [code, List.length_cons]; omega

theorem code_append_low {p q : Player} {l : List Player} (h : l.length < 3) :
    code p (l ++ [q]) = 2 * code p l + bitOf p q := by
  match l, h with
  | [], _ => rfl
  | [a], _ => simp only [code, List.cons_append, List.nil_append]; omega
  | [a, b], _ => simp only [code, List.cons_append, List.nil_append]; omega

theorem code_append_high {p q : Player} {l : List Player} (h : 3 ≤ l.length) : code p (l ++ [q]) = code p l := by
  match l, h with
  | a :: b :: c :: l, _ => rfl

/-- With two discs or more, the number is at least 4. -/
theorem four_le_code {p : Player} {l : List Player} (h : 2 ≤ l.length) : 4 ≤ code p l :=
  Nat.le_of_not_lt fun h' => by
    have := (code_lt (p := p) (l := l) (n := 2) (by omega)).1 h'
    omega

/-- What the opponent has, the number says. -/
theorem claim_of_disc {p : Player} {l : List Player} {r : Nat} (hl : Above p l) (h : l[r]? = some p.other) :
    claim (code p l) (low r) = true := by
  rcases Nat.lt_or_ge r 3 with hr | hr
  · have hlen := (List.getElem?_eq_some_iff.1 h).1
    match l, r with
    | [a], 0 => simp at h; subst h; simp [code, low, claim]
    | [a, b], 0 =>
      simp at h; subst h; have := bitOf_le p b; simp [code, low, claim]; omega
    | [a, b], 1 =>
      simp at h; subst h; have := bitOf_le p a; simp [code, low, claim]; omega
    | a :: b :: c :: l, 0 =>
      simp at h; subst h; have := bitOf_le p b; have := bitOf_le p c; simp [code, low, claim]; omega
    | a :: b :: c :: l, 1 =>
      simp at h; subst h; have := bitOf_le p a; have := bitOf_le p c; simp [code, low, claim]; omega
    | a :: b :: c :: l, 2 =>
      simp at h; subst h; have := bitOf_le p a; have := bitOf_le p b; simp [code, low, claim]; omega
    | [], r => simp at hlen
    | [a], r + 1 => simp at hlen
    | [a, b], r + 2 => simp at hlen; omega
    | a :: b :: c :: l, r + 3 => omega
  · exact hl r hr h

/-- The opponent never has two neighbouring cells from the third row on. -/
theorem claim_apart {v r : Nat} (h₁ : claim v (low (r + 2)) = true) (h₂ : claim v (low (r + 3)) = true) : False := by
  have key : ∀ x, (claim v 2 = true → claim v 3 = true → x) := by
    intro x a b
    simp only [claim, Bool.and_eq_true, beq_iff_eq] at a b
    omega
  have l2 : low (r + 2) = 2 + r % 2 := by unfold low; split <;> omega
  have l3 : low (r + 3) = 3 - r % 2 := by unfold low; split <;> omega
  rw [l2] at h₁
  rw [l3] at h₂
  rcases Nat.mod_two_eq_zero_or_one r with e | e <;> rw [e] at h₁ h₂
  · exact key _ h₁ h₂
  · exact key _ h₂ h₁

theorem low_two {r : Nat} (h : 2 ≤ r) : low (r + 2) = low r := by
  unfold low
  split <;> split <;> omega

/-! ## A disc is dropped -/

theorem above_low {p : Player} {l : List Player} (h : l.length ≤ 3) : Above p l := by
  intro r hr hh
  have := (List.getElem?_eq_some_iff.1 hh).1
  omega

theorem above_ours {p : Player} {l : List Player} (h : Above p l) : Above p (l ++ [p]) := by
  rcases Nat.lt_or_ge l.length 3 with hl | hl
  · exact above_low (by simp; omega)
  · intro r hr hh
    rw [code_append_high hl]
    rcases Nat.lt_or_ge r l.length with hr' | hr'
    · rw [List.getElem?_append_left hr'] at hh
      exact h r hr hh
    · have := (List.getElem?_eq_some_iff.1 hh).1
      have e : r = l.length := by simp at this; omega
      subst e
      rw [List.getElem?_concat_length] at hh
      exact absurd (Option.some.inj hh) (by cases p <;> simp [Player.other])

theorem above_theirs {height : Option Nat} {p : Player} {l : List Player} (h : Above p l) (hn : Next height p l)
    (hroom : HasRoom height l) : Above p (l ++ [p.other]) := by
  rcases Nat.lt_or_ge l.length 3 with hl | hl
  · exact above_low (by simp; omega)
  · intro r hr hh
    rw [code_append_high hl]
    rcases Nat.lt_or_ge r l.length with hr' | hr'
    · rw [List.getElem?_append_left hr'] at hh
      exact h r hr hh
    · have := (List.getElem?_eq_some_iff.1 hh).1
      have e : r = l.length := by simp at this; omega
      subst e
      exact hn hl hroom

/-- The answer on top of the opponent's disc, from the third row on. -/
theorem next_top {height : Option Nat} {p : Player} {l : List Player} (h2 : 2 ≤ l.length) (hn : Next height p l)
    (hroom : HasRoom height l) : Next height p (l ++ [p.other] ++ [p]) := by
  intro _ _
  rw [code_append_high (by simp; omega)]
  have e : (l ++ [p.other] ++ [p]).length = l.length + 2 := by simp
  rw [e]
  rcases Nat.lt_or_ge l.length 3 with hl | hl
  · have hl : l.length = 2 := by omega
    rw [hl, code_append_low (by omega), bitOf_other]
    have h2 := four_le_code (p := p) (l := l) (by omega)
    show claim (2 * code p l + 1) 2 = true
    simp [claim]
    omega
  · rw [code_append_high hl, low_two (by omega)]
    exact hn hl hroom

/-- An answer in one of the three lowest rows. -/
theorem next_ours {height : Option Nat} {p : Player} {l : List Player} (hl : l.length < 3) :
    Next height p (l ++ [p]) := by
  intro h3 _
  have hl : l.length = 2 := by simp at h3; omega
  have h2 := four_le_code (p := p) (l := l) (by omega)
  rw [code_append_low (by omega), bitOf_self, List.length_append, hl]
  show claim (2 * code p l + 0) 3 = true
  simp [claim]
  omega

end Connect4.Endless
