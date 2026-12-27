/-!
# Physical 7-Column Gravity Connect-Four (`C4W7.Game`) — Zero-Mathlib Core

Self-contained formalization of standard gravity Connect-Four on a `7 × H` board
(zero external dependencies, zero Mathlib, strict standard Lean 4 kernel axioms only):

- `Player.black` moves first (`totalStones % 2 = 0`), `Player.white` moves second.
- Columns `0..6` are bottom-up lists of stones (`row 0` is the bottom cell).
- `HasFour H b p`: player `p` has 4 consecutive stones horizontally, vertically, or diagonally
  inside `[0, 7) × [0, H)`.
- `WinFor H p k b`: player `p` has a forced win from board `b` within `k` plies.
- `Won H b := ∃ k, WinFor H .black k b`: Black has a forced win from `b`.
- `mirrorBoard`: left-right symmetry reducing White replies `4, 5, 6` to `2, 1, 0`.
- `towerPos n` (`3^n`) and `seven_even_win_of_all_odd_towers`:
  reduces `WinFor (2 * m) .black (7 * (2 * m)) emptyBoard` to odd centre-tower branches
  `3^n · w` (`w ∈ {0, 1, 2}`) plus full-centre `3^(2*m)`.
-/

namespace C4W7

inductive Player : Type
  | black
  | white
  deriving DecidableEq, Repr

def Player.opponent : Player → Player
  | .black => .white
  | .white => .black

@[simp] theorem Player.opponent_black : Player.opponent .black = .white := rfl
@[simp] theorem Player.opponent_white : Player.opponent .white = .black := rfl
@[simp] theorem Player.opponent_involutive (p : Player) : p.opponent.opponent = p := by
  cases p <;> rfl

/-- Helper: split any `c : Fin 7` into its 7 concrete values without Mathlib `fin_cases`. -/
theorem fin7_cases {P : Fin 7 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) :
    ∀ c : Fin 7, P c := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6

theorem fin7_rev_injective {a b : Fin 7} (h : a.rev = b.rev) : a = b := by
  have hv := congrArg Fin.val h
  simp only [Fin.val_rev] at hv
  exact Fin.ext (by omega)

/-- A 7-column gravity board: each column `c : Fin 7` stores stones bottom-up (`row 0` first). -/
abbrev Board : Type := Fin 7 → List Player

def emptyBoard : Board := fun _ => []

/-- Read stone at row `r` (0-indexed from bottom) of a column. -/
def stone : List Player → Nat → Option Player
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, r + 1 => stone xs r

theorem stone_bound : ∀ (col : List Player) (r : Nat) (p : Player),
    stone col r = some p → r < col.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, r + 1, p, h => Nat.succ_lt_succ (stone_bound xs r p h)

theorem stone_none_of_ge : ∀ (col : List Player) (r : Nat),
    col.length ≤ r → stone col r = none
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: xs, r + 1, h => stone_none_of_ge xs r (Nat.le_of_succ_le_succ h)

theorem stone_append : ∀ (col : List Player) (q : Player) (r : Nat),
    stone (col ++ [q]) r =
      if r < col.length then stone col r
      else if r = col.length then some q
      else none
  | [], q, 0 => rfl
  | [], q, r + 1 => rfl
  | x :: xs, q, 0 => by simp [stone]
  | x :: xs, q, r + 1 => by
      simp only [List.cons_append, stone, List.length_cons]
      rw [stone_append xs q r]
      by_cases hlt : r < xs.length
      · have h1 : r + 1 < xs.length + 1 := Nat.succ_lt_succ hlt
        rw [ite_eq_left hlt, ite_eq_left h1]
      · rw [ite_eq_right hlt, ite_eq_right (show ¬ (r + 1 < xs.length + 1) by omega)]
        by_cases heq : r = xs.length
        · rw [ite_eq_left heq, ite_eq_left (show r + 1 = xs.length + 1 by omega)]
        · rw [ite_eq_right heq, ite_eq_right (show r + 1 ≠ xs.length + 1 by omega)]

theorem stone_append_other {col : List Player} {p q : Player} {r : Nat}
    (hne : q ≠ p) (h : stone (col ++ [q]) r = some p) : stone col r = some p := by
  rw [stone_append] at h
  by_cases hlt : r < col.length
  · rw [ite_eq_left hlt] at h; exact h
  · rw [ite_eq_right hlt] at h
    by_cases heq : r = col.length
    · rw [ite_eq_left heq] at h
      have hqp : q = p := Option.some.inj h
      exact absurd hqp hne
    · rw [ite_eq_right heq] at h; cases h

/-- Cell lookup at integer coordinates `(x, y)` on a `7 × H` board. -/
def cellAtInt (H : Nat) (b : Board) (x y : Int) : Option Player :=
  if hx : 0 ≤ x ∧ x < 7 then
    if 0 ≤ y ∧ y < (H : Int) then
      stone (b ⟨x.toNat, by omega⟩) y.toNat
    else none
  else none

theorem cellAtInt_some {H : Nat} {b : Board} {x y : Int} {p : Player}
    (h : cellAtInt H b x y = some p) :
    ∃ c : Fin 7, x = (c.val : Int) ∧ 0 ≤ y ∧ y < (H : Int) ∧ stone (b c) y.toNat = some p := by
  unfold cellAtInt at h
  by_cases hx : 0 ≤ x ∧ x < 7
  · rw [dite_eq_left hx] at h
    by_cases hy : 0 ≤ y ∧ y < (H : Int)
    · rw [ite_eq_left hy] at h
      refine ⟨⟨x.toNat, by omega⟩, ?_, hy.1, hy.2, h⟩
      change x = (x.toNat : Int)
      omega
    · rw [ite_eq_right hy] at h; cases h
  · rw [dite_eq_right hx] at h; cases h

theorem cellAtInt_of_fin {H : Nat} (b : Board) (c : Fin 7) (r : Nat) (hr : r < H) :
    cellAtInt H b (c.val : Int) (r : Int) = stone (b c) r := by
  unfold cellAtInt
  have hx : 0 ≤ (c.val : Int) ∧ (c.val : Int) < 7 := ⟨Int.natCast_nonneg _, by omega⟩
  have hy : 0 ≤ (r : Int) ∧ (r : Int) < (H : Int) := ⟨Int.natCast_nonneg _, by omega⟩
  rw [dite_eq_left hx, ite_eq_left hy]
  have hf : (⟨(c.val : Int).toNat, by omega⟩ : Fin 7) = c := Fin.ext (by simp)
  rw [hf]; simp

/-- Four consecutive stones of player `p` starting at `(x, y)` in direction `(dx, dy)`. -/
def HasFourDir (H : Nat) (b : Board) (p : Player) (x y dx dy : Int) : Prop :=
  ∀ i : Fin 4, cellAtInt H b (x + (i : Int) * dx) (y + (i : Int) * dy) = some p

/-- Player `p` has a 4-in-a-row (vertical, horizontal, diag-up, or diag-down). -/
def HasFour (H : Nat) (b : Board) (p : Player) : Prop :=
  (∃ x y : Int, HasFourDir H b p x y 0 1) ∨
  (∃ x y : Int, HasFourDir H b p x y 1 0) ∨
  (∃ x y : Int, HasFourDir H b p x y 1 1) ∨
  (∃ x y : Int, HasFourDir H b p x y 1 (-1))

def Valid (H : Nat) (b : Board) : Prop := ∀ c : Fin 7, (b c).length ≤ H
def Legal (H : Nat) (b : Board) (c : Fin 7) : Prop := (b c).length < H
def BoardFull (H : Nat) (b : Board) : Prop := ∀ c : Fin 7, (b c).length = H

def play (b : Board) (c : Fin 7) (p : Player) : Board :=
  fun d => if d = c then b d ++ [p] else b d

@[simp] theorem play_eq (b : Board) (c : Fin 7) (p : Player) :
    play b c p c = b c ++ [p] := by simp [play]

@[simp] theorem play_ne (b : Board) (c d : Fin 7) (p : Player) (hne : d ≠ c) :
    play b c p d = b d := by simp [play, hne]

def totalStones (b : Board) : Nat :=
  (b 0).length + (b 1).length + (b 2).length + (b 3).length +
  (b 4).length + (b 5).length + (b 6).length

def toMove (b : Board) : Player :=
  if totalStones b % 2 = 0 then .black else .white

theorem totalStones_play (b : Board) (c : Fin 7) (p : Player) :
    totalStones (play b c p) = totalStones b + 1 := by
  refine fin7_cases (P := fun c => totalStones (play b c p) = totalStones b + 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ c <;> (unfold totalStones play; simp; omega)

theorem toMove_play (b : Board) (c : Fin 7) (p : Player) :
    toMove (play b c p) = (toMove b).opponent := by
  unfold toMove
  rw [totalStones_play]
  by_cases he : totalStones b % 2 = 0
  · have ho : (totalStones b + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_left he, ite_eq_right ho]; rfl
  · have he' : (totalStones b + 1) % 2 = 0 := by omega
    rw [ite_eq_right he, ite_eq_left he']; rfl

theorem valid_play {H : Nat} {b : Board} {c : Fin 7} {p : Player}
    (hv : Valid H b) (hl : Legal H b c) : Valid H (play b c p) := by
  intro d
  by_cases hd : d = c
  · subst hd; simp only [play_eq, List.length_append, List.length_singleton]; exact hl
  · rw [play_ne b c d p hd]; exact hv d

/-- Forced win for player `p` from board `b` within `k` plies. -/
def WinFor (H : Nat) (p : Player) : Nat → Board → Prop
  | 0, b => HasFour H b p ∧ ¬ HasFour H b p.opponent
  | k + 1, b =>
      ¬ HasFour H b p.opponent ∧
      (HasFour H b p ∨
       (¬ BoardFull H b ∧
        if toMove b = p then
          ∃ c : Fin 7, Legal H b c ∧ WinFor H p k (play b c p)
        else
          ∀ c : Fin 7, Legal H b c → WinFor H p k (play b c p.opponent)))

/-- Black has a forced win from `b` on `7 × H`. -/
def Won (H : Nat) (b : Board) : Prop := ∃ k : Nat, WinFor H .black k b

theorem WinFor.mono {H : Nat} {p : Player} : ∀ {k k' : Nat} {b : Board},
    k ≤ k' → WinFor H p k b → WinFor H p k' b
  | 0, 0, _, _, h => h
  | 0, _ + 1, _, _, ⟨hp, ho⟩ => ⟨ho, Or.inl hp⟩
  | _ + 1, 0, _, hle, _ => by omega
  | k + 1, k' + 1, b, hle, ⟨ho, hbody⟩ => by
      refine ⟨ho, ?_⟩
      rcases hbody with hp | ⟨hnf, hstep⟩
      · exact Or.inl hp
      · refine Or.inr ⟨hnf, ?_⟩
        by_cases ht : toMove b = p
        · rw [ite_eq_left ht] at hstep ⊢
          obtain ⟨c, hl, hw⟩ := hstep
          exact ⟨c, hl, WinFor.mono (Nat.le_of_succ_le_succ hle) hw⟩
        · rw [ite_eq_right ht] at hstep ⊢
          intro c hl
          exact WinFor.mono (Nat.le_of_succ_le_succ hle) (hstep c hl)

theorem won_of_hasFour_black {H : Nat} {b : Board}
    (hb : HasFour H b .black) (hnw : ¬ HasFour H b .white) : Won H b :=
  ⟨0, hb, hnw⟩

theorem won_step_black {H : Nat} {b : Board} {c : Fin 7}
    (htm : toMove b = .black) (hnw : ¬ HasFour H b .white)
    (hl : Legal H b c) (hw : Won H (play b c .black)) : Won H b := by
  obtain ⟨k, hk⟩ := hw
  refine ⟨k + 1, hnw, Or.inr ⟨fun hfull => Nat.ne_of_lt hl (hfull c), ?_⟩⟩
  rw [ite_eq_left htm]
  exact ⟨c, hl, hk⟩

theorem won_step_white {H : Nat} {b : Board}
    (htm : toMove b = .white) (hnw : ¬ HasFour H b .white) (hnf : ¬ BoardFull H b)
    (hstep : ∀ c : Fin 7, Legal H b c → Won H (play b c .white)) : Won H b := by
  have hne : toMove b ≠ .black := by rw [htm]; decide
  have hex : ∀ c : Fin 7, ∃ k : Nat, Legal H b c → WinFor H .black k (play b c .white) := by
    intro c
    by_cases hl : Legal H b c
    · obtain ⟨k, hk⟩ := hstep c hl
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hl⟩
  let kf : Fin 7 → Nat := fun c => Classical.choose (hex c)
  have hkf : ∀ c : Fin 7, Legal H b c → WinFor H .black (kf c) (play b c .white) :=
    fun c => Classical.choose_spec (hex c)
  let K := max (kf 0) (max (kf 1) (max (kf 2) (max (kf 3) (max (kf 4) (max (kf 5) (kf 6))))))
  refine ⟨K + 1, hnw, Or.inr ⟨hnf, ?_⟩⟩
  rw [ite_eq_right hne]
  intro c hl
  have hle : kf c ≤ K :=
    fin7_cases (P := fun c => kf c ≤ K)
      (by dsimp only [K]; omega) (by dsimp only [K]; omega) (by dsimp only [K]; omega)
      (by dsimp only [K]; omega) (by dsimp only [K]; omega) (by dsimp only [K]; omega)
      (by dsimp only [K]; omega) c
  exact WinFor.mono hle (hkf c hl)

/-- Playing any stone preserves every existing 4-in-a-row. -/
theorem hasFour_play_mono {H : Nat} {b : Board} {p q : Player} {c : Fin 7}
    (hf : HasFour H b p) : HasFour H (play b c q) p := by
  have stepDir : ∀ x y dx dy : Int,
      HasFourDir H b p x y dx dy → HasFourDir H (play b c q) p x y dx dy := by
    intro x y dx dy hd i
    obtain ⟨d, hdx, hy0, hylt, hst⟩ := cellAtInt_some (hd i)
    have hst' : stone (play b c q d) (y + (i : Int) * dy).toNat = some p := by
      by_cases hdc : d = c
      · subst hdc
        rw [play_eq, stone_append, ite_eq_left (stone_bound _ _ _ hst)]
        exact hst
      · rw [play_ne b c d q hdc]; exact hst
    have hy_eq : y + (i : Int) * dy = ((y + (i : Int) * dy).toNat : Int) := by omega
    rw [hdx, hy_eq, cellAtInt_of_fin (play b c q) d _ (by omega)]
    exact hst'
  rcases hf with ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩
  · exact Or.inl ⟨x, y, stepDir _ _ _ _ hd⟩
  · exact Or.inr (Or.inl ⟨x, y, stepDir _ _ _ _ hd⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x, y, stepDir _ _ _ _ hd⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, y, stepDir _ _ _ _ hd⟩))

/-- Playing a stone of player `q ≠ p` cannot create a 4-in-a-row for player `p`. -/
theorem hasFour_of_play_other {H : Nat} {b : Board} {p q : Player} {c : Fin 7}
    (hne : q ≠ p) (hf : HasFour H (play b c q) p) : HasFour H b p := by
  have stepDir : ∀ x y dx dy : Int,
      HasFourDir H (play b c q) p x y dx dy → HasFourDir H b p x y dx dy := by
    intro x y dx dy hd i
    obtain ⟨d, hdx, hy0, hylt, hst⟩ := cellAtInt_some (hd i)
    have hst' : stone (b d) (y + (i : Int) * dy).toNat = some p := by
      by_cases hdc : d = c
      · subst hdc
        rw [play_eq] at hst
        exact stone_append_other hne hst
      · rw [play_ne b c d q hdc] at hst; exact hst
    have hy_eq : y + (i : Int) * dy = ((y + (i : Int) * dy).toNat : Int) := by omega
    rw [hdx, hy_eq, cellAtInt_of_fin b d _ (by omega)]
    exact hst'
  rcases hf with ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩
  · exact Or.inl ⟨x, y, stepDir _ _ _ _ hd⟩
  · exact Or.inr (Or.inl ⟨x, y, stepDir _ _ _ _ hd⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x, y, stepDir _ _ _ _ hd⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, y, stepDir _ _ _ _ hd⟩))

theorem play_comm {b : Board} {c₁ c₂ : Fin 7} (hne : c₁ ≠ c₂) (p₁ p₂ : Player) :
    play (play b c₁ p₁) c₂ p₂ = play (play b c₂ p₂) c₁ p₁ := by
  funext d
  by_cases h1 : d = c₁
  · subst h1
    rw [play_ne _ c₂ d p₂ hne, play_eq, play_eq, play_ne _ c₂ d p₂ hne]
  · by_cases h2 : d = c₂
    · subst h2
      rw [play_eq, play_ne _ c₁ d p₁ h1, play_ne _ c₁ d p₁ h1, play_eq]
    · rw [play_ne _ c₂ d p₂ h2, play_ne _ c₁ d p₁ h1,
          play_ne _ c₁ d p₁ h1, play_ne _ c₂ d p₂ h2]

/-- **Double-Threat Leaf Theorem**: White to move, no immediate White win, and two distinct
    legal immediate Black wins ⇒ Black wins in 2 plies. -/
theorem double_threat_wins {H : Nat} {b : Board}
    (htm : toMove b = .white)
    (hnow : ¬ HasFour H b .white)
    (hno_imm_w : ∀ w : Fin 7, Legal H b w → ¬ HasFour H (play b w .white) .white)
    {c₁ c₂ : Fin 7} (hne : c₁ ≠ c₂)
    (hl₁ : Legal H b c₁) (hl₂ : Legal H b c₂)
    (hw₁ : HasFour H (play b c₁ .black) .black)
    (hw₂ : HasFour H (play b c₂ .black) .black) :
    WinFor H .black 2 b := by
  refine ⟨hnow, Or.inr ⟨fun hfull => Nat.ne_of_lt hl₁ (hfull c₁), ?_⟩⟩
  have hne_tm : toMove b ≠ .black := by rw [htm]; decide
  rw [ite_eq_right hne_tm]
  intro w hlw
  let b₁ := play b w .white
  have hnow₁ : ¬ HasFour H b₁ .white := hno_imm_w w hlw
  have htm₁ : toMove b₁ = .black := by
    change toMove (play b w .white) = .black
    rw [toMove_play, htm]; rfl
  have reply_wins : ∀ c : Fin 7, c ≠ w → Legal H b c →
      HasFour H (play b c .black) .black → WinFor H .black 1 b₁ := by
    intro c hcw hlc hwc
    have hlc₁ : Legal H b₁ c := by
      unfold Legal; change (play b w .white c).length < H
      rw [play_ne b w c .white hcw]; exact hlc
    refine ⟨hnow₁, Or.inr ⟨fun hfull => Nat.ne_of_lt hlc₁ (hfull c), ?_⟩⟩
    rw [ite_eq_left htm₁]
    refine ⟨c, hlc₁, ?_⟩
    have hcomm : play b₁ c .black = play (play b c .black) w .white :=
      play_comm hcw.symm .white .black
    exact ⟨by rw [hcomm]; exact hasFour_play_mono hwc,
           fun hwf => hnow₁ (hasFour_of_play_other (by decide) hwf)⟩
  by_cases hw_eq : w = c₁
  · exact reply_wins c₂ (by rw [hw_eq]; exact hne.symm) hl₂ hw₂
  · exact reply_wins c₁ (Ne.symm hw_eq) hl₁ hw₁

/-- If Black has a forced win on `7 × H`, then `WinFor H .black (7 * H - totalStones b) b`. -/
theorem winFor_bound {H : Nat} {p : Player} : ∀ {k : Nat} {b : Board},
    Valid H b → WinFor H p k b → WinFor H p (7 * H - totalStones b) b := by
  intro k
  induction k with
  | zero =>
      intro b _ h
      exact WinFor.mono (Nat.zero_le _) h
  | succ k ih =>
      intro b hv ⟨ho, hbody⟩
      rcases hbody with hp | ⟨hnf, hstep⟩
      · exact WinFor.mono (Nat.zero_le _) ⟨hp, ho⟩
      · have htot_lt : totalStones b < 7 * H := by
          have hex : ∃ c : Fin 7, (b c).length < H :=
            Classical.byContradiction fun hall => by
              apply hnf
              intro c
              have hge : H ≤ (b c).length :=
                Classical.byContradiction fun hlt => hall ⟨c, Nat.lt_of_not_ge hlt⟩
              exact Nat.le_antisymm (hv c) hge
          obtain ⟨c, hc⟩ := hex
          have h0 := hv 0; have h1 := hv 1; have h2 := hv 2; have h3 := hv 3
          have h4 := hv 4; have h5 := hv 5; have h6 := hv 6
          have hlt7 : (b c).length < H → totalStones b < 7 * H :=
            fin7_cases (P := fun c => (b c).length < H → totalStones b < 7 * H)
              (fun h => by unfold totalStones; omega)
              (fun h => by unfold totalStones; omega)
              (fun h => by unfold totalStones; omega)
              (fun h => by unfold totalStones; omega)
              (fun h => by unfold totalStones; omega)
              (fun h => by unfold totalStones; omega)
              (fun h => by unfold totalStones; omega) c
          exact hlt7 hc
        have heq : 7 * H - totalStones b = (7 * H - (totalStones b + 1)) + 1 := by omega
        rw [heq]
        refine ⟨ho, Or.inr ⟨hnf, ?_⟩⟩
        by_cases ht : toMove b = p
        · rw [ite_eq_left ht] at hstep ⊢
          obtain ⟨c, hl, hw⟩ := hstep
          refine ⟨c, hl, ?_⟩
          have hw' := ih (valid_play hv hl) hw
          rw [totalStones_play] at hw'
          exact hw'
        · rw [ite_eq_right ht] at hstep ⊢
          intro c hl
          have hw' := ih (valid_play hv hl) (hstep c hl)
          rw [totalStones_play] at hw'
          exact hw'

theorem won_empty_iff_winFor_full (H : Nat) :
    Won H emptyBoard ↔ WinFor H .black (7 * H) emptyBoard := by
  constructor
  · intro ⟨k, hk⟩
    have hv : Valid H emptyBoard := fun _ => Nat.zero_le _
    have h0 : totalStones emptyBoard = 0 := rfl
    have h := winFor_bound hv hk
    simpa [h0] using h
  · intro h; exact ⟨7 * H, h⟩

/-! ## Left-Right Mirror Symmetry -/

def mirrorBoard (b : Board) : Board := fun c => b c.rev

@[simp] theorem mirrorBoard_apply (b : Board) (c : Fin 7) : mirrorBoard b c = b c.rev := rfl

@[simp] theorem mirrorBoard_involutive (b : Board) : mirrorBoard (mirrorBoard b) = b := by
  funext c; simp [mirrorBoard]

theorem cellAtInt_mirrorBoard {H : Nat} (b : Board) (x y : Int) :
    cellAtInt H (mirrorBoard b) x y = cellAtInt H b (6 - x) y := by
  unfold cellAtInt
  by_cases hx : 0 ≤ x ∧ x < 7
  · have hx' : 0 ≤ 6 - x ∧ 6 - x < 7 := by omega
    rw [dite_eq_left hx, dite_eq_left hx']
    have heq : (Fin.rev ⟨x.toNat, by omega⟩ : Fin 7) = ⟨(6 - x).toNat, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    simp only [mirrorBoard]; rw [heq]
  · have hx' : ¬ (0 ≤ 6 - x ∧ 6 - x < 7) := by omega
    rw [dite_eq_right hx, dite_eq_right hx']

theorem hasFour_of_mirrorBoard {H : Nat} {b : Board} {p : Player}
    (hf : HasFour H (mirrorBoard b) p) : HasFour H b p := by
  have hrev : ∀ i : Fin 4, ((Fin.rev i : Fin 4) : Nat) + (i : Nat) = 3 := by
    intro i; have := i.isLt; simp only [Fin.val_rev]; omega
  rcases hf with ⟨x, y, hf⟩ | ⟨x, y, hf⟩ | ⟨x, y, hf⟩ | ⟨x, y, hf⟩
  · refine Or.inl ⟨6 - x, y, fun i => ?_⟩
    have hi := hf i; rw [cellAtInt_mirrorBoard] at hi
    have e : 6 - (x + (i : Int) * 0) = 6 - x + (i : Int) * 0 := by omega
    rw [e] at hi; exact hi
  · refine Or.inr (Or.inl ⟨3 - x, y, fun i => ?_⟩)
    have hi := hf i.rev; have hr := hrev i; rw [cellAtInt_mirrorBoard] at hi
    have e1 : 6 - (x + ((i.rev : Fin 4) : Int) * 1) = 3 - x + (i : Int) * 1 := by omega
    have e2 : y + ((i.rev : Fin 4) : Int) * 0 = y + (i : Int) * 0 := by omega
    rw [e1, e2] at hi; exact hi
  · refine Or.inr (Or.inr (Or.inr ⟨3 - x, y + 3, fun i => ?_⟩))
    have hi := hf i.rev; have hr := hrev i; rw [cellAtInt_mirrorBoard] at hi
    have e1 : 6 - (x + ((i.rev : Fin 4) : Int) * 1) = 3 - x + (i : Int) * 1 := by omega
    have e2 : y + ((i.rev : Fin 4) : Int) * 1 = y + 3 + (i : Int) * (-1) := by omega
    rw [e1, e2] at hi; exact hi
  · refine Or.inr (Or.inr (Or.inl ⟨3 - x, y - 3, fun i => ?_⟩))
    have hi := hf i.rev; have hr := hrev i; rw [cellAtInt_mirrorBoard] at hi
    have e1 : 6 - (x + ((i.rev : Fin 4) : Int) * 1) = 3 - x + (i : Int) * 1 := by omega
    have e2 : y + ((i.rev : Fin 4) : Int) * (-1) = y - 3 + (i : Int) * 1 := by omega
    rw [e1, e2] at hi; exact hi

theorem hasFour_mirrorBoard_iff {H : Nat} (b : Board) (p : Player) :
    HasFour H (mirrorBoard b) p ↔ HasFour H b p :=
  ⟨hasFour_of_mirrorBoard, fun hf =>
    hasFour_of_mirrorBoard (b := mirrorBoard b) (by rw [mirrorBoard_involutive]; exact hf)⟩

theorem totalStones_mirrorBoard (b : Board) : totalStones (mirrorBoard b) = totalStones b := by
  unfold totalStones mirrorBoard
  have r0 : (0 : Fin 7).rev = 6 := rfl
  have r1 : (1 : Fin 7).rev = 5 := rfl
  have r2 : (2 : Fin 7).rev = 4 := rfl
  have r3 : (3 : Fin 7).rev = 3 := rfl
  have r4 : (4 : Fin 7).rev = 2 := rfl
  have r5 : (5 : Fin 7).rev = 1 := rfl
  have r6 : (6 : Fin 7).rev = 0 := rfl
  rw [r0, r1, r2, r3, r4, r5, r6]; omega

theorem toMove_mirrorBoard (b : Board) : toMove (mirrorBoard b) = toMove b := by
  unfold toMove; rw [totalStones_mirrorBoard]

theorem play_mirrorBoard (b : Board) (c : Fin 7) (p : Player) :
    play (mirrorBoard b) c p = mirrorBoard (play b c.rev p) := by
  funext d
  by_cases hd : d = c
  · subst hd; simp [mirrorBoard, play]
  · have hne : d.rev ≠ c.rev := fun e => hd (fin7_rev_injective e)
    simp [mirrorBoard, play, hd, hne]

theorem winFor_mirrorBoard {H : Nat} (p : Player) (k : Nat) (b : Board)
    (hw : WinFor H p k b) : WinFor H p k (mirrorBoard b) := by
  induction k generalizing b with
  | zero =>
      exact ⟨(hasFour_mirrorBoard_iff b p).mpr hw.1,
             fun hf => hw.2 (hasFour_of_mirrorBoard hf)⟩
  | succ k ih =>
      refine ⟨fun hf => hw.1 (hasFour_of_mirrorBoard hf), ?_⟩
      rcases hw.2 with hwin | ⟨hnf, hstep⟩
      · exact Or.inl ((hasFour_mirrorBoard_iff b p).mpr hwin)
      · have hnf' : ¬ BoardFull H (mirrorBoard b) := by
          intro hfull; apply hnf; intro c; simpa [mirrorBoard] using hfull c.rev
        refine Or.inr ⟨hnf', ?_⟩
        rw [toMove_mirrorBoard]
        by_cases ht : toMove b = p
        · rw [ite_eq_left ht] at hstep ⊢
          obtain ⟨c, hc, hchild⟩ := hstep
          refine ⟨c.rev, by simpa [Legal, mirrorBoard] using hc, ?_⟩
          rw [play_mirrorBoard, Fin.rev_rev]
          exact ih _ hchild
        · rw [ite_eq_right ht] at hstep ⊢
          intro c hc
          rw [play_mirrorBoard]
          exact ih _ (hstep c.rev hc)

theorem won_mirrorBoard {H : Nat} {b : Board} (hw : Won H b) : Won H (mirrorBoard b) := by
  obtain ⟨k, hk⟩ := hw; exact ⟨k, winFor_mirrorBoard .black k b hk⟩

/-! ## Centre Tower `3^n` & Universal Even-Height Reduction -/

def turnPlayer (n : Nat) : Player := if n % 2 = 0 then .black else .white

def towerCol : Nat → List Player
  | 0 => []
  | n + 1 => towerCol n ++ [turnPlayer n]

@[simp] theorem towerCol_length (n : Nat) : (towerCol n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [towerCol, ih]

def towerPos (n : Nat) : Board :=
  fun c => if c = (3 : Fin 7) then towerCol n else []

theorem play_towerPos_center (n : Nat) :
    play (towerPos n) 3 (turnPlayer n) = towerPos (n + 1) := by
  funext c
  by_cases hc : c = 3
  · subst hc; simp [play, towerPos, towerCol]
  · simp [play, towerPos, hc]

theorem totalStones_towerPos (n : Nat) : totalStones (towerPos n) = n := by
  unfold totalStones towerPos; simp

theorem toMove_towerPos (n : Nat) : toMove (towerPos n) = turnPlayer n := by
  unfold toMove turnPlayer; rw [totalStones_towerPos]

theorem mirrorBoard_towerPos (n : Nat) : mirrorBoard (towerPos n) = towerPos n := by
  funext c
  exact fin7_cases (P := fun c => mirrorBoard (towerPos n) c = towerPos n c)
    rfl rfl rfl rfl rfl rfl rfl c

theorem won_towerPos_mirror {H n : Nat} (w : Fin 7)
    (hw : Won H (play (towerPos n) w .white)) :
    Won H (play (towerPos n) w.rev .white) := by
  have hm := won_mirrorBoard hw
  have hb : mirrorBoard (play (towerPos n) w .white) = play (towerPos n) w.rev .white := by
    have h1 : play (towerPos n) w.rev .white = play (mirrorBoard (towerPos n)) w.rev .white := by
      rw [mirrorBoard_towerPos]
    rw [h1, play_mirrorBoard, Fin.rev_rev]
  rw [hb] at hm; exact hm

theorem towerPos_no_white_four (H n : Nat) : ¬ HasFour H (towerPos n) .white := by
  intro hf
  have hcol : ∀ (c : Fin 7) (r : Nat), c ≠ 3 → stone (towerPos n c) r ≠ some .white := by
    intro c r hc; simp [towerPos, hc, stone]
  have hstone : ∀ m k, k < m → stone (towerCol m) k = some (turnPlayer k) := by
    intro m
    induction m with
    | zero => intro k hk; omega
    | succ m ih =>
        intro k hk
        simp only [towerCol, stone_append, towerCol_length]
        by_cases hlt : k < m
        · rw [ite_eq_left hlt]; exact ih k hlt
        · have heq : k = m := by omega
          rw [ite_eq_right hlt, ite_eq_left heq, heq]
  have hno_vert : ∀ (r : Nat), ¬ (stone (towerCol n) r = some .white ∧
      stone (towerCol n) (r + 1) = some .white) := by
    intro r ⟨h1, h2⟩
    have hlt1 : r < n := by simpa [towerCol_length] using stone_bound _ _ _ h1
    have hlt2 : r + 1 < n := by simpa [towerCol_length] using stone_bound _ _ _ h2
    rw [hstone n r hlt1] at h1
    rw [hstone n (r + 1) hlt2] at h2
    unfold turnPlayer at h1 h2
    by_cases he : r % 2 = 0
    · rw [ite_eq_left he] at h1; cases h1
    · have he2 : (r + 1) % 2 = 0 := by omega
      rw [ite_eq_left he2] at h2; cases h2
  have must3 : ∀ (c : Fin 7) (r : Nat), stone (towerPos n c) r = some .white → c = 3 :=
    fun c r h => Classical.byContradiction fun hc => hcol c r hc h
  rcases hf with ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩
  · obtain ⟨c0, hx0, hy0, _, hs0⟩ := cellAtInt_some (hd 0)
    obtain ⟨c1, hx1, hy1, _, hs1⟩ := cellAtInt_some (hd 1)
    have hc0 := must3 c0 _ hs0; have hc1 := must3 c1 _ hs1
    subst hc0; subst hc1
    simp only [towerPos, ↓reduceIte] at hs0 hs1
    have hr : (y + (1 : Fin 4) * 1).toNat = (y + (0 : Fin 4) * 1).toNat + 1 := by omega
    rw [hr] at hs1
    exact hno_vert _ ⟨hs0, hs1⟩
  · obtain ⟨c0, hx0, _, _, hs0⟩ := cellAtInt_some (hd 0)
    obtain ⟨c1, hx1, _, _, hs1⟩ := cellAtInt_some (hd 1)
    have hc0 := must3 c0 _ hs0; have hc1 := must3 c1 _ hs1
    subst hc0; subst hc1; omega
  · obtain ⟨c0, hx0, _, _, hs0⟩ := cellAtInt_some (hd 0)
    obtain ⟨c1, hx1, _, _, hs1⟩ := cellAtInt_some (hd 1)
    have hc0 := must3 c0 _ hs0; have hc1 := must3 c1 _ hs1
    subst hc0; subst hc1; omega
  · obtain ⟨c0, hx0, _, _, hs0⟩ := cellAtInt_some (hd 0)
    obtain ⟨c1, hx1, _, _, hs1⟩ := cellAtInt_some (hd 1)
    have hc0 := must3 c0 _ hs0; have hc1 := must3 c1 _ hs1
    subst hc0; subst hc1; omega

/-- Downward induction on centre tower from `3^H` down to `3^0 = emptyBoard`. -/
theorem tower_full_even_induction {m : Nat} (hm : 3 ≤ m)
    (hside : ∀ n : Nat, 1 ≤ n → n < 2 * m → n % 2 = 1 →
      ∀ w : Fin 7, w.val ≤ 2 → Won (2 * m) (play (towerPos n) w .white))
    (hfull : Won (2 * m) (towerPos (2 * m))) :
    ∀ d : Nat, 2 * d ≤ 2 * m → Won (2 * m) (towerPos (2 * m - 2 * d)) := by
  intro d
  induction d with
  | zero => intro _; simpa using hfull
  | succ d ih =>
      intro hd
      let n := 2 * m - 2 * (d + 1)
      have hn_lt : n < 2 * m := by omega
      have hn_even : n % 2 = 0 := by omega
      have hn1_odd : (n + 1) % 2 = 1 := by omega
      have hn2_eq : n + 2 = 2 * m - 2 * d := by omega
      have ih_step : Won (2 * m) (towerPos (n + 2)) := by
        rw [hn2_eq]; exact ih (by omega)
      have htm_n : toMove (towerPos n) = .black := by
        rw [toMove_towerPos]; simp [turnPlayer, hn_even]
      have hl_n : Legal (2 * m) (towerPos n) 3 := by
        unfold Legal; simpa [towerPos] using hn_lt
      refine won_step_black htm_n (towerPos_no_white_four (2 * m) n) hl_n ?_
      have hpb : play (towerPos n) 3 .black = towerPos (n + 1) := by
        have ht : turnPlayer n = .black := by simp [turnPlayer, hn_even]
        rw [← ht]; exact play_towerPos_center n
      rw [hpb]
      have htm_n1 : toMove (towerPos (n + 1)) = .white := by
        rw [toMove_towerPos]; simp [turnPlayer, hn1_odd]
      have hnf : ¬ BoardFull (2 * m) (towerPos (n + 1)) := by
        intro hf; have h0 := hf 0; simp [towerPos] at h0; omega
      refine won_step_white htm_n1 (towerPos_no_white_four (2 * m) (n + 1)) hnf ?_
      intro w _
      refine fin7_cases (P := fun w => Won (2 * m) (play (towerPos (n + 1)) w .white))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ w
      · exact hside (n + 1) (by omega) (by omega) hn1_odd 0 (by decide)
      · exact hside (n + 1) (by omega) (by omega) hn1_odd 1 (by decide)
      · exact hside (n + 1) (by omega) (by omega) hn1_odd 2 (by decide)
      · change Won (2 * m) (play (towerPos (n + 1)) 3 .white)
        have hpw : play (towerPos (n + 1)) 3 .white = towerPos (n + 2) := by
          have ht : turnPlayer (n + 1) = .white := by simp [turnPlayer, hn1_odd]
          rw [← ht]; exact play_towerPos_center (n + 1)
        rw [hpw]; exact ih_step
      · exact won_towerPos_mirror (2 : Fin 7) (hside (n + 1) (by omega) (by omega) hn1_odd 2 (by decide))
      · exact won_towerPos_mirror (1 : Fin 7) (hside (n + 1) (by omega) (by omega) hn1_odd 1 (by decide))
      · exact won_towerPos_mirror (0 : Fin 7) (hside (n + 1) (by omega) (by omega) hn1_odd 0 (by decide))

/-- **Master Reduction from Empty Board (`seven_even_win_of_all_odd_towers`)**:
    On any even height `H = 2 * m` (`m ≥ 3`), proving `Won H (play (towerPos n) w .white)`
    for every odd `1 ≤ n < H` and `w ∈ {0, 1, 2}` plus `Won H (towerPos H)` directly yields
    `WinFor (2 * m) .black (7 * (2 * m)) emptyBoard`! -/
theorem seven_even_win_of_all_odd_towers (m : Nat) (hm : 3 ≤ m)
    (hside : ∀ n : Nat, 1 ≤ n → n < 2 * m → n % 2 = 1 →
      ∀ w : Fin 7, w.val ≤ 2 → Won (2 * m) (play (towerPos n) w .white))
    (hfull : Won (2 * m) (towerPos (2 * m))) :
    WinFor (2 * m) .black (7 * (2 * m)) emptyBoard := by
  have h0 : Won (2 * m) (towerPos 0) := by
    have hb := tower_full_even_induction hm hside hfull m (by omega)
    simpa using hb
  have heq : towerPos 0 = emptyBoard := by
    funext c; by_cases hc : c = 3 <;> simp [towerPos, emptyBoard, towerCol, hc]
  rw [heq] at h0
  exact (won_empty_iff_winFor_full (2 * m)).mp h0

end C4W7
