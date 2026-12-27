import C4W7.Game

/-!
# Shift Rule for 7-Column Connect-Four (`C4W7.ShiftRule`) — Zero-Mathlib Core

Formalizes the Shift Rule (`coveredCells`) on `C4W7.Board` with zero Mathlib, zero `sorry`,
and strict standard Lean 4 kernel axioms:
- `shiftRule_dir`, `shiftRule_flat`: any horizontal/diagonal White 4-in-a-row whose 4 cells
  all have a Black stone directly underneath implies a pre-existing Black 4-in-a-row `L ↓ 1`.
- `shiftRule_of_coverInv`, `shiftRule_no_covered_white_win_on_move`.
- `ClaimevenCol` + `claimeven_cell_covered` & `FlippedCol` + `flipped_cell_covered`.
-/

namespace C4W7.ShiftRule

open C4W7

/-- Horizontal or diagonal (non-vertical) 4-in-a-row. -/
def HasFlatFour (H : Nat) (b : Board) (p : Player) : Prop :=
  (∃ x y : Int, HasFourDir H b p x y 1 0) ∨
  (∃ x y : Int, HasFourDir H b p x y 1 1) ∨
  (∃ x y : Int, HasFourDir H b p x y 1 (-1))

theorem HasFlatFour.toHasFour {H : Nat} {b : Board} {p : Player} (hf : HasFlatFour H b p) :
    HasFour H b p := by
  rcases hf with h1 | h2 | h3
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr h3))

def CellCovered (b : Board) (x y : Int) : Prop :=
  ∃ c : Fin 7, x = (c.val : Int) ∧ 1 ≤ y ∧ stone (b c) (y.toNat - 1) = some .black

theorem shiftRule_dir {H : Nat} {b : Board} {x y dx dy : Int}
    (hw : HasFourDir H b .white x y dx dy)
    (hcov : ∀ i : Fin 4, CellCovered b (x + (i : Int) * dx) (y + (i : Int) * dy)) :
    HasFourDir H b .black x (y - 1) dx dy := by
  intro i
  obtain ⟨c, hcx, _, hy_lt, _⟩ := cellAtInt_some (hw i)
  obtain ⟨c', hcx', hy1, hblk⟩ := hcov i
  have hceq : c' = c := by apply Fin.ext; omega
  subst hceq
  have hrow_eq : (y - 1) + (i : Int) * dy = (((y + (i : Int) * dy).toNat - 1 : Nat) : Int) := by
    omega
  have hrow_lt : (y + (i : Int) * dy).toNat - 1 < H := by omega
  rw [hcx, hrow_eq, cellAtInt_of_fin b c' _ hrow_lt]
  exact hblk

theorem shiftRule_flat {H : Nat} {b : Board} {x y dx dy : Int}
    (hdir : (dx = 1 ∧ dy = 0) ∨ (dx = 1 ∧ dy = 1) ∨ (dx = 1 ∧ dy = -1))
    (hw : HasFourDir H b .white x y dx dy)
    (hcov : ∀ i : Fin 4, CellCovered b (x + (i : Int) * dx) (y + (i : Int) * dy)) :
    HasFlatFour H b .black ∧ HasFour H b .black := by
  have hshift : HasFourDir H b .black x (y - 1) dx dy := shiftRule_dir hw hcov
  have hflat : HasFlatFour H b .black := by
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨x, y - 1, hshift⟩
    · exact Or.inr (Or.inl ⟨x, y - 1, hshift⟩)
    · exact Or.inr (Or.inr ⟨x, y - 1, hshift⟩)
  exact ⟨hflat, hflat.toHasFour⟩

def LineInMask (C : Fin 7 → Nat → Prop) (x y dx dy : Int) : Prop :=
  ∀ i : Fin 4, ∀ c : Fin 7,
    x + (i : Int) * dx = (c.val : Int) →
    0 ≤ y + (i : Int) * dy →
    C c (y + (i : Int) * dy).toNat

def CoverInv (b : Board) (C : Fin 7 → Nat → Prop) : Prop :=
  ∀ (c : Fin 7) (r : Nat), C c r → stone (b c) r = some .white →
    1 ≤ r ∧ stone (b c) (r - 1) = some .black

theorem shiftRule_of_coverInv {H : Nat} {b : Board} {C : Fin 7 → Nat → Prop} {x y dx dy : Int}
    (hinv : CoverInv b C)
    (hdir : (dx = 1 ∧ dy = 0) ∨ (dx = 1 ∧ dy = 1) ∨ (dx = 1 ∧ dy = -1))
    (hw : HasFourDir H b .white x y dx dy)
    (hmask : LineInMask C x y dx dy) :
    HasFour H b .black := by
  refine (shiftRule_flat hdir hw ?_).2
  intro i
  obtain ⟨c, hcx, hy0, _, hst⟩ := cellAtInt_some (hw i)
  have hcm : C c (y + (i : Int) * dy).toNat := hmask i c hcx hy0
  obtain ⟨hr1, hblk⟩ := hinv c (y + (i : Int) * dy).toNat hcm hst
  exact ⟨c, hcx, by omega, hblk⟩

theorem coverInv_play_white {b : Board} {C : Fin 7 → Nat → Prop} {c : Fin 7}
    (hinv : CoverInv b C)
    (htop : C c (b c).length →
      1 ≤ (b c).length ∧ stone (b c) ((b c).length - 1) = some .black) :
    CoverInv (play b c .white) C := by
  intro d r hcr hst
  by_cases hdc : d = c
  · subst hdc
    rw [play_eq] at hst ⊢
    rw [stone_append] at hst
    by_cases hlt : r < (b d).length
    · rw [ite_eq_left hlt] at hst
      obtain ⟨hr1, hblk⟩ := hinv d r hcr hst
      exact ⟨hr1, by rw [stone_append, ite_eq_left (by omega)]; exact hblk⟩
    · rw [ite_eq_right hlt] at hst
      by_cases heq : r = (b d).length
      · subst heq
        obtain ⟨hr1, hblk⟩ := htop hcr
        exact ⟨hr1, by rw [stone_append, ite_eq_left (by omega)]; exact hblk⟩
      · rw [ite_eq_right heq] at hst; cases hst
  · rw [play_ne b c d .white hdc] at hst ⊢
    exact hinv d r hcr hst

theorem shiftRule_no_covered_white_win_on_move {H : Nat} {b : Board} {C : Fin 7 → Nat → Prop}
    {c : Fin 7} {x y dx dy : Int}
    (hnoblk : ¬ HasFour H b .black)
    (hinv : CoverInv b C)
    (htop : C c (b c).length →
      1 ≤ (b c).length ∧ stone (b c) ((b c).length - 1) = some .black)
    (hdir : (dx = 1 ∧ dy = 0) ∨ (dx = 1 ∧ dy = 1) ∨ (dx = 1 ∧ dy = -1))
    (hmask : LineInMask C x y dx dy) :
    ¬ HasFourDir H (play b c .white) .white x y dx dy := by
  intro hw
  have hinv' : CoverInv (play b c .white) C := coverInv_play_white hinv htop
  have hblk' : HasFour H (play b c .white) .black := shiftRule_of_coverInv hinv' hdir hw hmask
  exact hnoblk (hasFour_of_play_other (by decide) hblk')

/-- Claimeven column invariant above `h0`: White owns `h0 + 2j`, Black owns `h0 + 2j + 1`. -/
def ClaimevenCol (h0 : Nat) (col : List Player) : Prop :=
  ∀ r < col.length, h0 ≤ r →
    stone col r = some (if (r - h0) % 2 = 0 then .white else .black)

theorem claimeven_cell_covered {h0 : Nat} {col : List Player}
    (hcl : ClaimevenCol h0 col) {r : Nat} (hr : h0 < r)
    (hw : stone col r = some .white) :
    1 ≤ r ∧ stone col (r - 1) = some .black := by
  have hlt : r < col.length := stone_bound col r .white hw
  have hcur := hcl r hlt (by omega)
  rw [hw] at hcur
  have heven : (r - h0) % 2 = 0 :=
    Classical.byContradiction fun hodd => by simp [hodd] at hcur
  have hprev := hcl (r - 1) (by omega) (by omega)
  have hodd_prev : ((r - 1) - h0) % 2 ≠ 0 := by omega
  simp [hodd_prev] at hprev
  exact ⟨by omega, hprev⟩

/-- Flipped column invariant above `h0`: one free Black stone at `h0 + 2*k` flips parity above. -/
def FlippedCol (h0 k : Nat) (col : List Player) : Prop :=
  ∀ r < col.length, h0 ≤ r →
    if r < h0 + 2 * k then
      stone col r = some (if (r - h0) % 2 = 0 then .white else .black)
    else
      stone col r = some (if (r - h0) % 2 = 0 then .black else .white)

theorem flipped_cell_covered {h0 k : Nat} {col : List Player}
    (hfl : FlippedCol h0 k col) {r : Nat} (hr : h0 < r)
    (hw : stone col r = some .white) :
    1 ≤ r ∧ stone col (r - 1) = some .black := by
  have hlt : r < col.length := stone_bound col r .white hw
  have hcur := hfl r hlt (by omega)
  have hprev := hfl (r - 1) (by omega) (by omega)
  by_cases hltf : r < h0 + 2 * k
  · simp [hltf] at hcur
    rw [hw] at hcur
    have heven : (r - h0) % 2 = 0 :=
      Classical.byContradiction fun hodd => by simp [hodd] at hcur
    have hltf' : r - 1 < h0 + 2 * k := by omega
    have hodd' : ((r - 1) - h0) % 2 ≠ 0 := by omega
    simp [hltf', hodd'] at hprev
    exact ⟨by omega, hprev⟩
  · simp [hltf] at hcur
    rw [hw] at hcur
    have hodd : (r - h0) % 2 ≠ 0 :=
      Classical.byContradiction fun heven => by simp [heven] at hcur
    have hge_prev : ¬ (r - 1 < h0 + 2 * k) := by omega
    have heven' : ((r - 1) - h0) % 2 = 0 := by omega
    simp [hge_prev, heven'] at hprev
    exact ⟨by omega, hprev⟩

end C4W7.ShiftRule
