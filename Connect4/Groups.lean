import Connect4.Duel

/-!
# A plan with groups of columns works

If `groups` says yes, then `p` reaches the goal (`groups_holds`): in each group `p` plays the game that `duel` has checked, and everywhere
else the answer goes on top. A line of the opponent would need its whole part in one of the groups, which `p` prevents, or it comes too late.
-/

namespace Connect4

/-! ## The lines a group takes care of -/

/-- No line that starts in `a` lies in `x`. -/
theorem noLine_sound {d x a i : Nat} (hh : noLine d x a = true) (ha : a.testBit i = true) :
    ¬(linesIn d x).testBit i = true := by
  have e : noLine d x a = pick (Nat.beq a 0) true (Nat.beq (linesIn d x &&& a) 0) := rfl
  rw [e] at hh
  simp only [pick_iff, beq_iff, and_true] at hh
  rcases hh with rfl | ⟨_, hh⟩
  · simp at ha
  · intro hi
    have : (linesIn d x &&& a).testBit i = true := by rw [Nat.testBit_and, hi, ha]; rfl
    rw [hh] at this
    simp at this

theorem harmless_iff {h a₁ a₂ a₃ a₄ x : Nat} : harmless h a₁ a₂ a₃ a₄ x = true ↔ noLine 1 x a₁ = true ∧
    noLine (h + 1) x a₂ = true ∧ noLine (h + 2) x a₃ = true ∧ noLine h x a₄ = true := by
  have e : harmless h a₁ a₂ a₃ a₄ x = both (noLine 1 x a₁) (both (noLine (h + 1) x a₂) (both (noLine (h + 2) x a₃) (noLine h x a₄))) := rfl
  rw [e]; simp only [both_iff]

theorem linesIn_mono {d x y : Nat} (hh : Sub x y) : Sub (linesIn d x) (linesIn d y) := fun i hi => by
  rw [testBit_linesIn] at hi ⊢
  exact ⟨hh _ hi.1, hh _ hi.2.1, hh _ hi.2.2.1, hh _ hi.2.2.2⟩

theorem noLine_mono {d x y a : Nat} (hh : Sub x y) (hy : noLine d y a = true) : noLine d x a = true := by
  have e : ∀ x, noLine d x a = pick (Nat.beq a 0) true (Nat.beq (linesIn d x &&& a) 0) := fun _ => rfl
  rw [e] at hy ⊢
  simp only [pick_iff, beq_iff, and_true] at hy ⊢
  refine hy.imp id fun hy => ⟨hy.1, ?_⟩
  apply Classical.byContradiction
  intro hne
  obtain ⟨i, hi⟩ := ne_zero_iff.1 hne
  rw [Nat.testBit_and, Bool.and_eq_true] at hi
  have : (linesIn d y &&& a).testBit i = true := by rw [Nat.testBit_and, linesIn_mono hh _ hi.1, hi.2]; rfl
  rw [hy.2] at this
  simp at this

/-- A group only takes care of lines that go through one of its empty cells. -/
theorem takes_through {d s f later first i : Nat} (hh : (takes d s f later first).testBit i = true) :
    s.testBit i = true ∧ (linesAt d f).testBit i = true := by
  have key : (s &&& linesAt d f).testBit i = true → s.testBit i = true ∧ (linesAt d f).testBit i = true := by
    rw [Nat.testBit_and, Bool.and_eq_true]; exact id
  cases first with
  | zero =>
    have e : takes d s f later 0 = (s &&& linesAt d f) ^^^ ((s &&& linesAt d f) &&& linesAt d later) := rfl
    rw [e, testBit_diff] at hh
    exact key hh.1
  | succ n =>
    have e : takes d s f later (n + 1) = s &&& linesAt d f := rfl
    rw [e] at hh
    exact key hh

theorem testBit_xor_takes {s a i : Nat} (hi : s.testBit i = true) (ha : ¬a.testBit i = true) : (s ^^^ a).testBit i = true := by
  rw [Nat.testBit_xor, hi, Bool.eq_false_iff.2 ha]; rfl

/-! ## The groups, one after the other -/

/-- A group: its columns, its empty cells, and the lines that it takes care of. -/
structure Group where
  a : Nat
  b : Nat
  c : Nat
  f : Nat
  a₁ : Nat
  a₂ : Nat
  a₃ : Nat
  a₄ : Nat
  need : Nat
  renew : Nat

namespace Group

/-- A column of the group. -/
def Mem (g : Group) (x : Nat) : Prop := x = g.a ∨ x = g.b ∨ x = g.c

/-- What the opponent's discs in the group have to satisfy, if they had `old` before. -/
noncomputable def clear (h theirs : Nat) (g : Group) (ob : Nat) : Bool := harmless h g.a₁ g.a₂ g.a₃ g.a₄ ((theirs ^^^ g.f) ||| ob)

noncomputable def last (h ours : Nat) (g : Group) (pb : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun _ _ => four h (ours ||| pb)) g.need

noncomputable def win (h mine : Nat) (g : Group) (pb W : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) W (fun _ _ => winning h (mine ||| pb)) g.renew

theorem clear_mono (h theirs : Nat) (g : Group) (x y : Nat) (hh : Sub x y) (hy : g.clear h theirs y = true) : g.clear h theirs x = true := by
  have sub : Sub ((theirs ^^^ g.f) ||| x) ((theirs ^^^ g.f) ||| y) := fun i hi => by
    rw [Nat.testBit_or, Bool.or_eq_true] at hi ⊢
    exact hi.imp id (hh i)
  unfold Group.clear at hy ⊢
  rw [harmless_iff] at hy ⊢
  exact ⟨noLine_mono sub hy.1, noLine_mono sub hy.2.1, noLine_mono sub hy.2.2.1, noLine_mono sub hy.2.2.2⟩

theorem win_or (h mine : Nat) (g : Group) (pb W : Nat) : g.win h mine pb W = W ∨ g.win h mine pb W = winning h (mine ||| pb) := by
  unfold win
  cases g.renew with
  | zero => exact .inl rfl
  | succ n => exact .inr rfl

end Group

/-- What `eachGroup` has made sure of, for the groups `l`. `later` has the empty cells of these groups. -/
structure Checked (w h mine ours free next theirs later : Nat) (won : Bool) (l : List Group) (s₁ s₂ s₃ s₄ t₁ t₂ t₃ t₄ : Nat) : Prop where
  cells : ∀ g, g ∈ l → ∀ x r, r ≤ h → (g.f.testBit (bit h x r) = true ↔ free.testBit (bit h x r) = true ∧ g.Mem x)
  apart : ∀ i, i < l.length → ∀ j, j < i → ∀ x r, r ≤ h → ∀ g g', l[i]? = some g → l[j]? = some g' →
    ¬(g.f.testBit (bit h x r) = true ∧ g'.f.testBit (bit h x r) = true)
  inside : ∀ g, g ∈ l → ∀ x r, r ≤ h → g.f.testBit (bit h x r) = true → later.testBit (bit h x r) = true
  game : ∀ g, g ∈ l → ∃ t, duel w h (g.clear h theirs) (g.last h ours) (g.win h mine)
    (column h h g.a) (column h h g.b) (column h h g.c) (2 * h) 0 0 (next &&& g.f) (winning h mine) t ≠ 0
  lines₁ : ∀ i, s₁.testBit i = true → (∃ g, g ∈ l ∧ g.a₁.testBit i = true) ∨ t₁.testBit i = true
  lines₂ : ∀ i, s₂.testBit i = true → (∃ g, g ∈ l ∧ g.a₂.testBit i = true) ∨ t₂.testBit i = true
  lines₃ : ∀ i, s₃.testBit i = true → (∃ g, g ∈ l ∧ g.a₃.testBit i = true) ∨ t₃.testBit i = true
  lines₄ : ∀ i, s₄.testBit i = true → (∃ g, g ∈ l ∧ g.a₄.testBit i = true) ∨ t₄.testBit i = true
  won : won = true ∨ ∃ g, g ∈ l ∧ ¬g.need = 0

theorem testBit_groupCells {h q x r : Nat} (hr : r ≤ h) : (groupCells h q).testBit (bit h x r) = true ↔
    (x = q % 32 ∨ x = q / 32 % 32 ∨ x = q / 1024 % 32) ∧ r < h := by
  have e : groupCells h q = (column h h (q % 32) ||| column h h (q / 32 % 32)) ||| column h h (q / 1024 % 32) := rfl
  rw [e, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, testBit_column (by omega) hr,
    testBit_column (by omega) hr, testBit_column (by omega) hr]
  constructor
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact ⟨.inl h1, h2⟩
    · exact ⟨.inr (.inl h1), h2⟩
    · exact ⟨.inr (.inr h1), h2⟩
  · rintro ⟨h1 | h1 | h1, h2⟩
    · exact .inl (.inl ⟨h1, h2⟩)
    · exact .inl (.inr ⟨h1, h2⟩)
    · exact .inr ⟨h1, h2⟩

/-- `eachGroup` checks the groups in `q`. -/
theorem eachGroup_sound {w h mine ours free next theirs : Nat} {rest : Nat → Nat → Nat → Nat → Bool}
    (hfree : ∀ x r, r ≤ h → free.testBit (bit h x r) = true → r < h) :
    ∀ (n q later : Nat) (won : Bool) (s₁ s₂ s₃ s₄ t : Nat),
      eachGroup w h mine ours free next theirs rest n q later won s₁ s₂ s₃ s₄ t = true →
      ∃ l t₁ t₂ t₃ t₄, rest t₁ t₂ t₃ t₄ = true ∧
        Checked w h mine ours free next theirs later won l s₁ s₂ s₃ s₄ t₁ t₂ t₃ t₄ ∧
        ∀ x r, r ≤ h → ((allCells h n q).testBit (bit h x r) = true ↔ (∃ g, g ∈ l ∧ g.Mem x) ∧ r < h) := by
  intro n
  induction n with
  | zero => intro q later won s₁ s₂ s₃ s₄ t hh; exact absurd hh (by simp [eachGroup])
  | succ n ih =>
    intro q later won s₁ s₂ s₃ s₄ t hh
    generalize ha : (⟨q % 32, q / 32 % 32, q / 1024 % 32, free &&& groupCells h q,
      takes 1 s₁ (free &&& groupCells h q) (later ^^^ (free &&& groupCells h q)) 1,
      takes (h + 1) s₂ (free &&& groupCells h q) (later ^^^ (free &&& groupCells h q)) (q / 32768 % 2),
      takes (h + 2) s₃ (free &&& groupCells h q) (later ^^^ (free &&& groupCells h q)) (q / 32768 / 2 % 2),
      takes h s₄ (free &&& groupCells h q) (later ^^^ (free &&& groupCells h q)) (q / 32768 / 4 % 2),
      q / 32768 / 8 % 2, q / 32768 / 16 % 2⟩ : Group) = g
    have e : eachGroup w h mine ours free next theirs rest (n + 1) q later won s₁ s₂ s₃ s₄ t =
        pick (Nat.beq (q % 1048576) 0) (both won (rest s₁ s₂ s₃ s₄)) (both (Nat.beq (later &&& groupCells h q) g.f)
          (Nat.rec (motive := fun _ => Bool) false
            (fun t _ => eachGroup w h mine ours free next theirs rest n (q / 1048576) (later ^^^ g.f) (won || Nat.beq g.need 1)
              (s₁ ^^^ g.a₁) (s₂ ^^^ g.a₂) (s₃ ^^^ g.a₃) (s₄ ^^^ g.a₄) t)
            (duel w h (g.clear h theirs) (g.last h ours) (g.win h mine)
              (column h h g.a) (column h h g.b) (column h h g.c) (2 * h) 0 0 (next &&& g.f) (winning h mine) t))) := by
      subst ha; rfl
    rw [e] at hh
    simp only [pick_iff, both_iff, beq_iff] at hh
    have ea : allCells h (n + 1) q = Bool.rec (groupCells h q ||| allCells h n (q / 1048576)) 0 (Nat.beq (q % 1048576) 0) := rfl
    rcases hh with ⟨h0, hw, hr⟩ | ⟨h0, hl, hh⟩
    · refine ⟨[], s₁, s₂, s₃, s₄, hr, ?_, fun x r hr => by rw [ea, beq_iff.2 h0]; simp⟩
      exact { cells := by simp, apart := by simp, inside := by simp, game := by simp, lines₁ := fun _ k => .inr k,
              lines₂ := fun _ k => .inr k, lines₃ := fun _ k => .inr k, lines₄ := fun _ k => .inr k, won := .inl hw }
    · obtain ⟨hgame, t', hrest⟩ : duel w h (g.clear h theirs) (g.last h ours) (g.win h mine)
          (column h h g.a) (column h h g.b) (column h h g.c) (2 * h) 0 0 (next &&& g.f) (winning h mine) t ≠ 0 ∧ ∃ t',
          eachGroup w h mine ours free next theirs rest n (q / 1048576) (later ^^^ g.f) (won || Nat.beq g.need 1)
              (s₁ ^^^ g.a₁) (s₂ ^^^ g.a₂) (s₃ ^^^ g.a₃) (s₄ ^^^ g.a₄) t' = true := by
        generalize duel w h (g.clear h theirs) (g.last h ours) (g.win h mine)
          (column h h g.a) (column h h g.b) (column h h g.c) (2 * h) 0 0 (next &&& g.f) (winning h mine) t = r at hh
        cases r with
        | zero => exact absurd hh (by simp)
        | succ t' => exact ⟨by omega, t', hh⟩
      obtain ⟨l, t₁, t₂, t₃, t₄, hr, hc, hall⟩ := ih _ _ _ _ _ _ _ _ hrest
      have hf : ∀ x r, r ≤ h → (g.f.testBit (bit h x r) = true ↔ free.testBit (bit h x r) = true ∧ g.Mem x) := by
        intro x r hr
        subst ha
        rw [show (free &&& groupCells h q).testBit (bit h x r) = _ from Nat.testBit_and .., Bool.and_eq_true, testBit_groupCells hr]
        exact ⟨fun k => ⟨k.1, k.2.1⟩, fun k => ⟨k.1, k.2, hfree x r hr k.1⟩⟩
      have hsub : ∀ i, g.f.testBit i = true → later.testBit i = true := by
        intro i hi
        rw [← hl, Nat.testBit_and, Bool.and_eq_true] at hi
        exact hi.1
      have hafter : ∀ i, (later ^^^ g.f).testBit i = true → later.testBit i = true ∧ ¬g.f.testBit i = true := by
        intro i hi
        rw [Nat.testBit_xor] at hi
        by_cases k : g.f.testBit i = true
        · rw [k, hsub i k] at hi; simp at hi
        · rw [Bool.eq_false_iff.2 k, Bool.xor_false] at hi; exact ⟨hi, k⟩
      have pass : ∀ {s a t : Nat} {P : Group → Nat}, P g = a →
          (∀ i, (s ^^^ a).testBit i = true → (∃ g, g ∈ l ∧ (P g).testBit i = true) ∨ t.testBit i = true) →
          ∀ i, s.testBit i = true → (∃ g', g' ∈ g :: l ∧ (P g').testBit i = true) ∨ t.testBit i = true := by
        intro s a t P hP hh i hi
        by_cases k : a.testBit i = true
        · exact .inl ⟨g, .head _, by rw [hP]; exact k⟩
        · exact (hh i (testBit_xor_takes hi k)).imp (fun ⟨g', h1, h2⟩ => ⟨g', .tail _ h1, h2⟩) id
      refine ⟨g :: l, t₁, t₂, t₃, t₄, hr, ?_, fun x r hr => ?_⟩
      rotate_left
      · rw [ea, h0]
        change (groupCells h q ||| allCells h n (q / 1048576)).testBit (bit h x r) = true ↔ _
        rw [Nat.testBit_or, Bool.or_eq_true, testBit_groupCells hr, hall x r hr]
        subst ha
        constructor
        · rintro (⟨h1, h2⟩ | ⟨⟨g', h1, h2⟩, h3⟩)
          · exact ⟨⟨_, .head _, h1⟩, h2⟩
          · exact ⟨⟨g', .tail _ h1, h2⟩, h3⟩
        · rintro ⟨⟨g', h1, h2⟩, h3⟩
          rcases List.mem_cons.1 h1 with rfl | h1
          · exact .inl ⟨h2, h3⟩
          · exact .inr ⟨⟨g', h1, h2⟩, h3⟩
      refine { cells := ?_, apart := ?_, inside := ?_, game := ?_, lines₁ := pass (P := Group.a₁) rfl hc.lines₁,
               lines₂ := pass (P := Group.a₂) rfl hc.lines₂, lines₃ := pass (P := Group.a₃) rfl hc.lines₃,
               lines₄ := pass (P := Group.a₄) rfl hc.lines₄, won := ?_ }
      · intro g' hg'
        rcases List.mem_cons.1 hg' with rfl | hg'
        · exact hf
        · exact hc.cells g' hg'
      · intro i hi j hj x r hr g₁ g₂ h1 h2 ⟨k1, k2⟩
        cases i with
        | zero => omega
        | succ i =>
          rw [List.getElem?_cons_succ] at h1
          have hm₁ := List.mem_of_getElem? h1
          cases j with
          | zero =>
            rw [List.getElem?_cons_zero, Option.some.injEq] at h2
            subst h2
            exact (hafter _ (hc.inside g₁ hm₁ x r hr k1)).2 k2
          | succ j =>
            rw [List.getElem?_cons_succ] at h2
            exact hc.apart i (by simpa using hi) j (by omega) x r hr g₁ g₂ h1 h2 ⟨k1, k2⟩
      · intro g' hg' x r hr hi
        rcases List.mem_cons.1 hg' with rfl | hg'
        · exact hsub _ hi
        · exact (hafter _ (hc.inside g' hg' x r hr hi)).1
      · intro g' hg'
        rcases List.mem_cons.1 hg' with rfl | hg'
        · exact ⟨t, hgame⟩
        · exact hc.game g' hg'
      · rcases hc.won with k | ⟨g', h1, h2⟩
        · rw [Bool.or_eq_true, beq_iff] at k
          exact k.imp id fun k => ⟨g, .head _, by omega⟩
        · exact .inr ⟨g', .tail _ h1, h2⟩

/-- `late` is right: when the opponent has all cells of the line, `p` has a line already. -/
theorem late_sound {w h : Nat} {p : Player} {b' : Board} {mine low d i : Nat} (hf : Fits w h b')
    (room : ∀ c r, r ≤ h → low.testBit (bit h c r) = true → c < w ∧ r + 1 < h)
    (hm : ∀ c r, r ≤ h → mine.testBit (bit h c r) = true → b'.Has p c r)
    (hab : ∀ c r r', low.testBit (bit h c r) = true → r < r' → b'.Has p.other c r' → b'.Has p c (r + 1))
    (hall : ∀ k, k < 4 → ∃ c r, r ≤ h ∧ i + k * d = bit h c r ∧ b'.Has p.other c r) (hlate : late h mine low d i = true) :
    b'.Four w h p := by
  refine board_of_four hf (fun c r hr hi => ?_) hlate
  have hi : (mine ||| ((low &&& ((under h i ||| under h (i + d)) ||| (under h (i + 2 * d) |||
      under h (i + 3 * d)))) <<< 1)).testBit (bit h c r) = true := hi
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
  rcases hi with hi | ⟨h1, hi⟩
  · exact hm c r hr hi
  · obtain ⟨c', s', hs', e⟩ := exists_bit h (bit h c r - 1)
    rw [e, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
      Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hi
    obtain ⟨hlo, hu⟩ := hi
    have := (room c' s' hs' hlo).2
    have : bit h c r = bit h c' (s' + 1) := by rw [bit_up]; omega
    obtain ⟨rfl, rfl⟩ := (bit_inj hr (by omega)).1 this
    have hbelow : ∀ k, k < 4 → (under h (i + k * d)).testBit (bit h c s') = true → b'.Has p c (s' + 1) := by
      intro k hk hu
      obtain ⟨c'', r'', hr'', e'', hh⟩ := hall k hk
      rw [e''] at hu
      obtain ⟨rfl, hlt⟩ := (testBit_under hr'' hs').1 hu
      exact hab c s' r'' hlo hlt hh
    rcases hu with (hu | hu) | hu | hu
    · exact hbelow 0 (by omega) (by simpa using hu)
    · exact hbelow 1 (by omega) (by simpa using hu)
    · exact hbelow 2 (by omega) hu
    · exact hbelow 3 (by omega) hu

/-- Columns only grow. -/
theorem length_le_drop (b : Board) (q : Player) (c x : Nat) : (b x).length ≤ ((b.drop q c) x).length := by
  rw [length_drop]
  split
  · next e => rw [e]; omega
  · exact Nat.le_refl _

/-- What the opponent has in the groups. -/
def Clear (h theirs : Nat) (l : List Group) (p : Player) (b : Board) : Prop :=
  ∀ g, g ∈ l → ∃ ob, g.clear h theirs ob = true ∧
    ∀ x r, g.Mem x → b.Has p.other x r → ((theirs ^^^ g.f) ||| ob).testBit (bit h x r) = true

/-- If `groups` says yes, then `p` reaches the goal. -/
theorem groups_holds {w h : Nat} {win : Bool} {p : Player} {b : Board} {mine opp next q : Nat}
    (hs : Shows w h p b mine opp next) (hp : groups w h win mine opp next q = true) (h4 : ¬b.Four w h p) : Holds w h win p b := by
  generalize hcells : allCells h (w + 1) q &&& rows h h w = cells
  generalize hfr : cells ^^^ (cells &&& (mine ||| opp)) = free
  generalize hstart : (next &&& rows h h w) ^^^ ((next &&& rows h h w) &&& cells) = start
  generalize hlow : onTop w h (winning h mine) start = low
  generalize ht : (opp ||| low) ||| free = theirs
  generalize ho : mine ||| (low <<< 1) = ours
  have hp : low ||| rows h (h - 1) w = rows h (h - 1) w ∧ eachGroup w h mine ours free next theirs
      (fun s₁ s₂ s₃ s₄ => both (every (late h mine low 1) 64 s₁) (both (every (late h mine low (h + 1)) 64 s₂)
        (both (every (late h mine low (h + 2)) 64 s₃) (every (late h mine low h) 64 s₄))))
      (w + 1) q free (!win || four h ours) (linesIn 1 theirs) (linesIn (h + 1) theirs) (linesIn (h + 2) theirs) (linesIn h theirs)
      (afterGroups (w + 1) q) = true := by
    subst ho ht hlow hstart hfr hcells
    have := both_iff.1 hp
    exact ⟨beq_iff.1 this.1, this.2⟩
  obtain ⟨htop, heach⟩ := hp
  -- the empty cells of the groups
  have cells_lt : ∀ x r, r ≤ h → cells.testBit (bit h x r) = true → x < w ∧ r < h := by
    intro x r hr hi
    rw [← hcells, Nat.testBit_and, Bool.and_eq_true, testBit_rows (by omega) hr] at hi
    exact hi.2
  have taken : ∀ x r, r ≤ h → ((mine ||| opp).testBit (bit h x r) = true ↔ r < (b x).length) := by
    intro x r hr
    rw [Nat.testBit_or, Bool.or_eq_true, hs.mine x r hr, hs.opp x r hr]
    constructor
    · rintro (k | k) <;> exact k.lt
    · intro k
      rcases Player.eq_or_eq_other p ((b x)[r]) with e | e
      · exact .inl (by rw [Board.Has, List.getElem?_eq_getElem k, e])
      · exact .inr (by rw [Board.Has, List.getElem?_eq_getElem k, e])
  have free_cells : ∀ x r, r ≤ h → (free.testBit (bit h x r) = true ↔ cells.testBit (bit h x r) = true ∧ (b x).length ≤ r) := by
    intro x r hr
    rw [← hfr, testBit_diff, taken x r hr]
    constructor
    · rintro ⟨h1, k⟩; exact ⟨h1, Nat.le_of_not_lt fun k' => k k'⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, fun k => absurd k (Nat.not_lt.2 h3)⟩
  obtain ⟨l, t₁, t₂, t₃, t₄, hrest, hl, hall⟩ := eachGroup_sound
    (fun x r hr hi => (cells_lt x r hr ((free_cells x r hr).1 hi).1).2) _ _ _ _ _ _ _ _ _ heach
  simp only [both_iff] at hrest
  obtain ⟨hr₁, hr₂, hr₃, hr₄⟩ := hrest
  generalize hX : (fun x => ∃ g, g ∈ l ∧ g.Mem x) = X at *
  have X_iff : ∀ x, X x ↔ ∃ g, g ∈ l ∧ g.Mem x := fun x => by rw [← hX]
  have cells_iff : ∀ x r, r ≤ h → (cells.testBit (bit h x r) = true ↔ X x ∧ x < w ∧ r < h) := by
    intro x r hr
    rw [← hcells, Nat.testBit_and, Bool.and_eq_true, hall x r hr, testBit_rows (by omega) hr, X_iff]
    exact ⟨fun k => ⟨k.1.1, k.2.1, k.1.2⟩, fun k => ⟨⟨k.1, k.2.2⟩, k.2.1, k.2.2⟩⟩
  have free_iff : ∀ x r, r ≤ h → (free.testBit (bit h x r) = true ↔ X x ∧ x < w ∧ (b x).length ≤ r ∧ r < h) := by
    intro x r hr
    rw [free_cells x r hr, cells_iff x r hr]
    exact ⟨fun k => ⟨k.1.1, k.1.2.1, k.2, k.1.2.2⟩, fun k => ⟨⟨k.1, k.2.1, k.2.2.2⟩, k.2.2.1⟩⟩
  -- everywhere else, answers go on top
  have start_iff : ∀ c r, r ≤ h → (start.testBit (bit h c r) = true ↔
      ((c < w ∧ r = (b c).length) ∧ r < h) ∧ ¬X c) := by
    intro c r hr
    rw [← hstart, testBit_diff, Nat.testBit_and, Bool.and_eq_true, testBit_rows (by omega) hr, hs.next c r hr, cells_iff c r hr]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, _, h3⟩, k⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, fun k' => k ⟨k', h1, h3⟩⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, k⟩; exact ⟨⟨⟨h1, h2⟩, h1, h3⟩, fun k' => k k'.1⟩
  obtain ⟨room, apart, goes_on, start_low, above, out⟩ := onTop_lows (b := b) (X := X) hlow htop start_iff
  simp only [List.not_mem_nil, ite_false] at above
  have their_low : ∀ x, low.testBit x = true → theirs.testBit x = true := fun x hx => by
    rw [← ht, Nat.testBit_or, Nat.testBit_or, hx]; simp
  have their_opp : ∀ x, opp.testBit x = true → theirs.testBit x = true := fun x hx => by
    rw [← ht, Nat.testBit_or, Nat.testBit_or, hx]; simp
  have their_free : ∀ x, free.testBit x = true → theirs.testBit x = true := fun x hx => by
    rw [← ht, Nat.testBit_or, hx]; simp
  -- a column with an empty cell is in one group only
  have uniq : ∀ g, g ∈ l → ∀ g', g' ∈ l → ∀ x, g.Mem x → g'.Mem x → b.Legal w h x → g = g' := by
    intro g hg g' hg' x hx hx' hc
    have hle := Nat.le_of_lt hc.2
    have hfree := (free_iff x _ hle).2 ⟨(X_iff x).2 ⟨g, hg, hx⟩, hc.1, Nat.le_refl _, hc.2⟩
    have k := (hl.cells g hg x _ hle).2 ⟨hfree, hx⟩
    have k' := (hl.cells g' hg' x _ hle).2 ⟨hfree, hx'⟩
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hg
    obtain ⟨j, hj, e'⟩ := List.getElem_of_mem hg'
    have e : l[i]? = some g := by rw [List.getElem?_eq_getElem hi, e]
    have e' : l[j]? = some g' := by rw [List.getElem?_eq_getElem hj, e']
    rcases Nat.lt_trichotomy i j with hlt | rfl | hlt
    · exact (hl.apart j hj i hlt x _ hle g' g e' e ⟨k', k⟩).elim
    · rw [e] at e'; exact Option.some.inj e'
    · exact (hl.apart i hi j hlt x _ hle g g' e e' ⟨k, k'⟩).elim
  -- a cell outside of a group that the opponent may have
  have outside : ∀ g, g ∈ l → ∀ x r, r ≤ h → ¬g.Mem x → theirs.testBit (bit h x r) = true → (theirs ^^^ g.f).testBit (bit h x r) = true := by
    intro g hg x r hr hx ht
    rw [Nat.testBit_xor, ht, Bool.eq_false_iff.2 fun k => hx ((hl.cells g hg x r hr).1 k).2]; rfl
  have hplan : Plan w h win p b (fun _ _ => False) X (Clear h theirs l p)
      (fun b' => ∀ g, g ∈ l → ∃ pb, g.last h ours pb = true ∧ ∀ x r, r ≤ h → (mine ||| pb).testBit (bit h x r) = true → b'.Has p x r)
      mine low theirs := by
    refine { out := out, pair_out := fun k => k.elim, symm := fun k => k.elim, unique := fun k => k.elim, irrefl := fun k => k.elim,
             legal := fun k => k.elim, room := room, apart := apart, goes_on := goes_on, first := fun k => k.elim, second := fun k => k.elim,
             mem := their_low, cell := fun k => k.elim, safe := fun b' hf hin _ hm hab hp4 hclear h4 => ?_, line := fun hwin b' hf hend hm hab _ => ?_ }
    · -- a line of the opponent
      obtain ⟨d, i, hd, h0, h1, h2, h3⟩ := line_of_board
        (P := fun i => theirs.testBit i = true ∧ ∃ c r, r ≤ h ∧ i = bit h c r ∧ b'.Has p.other c r)
        (fun c r hh => ⟨hin c r hh, c, r, by have := hf.has hh; omega, rfl, hh⟩) h4
      have hcell : ∀ k, k < 4 → ∃ c r, r ≤ h ∧ i + k * d = bit h c r ∧ b'.Has p.other c r := by
        intro k hk
        match k, hk with
        | 0, _ => simpa using h0.2
        | 1, _ => simpa using h1.2
        | 2, _ => exact h2.2
        | 3, _ => exact h3.2
      have hi : (linesIn d theirs).testBit i = true := testBit_linesIn.2 ⟨h0.1, h1.1, h2.1, h3.1⟩
      -- in a group that takes care of it
      have inGroup : ∀ g, g ∈ l → ∀ a, a.testBit i = true → (∀ ob, g.clear h theirs ob = true → noLine d ((theirs ^^^ g.f) ||| ob) a = true) → False := by
        intro g hg a ha hno
        obtain ⟨ob, hob, his⟩ := hclear g hg
        have has : ∀ k, k < 4 → ((theirs ^^^ g.f) ||| ob).testBit (i + k * d) = true := by
          intro k hk
          obtain ⟨c, r, hr, e, hh⟩ := hcell k hk
          rw [e]
          by_cases hx : g.Mem c
          · exact his c r hx hh
          · rw [Nat.testBit_or, outside g hg c r hr hx (hin c r hh), Bool.true_or]
        exact noLine_sound (hno ob hob) ha (testBit_linesIn.2 ⟨by simpa using has 0 (by omega), by simpa using has 1 (by omega),
          has 2 (by omega), has 3 (by omega)⟩)
      -- or it comes too late
      have tooLate : ∀ t, every (late h mine low d) 64 t = true → t.testBit i = true → False := fun t ht hi =>
        hp4 (late_sound hf room hm hab hcell (every_sound _ _ ht i hi))
      rcases hd with rfl | rfl | rfl | rfl
      · rcases hl.lines₁ i hi with ⟨g, hg, ha⟩ | k
        · exact inGroup g hg _ ha fun ob hh => (harmless_iff.1 hh).1
        · exact tooLate _ hr₁ k
      · rcases hl.lines₂ i hi with ⟨g, hg, ha⟩ | k
        · exact inGroup g hg _ ha fun ob hh => (harmless_iff.1 hh).2.1
        · exact tooLate _ hr₂ k
      · rcases hl.lines₃ i hi with ⟨g, hg, ha⟩ | k
        · exact inGroup g hg _ ha fun ob hh => (harmless_iff.1 hh).2.2.1
        · exact tooLate _ hr₃ k
      · rcases hl.lines₄ i hi with ⟨g, hg, ha⟩ | k
        · exact inGroup g hg _ ha fun ob hh => (harmless_iff.1 hh).2.2.2
        · exact tooLate _ hr₄ k
    · -- `p`'s line
      have hours : ∀ c r, r ≤ h → ours.testBit (bit h c r) = true → b'.Has p c r := by
        intro c r hr hi
        rw [← ho, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
        rcases hi with hi | ⟨h1, hi⟩
        · exact hm c r hr hi
        · obtain ⟨c', s, hs', e⟩ := exists_bit h (bit h c r - 1)
          rw [e] at hi
          have := (room c' s hs' hi).2
          have : bit h c r = bit h c' (s + 1) := by rw [bit_up]; omega
          obtain ⟨rfl, rfl⟩ := (bit_inj hr (by omega)).1 this
          exact hab c s hs' hi
      rcases hl.won with k | ⟨g, hg, hneed⟩
      · rw [hwin] at k
        exact board_of_four hf hours (by simpa using k)
      · obtain ⟨pb, hlast, hpb⟩ := hend g hg
        have hlast : four h (ours ||| pb) = true := by
          unfold Group.last at hlast
          cases k : g.need with
          | zero => exact (hneed k).elim
          | succ n => rw [k] at hlast; exact hlast
        refine board_of_four hf (fun c r hr hi => ?_) hlast
        rw [Nat.testBit_or, Bool.or_eq_true] at hi
        exact hi.elim (hours c r hr) fun hi => hpb c r hr (by rw [Nat.testBit_or, hi, Bool.or_true])
  -- what holds before each move of the opponent
  refine Running.holds (S := fun b' => (∀ x, (b x).length ≤ (b' x).length) ∧ ∀ g, g ∈ l →
      InDuel w h p (theirs ^^^ g.f) mine (g.clear h theirs) (g.last h ours) (g.win h mine) g.a g.b g.c b')
    hplan (fun b' hS full g hg => (hS.2 g hg).full full) (fun b' c hS hc g hg => ?_) (fun b' c d hS hc hd => ⟨fun x => ?_, fun g hg => ?_⟩)
    (fun b' c hS hr hc hx => ?_) _ b rfl
    ⟨hs.fits, fun c r hr hm => (hs.mine c r hr).1 hm, fun c r hh => their_opp _ ((hs.opp c r (by have := hs.fits.has hh; omega)).2 hh),
      fun c r hr hi => .inr (above c r hr hi), fun c d k => k.elim, fun c hx hc => .inl (start_low _ ((start_iff c _ (hs.fits.height c)).2
        ⟨⟨⟨hc.1, rfl⟩, hc.2⟩, hx⟩))⟩ ⟨fun x => Nat.le_refl _, fun g hg => ?_⟩ h4
  · -- the opponent moves somewhere else
    obtain ⟨ob, hcl, his⟩ := (hS.2 g hg).their_discs (Group.clear_mono h theirs g)
    refine ⟨ob, hcl, fun x r hx hh => his x r hx ((has_drop.1 hh).resolve_right fun k => ?_)⟩
    exact hc ((X_iff c).2 ⟨g, hg, k.2.1 ▸ hx⟩)
  · exact Nat.le_trans (hS.1 x) (Nat.le_trans (length_le_drop _ _ _ _) (length_le_drop _ _ _ _))
  · refine (hS.2 g hg).congr (fun x hx => ?_) fun x r hh => has_mine.2 (.inl hh)
    have h1 : x ≠ d := fun e => hd ((X_iff d).2 ⟨g, hg, e ▸ hx⟩)
    have h2 : x ≠ c := fun e => hc ((X_iff c).2 ⟨g, hg, e ▸ hx⟩)
    rw [Board.drop_ne _ _ h1, Board.drop_ne _ _ h2]
  · -- the opponent moves in a group
    obtain ⟨g, hg, hgc⟩ := (X_iff c).1 hx
    have legal₀ : ∀ {x}, x < w → (b' x).length < h → b.Legal w h x := fun {x} h1 h2 => ⟨h1, Nat.lt_of_le_of_lt (hS.1 x) h2⟩
    have hc₀ := legal₀ hc.1 hc.2
    obtain ⟨⟨ob, hcl, his⟩, d, hgd, hld, hgo⟩ := (hS.2 g hg).move (Group.clear_mono h theirs g) (Group.win_or h mine g) hr.fits hc hgc
    refine ⟨their_free _ ((free_iff c _ (Nat.le_of_lt hc.2)).2 ⟨hx, hc.1, hS.1 c, hc.2⟩), fun g' hg' => ?_, d, (X_iff d).2 ⟨g, hg, hgd⟩, hld, ?_⟩
    · by_cases e : g' = g
      · subst e; exact ⟨ob, hcl, his⟩
      · have hne : ¬g'.Mem c := fun k => e (uniq g' hg' g hg c k hgc hc₀)
        obtain ⟨ob', hcl', his'⟩ := (hS.2 g' hg').their_discs (Group.clear_mono h theirs g')
        refine ⟨ob', hcl', fun x r hx hh => his' x r hx ((has_drop.1 hh).resolve_right fun k => hne (k.2.1 ▸ hx))⟩
    · rcases hgo with hgo | hgo
      · exact .inl hgo
      · refine .inr ⟨fun x => ?_, fun g' hg' => ?_⟩
        · exact Nat.le_trans (hS.1 x) (Nat.le_trans (length_le_drop _ _ _ _) (length_le_drop _ _ _ _))
        · by_cases e : g' = g
          · subst e; exact hgo
          · have hd₀ : b.Legal w h d := by
              exact legal₀ hld.1 (Nat.lt_of_le_of_lt (length_le_drop _ _ _ _) hld.2)
            refine (hS.2 g' hg').congr (fun x hx => ?_) fun x r hh => has_mine.2 (.inl hh)
            have h1 : x ≠ d := fun k => e (uniq g' hg' g hg d (k ▸ hx) hgd hd₀)
            have h2 : x ≠ c := fun k => e (uniq g' hg' g hg c (k ▸ hx) hgc hc₀)
            rw [Board.drop_ne _ _ h1, Board.drop_ne _ _ h2]
  · -- at the start
    obtain ⟨t, hduel⟩ := hl.game g hg
    refine .inl ⟨_, 0, 0, _, _, t, hduel, fun x r hx hh => ?_, fun x r hr hi => (hs.mine x r hr).1 (by simpa using hi), fun x r hr => ?_,
      mine, rfl, fun x r hr hi => (hs.mine x r hr).1 hi⟩
    · have hr : r ≤ h := by have := hs.fits.has hh; omega
      have hno : ¬g.f.testBit (bit h x r) = true := fun k => by
        have := ((free_iff x r hr).1 ((hl.cells g hg x r hr).1 k).1).2.2.1
        have := hh.lt
        omega
      rw [Nat.or_zero, Nat.testBit_xor, their_opp _ ((hs.opp x r hr).2 hh), Bool.eq_false_iff.2 hno]; rfl
    · rw [Nat.testBit_and, Bool.and_eq_true, hs.next x r hr, hl.cells g hg x r hr, free_iff x r hr]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨_, _, _, h3⟩, h4⟩; exact ⟨⟨h4, h1⟩, h2, h3⟩
      · rintro ⟨⟨h4, h1⟩, h2, h3⟩; exact ⟨⟨h1, h2⟩, ⟨(X_iff x).2 ⟨g, hg, h4⟩, h1, by omega, h3⟩, h4⟩

end Connect4
