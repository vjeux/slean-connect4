import Connect4.Plan

/-!
# The checker is right

If a table passes the checker, then `p` reaches the goal from every position in the table. So a table
with the start of the game in it proves that the first player wins, that the second player wins, or that
one of them can't lose.
-/

namespace Connect4

/-! ## `lowers` -/

theorem sub_lowers (go n x : Nat) : Sub x (lowers go n x) := by
  intro i hi
  cases n with
  | zero => exact hi
  | succ n =>
    show (x ||| _).testBit i = true
    rw [Nat.testBit_or, hi, Bool.true_or]

/-- With enough steps, `lowers` goes on two cells higher wherever `go` allows it. -/
theorem lowers_goes_on {h go : Nat}
    (hgo : ∀ c r, r ≤ h → go.testBit (bit h c r) = true → r + 2 < h) :
    ∀ n x, (∀ c r, r ≤ h → x.testBit (bit h c r) = true → h ≤ r + 2 * n + 2) →
      ∀ c r, r ≤ h → (lowers go n x).testBit (bit h c r) = true → go.testBit (bit h c r) = true →
        (lowers go n x).testBit (bit h c (r + 2)) = true := by
  intro n
  induction n with
  | zero =>
    intro x hx c r hr h1 h2
    have := hx c r hr h1
    have := hgo c r hr h2
    omega
  | succ n ih =>
    intro x hx c r hr h1 h2
    have e : lowers go (n + 1) x = x ||| lowers go n ((x &&& go) <<< 2) := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true] at h1 ⊢
    rcases h1 with h1 | h1
    · refine .inr (sub_lowers _ _ _ _ ?_)
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        show bit h c (r + 2) = bit h c r + 2 from rfl]
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_cancel, Nat.testBit_and, h1, h2]
      rfl
    · refine .inr (ih _ ?_ c r hr h1 h2)
      intro c' r' hr' hi
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and,
        Bool.and_eq_true] at hi
      obtain ⟨h2', hi, hg⟩ := hi
      obtain ⟨c'', r'', hr'', e''⟩ := exists_bit h (bit h c' r' - 2)
      rw [e''] at hi hg
      have k1 := hgo _ _ hr'' hg
      have k2 := hx _ _ hr'' hi
      have : bit h c' r' = bit h c'' (r'' + 2) := by
        have : bit h c'' (r'' + 2) = bit h c'' r'' + 2 := rfl
        omega
      obtain ⟨rfl, rfl⟩ := (bit_inj hr' (by omega)).1 this
      omega

/-- Everything in `lowers` comes from `x`, going up two cells at a time. -/
theorem lowers_ind {h go : Nat} {P : Nat → Nat → Prop}
    (hgo : ∀ c r, r ≤ h → go.testBit (bit h c r) = true → r + 2 < h)
    (hP : ∀ c r, P c r → P c (r + 2)) :
    ∀ n x, (∀ c r, r ≤ h → x.testBit (bit h c r) = true → P c r) →
      ∀ c r, r ≤ h → (lowers go n x).testBit (bit h c r) = true → P c r := by
  intro n
  induction n with
  | zero => exact fun x hx => hx
  | succ n ih =>
    intro x hx c r hr hi
    have e : lowers go (n + 1) x = x ||| lowers go n ((x &&& go) <<< 2) := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · exact hx c r hr hi
    · refine ih _ ?_ c r hr hi
      intro c' r' hr' hi
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and,
        Bool.and_eq_true] at hi
      obtain ⟨h2', hi, hg⟩ := hi
      obtain ⟨c'', r'', hr'', e''⟩ := exists_bit h (bit h c' r' - 2)
      rw [e''] at hi hg
      have k1 := hgo _ _ hr'' hg
      have : bit h c' r' = bit h c'' (r'' + 2) := by
        have : bit h c'' (r'' + 2) = bit h c'' r'' + 2 := rfl
        omega
      obtain ⟨rfl, rfl⟩ := (bit_inj hr' (by omega)).1 this
      exact hP _ _ (hx _ _ hr'' hi)

/-! ## The pairs of a plan -/

/-- The pairs in `q`, at most `n`. -/
def pairList : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, q => if q = 0 then [] else (q % 32, q / 32 % 32) :: pairList n (q / 1024)

/-- The columns of the pairs. -/
def cols (l : List (Nat × Nat)) : List Nat := l.flatMap fun x => [x.1, x.2]

/-- A line, given by its first cell and the distance to the next one, has the cell on top of column `c`. -/
def OnLine (h d i : Nat) (b : Board) (c : Nat) : Prop := ∃ k, k < 4 ∧ i + k * d = bit h c (b c).length

theorem testBit_linesIn {d x i : Nat} : (linesIn d x).testBit i = true ↔ x.testBit i = true ∧
    x.testBit (i + d) = true ∧ x.testBit (i + 2 * d) = true ∧ x.testBit (i + 3 * d) = true := by
  have e : linesIn d x = x &&& (x >>> d) &&& ((x &&& (x >>> d)) >>> (d + d)) := rfl
  rw [e]
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
  rw [Nat.add_comm d i, show d + d + i = i + 2 * d by omega, show d + (i + 2 * d) = i + 3 * d by omega]
  simp only [and_assoc]

theorem testBit_linesAt {d x i : Nat} : (linesAt d x).testBit i = true ↔
    ∃ k, k < 4 ∧ x.testBit (i + k * d) = true := by
  have e : linesAt d x = x ||| (x >>> d) ||| ((x ||| (x >>> d)) >>> (d + d)) := rfl
  rw [e]
  simp only [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true]
  rw [Nat.add_comm d i, show d + d + i = i + 2 * d by omega, show d + (i + 2 * d) = i + 3 * d by omega]
  constructor
  · rintro ((hh | hh) | hh | hh)
    · exact ⟨0, by omega, by simpa using hh⟩
    · exact ⟨1, by omega, by simpa using hh⟩
    · exact ⟨2, by omega, hh⟩
    · exact ⟨3, by omega, hh⟩
  · rintro ⟨k, hk, hh⟩
    match k, hk with
    | 0, _ => exact .inl (.inl (by simpa using hh))
    | 1, _ => exact .inl (.inr (by simpa using hh))
    | 2, _ => exact .inr (.inl hh)
    | 3, _ => exact .inr (.inr hh)

theorem hit_eq_false {d x : Nat} (hx : hit d x = false) (i : Nat) :
    ¬(x.testBit i = true ∧ x.testBit (i + d) = true ∧ x.testBit (i + 2 * d) = true ∧
      x.testBit (i + 3 * d) = true) := fun k => by
  rw [hit_iff.2 ⟨i, k⟩] at hx
  simp at hx

/-- `blocked` says that every line in `s` contains both cells of a pair, or that `rest` holds for a set of lines
with this one. -/
theorem blocked_sound {w h : Nat} {p : Player} {b : Board} {mine opp next d : Nat} {rest : Nat → Bool}
    (hs : Shows w h p b mine opp next) : ∀ (n q s : Nat),
      (∀ x, x ∈ pairList n q → b.Legal w h x.1 ∧ b.Legal w h x.2) →
      blocked h next d rest n q s = true → ∀ i, s.testBit i = true →
      (∃ x, x ∈ pairList n q ∧ OnLine h d i b x.1 ∧ OnLine h d i b x.2) ∨
        ∃ s', rest s' = true ∧ s'.testBit i = true := by
  intro n
  induction n with
  | zero => exact fun q s _ hb i hi => .inr ⟨s, hb, hi⟩
  | succ n ih =>
    intro q s hq hb i hi
    have e : blocked h next d rest (n + 1) q s = pick (Nat.beq s 0) true (pick (Nat.beq q 0) (rest s)
      (blocked h next d rest n (q / 1024) (s ^^^ (s &&& (linesAt d (landing h next (q % 32)) &&&
        linesAt d (landing h next (q / 32 % 32))))))) := rfl
    rw [e] at hb
    simp only [pick_iff, beq_iff, and_true] at hb
    rcases hb with rfl | ⟨_, ⟨_, hb⟩ | ⟨hq0, hb⟩⟩
    · simp at hi
    · exact .inr ⟨s, hb, hi⟩
    · have hq0 : ¬q = 0 := Nat.ne_of_beq_eq_false hq0
      have el : pairList (n + 1) q = (q % 32, q / 32 % 32) :: pairList n (q / 1024) := ite_eq_right hq0
      rw [el] at hq ⊢
      have hl := hq _ (.head _)
      by_cases k : (linesAt d (landing h next (q % 32))).testBit i = true ∧
          (linesAt d (landing h next (q / 32 % 32))).testBit i = true
      · refine .inl ⟨_, .head _, ?_, ?_⟩
        · obtain ⟨j, hj, hh⟩ := testBit_linesAt.1 k.1
          exact ⟨j, hj, (testBit_landing' hs hl.1).1 hh⟩
        · obtain ⟨j, hj, hh⟩ := testBit_linesAt.1 k.2
          exact ⟨j, hj, (testBit_landing' hs hl.2).1 hh⟩
      · refine (ih _ _ (fun x hx => hq x (.tail _ hx)) hb i (by
          rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and, hi]
          rw [← Bool.and_eq_true] at k
          simp [Bool.eq_false_iff.2 k])).imp ?_ id
        exact fun ⟨x, hx, hh⟩ => ⟨x, .tail _ hx, hh⟩

/-- `allLate` checks each line. -/
theorem allLate_sound {h mine low d : Nat} : ∀ (n s : Nat), allLate h mine low d n s = true →
    ∀ i, s.testBit i = true → late h mine low d i = true := by
  intro n
  induction n with
  | zero =>
    intro s hs i hi
    rw [show s = 0 from beq_iff.1 hs] at hi
    simp at hi
  | succ n ih =>
    intro s hs i hi
    have e : allLate h mine low d (n + 1) s = pick (Nat.beq s 0) true
      (both (late h mine low d (Nat.log2 s)) (allLate h mine low d n (s ^^^ 2 ^ Nat.log2 s))) := rfl
    rw [e] at hs
    simp only [pick_iff, both_iff, beq_iff, and_true] at hs
    rcases hs with rfl | ⟨_, h1, h2⟩
    · simp at hi
    · by_cases k : i = Nat.log2 s
      · rw [k]; exact h1
      · refine ih _ h2 i ?_
        rw [Nat.testBit_xor, hi, Nat.testBit_two_pow, decide_eq_false (Ne.symm k)]
        rfl

/-- The cells below a cell. -/
theorem testBit_under {h c r c' r' : Nat} (hr : r ≤ h) (hr' : r' ≤ h) :
    (under h (bit h c r)).testBit (bit h c' r') = true ↔ c' = c ∧ r' < r := by
  have e1 : bit h c r % (h + 1) = r := by
    rw [bit, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have e2 : bit h c r / (h + 1) = c := by
    rw [bit, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have e : under h (bit h c r) = column h (bit h c r % (h + 1)) (bit h c r / (h + 1)) := rfl
  rw [e, e1, e2, testBit_column (by omega) hr']

/-- `withPairs` makes sure that the columns are different and not full, and collects their landing cells. -/
theorem withPairs_sound {w h : Nat} {p : Player} {b : Board} {mine opp next : Nat} {k : Nat → Bool}
    (hs : Shows w h p b mine opp next) : ∀ (n q cells : Nat) (l : List Nat),
      (∀ c r, r ≤ h → (cells.testBit (bit h c r) = true ↔ c ∈ l ∧ r = (b c).length)) →
      withPairs h next n q cells k = true → ∃ cells', k cells' = true ∧
        (∀ x, x ∈ pairList n q → b.Legal w h x.1 ∧ b.Legal w h x.2) ∧ (cols (pairList n q)).Nodup ∧
        (∀ c, c ∈ cols (pairList n q) → c ∉ l) ∧
        ∀ c r, r ≤ h → (cells'.testBit (bit h c r) = true ↔ (c ∈ l ∨ c ∈ cols (pairList n q)) ∧ r = (b c).length) := by
  intro n
  induction n with
  | zero =>
    intro q cells l hc hk
    exact ⟨cells, hk, fun x hx => by simp [pairList] at hx, by simp [pairList, cols],
      fun c hx => by simp [pairList, cols] at hx, fun c r hr => by simpa [pairList, cols] using hc c r hr⟩
  | succ n ih =>
    intro q cells l hc hk
    have e : withPairs h next (n + 1) q cells k = pick (Nat.beq q 0) (k cells)
      (both (some? (landing h next (q % 32))) (both (some? (landing h next (q / 32 % 32)))
        (both (Nat.beq (cells &&& landing h next (q % 32)) 0)
          (both (Nat.beq ((cells ||| landing h next (q % 32)) &&& landing h next (q / 32 % 32)) 0)
            (withPairs h next n (q / 1024) ((cells ||| landing h next (q % 32)) |||
              landing h next (q / 32 % 32)) k))))) := rfl
    rw [e] at hk
    simp only [pick_iff, both_iff, beq_iff, some?_iff] at hk
    rcases hk with ⟨rfl, hk⟩ | ⟨hq0, ha, hb, hca, hcb, hk⟩
    · exact ⟨cells, hk, fun x hx => by simp [pairList] at hx, by simp [pairList, cols],
        fun c hx => by simp [pairList, cols] at hx, fun c r hr => by simpa [pairList, cols] using hc c r hr⟩
    · have hq0 : ¬q = 0 := Nat.ne_of_beq_eq_false hq0
      have el : pairList (n + 1) q = (q % 32, q / 32 % 32) :: pairList n (q / 1024) := ite_eq_right hq0
      rw [el]
      generalize q % 32 = x at *
      generalize q / 32 % 32 = y at *
      have hx := (landing_ne_zero hs).1 ha
      have hy := (landing_ne_zero hs).1 hb
      have hxl : x ∉ l := by
        intro hx'
        have k1 := (hc x _ (hs.fits.height x)).2 ⟨hx', rfl⟩
        have k2 := (testBit_landing' hs hx).2 rfl
        have : (cells &&& landing h next x).testBit (bit h x (b x).length) = true := by
          rw [Nat.testBit_and, k1, k2]; rfl
        rw [hca] at this
        simp at this
      have key : ∀ c r, r ≤ h → ((cells ||| landing h next x).testBit (bit h c r) = true ↔
          (c ∈ l ∨ c = x) ∧ r = (b c).length) := by
        intro c r hr
        rw [Nat.testBit_or, Bool.or_eq_true, hc c r hr, testBit_landing' hs hx, bit_inj hr (hs.fits.height x)]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
          · exact ⟨.inl h1, h2⟩
          · exact ⟨.inr rfl, h2⟩
        · rintro ⟨h1 | rfl, h2⟩
          · exact .inl ⟨h1, h2⟩
          · exact .inr ⟨rfl, h2⟩
      have hyl : ¬(y ∈ l ∨ y = x) := by
        intro hy'
        have k1 := (key y _ (hs.fits.height y)).2 ⟨hy', rfl⟩
        have k2 := (testBit_landing' hs hy).2 rfl
        have : ((cells ||| landing h next x) &&& landing h next y).testBit (bit h y (b y).length) = true := by
          rw [Nat.testBit_and, k1, k2]; rfl
        rw [hcb] at this
        simp at this
      obtain ⟨cells', hk', hl, hnd, hdis, hcells⟩ := ih _ _ (y :: x :: l) (fun c r hr => by
        rw [Nat.testBit_or, Bool.or_eq_true, key c r hr, testBit_landing' hs hy,
          bit_inj hr (hs.fits.height y), List.mem_cons, List.mem_cons]
        constructor
        · rintro (⟨h1 | h1, h2⟩ | ⟨rfl, h2⟩)
          · exact ⟨.inr (.inr h1), h2⟩
          · exact ⟨.inr (.inl h1), h2⟩
          · exact ⟨.inl rfl, h2⟩
        · rintro ⟨rfl | rfl | h1, h2⟩
          · exact .inr ⟨rfl, h2⟩
          · exact .inl ⟨.inr rfl, h2⟩
          · exact .inl ⟨.inl h1, h2⟩) hk
      have ec : cols ((x, y) :: pairList n (q / 1024)) = x :: y :: cols (pairList n (q / 1024)) := rfl
      rw [ec]
      refine ⟨cells', hk', fun z hz => ?_, ?_, fun c hcm => ?_, fun c r hr => ?_⟩
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨hx, hy⟩
        · exact hl z hz
      · rw [List.nodup_cons, List.nodup_cons]
        refine ⟨fun hh => ?_, fun hh => hdis y hh (.head _), hnd⟩
        rcases List.mem_cons.1 hh with e | hh
        · exact hyl (.inr e.symm)
        · exact hdis x hh (.tail _ (.head _))
      · rcases List.mem_cons.1 hcm with rfl | hcm
        · exact hxl
        · rcases List.mem_cons.1 hcm with rfl | hcm
          · exact fun hh => hyl (.inl hh)
          · exact fun hh => hdis c hcm (.tail _ (.tail _ hh))
      · rw [hcells c r hr]
        simp only [List.mem_cons]
        constructor
        · rintro ⟨(rfl | rfl | h1) | h1, h2⟩
          · exact ⟨.inr (.inr (.inl rfl)), h2⟩
          · exact ⟨.inr (.inl rfl), h2⟩
          · exact ⟨.inl h1, h2⟩
          · exact ⟨.inr (.inr (.inr h1)), h2⟩
        · rintro ⟨h1 | rfl | rfl | h1, h2⟩
          · exact ⟨.inl (.inr (.inr h1)), h2⟩
          · exact ⟨.inl (.inr (.inl rfl)), h2⟩
          · exact ⟨.inl (.inl rfl), h2⟩
          · exact ⟨.inr h1, h2⟩

/-- Two columns are in a pair of the list. -/
def InPair (l : List (Nat × Nat)) (c d : Nat) : Prop := (c, d) ∈ l ∨ (d, c) ∈ l

theorem mem_cols {l : List (Nat × Nat)} {c d : Nat} (hh : InPair l c d) : c ∈ cols l := by
  unfold cols
  rw [List.mem_flatMap]
  rcases hh with hh | hh
  · exact ⟨_, hh, by simp⟩
  · exact ⟨_, hh, by simp⟩

theorem InPair.symm {l : List (Nat × Nat)} {c d : Nat} (hh : InPair l c d) : InPair l d c := Or.symm hh

theorem pair_unique {l : List (Nat × Nat)} (hn : (cols l).Nodup) : ∀ {c d d' : Nat}, InPair l c d →
    InPair l c d' → d = d' := by
  induction l with
  | nil => intro c d d' hh; rcases hh with hh | hh <;> simp at hh
  | cons x l ih =>
    intro c d d' h1 h2
    obtain ⟨a, b⟩ := x
    have e : cols ((a, b) :: l) = a :: b :: cols l := rfl
    rw [e, List.nodup_cons, List.nodup_cons, List.mem_cons] at hn
    obtain ⟨n1, n2, n3⟩ := hn
    have key : ∀ {c d}, InPair ((a, b) :: l) c d → (c = a ∧ d = b) ∨ (c = b ∧ d = a) ∨ InPair l c d := by
      rintro c d (hh | hh)
      · rcases List.mem_cons.1 hh with hh | hh
        · exact .inl (Prod.mk.inj hh)
        · exact .inr (.inr (.inl hh))
      · rcases List.mem_cons.1 hh with hh | hh
        · have := Prod.mk.inj hh; exact .inr (.inl ⟨this.2, this.1⟩)
        · exact .inr (.inr (.inr hh))
    rcases key h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h1 <;> rcases key h2 with ⟨e, e'⟩ | ⟨e, e'⟩ | h2
    · exact e'.symm
    · exact (n1 (.inl e)).elim
    · exact (n1 (.inr (mem_cols h2))).elim
    · exact (n1 (.inl e.symm)).elim
    · exact e'.symm
    · exact (n2 (mem_cols h2)).elim
    · rw [e] at h1; exact (n1 (.inr (mem_cols h1))).elim
    · rw [e] at h1; exact (n2 (mem_cols h1)).elim
    · exact ih n3 h1 h2

theorem pair_irrefl {l : List (Nat × Nat)} (hn : (cols l).Nodup) {c : Nat} : ¬InPair l c c := by
  intro hh
  induction l with
  | nil => rcases hh with hh | hh <;> simp at hh
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    have e : cols ((a, b) :: l) = a :: b :: cols l := rfl
    rw [e, List.nodup_cons, List.nodup_cons, List.mem_cons] at hn
    have hh : (c, c) ∈ (a, b) :: l := hh.elim id id
    rcases List.mem_cons.1 hh with hh | hh
    · have := Prod.mk.inj hh
      exact hn.1 (.inl (this.1.symm.trans this.2))
    · exact ih hn.2.2 (.inl hh)

theorem inPair_of_mem_cols {l : List (Nat × Nat)} {c : Nat} (hh : c ∈ cols l) : ∃ d, InPair l c d := by
  unfold cols at hh
  rw [List.mem_flatMap] at hh
  obtain ⟨⟨a, b⟩, h1, h2⟩ := hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
  rcases h2 with rfl | rfl
  · exact ⟨b, .inl h1⟩
  · exact ⟨a, .inr h1⟩

/-- A line of the opponent has both cells of a pair, which is impossible, or it's one of those that `rest` is
about. -/
theorem line_not_blocked {w h : Nat} {p : Player} {b b' : Board} {mine opp next theirs q : Nat}
    {rest : Nat → Nat → Bool} (hs : Shows w h p b mine opp next) (hf : Fits w h b')
    (hq : ∀ x, x ∈ pairList (w + 1) q → b.Legal w h x.1 ∧ b.Legal w h x.2)
    (hvert : hit 1 theirs = false)
    (hb₁ : blocked h next (h + 1) (rest (h + 1)) (w + 1) q (linesIn (h + 1) theirs) = true)
    (hb₂ : blocked h next (h + 2) (rest (h + 2)) (w + 1) q (linesIn (h + 2) theirs) = true)
    (hb₃ : blocked h next h (rest h) (w + 1) q (linesIn h theirs) = true)
    (hin : ∀ c r, b'.Has p.other c r → theirs.testBit (bit h c r) = true)
    (hone : ∀ c d, InPair (pairList (w + 1) q) c d → b'.Has p.other c (b c).length →
      ¬b'.Has p.other d (b d).length) (h4 : b'.Four w h p.other) :
    ∃ d i s, rest d s = true ∧ s.testBit i = true ∧
      ∀ k, k < 4 → ∃ c r, r ≤ h ∧ i + k * d = bit h c r ∧ b'.Has p.other c r := by
  obtain ⟨d, i, hd, h0, h1, h2, h3⟩ := line_of_board
    (P := fun i => theirs.testBit i = true ∧ ∃ c r, r ≤ h ∧ i = bit h c r ∧ b'.Has p.other c r)
    (fun c r hh => ⟨hin c r hh, c, r, by have := hf.has hh; omega, rfl, hh⟩) h4
  have hall : ∀ k, k < 4 → ∃ c r, r ≤ h ∧ i + k * d = bit h c r ∧ b'.Has p.other c r := by
    intro k hk
    match k, hk with
    | 0, _ => simpa using h0.2
    | 1, _ => simpa using h1.2
    | 2, _ => exact h2.2
    | 3, _ => exact h3.2
  have hi : (linesIn d theirs).testBit i = true := testBit_linesIn.2 ⟨h0.1, h1.1, h2.1, h3.1⟩
  have hbl : ∀ s, blocked h next d (rest d) (w + 1) q s = true → s.testBit i = true →
      ∃ s, rest d s = true ∧ s.testBit i = true := by
    intro s hb hi
    refine (blocked_sound hs (w + 1) q s hq hb i hi).resolve_left ?_
    rintro ⟨x, hx, ⟨k, hk, e⟩, ⟨k', hk', e'⟩⟩
    have has : ∀ k c, k < 4 → i + k * d = bit h c (b c).length → b'.Has p.other c (b c).length := by
      intro k c hk e
      obtain ⟨c', r, hr, e', hh⟩ := hall k hk
      obtain ⟨rfl, rfl⟩ := (bit_inj (hs.fits.height c) hr).1 (e.symm.trans e')
      exact hh
    exact hone x.1 x.2 (.inl hx) (has k _ hk e) (has k' _ hk' e')
  rcases hd with rfl | rfl | rfl | rfl
  · exact (hit_eq_false hvert i ⟨h0.1, h1.1, h2.1, h3.1⟩).elim
  · obtain ⟨s, h5, h6⟩ := hbl _ hb₁ hi; exact ⟨_, i, s, h5, h6, hall⟩
  · obtain ⟨s, h5, h6⟩ := hbl _ hb₂ hi; exact ⟨_, i, s, h5, h6, hall⟩
  · obtain ⟨s, h5, h6⟩ := hbl _ hb₃ hi; exact ⟨_, i, s, h5, h6, hall⟩

theorem plan_holds {w h : Nat} {win : Bool} {p : Player} {b : Board} {mine opp next q : Nat}
    (hs : Shows w h p b mine opp next) (hp : plan w h win mine opp next q = true)
    (h4 : ¬b.Four w h p) : Holds w h win p b := by
  -- unfold the checker
  obtain ⟨cells, hp, hlegal, hnd, _, hcells⟩ := withPairs_sound hs (w + 1) q 0 [] (by simp) hp
  generalize hl : pairList (w + 1) q = l at hlegal hnd hcells
  simp only [List.not_mem_nil, false_or] at hcells
  generalize hgo : rows h (h - 2) w ^^^ (rows h (h - 2) w &&& (winning h mine >>> 1)) = go
  generalize hstart : after next cells &&& rows h h w = start
  generalize hlow : lowers go ((h - 1) / 2) start = low
  generalize ht : (opp ||| cells) ||| low = theirs
  generalize ho : mine ||| (low <<< 1) = ours
  have hp : low ||| rows h (h - 1) w = rows h (h - 1) w ∧ low &&& (low <<< 1) = 0 ∧ hit 1 theirs = false ∧
      blocked h next (h + 1) (allLate h mine low (h + 1) 64) (w + 1) q (linesIn (h + 1) theirs) = true ∧
      blocked h next (h + 2) (allLate h mine low (h + 2) 64) (w + 1) q (linesIn (h + 2) theirs) = true ∧
      blocked h next h (allLate h mine low h 64) (w + 1) q (linesIn h theirs) = true ∧
      pick win (pick (four h ours) true (both (some? q) (both (four h (ours ||| landing h next (q % 32)))
        (four h (ours ||| landing h next (q / 32 % 32)))))) true = true := by
    subst hgo hstart hlow ht ho
    simp only [both_iff, beq_iff, Bool.not_eq_true'] at hp
    exact hp
  obtain ⟨htop, hapart, hvert, hb₁, hb₂, hb₃, hline⟩ := hp
  -- where the next disc lands, after the pairs
  have after_iff : ∀ c r, r ≤ h → ((after next cells).testBit (bit h c r) = true ↔
      c < w ∧ r = if c ∈ cols l then (b c).length + 1 else (b c).length) := by
    intro c r hr
    have shift : (cells <<< 1).testBit (bit h c r) = true ↔ c ∈ cols l ∧ r = (b c).length + 1 := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨c', r', hr', e⟩ := exists_bit h (bit h c r - 1)
        rw [e, hcells c' r' hr'] at h2
        obtain ⟨d, hd⟩ := inPair_of_mem_cols h2.1
        have hlt : (b c').length < h := (hd.elim (fun k => (hlegal _ k).1) fun k => (hlegal _ k).2).2
        have : bit h c r = bit h c' (r' + 1) := by rw [bit_up]; omega
        obtain ⟨rfl, rfl⟩ := (bit_inj hr (by omega)).1 this
        exact ⟨h2.1, by omega⟩
      · rintro ⟨h1, rfl⟩
        rw [bit_up]
        exact ⟨by omega, (hcells c _ (by omega)).2 ⟨h1, rfl⟩⟩
    have e : (after next cells).testBit (bit h c r) = ((next.testBit (bit h c r) ^^ cells.testBit (bit h c r)) ^^
        (cells <<< 1).testBit (bit h c r)) := by
      rw [after, xor_eq, xor_eq, shl_eq, Nat.testBit_xor, Nat.testBit_xor]
    have hn := hs.next c r hr
    have hc := hcells c r hr
    rw [e]
    by_cases k : c ∈ cols l
    · rw [ite_eq_left k]
      have hcw : c < w := by
        obtain ⟨d, hd⟩ := inPair_of_mem_cols k
        exact (hd.elim (fun k => (hlegal _ k).1) fun k => (hlegal _ k).2).1
      by_cases e₁ : r = (b c).length
      · have e₃ : (cells <<< 1).testBit (bit h c r) = false := by
          rw [Bool.eq_false_iff]; intro hh; have := (shift.1 hh).2; omega
        rw [hn.2 ⟨hcw, e₁⟩, hc.2 ⟨k, e₁⟩, e₃, show ((true ^^ true) ^^ false) = false from rfl]
        simp only [Bool.false_eq_true, false_iff]
        omega
      · have e₂ : next.testBit (bit h c r) = false := by
          rw [Bool.eq_false_iff]; intro hh; exact e₁ (hn.1 hh).2
        have e₃ : cells.testBit (bit h c r) = false := by
          rw [Bool.eq_false_iff]; intro hh; exact e₁ (hc.1 hh).2
        rw [e₂, e₃, show ∀ x, ((false ^^ false) ^^ x) = x from by decide, shift]
        exact ⟨fun hh => ⟨hcw, hh.2⟩, fun hh => ⟨k, hh.2⟩⟩
    · have e₂ : cells.testBit (bit h c r) = false := by
        rw [Bool.eq_false_iff]; intro hh; exact k (hc.1 hh).1
      have e₃ : (cells <<< 1).testBit (bit h c r) = false := by
        rw [Bool.eq_false_iff]; intro hh; exact k (shift.1 hh).1
      rw [ite_eq_right k, e₂, e₃, show ∀ x, ((x ^^ false) ^^ false) = x from by decide]
      exact hn
  -- what `go` and `low` are
  have go_iff : ∀ c r, r ≤ h → (go.testBit (bit h c r) = true ↔
      (c < w ∧ r + 2 < h) ∧ ¬(winning h mine).testBit (bit h c (r + 1)) = true) := by
    intro c r hr
    rw [← hgo, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm 1, ← bit_up]
    have hrows := testBit_rows (w := w) (c := c) (show h - 2 ≤ h + 1 by omega) hr
    have : (c < w ∧ r + 2 < h) ↔ (c < w ∧ r < h - 2) := by omega
    rw [this, ← hrows]
    cases (rows h (h - 2) w).testBit (bit h c r) <;>
      cases (winning h mine).testBit (bit h c (r + 1)) <;> simp
  have room : ∀ c r, r ≤ h → low.testBit (bit h c r) = true → c < w ∧ r + 1 < h := by
    intro c r hr hi
    have : (rows h (h - 1) w).testBit (bit h c r) = true := by
      rw [← htop, Nat.testBit_or, hi, Bool.true_or]
    have := (testBit_rows (by omega) hr).1 this
    omega
  have apart : ∀ c r, r + 1 ≤ h → low.testBit (bit h c r) = true →
      ¬low.testBit (bit h c (r + 1)) = true := by
    intro c r _ h0 h1
    have : (low &&& (low <<< 1)).testBit (bit h c (r + 1)) = true := by
      rw [Nat.testBit_and, h1, Nat.testBit_shiftLeft, bit_up, Nat.add_sub_cancel, h0]
      simp
    rw [hapart] at this
    simp at this
  have start_iff : ∀ c r, r ≤ h → (start.testBit (bit h c r) = true ↔
      (c < w ∧ r = if c ∈ cols l then (b c).length + 1 else (b c).length) ∧ r < h) := by
    intro c r hr
    rw [← hstart, Nat.testBit_and, Bool.and_eq_true, testBit_rows (by omega) hr, after_iff c r hr]
    omega
  have goes_on : ∀ c r, r + 2 < h → low.testBit (bit h c r) = true →
      (winning h mine).testBit (bit h c (r + 1)) = true ∨ low.testBit (bit h c (r + 2)) = true := by
    intro c r hr hi
    by_cases hw : (winning h mine).testBit (bit h c (r + 1)) = true
    · exact .inl hw
    · refine .inr ?_
      rw [← hlow] at hi ⊢
      refine lowers_goes_on (fun c r hr hg => ((go_iff c r hr).1 hg).1.2) _ _ ?_ c r (by omega) hi
        ((go_iff c r (by omega)).2 ⟨⟨(room c r (by omega) (hlow ▸ hi)).1, hr⟩, hw⟩)
      intro c' r' _ hi'
      omega
  have start_low : Sub start low := hlow ▸ sub_lowers _ _ _
  -- `low` starts on top of the columns, or one cell higher in a pair, and goes up
  have above : ∀ c r, r ≤ h → low.testBit (bit h c r) = true →
      (if c ∈ cols l then (b c).length + 1 else (b c).length) ≤ r := by
    intro c r hr hi
    rw [← hlow] at hi
    refine lowers_ind (P := fun c r => (if c ∈ cols l then (b c).length + 1 else (b c).length) ≤ r)
      (fun c r hr hg => ((go_iff c r hr).1 hg).1.2) (fun c r => by omega) _ _ ?_ c r hr hi
    intro c r hr hi
    have := ((start_iff c r hr).1 hi).1.2
    omega
  have hcol : ∀ {c d}, InPair l c d → c ∈ cols l ∧ b.Legal w h c := fun hh =>
    ⟨mem_cols hh, hh.elim (fun k => (hlegal _ k).1) fun k => (hlegal _ k).2⟩
  have their_cell : ∀ {c d}, InPair l c d → theirs.testBit (bit h c (b c).length) = true := by
    intro c d hh
    rw [← ht, Nat.testBit_or, Nat.testBit_or,
      (hcells c _ (hs.fits.height c)).2 ⟨(hcol hh).1, rfl⟩]
    simp
  have hplan : Plan w h win p b (InPair l) mine low theirs := by
    refine { symm := InPair.symm, unique := pair_unique hnd, irrefl := pair_irrefl hnd,
             legal := fun hh => (hcol hh).2, room := room, apart := apart, goes_on := goes_on,
             first := fun {c d} hh hi => ?_, second := fun {c d} hh hlt => ?_, mem := fun i hi => ?_,
             cell := their_cell, safe := fun b' hf hin hone hm hab hp4 h4 => ?_,
             line := fun hwin b' hf hm hab hone => ?_ }
    · have := above c _ (hs.fits.height c) hi
      rw [ite_eq_left (hcol hh).1] at this
      omega
    · refine start_low _ ((start_iff c _ (by omega)).2 ⟨⟨(hcol hh).2.1, ?_⟩, hlt⟩)
      rw [ite_eq_left (hcol hh).1]
    · rw [← ht, Nat.testBit_or, hi, Bool.or_true]
    · -- a line that `late` says yes to: `p` would have one by now
      obtain ⟨d, i, s, hr, hi, hall⟩ := line_not_blocked (rest := fun d => allLate h mine low d 64) hs hf
        (by rw [hl]; exact hlegal) hvert hb₁ hb₂ hb₃ hin (by rw [hl]; exact hone) h4
      have hlate := allLate_sound _ _ hr i hi
      refine hp4 (board_of_four hf (fun c r hr hi => ?_) hlate)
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
        have hbelow : ∀ k, k < 4 → (under h (i + k * d)).testBit (bit h c s') = true →
            b'.Has p c (s' + 1) := by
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
    · -- `p`'s line
      have hours : ∀ c r, r ≤ h → ours.testBit (bit h c r) = true → b'.Has p c r := by
        intro c r hr hi
        rw [← ho, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
          decide_eq_true_eq] at hi
        rcases hi with hi | ⟨h1, hi⟩
        · exact hm c r hr hi
        · obtain ⟨c', s, hs', e⟩ := exists_bit h (bit h c r - 1)
          rw [e] at hi
          have := (room c' s hs' hi).2
          have : bit h c r = bit h c' (s + 1) := by rw [bit_up]; omega
          obtain ⟨rfl, rfl⟩ := (bit_inj hr (by omega)).1 this
          exact hab c s hs' hi
      simp only [pick_iff, both_iff, some?_iff, hwin, true_and, and_true, Bool.true_eq_false, or_false] at hline
      rcases hline with hline | ⟨_, hq0, hx, hy⟩
      · exact board_of_four hf hours hline
      · have hmem : (q % 32, q / 32 % 32) ∈ l := by
          rw [← hl, pairList, ite_eq_right hq0]
          exact .head _
        have hlx := hlegal _ hmem
        have add : ∀ c, b.Legal w h c → b'.Has p c (b c).length → four h (ours ||| landing h next c) = true →
            b'.Four w h p := by
          intro c hc hh hf4
          refine board_of_four hf (fun c' r hr hi => ?_) hf4
          rw [Nat.testBit_or, Bool.or_eq_true, testBit_landing' hs hc, bit_inj hr (hs.fits.height c)] at hi
          rcases hi with hi | ⟨rfl, rfl⟩
          · exact hours _ _ hr hi
          · exact hh
        rcases hone _ _ (.inl hmem) with hh | hh
        · exact add _ hlx.1 hh hx
        · exact add _ hlx.2 hh hy
  refine Running.holds hplan _ b rfl ⟨hs.fits, fun c r hr hm => (hs.mine c r hr).1 hm, fun c r hh => ?_,
    fun c r hr hi => .inr ?_, fun c d _ => .inl ⟨rfl, rfl⟩, fun c hc => ?_⟩ h4
  · rw [← ht, Nat.testBit_or, Nat.testBit_or,
      (hs.opp c r (by have := hs.fits.has hh; omega)).2 hh]
    simp
  · have := above c r hr hi
    split at this <;> omega
  · by_cases k : c ∈ cols l
    · obtain ⟨d, hd⟩ := inPair_of_mem_cols k
      exact .inr ⟨d, hd, rfl⟩
    · refine .inl (start_low _ ((start_iff c _ (hs.fits.height c)).2 ⟨⟨hc.1, ?_⟩, hc.2⟩))
      rw [ite_eq_right k]

/-! ## Blocking every line -/

/-- `p` has one cell of each pair, or both are still empty and next. -/
structure Blocks (w h : Nat) (p : Player) (s : Board) (l : List (Nat × Nat)) (mine : Nat) (b : Board) : Prop where
  fits : Fits w h b
  mine : ∀ c r, r ≤ h → mine.testBit (bit h c r) = true → b.Has p c r
  pairs : ∀ c d, InPair l c d → (b c = s c ∧ b d = s d) ∨ b.Has p c (s c).length ∨ b.Has p d (s d).length

theorem Blocks.holds {w h : Nat} {p : Player} {s : Board} {l : List (Nat × Nat)} {mine : Nat}
    (hn : (cols l).Nodup) (hl : ∀ c d, InPair l c d → s.Legal w h c)
    (hsafe : ∀ b : Board, Fits w h b → (∀ c r, b.Has p.other c r → ¬mine.testBit (bit h c r) = true) →
      (∀ c d, InPair l c d → b.Has p.other c (s c).length → ¬b.Has p.other d (s d).length) → ¬b.Four w h p.other) :
    ∀ (n : Nat) (b : Board), empties h b w = n → Blocks w h p s l mine b → Holds w h false p b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b hn' hb
    refine Holds.step (by simp) fun c hc => ?_
    have hf := hb.fits.drop (p := p.other) hc
    have hm : ∀ c' r, r ≤ h → mine.testBit (bit h c' r) = true → (b.drop p.other c).Has p c' r :=
      fun c' r hr hi => has_drop.2 (.inl (hb.mine c' r hr hi))
    -- a pair that the opponent hasn't touched, or where `p` has a cell already
    have keep : ∀ x y, InPair l x y → x ≠ c → y ≠ c → ((b.drop p.other c) x = s x ∧ (b.drop p.other c) y = s y) ∨
        (b.drop p.other c).Has p x (s x).length ∨ (b.drop p.other c).Has p y (s y).length := by
      intro x y hxy hx hy
      rw [Board.drop_ne _ _ hx, Board.drop_ne _ _ hy]
      exact (hb.pairs x y hxy).imp id (Or.imp (fun k => has_drop.2 (.inl k)) fun k => has_drop.2 (.inl k))
    refine ⟨hsafe _ hf (fun x r hh hi => not_has_both (hm x r (by have := hf.has hh; omega) hi) hh)
      fun x y hxy h1 h2 => ?_, ?_⟩
    · rcases hb.pairs x y hxy with ⟨e1, e2⟩ | k | k
      · have new : ∀ z, b z = s z → (b.drop p.other c).Has p.other z (s z).length → z = c := by
          intro z e hh
          rw [← e] at hh
          exact ((has_drop.1 hh).resolve_left not_has_top).2.1
        have e3 := new x e1 h1
        have e4 := new y e2 h2
        rw [e3, e4] at hxy
        exact pair_irrefl hn hxy
      · exact not_has_both (has_drop.2 (.inl k)) h1
      · exact not_has_both (has_drop.2 (.inl k)) h2
    · have go : ∀ d, (b.drop p.other c).Legal w h d → Blocks w h p s l mine ((b.drop p.other c).drop p d) →
          ∃ d, (b.drop p.other c).Legal w h d ∧ (((b.drop p.other c).drop p d).Four w h p ∨
            Holds w h false p ((b.drop p.other c).drop p d)) := by
        intro d hd hb'
        refine ⟨d, hd, .inr (ih _ ?_ _ rfl hb')⟩
        have := empties_drop (p := p.other) hc
        have := empties_drop (p := p) hd
        omega
      by_cases hfresh : ∃ d, InPair l c d ∧ b c = s c ∧ b d = s d
      · -- the other cell of the pair
        obtain ⟨d, hcd, e1, e2⟩ := hfresh
        have hne : c ≠ d := fun e => pair_irrefl hn (e ▸ hcd)
        have ed : (b.drop p.other c) d = b d := Board.drop_ne _ _ (Ne.symm hne)
        have hd : (b.drop p.other c).Legal w h d := by
          unfold Board.Legal
          rw [ed, e2]
          exact hl d c hcd.symm
        have kd : ((b.drop p.other c).drop p d).Has p d (s d).length :=
          has_drop.2 (.inr ⟨rfl, rfl, by rw [ed, e2]⟩)
        refine .inr (go d hd ⟨hf.drop hd, fun c' r hr hi => has_drop.2 (.inl (hm c' r hr hi)), fun x y hxy => ?_⟩)
        by_cases hx : x = c
        · subst hx
          cases pair_unique hn hxy hcd
          exact .inr (.inr kd)
        · by_cases hx' : x = d
          · subst hx'
            exact .inr (.inl kd)
          · have hy : y ≠ c := fun k => hx' (pair_unique hn (k ▸ hxy.symm) hcd)
            have hy' : y ≠ d := fun k => hx (pair_unique hn (k ▸ hxy.symm) hcd.symm)
            rw [Board.drop_ne _ _ hx', Board.drop_ne _ _ hy']
            exact (keep x y hxy hx hy).imp id
              (Or.imp (fun k => has_drop.2 (.inl k)) fun k => has_drop.2 (.inl k))
      · -- nothing to answer: any move will do
        have hkeep : ∀ x y, InPair l x y → ((b.drop p.other c) x = s x ∧ (b.drop p.other c) y = s y) ∨
            (b.drop p.other c).Has p x (s x).length ∨ (b.drop p.other c).Has p y (s y).length := by
          intro x y hxy
          rcases hb.pairs x y hxy with ⟨e1, e2⟩ | k | k
          · refine keep x y hxy (fun e => hfresh ⟨y, e ▸ hxy, e ▸ e1, e2⟩) fun e => ?_
            exact hfresh ⟨x, e ▸ hxy.symm, e ▸ e2, e1⟩
          · exact .inr (.inl (has_drop.2 (.inl k)))
          · exact .inr (.inr (has_drop.2 (.inl k)))
        by_cases hroom : ∃ d, (b.drop p.other c).Legal w h d
        · obtain ⟨d, hd⟩ := hroom
          refine .inr (go d hd ⟨hf.drop hd, fun c' r hr hi => has_drop.2 (.inl (hm c' r hr hi)), fun x y hxy => ?_⟩)
          rcases hkeep x y hxy with ⟨e1, e2⟩ | k | k
          · by_cases hx : x = d
            · exact .inr (.inl (has_drop.2 (.inr ⟨rfl, hx, by rw [← hx, e1]⟩)))
            · by_cases hy : y = d
              · exact .inr (.inr (has_drop.2 (.inr ⟨rfl, hy, by rw [← hy, e2]⟩)))
              · exact .inl ⟨by rw [Board.drop_ne _ _ hx]; exact e1, by rw [Board.drop_ne _ _ hy]; exact e2⟩
          · exact .inr (.inl (has_drop.2 (.inl k)))
          · exact .inr (.inr (has_drop.2 (.inl k)))
        · exact .inl ⟨rfl, fun d hd => hroom ⟨d, hd⟩⟩

/-- If `safe` says yes, the opponent can't win. -/
theorem safe_pairs_holds {w h : Nat} {p : Player} {b : Board} {mine opp next q : Nat}
    (hs : Shows w h p b mine opp next) (hp : safe w h mine next q = true) : Holds w h false p b := by
  obtain ⟨_, hp, hlegal, hnd, _, _⟩ := withPairs_sound hs (w + 1) q 0 [] (by simp) hp
  simp only [both_iff, Bool.not_eq_true'] at hp
  obtain ⟨hvert, hb₁, hb₂, hb₃⟩ := hp
  refine Blocks.holds hnd (fun c d hh => hh.elim (fun k => (hlegal _ k).1) fun k => (hlegal _ k).2)
    (fun b' hf hin hone h4 => ?_) _ b rfl
    ⟨hs.fits, fun c r hr hi => (hs.mine c r hr).1 hi, fun c d _ => .inl ⟨rfl, rfl⟩⟩
  have hin' : ∀ c r, b'.Has p.other c r → (rows h h w ^^^ mine).testBit (bit h c r) = true := by
    intro c r hh
    have hfit := hf.has hh
    rw [Nat.testBit_xor, (testBit_rows (by omega) (by omega)).2 hfit, Bool.eq_false_iff.2 (hin c r hh)]
    rfl
  obtain ⟨_, i, s, hr, hi, _⟩ := line_not_blocked (rest := fun _ s => Nat.beq s 0) hs hf hlegal hvert hb₁ hb₂ hb₃
    hin' hone h4
  rw [show s = 0 from beq_iff.1 hr] at hi
  simp at hi

/-! ## Mirror images -/

/-- The mirror image of a board. -/
def flip (w : Nat) (b : Board) : Board := fun c => if c < w then b (w - 1 - c) else []

theorem flip_lt {w c : Nat} (b : Board) (hc : c < w) : flip w b c = b (w - 1 - c) := by
  simp [flip, hc]

theorem flip_ge {w c : Nat} (b : Board) (hc : w ≤ c) : flip w b c = [] := by
  simp [flip, Nat.not_lt.2 hc]

theorem flip_flip {w h : Nat} {b : Board} (hb : Fits w h b) : flip w (flip w b) = b := by
  funext c
  rcases Nat.lt_or_ge c w with hc | hc
  · rw [flip_lt _ hc, flip_lt _ (by omega), show w - 1 - (w - 1 - c) = c by omega]
  · rw [flip_ge _ hc, hb.outside c hc]

theorem fits_flip {w h : Nat} {b : Board} (hb : Fits w h b) : Fits w h (flip w b) where
  outside c hc := flip_ge b hc
  height c := by
    rcases Nat.lt_or_ge c w with hc | hc
    · rw [flip_lt _ hc]; exact hb.height _
    · rw [flip_ge _ hc]; exact Nat.zero_le _

theorem has_flip {w : Nat} {b : Board} {p : Player} {c r : Nat} :
    (flip w b).Has p c r ↔ c < w ∧ b.Has p (w - 1 - c) r := by
  unfold Board.Has
  rcases Nat.lt_or_ge c w with hc | hc
  · simp [flip_lt _ hc, hc]
  · simp [flip_ge _ hc, Nat.not_lt.2 hc]

theorem legal_flip {w h c : Nat} {b : Board} (hc : c < w) :
    (flip w b).Legal w h c ↔ b.Legal w h (w - 1 - c) := by
  unfold Board.Legal
  rw [flip_lt _ hc]
  constructor
  · exact fun hl => ⟨by omega, hl.2⟩
  · exact fun hl => ⟨hc, hl.2⟩

theorem drop_flip {w c : Nat} {b : Board} {p : Player} (hc : c < w) :
    (flip w b).drop p c = flip w (b.drop p (w - 1 - c)) := by
  funext c'
  by_cases e : c' = c
  · subst e
    rw [Board.drop_same, flip_lt _ hc, flip_lt _ hc, Board.drop_same]
  · rw [Board.drop_ne _ _ e]
    rcases Nat.lt_or_ge c' w with hc' | hc'
    · rw [flip_lt _ hc', flip_lt _ hc', Board.drop_ne _ _ (by omega)]
    · rw [flip_ge _ hc', flip_ge _ hc']

theorem Board.Four.flip {w h : Nat} {b : Board} {p : Player} (h4 : (flip w b).Four w h p) :
    b.Four w h p := by
  obtain ⟨c, hc, r, hr, h4 | h4 | h4 | h4⟩ := h4
  · have k := fun i hi => has_flip.1 (h4 i hi)
    have := (k 3 (by omega)).1
    refine ⟨w - 1 - (c + 3), by omega, r, hr, .inl fun i hi => ?_⟩
    have := (k (3 - i) (by omega)).2
    rwa [show w - 1 - (c + (3 - i)) = w - 1 - (c + 3) + i by omega] at this
  · exact ⟨w - 1 - c, by omega, r, hr, .inr (.inl fun i hi => (has_flip.1 (h4 i hi)).2)⟩
  · have k := fun i hi => has_flip.1 (h4 i hi)
    have := (k 3 (by omega)).1
    refine ⟨w - 1 - (c + 3), by omega, r, hr, .inr (.inr (.inr fun i hi => ?_))⟩
    have := (k (3 - i) (by omega)).2
    rwa [show w - 1 - (c + (3 - i)) = w - 1 - (c + 3) + i by omega,
      show r + (3 - i) = r + 3 - i by omega] at this
  · have k := fun i hi => has_flip.1 (h4 i hi)
    have := (k 3 (by omega)).1
    refine ⟨w - 1 - (c + 3), by omega, r, hr, .inr (.inr (.inl fun i hi => ?_))⟩
    have := (k (3 - i) (by omega)).2
    rwa [show w - 1 - (c + (3 - i)) = w - 1 - (c + 3) + i by omega,
      show r + 3 - (3 - i) = r + i by omega] at this

theorem four_flip {w h : Nat} {b : Board} {p : Player} (hb : Fits w h b) :
    (flip w b).Four w h p ↔ b.Four w h p :=
  ⟨Board.Four.flip, fun h4 => Board.Four.flip (by rwa [flip_flip hb])⟩

theorem forces_flip {w h : Nat} {p : Player} : ∀ (n : Nat) (q : Player) (b : Board), Fits w h b →
    (Forces w h p n q (flip w b) ↔ Forces w h p n q b) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ => Iff.rfl
  | succ n ih =>
    intro q b hb
    have key : ∀ c, c < w → b.Legal w h (w - 1 - c) →
        ((((flip w b).drop q c).Four w h q ↔ (b.drop q (w - 1 - c)).Four w h q) ∧
        (Forces w h p n q.other ((flip w b).drop q c) ↔
          Forces w h p n q.other (b.drop q (w - 1 - c)))) := by
      intro c hc hl
      rw [drop_flip hc, four_flip (hb.drop hl), ih _ _ (hb.drop hl)]
      exact ⟨Iff.rfl, Iff.rfl⟩
    rw [Forces, Forces]
    split
    · constructor
      · rintro ⟨c, hc, hw⟩
        have hl := (legal_flip hc.1).1 hc
        obtain ⟨k₁, k₂⟩ := key c hc.1 hl
        exact ⟨w - 1 - c, hl, by rwa [k₁, k₂] at hw⟩
      · rintro ⟨c, hc, hw⟩
        have hcw := hc.1
        have e : w - 1 - (w - 1 - c) = c := by omega
        have hl : b.Legal w h (w - 1 - (w - 1 - c)) := by rwa [e]
        obtain ⟨k₁, k₂⟩ := key (w - 1 - c) (by omega) hl
        rw [e] at k₁ k₂
        exact ⟨w - 1 - c, (legal_flip (by omega)).2 hl, by rwa [k₁, k₂]⟩
    · constructor
      · intro H c hc
        have hcw := hc.1
        have e : w - 1 - (w - 1 - c) = c := by omega
        have hl : b.Legal w h (w - 1 - (w - 1 - c)) := by rwa [e]
        obtain ⟨k₁, k₂⟩ := key (w - 1 - c) (by omega) hl
        rw [e] at k₁ k₂
        have := H (w - 1 - c) ((legal_flip (by omega)).2 hl)
        rwa [k₁, k₂] at this
      · intro H c hc
        have hl := (legal_flip hc.1).1 hc
        obtain ⟨k₁, k₂⟩ := key c hc.1 hl
        rw [k₁, k₂]
        exact H _ hl

theorem empties_congr {h w : Nat} {b b' : Board} (hb : ∀ c, c < w → b c = b' c) :
    empties h b w = empties h b' w := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [empties, ih fun c hc => hb c (by omega), hb w (by omega)]

theorem empties_succ_left {h w : Nat} {b : Board} :
    empties h b (w + 1) = empties h (fun c => b (c + 1)) w + (h - (b 0).length) := by
  induction w with
  | zero => simp [empties]
  | succ w ih => rw [empties, ih]; simp only [empties]; omega

theorem empties_flip {h : Nat} : ∀ (w : Nat) (b : Board), empties h (flip w b) w = empties h b w := by
  intro w
  induction w with
  | zero => exact fun _ => rfl
  | succ w ih =>
    intro b
    rw [empties_succ_left (b := b), empties, ← ih fun c => b (c + 1), flip_lt _ (by omega : w < w + 1),
      show w + 1 - 1 - w = 0 by omega]
    congr 1
    refine empties_congr fun c hc => ?_
    rw [flip_lt _ (by omega), flip_lt _ hc, show w + 1 - 1 - c = w - 1 - c + 1 by omega]

theorem holds_flip {w h : Nat} {win : Bool} {p : Player} {b : Board} (hb : Fits w h b) :
    Holds w h win p (flip w b) ↔ Holds w h win p b := by
  unfold Holds
  rw [empties_flip, forces_flip _ _ _ hb, forces_flip _ _ _ hb]

theorem testBit_mirrorOnto {h : Nat} : ∀ (w x y c r : Nat), r ≤ h →
    (mirrorOnto h w x y).testBit (bit h c r) =
      if c < w then x.testBit (bit h (w - 1 - c) r) else y.testBit (bit h (c - w) r) := by
  intro w
  induction w with
  | zero => intro x y c r _; rfl
  | succ w ih =>
    intro x y c r hr
    have e : mirrorOnto h (w + 1) x y =
      mirrorOnto h w (x >>> (h + 1)) ((y <<< (h + 1)) ||| x % 2 ^ (h + 1)) := rfl
    rw [e, ih _ _ _ _ hr]
    by_cases hc : c < w
    · rw [ite_eq_left hc, ite_eq_left (by omega), Nat.testBit_shiftRight, Nat.add_comm, ← bit_right,
        show w - 1 - c + 1 = w + 1 - 1 - c by omega]
    · rw [ite_eq_right hc, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
      by_cases e : c = w
      · subst e
        have : bit h (c - c) r = r := by simp [bit]
        rw [ite_eq_left (by omega), this, show c + 1 - 1 - c = c - c by omega, this,
          decide_eq_false (by omega : ¬r ≥ h + 1), decide_eq_true (by omega : r < h + 1)]
        simp
      · have : bit h (c - w) r = bit h (c - (w + 1)) r + (h + 1) := by
          rw [← bit_right, show c - (w + 1) + 1 = c - w by omega]
        rw [ite_eq_right (by omega), this, Nat.add_sub_cancel, decide_eq_true (by omega),
          decide_eq_false (by omega)]
        simp

theorem testBit_mirror {h w x c r : Nat} (hr : r ≤ h) :
    (mirror h w x).testBit (bit h c r) = true ↔ c < w ∧ x.testBit (bit h (w - 1 - c) r) = true := by
  rw [mirror, testBit_mirrorOnto _ _ _ _ _ hr]
  by_cases hc : c < w <;> simp [hc]

theorem Shows.flip {w h : Nat} {p : Player} {b : Board} {mine opp next : Nat}
    (hs : Shows w h p b mine opp next) :
    Shows w h p (flip w b) (mirror h w mine) (mirror h w opp) (mirror h w next) where
  fits := fits_flip hs.fits
  mine c r hr := by rw [testBit_mirror hr, hs.mine _ _ hr, has_flip]
  opp c r hr := by rw [testBit_mirror hr, hs.opp _ _ hr, has_flip]
  next c r hr := by
    rw [testBit_mirror hr, hs.next _ _ hr]
    constructor
    · rintro ⟨hc, _, e⟩
      exact ⟨hc, by rw [flip_lt _ hc]; exact e⟩
    · rintro ⟨hc, e⟩
      exact ⟨hc, by omega, by rwa [flip_lt _ hc] at e⟩

/-! ## Tables -/

/-- What was checked for all entries was checked for the one that was found. -/
theorem Table.find_all {f : Nat → Bool} {n key mine opp next : Nat} :
    ∀ {t : Table}, t.find n key mine opp next = true → t.all f = true →
      ∃ x, f x = true ∧ field n x 0 = mine ∧ field n x 1 = opp ∧ field n x 2 = next := by
  intro t
  induction t with
  | entry x =>
    intro hf ha
    simp only [Table.find, both_iff, beq_iff] at hf
    exact ⟨x, ha, hf⟩
  | split l k r ihl ihr =>
    intro hf ha
    have ha : l.all f = true ∧ r.all f = true := both_iff.1 ha
    have hf : (Bool.rec (r.find n key mine opp next) (l.find n key mine opp next) (Nat.ble key k) : Bool)
      = true := hf
    cases hk : Nat.ble key k
    · rw [hk] at hf; exact ihr hf ha.2
    · rw [hk] at hf; exact ihl hf ha.1

theorem columns_iff {f : Nat → Bool} {w : Nat} : columns f w = true ↔ ∀ c, c < w → f c = true := by
  induction w with
  | zero => exact ⟨fun _ c hc => absurd hc (Nat.not_lt_zero c), fun _ => rfl⟩
  | succ w ih =>
    show both (columns f w) (f w) = true ↔ _
    rw [both_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ c hc
      rcases Nat.lt_or_ge c w with h | h
      · exact h1 c h
      · rwa [show c = w by omega]
    · exact fun H => ⟨fun c hc => H c (by omega), H w (by omega)⟩

/-- A good reply is a move after which `p` has won, or still reaches the goal. -/
theorem reply_holds {w h : Nat} {win : Bool} {p : Player} {t : Table} {b : Board}
    {mine opp next q : Nat} (hs : Shows w h p b mine opp next) (h4 : ¬b.Four w h p.other)
    (ht : ∀ (b' : Board) (k m o n : Nat), empties h b' w < empties h b w → t.find (w * (h + 1)) k m o n = true →
      Shows w h p b' m o n → ¬b'.Four w h p.other → Holds w h win p b')
    (hr : replyOK w h win t mine opp next q = true) :
    ∃ d, b.Legal w h d ∧ ((b.drop p d).Four w h p ∨ Holds w h win p (b.drop p d)) := by
  let m := landing h next (q % 32)
  -- all kinds of replies need a column that isn't full
  have go : m ≠ 0 → (¬(b.drop p (q % 32)).Four w h p → b.Legal w h (q % 32) →
      Shows w h p (b.drop p (q % 32)) (mine ||| m) opp (after next m) →
      ¬(b.drop p (q % 32)).Four w h p.other →
      empties h (b.drop p (q % 32)) w < empties h b w → Holds w h win p (b.drop p (q % 32))) →
      ∃ d, b.Legal w h d ∧ ((b.drop p d).Four w h p ∨ Holds w h win p (b.drop p d)) := by
    intro hm H
    have hl := (landing_ne_zero hs).1 hm
    refine ⟨_, hl, ?_⟩
    by_cases k4 : (b.drop p (q % 32)).Four w h p
    · exact .inl k4
    · have hs' := hs.mine_moves hl
      refine .inr (H k4 hl hs' (fun k => h4 (hs.four_opp.1 (hs'.four_opp.2 k))) ?_)
      have := empties_drop (p := p) hl
      omega
  unfold replyOK at hr
  generalize Nat.mod (Nat.div q 32) 8 = kind at hr
  match kind with
  | 0 =>
    obtain ⟨hm, hf⟩ := both_iff.1 hr
    exact go (some?_iff.1 hm) fun _ _ hs' k he => ht _ _ _ _ _ he hf hs' k
  | 1 =>
    obtain ⟨hm, hf⟩ := both_iff.1 hr
    refine go (some?_iff.1 hm) fun _ _ hs' k he => (holds_flip hs'.fits).1 ?_
    exact ht _ _ _ _ _ (by rwa [empties_flip]) hf hs'.flip (fun k' => k k'.flip)
  | 2 =>
    obtain ⟨hm, hr⟩ := both_iff.1 hr
    exact go (some?_iff.1 hm) fun k4 _ hs' _ _ => plan_holds hs' hr k4
  | kind + 3 =>
    obtain ⟨hm, hr⟩ := both_iff.1 hr
    obtain ⟨hw, hd⟩ := both_iff.1 hr
    rw [Bool.not_eq_true'] at hw
    subst hw
    exact go (some?_iff.1 hm) fun _ _ hs' _ _ => safe_pairs_holds hs' hd

/-- **The checker is right:** if it accepts a table, then `p` reaches the goal from every position in
the table. -/
theorem table_holds {w h k : Nat} {win : Bool} {p : Player} {t : Table}
    (ht : t.all (t.good w h win k) = true) : ∀ (n : Nat) (b : Board) (key mine opp next : Nat), empties h b w = n →
      t.find (w * (h + 1)) key mine opp next = true → Shows w h p b mine opp next → ¬b.Four w h p.other →
      Holds w h win p b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b k mine opp next hn hf hs h4
    obtain ⟨x, he, rfl, rfl, rfl⟩ := Table.find_all hf ht
    simp only [Table.good, entryOK, both_iff, beq_iff, columns_iff,
      show Nat.mul w (Nat.add h 1) = w * (h + 1) from rfl] at he
    obtain ⟨hquiet, hroom, hcols⟩ := he
    apply Holds.step
    · intro hwin
      subst hwin
      simp only [pick_iff, some?_iff, true_and, Bool.true_eq_false, false_and, or_false] at hroom
      obtain ⟨i, hi⟩ := ne_zero_iff.1 hroom
      obtain ⟨c, r, hr, rfl⟩ := exists_bit h i
      rw [land_eq, Nat.testBit_and, Bool.and_eq_true, hs.next c r hr,
        testBit_rows (by omega) hr] at hi
      obtain ⟨⟨hc, rfl⟩, _, hlt⟩ := hi
      exact ⟨c, hc, hlt⟩
    · intro c hc
      have hs' := hs.opp_moves hc
      have hquiet : ¬(b.drop p.other c).Four w h p.other := by
        intro k4
        have h0 : four h (field (w * (h + 1)) x 1) = false := by
          rw [← Bool.not_eq_true, hs.four_opp]; exact h4
        have := winning_of_four (i := bit h c (b c).length) (by have := hc.2; omega) h0
          (hs'.four_opp.2 k4) (fun j hj => by
            rw [lor_eq, Nat.testBit_or, Bool.or_eq_true, testBit_landing' hs hc] at hj
            exact hj.symm)
        have hr := hs.fits.height c
        refine ne_zero_iff.2 ⟨bit h c (b c).length, ?_⟩ hquiet
        rw [land_eq, land_eq, Nat.testBit_and, Nat.testBit_and, this,
          (testBit_rows (by omega) hr).2 hc, (hs.next c _ hr).2 ⟨hc.1, rfl⟩]
        rfl
      refine ⟨hquiet, .inr ?_⟩
      have hcol := hcols c hc.1
      have hm := (landing_ne_zero hs).2 hc
      simp only [pick_iff, beq_iff, hm, false_and, false_or] at hcol
      rcases hcol.2 with ⟨hwin, _⟩ | ⟨_, hreply⟩
      · -- `p` wins at once
        obtain ⟨i, hi⟩ := ne_zero_iff.1 (some?_iff.1 hwin)
        obtain ⟨d, r, hr, rfl⟩ := exists_bit h i
        rw [land_eq, land_eq, Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
          hs'.next d r hr, testBit_rows (by omega) hr] at hi
        obtain ⟨⟨hw, _, hlt⟩, hd, rfl⟩ := hi
        have hl : (b.drop p.other c).Legal w h d := ⟨hd, hlt⟩
        refine ⟨d, hl, .inl ?_⟩
        refine four_of_disc (hs'.fits.drop hl) (fun c' r hr hi => ?_) hr hw
          (has_drop.2 (.inr ⟨rfl, rfl, rfl⟩))
        exact has_drop.2 (.inl ((hs'.mine c' r hr).1 hi))
      · refine reply_holds hs' hquiet (fun b' k m o n he hf hs'' k4 => ?_) hreply
        refine ih _ ?_ b' k m o n rfl hf hs'' k4
        have := empties_drop (p := p.other) hc
        omega

/-! ## The start of the game -/

theorem not_four_empty {w h : Nat} {p : Player} : ¬Board.empty.Four w h p := by
  rintro ⟨c, _, r, _, h4 | h4 | h4 | h4⟩ <;>
    simpa [Board.Has, Board.empty] using h4 0 (by omega)

/-- What an accepted table says about the first player. -/
theorem first_holds {w h c k : Nat} {win : Bool} {t : Table} (hf : t.first w h c = true)
    (ht : t.all (t.good w h win k) = true) :
    Board.empty.Legal w h c ∧ Holds w h win .first (Board.empty.drop .first c) := by
  simp only [Table.first, both_iff, some?_iff] at hf
  obtain ⟨hm, hf⟩ := hf
  have hs := shows_empty w h .first
  have hl := (landing_ne_zero hs).1 hm
  have hs' := hs.mine_moves hl
  rw [lor_eq, Nat.zero_or] at hs'
  exact ⟨hl, table_holds ht _ _ _ _ _ _ rfl hf hs' fun k =>
    not_four_empty (hs.four_opp.1 (hs'.four_opp.2 k))⟩

/-- What an accepted table says about the second player. -/
theorem second_holds {w h k : Nat} {win : Bool} {t : Table} (hf : t.second w h = true)
    (ht : t.all (t.good w h win k) = true) : Holds w h win .second Board.empty :=
  table_holds ht _ _ _ _ _ _ rfl hf (shows_empty w h .second) not_four_empty

theorem firstWins_of_table {w h c k : Nat} {t : Table} (hf : t.first w h c = true)
    (ht : t.all (t.good w h true k) = true) : FirstWins w h := by
  obtain ⟨hl, hh⟩ := first_holds hf ht
  rw [firstWins_iff, ← empties_empty h w, ← empties_drop (p := .first) hl, Forces, ite_eq_left rfl]
  exact ⟨c, hl, .inr hh⟩

theorem not_secondWins_of_table {w h c k : Nat} {t : Table} (hf : t.first w h c = true)
    (ht : t.all (t.good w h false k) = true) : ¬SecondWins w h := by
  obtain ⟨hl, hh⟩ := first_holds hf ht
  rw [secondWins_iff, ← empties_empty h w, ← empties_drop (p := .first) hl, Forces,
    ite_eq_right (by simp)]
  exact fun H => hh (H c hl).2

theorem secondWins_of_table {w h k : Nat} {t : Table} (hf : t.second w h = true)
    (ht : t.all (t.good w h true k) = true) : SecondWins w h := by
  have hh := second_holds hf ht
  rw [secondWins_iff, ← empties_empty h w]
  exact hh

theorem not_firstWins_of_table {w h k : Nat} {t : Table} (hf : t.second w h = true)
    (ht : t.all (t.good w h false k) = true) : ¬FirstWins w h := by
  have hh := second_holds hf ht
  rw [firstWins_iff, ← empties_empty h w]
  exact hh

/-- Two tables, one for each player, prove a draw. -/
theorem draw_of_tables {w h c k k' : Nat} {t₁ t₂ : Table} (h₁ : t₁.first w h c = true)
    (ht₁ : t₁.all (t₁.good w h false k) = true) (h₂ : t₂.second w h = true)
    (ht₂ : t₂.all (t₂.good w h false k') = true) : Draw w h :=
  draw_iff.2 ⟨not_firstWins_of_table h₂ ht₂, not_secondWins_of_table h₁ ht₁⟩

end Connect4
