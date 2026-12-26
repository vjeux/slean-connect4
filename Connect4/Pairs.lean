import Connect4.Plan

/-!
# What a check of a plan says

`Connect4/Checker.lean` computes with numbers. Here is what its pieces mean on the board: the cells that the opponent
gets when every disc is answered on top (`lowers`, `lows`), and the pairs of columns (`withPairs`, `blocked`).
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
    (hP : ∀ c r, go.testBit (bit h c r) = true → P c r → P c (r + 2)) :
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
      exact hP _ _ hg (hx _ _ hr'' hi)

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

/-- `every` checks each bit. -/
theorem every_sound {f : Nat → Bool} : ∀ (n s : Nat), every f n s = true → ∀ i, s.testBit i = true → f i = true := by
  intro n
  induction n with
  | zero =>
    intro s hs i hi
    rw [show s = 0 from beq_iff.1 hs] at hi
    simp at hi
  | succ n ih =>
    intro s hs i hi
    have e : every f (n + 1) s = pick (Nat.beq s 0) true
      (both (f (Nat.log2 s)) (every f n (s ^^^ 2 ^ Nat.log2 s))) := rfl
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
theorem line_not_blocked {w h : Nat} {p : Player} {b b' : Board} {mine opp next theirs n q : Nat}
    {rest : Nat → Nat → Bool} (hs : Shows w h p b mine opp next) (hf : Fits w h b')
    (hq : ∀ x, x ∈ pairList n q → b.Legal w h x.1 ∧ b.Legal w h x.2)
    (hvert : ∀ i, (∀ k, k < 4 → theirs.testBit (i + k) = true ∧
      ∃ c r, r ≤ h ∧ i + k = bit h c r ∧ b'.Has p.other c r) → False)
    (hb₁ : blocked h next (h + 1) (rest (h + 1)) n q (linesIn (h + 1) theirs) = true)
    (hb₂ : blocked h next (h + 2) (rest (h + 2)) n q (linesIn (h + 2) theirs) = true)
    (hb₃ : blocked h next h (rest h) n q (linesIn h theirs) = true)
    (hin : ∀ c r, b'.Has p.other c r → theirs.testBit (bit h c r) = true)
    (hone : ∀ c d, InPair (pairList n q) c d → b'.Has p.other c (b c).length →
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
  have hbl : ∀ s, blocked h next d (rest d) n q s = true → s.testBit i = true →
      ∃ s, rest d s = true ∧ s.testBit i = true := by
    intro s hb hi
    refine (blocked_sound hs n q s hq hb i hi).resolve_left ?_
    rintro ⟨x, hx, ⟨k, hk, e⟩, ⟨k', hk', e'⟩⟩
    have has : ∀ k c, k < 4 → i + k * d = bit h c (b c).length → b'.Has p.other c (b c).length := by
      intro k c hk e
      obtain ⟨c', r, hr, e', hh⟩ := hall k hk
      obtain ⟨rfl, rfl⟩ := (bit_inj (hs.fits.height c) hr).1 (e.symm.trans e')
      exact hh
    exact hone x.1 x.2 (.inl hx) (has k _ hk e) (has k' _ hk' e')
  rcases hd with rfl | rfl | rfl | rfl
  · refine (hvert i fun k hk => ?_).elim
    obtain ⟨c, r, hr, e, hh⟩ := hall k hk
    rw [Nat.mul_one] at e
    exact ⟨by rw [e]; exact hin c r hh, c, r, hr, e, hh⟩
  · obtain ⟨s, h5, h6⟩ := hbl _ hb₁ hi; exact ⟨_, i, s, h5, h6, hall⟩
  · obtain ⟨s, h5, h6⟩ := hbl _ hb₂ hi; exact ⟨_, i, s, h5, h6, hall⟩
  · obtain ⟨s, h5, h6⟩ := hbl _ hb₃ hi; exact ⟨_, i, s, h5, h6, hall⟩

/-- If there's no line of four in a column of `x`, it's no line on the board. -/
theorem no_vertical {theirs : Nat} {P : Nat → Prop} (hx : hit 1 theirs = false) (i : Nat)
    (hh : ∀ k, k < 4 → theirs.testBit (i + k) = true ∧ P k) : False :=
  hit_eq_false hx i ⟨(hh 0 (by omega)).1, (hh 1 (by omega)).1, (hh 2 (by omega)).1, (hh 3 (by omega)).1⟩

/-- Where the next disc lands, after the pairs. -/
theorem after_pairs {w h : Nat} {p : Player} {b : Board} {mine opp next cells : Nat} {l : List (Nat × Nat)}
    (hs : Shows w h p b mine opp next) (hlegal : ∀ x, x ∈ l → b.Legal w h x.1 ∧ b.Legal w h x.2)
    (hcells : ∀ c r, r ≤ h → (cells.testBit (bit h c r) = true ↔ c ∈ cols l ∧ r = (b c).length)) :
    ∀ c r, r ≤ h → ((after next cells).testBit (bit h c r) = true ↔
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

/-- What `low` is: the cells the opponent gets, apart from those in the columns `X`. `start` has the first ones. -/
structure Lows (w h : Nat) (b : Board) (X : Nat → Prop) (cs : List Nat) (mine start low : Nat) : Prop where
  room : ∀ c r, r ≤ h → low.testBit (bit h c r) = true → c < w ∧ r + 1 < h
  apart : ∀ c r, r + 1 ≤ h → low.testBit (bit h c r) = true → ¬low.testBit (bit h c (r + 1)) = true
  goes_on : ∀ c r, r + 2 < h → low.testBit (bit h c r) = true →
    (winning h mine).testBit (bit h c (r + 1)) = true ∨ low.testBit (bit h c (r + 2)) = true
  start_low : Sub start low
  above : ∀ c r, r ≤ h → low.testBit (bit h c r) = true →
    (if c ∈ cs then (b c).length + 1 else (b c).length) ≤ r
  out : ∀ c r, r ≤ h → low.testBit (bit h c r) = true → ¬X c

theorem lows {w h : Nat} {b : Board} {X : Nat → Prop} {cs : List Nat} {mine start low : Nat}
    (hlow : lowers (rows h (h - 2) w ^^^ (rows h (h - 2) w &&& (winning h mine >>> 1))) ((h - 1) / 2) start = low)
    (htop : low ||| rows h (h - 1) w = rows h (h - 1) w) (hapart : low &&& (low <<< 1) = 0)
    (start_iff : ∀ c r, r ≤ h → (start.testBit (bit h c r) = true ↔
      ((c < w ∧ r = if c ∈ cs then (b c).length + 1 else (b c).length) ∧ r < h) ∧ ¬X c)) :
    Lows w h b X cs mine start low := by
  generalize hgo : rows h (h - 2) w ^^^ (rows h (h - 2) w &&& (winning h mine >>> 1)) = go at hlow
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
      (if c ∈ cs then (b c).length + 1 else (b c).length) ≤ r := by
    intro c r hr hi
    rw [← hlow] at hi
    refine lowers_ind (P := fun c r => (if c ∈ cs then (b c).length + 1 else (b c).length) ≤ r)
      (fun c r hr hg => ((go_iff c r hr).1 hg).1.2) (fun c r _ => by omega) _ _ ?_ c r hr hi
    intro c r hr hi
    have := ((start_iff c r hr).1 hi).1.1.2
    omega
  exact ⟨room, apart, goes_on, start_low, above, fun c r hr hi => by
    rw [← hlow] at hi
    exact lowers_ind (P := fun c _ => ¬X c) (fun c r hr hg => ((go_iff c r hr).1 hg).1.2) (fun _ _ _ k => k) _ _
      (fun c r hr hi => ((start_iff c r hr).1 hi).2) c r hr hi⟩

end Connect4
