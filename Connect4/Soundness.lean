import Connect4.Steady

/-!
# The checker is right

If a table passes the checker, then `p` reaches the goal from every position in the table. So a table
with the start of the game in it proves that the first player wins, that the second player wins, or that
one of them can't lose.
-/

namespace Connect4

/-! ## Plans -/

/-- If `plan` says yes, then `p` reaches the goal. -/
theorem plan_holds {w h : Nat} {win : Bool} {p : Player} {b : Board} {mine opp next q : Nat}
    (hs : Shows w h p b mine opp next) (hp : plan w h win mine opp next q = true)
    (h4 : ¬b.Four w h p) : Holds w h win p b := by
  -- unfold the checker
  obtain ⟨cells, hp, hlegal, hnd, _, hcells⟩ := withPairs_sound hs (w + 1) q 0 [] (by simp) hp
  generalize hl : pairList (w + 1) q = l at hlegal hnd hcells
  simp only [List.not_mem_nil, false_or] at hcells
  generalize hstart : after next cells &&& rows h h w = start
  generalize hlow : lowers (rows h (h - 2) w ^^^ (rows h (h - 2) w &&& (winning h mine >>> 1))) ((h - 1) / 2) start = low
  generalize ht : (opp ||| cells) ||| low = theirs
  generalize ho : mine ||| (low <<< 1) = ours
  have hp : low ||| rows h (h - 1) w = rows h (h - 1) w ∧ low &&& (low <<< 1) = 0 ∧ hit 1 theirs = false ∧
      blocked h next (h + 1) (every (late h mine low (h + 1)) 64) (w + 1) q (linesIn (h + 1) theirs) = true ∧
      blocked h next (h + 2) (every (late h mine low (h + 2)) 64) (w + 1) q (linesIn (h + 2) theirs) = true ∧
      blocked h next h (every (late h mine low h) 64) (w + 1) q (linesIn h theirs) = true ∧
      pick win (pick (four h ours) true (both (some? q) (both (four h (ours ||| landing h next (q % 32)))
        (four h (ours ||| landing h next (q / 32 % 32)))))) true = true := by
    subst hstart hlow ht ho
    simp only [both_iff, beq_iff, Bool.not_eq_true'] at hp
    exact hp
  obtain ⟨htop, hapart, hvert, hb₁, hb₂, hb₃, hline⟩ := hp
  have start_iff : ∀ c r, r ≤ h → (start.testBit (bit h c r) = true ↔
      ((c < w ∧ r = if c ∈ cols l then (b c).length + 1 else (b c).length) ∧ r < h) ∧ ¬False) := by
    intro c r hr
    rw [← hstart, Nat.testBit_and, Bool.and_eq_true, testBit_rows (by omega) hr, after_pairs hs hlegal hcells c r hr]
    simp only [not_false_eq_true, and_true]
    omega
  obtain ⟨room, apart, goes_on, start_low, above, _⟩ := lows (X := fun _ => False) hlow htop hapart start_iff
  have hcol : ∀ {c d}, InPair l c d → c ∈ cols l ∧ b.Legal w h c := fun hh =>
    ⟨mem_cols hh, hh.elim (fun k => (hlegal _ k).1) fun k => (hlegal _ k).2⟩
  have their_cell : ∀ {c d}, InPair l c d → theirs.testBit (bit h c (b c).length) = true := by
    intro c d hh
    rw [← ht, Nat.testBit_or, Nat.testBit_or,
      (hcells c _ (hs.fits.height c)).2 ⟨(hcol hh).1, rfl⟩]
    simp
  have hplan : Plan w h win p b (InPair l) (fun _ => False) (fun _ => True) (fun _ => True) mine low theirs := by
    refine { out := fun _ _ _ _ k => k, pair_out := fun _ k => k, symm := InPair.symm, unique := pair_unique hnd, irrefl := pair_irrefl hnd,
             legal := fun hh => (hcol hh).2, room := room, apart := apart, goes_on := goes_on,
             first := fun {c d} hh hi => ?_, second := fun {c d} hh hlt => ?_, mem := fun i hi => ?_,
             cell := their_cell, safe := fun b' hf hin hone hm hab hp4 _ h4 => ?_,
             line := fun hwin b' hf _ hm hab hone => ?_ }
    · have := above c _ (hs.fits.height c) hi
      rw [ite_eq_left (hcol hh).1] at this
      omega
    · refine start_low _ ((start_iff c _ (by omega)).2 ⟨⟨⟨(hcol hh).2.1, ?_⟩, hlt⟩, id⟩)
      rw [ite_eq_left (hcol hh).1]
    · rw [← ht, Nat.testBit_or, hi, Bool.or_true]
    · -- a line that `late` says yes to: `p` would have one by now
      obtain ⟨d, i, s, hr, hi, hall⟩ := line_not_blocked (rest := fun d => every (late h mine low d) 64) hs hf
        (by rw [hl]; exact hlegal) (fun i hh => no_vertical hvert i hh) hb₁ hb₂ hb₃ hin (by rw [hl]; exact hone) h4
      have hlate := every_sound _ _ hr i hi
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
  refine Running.holds (S := fun _ => True) hplan (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ k => k.elim) _ b rfl
    ⟨hs.fits, fun c r hr hm => (hs.mine c r hr).1 hm, fun c r hh => ?_,
    fun c r hr hi => .inr ?_, fun c d _ => .inl ⟨rfl, rfl⟩, fun c _ hc => ?_⟩ trivial h4
  · rw [← ht, Nat.testBit_or, Nat.testBit_or,
      (hs.opp c r (by have := hs.fits.has hh; omega)).2 hh]
    simp
  · have := above c r hr hi
    split at this <;> omega
  · by_cases k : c ∈ cols l
    · obtain ⟨d, hd⟩ := inPair_of_mem_cols k
      exact .inr ⟨d, hd, rfl⟩
    · refine .inl (start_low _ ((start_iff c _ (hs.fits.height c)).2 ⟨⟨⟨hc.1, ?_⟩, hc.2⟩, id⟩))
      rw [ite_eq_right k]

/-- If `switches` says yes, then `p` reaches the goal. -/
theorem switches_holds {w h : Nat} {win : Bool} {p : Player} {b : Board} {mine opp next q : Nat}
    (hs : Shows w h p b mine opp next) (hp : switches w h win mine opp next q = true)
    (h4 : ¬b.Four w h p) : Holds w h win p b := by
  -- unfold the checker
  obtain ⟨hq0, hp⟩ := both_iff.1 hp
  have hq0 : ¬q = 0 := some?_iff.1 hq0
  obtain ⟨cells, hp, hlegal, hnd, _, hcells⟩ := withPairs_sound hs (w + 1) q 0 [] (by simp) hp
  have el : pairList (w + 1) q = (q % 32, q / 32 % 32) :: pairList w (q / 1024) := ite_eq_right hq0
  rw [el] at hlegal hnd hcells
  simp only [List.not_mem_nil, false_or] at hcells
  simp only [both_iff, beq_iff, some?_iff, Bool.not_eq_true'] at hp
  change landing h next (q % 32) &&& firsts h next (q % 32) ≠ 0 ∧ _ at hp
  rw [show q.mod 32 = q % 32 from rfl, show (q.div 32).mod 32 = q / 32 % 32 from rfl,
    show q.div 1024 = q / 1024 from rfl] at hp
  generalize q % 32 = i at *
  generalize q / 32 % 32 = j at *
  generalize hl : pairList w (q / 1024) = l at *
  have hli : b.Legal w h i := (hlegal _ (.head _)).1
  have hlj : b.Legal w h j := (hlegal _ (.head _)).2
  have hlegal' : ∀ x, x ∈ l → b.Legal w h x.1 ∧ b.Legal w h x.2 := fun x hx => hlegal x (.tail _ hx)
  have ec : cols ((i, j) :: l) = i :: j :: cols l := rfl
  have hnd' := hnd
  rw [ec, List.nodup_cons, List.nodup_cons, List.mem_cons] at hnd'
  obtain ⟨hil, hjl, hndl⟩ := hnd'
  have hij : i ≠ j := fun e => hil (.inl e)
  have hX : ∀ {c}, c ∈ cols l → ¬(c = i ∨ c = j) := by
    rintro c hc (rfl | rfl)
    · exact hil (.inr hc)
    · exact hjl hc
  have mem_iff : ∀ {c}, ¬(c = i ∨ c = j) → (c ∈ cols ((i, j) :: l) ↔ c ∈ cols l) := by
    intro c hc
    rw [ec, List.mem_cons, List.mem_cons]
    constructor
    · rintro (e | e | e)
      · exact (hc (.inl e)).elim
      · exact (hc (.inr e)).elim
      · exact e
    · exact fun e => .inr (.inr e)
  generalize hfi : firsts h next i = fi
  generalize hsi : seconds h next i = si
  generalize hfj : firsts h next j = fj
  generalize hsj : seconds h next j = sj
  generalize hstart : ((after next cells &&& rows h h w) ^^^ ((after next cells &&& rows h h w) &&&
    (column h h i ||| column h h j))) = start
  generalize hlow : lowers (rows h (h - 2) w ^^^ (rows h (h - 2) w &&& (winning h mine >>> 1))) ((h - 1) / 2) start = low
  generalize ht : ((opp ||| cells) ||| low) ||| (fi ||| fj) = theirs
  generalize ha : theirs ||| (si ||| sj) = all
  generalize ho : mine ||| (low <<< 1) = ours
  have hp : landing h next i &&& fi ≠ 0 ∧ landing h next j &&& fj ≠ 0 ∧
      low ||| rows h (h - 1) w = rows h (h - 1) w ∧ low &&& (low <<< 1) = 0 ∧ hit 1 theirs = false ∧
      blocked h next (h + 1) (every (lateSwitch h mine low fi si fj sj (h + 1)) 64) w (q / 1024)
        (linesIn (h + 1) all) = true ∧
      blocked h next (h + 2) (every (lateSwitch h mine low fi si fj sj (h + 2)) 64) w (q / 1024)
        (linesIn (h + 2) all) = true ∧
      blocked h next h (every (lateSwitch h mine low fi si fj sj h) 64) w (q / 1024) (linesIn h all) = true ∧
      pick win (pick (four h ours) true (both (lineAnyway h ours fi si sj) (lineAnyway h ours fj sj si))) true = true := by
    subst hfi hsi hfj hsj hstart hlow ht ha ho
    exact hp
  obtain ⟨hoi, hoj, htop, hapart, hvert, hb₁, hb₂, hb₃, hline⟩ := hp
  have start_iff : ∀ c r, r ≤ h → (start.testBit (bit h c r) = true ↔
      ((c < w ∧ r = if c ∈ cols l then (b c).length + 1 else (b c).length) ∧ r < h) ∧ ¬(c = i ∨ c = j)) := by
    intro c r hr
    have e : (column h h i ||| column h h j).testBit (bit h c r) = true ↔ (c = i ∨ c = j) ∧ r < h := by
      rw [Nat.testBit_or, Bool.or_eq_true, testBit_column (by omega) hr, testBit_column (by omega) hr]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨.inl h1, h2⟩
        · exact ⟨.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact .inl ⟨h1, h2⟩
        · exact .inr ⟨h1, h2⟩
    rw [← hstart, testBit_diff, Nat.testBit_and, Bool.and_eq_true, testBit_rows (by omega) hr,
      after_pairs hs hlegal hcells c r hr, e]
    by_cases k : c = i ∨ c = j
    · constructor
      · rintro ⟨⟨_, _, h1⟩, h2⟩; exact (h2 ⟨k, h1⟩).elim
      · exact fun hh => (hh.2 k).elim
    · simp only [mem_iff k]
      constructor
      · rintro ⟨⟨h1, _, h2⟩, _⟩; exact ⟨⟨h1, h2⟩, k⟩
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, h1.1, h2⟩, fun hh => k hh.1⟩
  obtain ⟨room, apart, goes_on, start_low, above, out⟩ := lows (X := fun c => c = i ∨ c = j) hlow htop hapart start_iff
  have hcol : ∀ {c d}, InPair l c d → c ∈ cols l ∧ b.Legal w h c := fun hh =>
    ⟨mem_cols hh, hh.elim (fun k => (hlegal' _ k).1) fun k => (hlegal' _ k).2⟩
  -- what the numbers mean
  have fst : ∀ {c}, (c = i ∨ c = j) → ∀ r, (b c).length ≤ r → r < h → Odd h r → theirs.testBit (bit h c r) = true := by
    intro c hc r h1 h2 h3
    rw [← ht, Nat.testBit_or, Nat.testBit_or (x := fi), ← hfi, ← hfj]
    rcases hc with rfl | rfl
    · rw [(testBit_firsts hs hli (by omega)).2 ⟨rfl, h1, h2, h3⟩]; simp
    · rw [(testBit_firsts hs hlj (by omega)).2 ⟨rfl, h1, h2, h3⟩]; simp
  have snd : ∀ {c}, (c = i ∨ c = j) → ∀ r, (b c).length ≤ r → r < h → ¬Odd h r → all.testBit (bit h c r) = true := by
    intro c hc r h1 h2 h3
    rw [← ha, Nat.testBit_or, Nat.testBit_or (x := si), ← hsi, ← hsj]
    rcases hc with rfl | rfl
    · rw [(testBit_seconds hs hli (by omega)).2 ⟨rfl, h1, h2, h3⟩]; simp
    · rw [(testBit_seconds hs hlj (by omega)).2 ⟨rfl, h1, h2, h3⟩]; simp
  have sub_all : ∀ x, theirs.testBit x = true → all.testBit x = true := fun x hx => by
    rw [← ha, Nat.testBit_or, hx, Bool.true_or]
  have their_cell : ∀ {c d}, InPair l c d → theirs.testBit (bit h c (b c).length) = true := by
    intro c d hh
    have : c ∈ cols ((i, j) :: l) := by rw [ec]; exact .tail _ (.tail _ (hcol hh).1)
    rw [← ht, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, (hcells c _ (hs.fits.height c)).2 ⟨this, rfl⟩]
    simp
  have their_low : ∀ x, low.testBit x = true → theirs.testBit x = true := fun x hx => by
    rw [← ht, Nat.testBit_or, Nat.testBit_or, hx]; simp
  have odd_top : ∀ {c}, b.Legal w h c → landing h next c &&& firsts h next c ≠ 0 → Odd h (b c).length := by
    intro c hc hh
    obtain ⟨x, hx⟩ := ne_zero_iff.1 hh
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_landing' hs hc] at hx
    obtain ⟨rfl, hx⟩ := hx
    exact ((testBit_firsts hs hc (hs.fits.height c)).1 hx).2.2.2
  have oi : Odd h (b i).length := odd_top hli (by rw [hfi]; exact hoi)
  have oj : Odd h (b j).length := odd_top hlj (by rw [hfj]; exact hoj)
  -- the opponent's discs are in `all`
  have in_all : ∀ (b' : Board), Fits w h b' → (∀ c r, ¬(c = i ∨ c = j) → b'.Has p.other c r → theirs.testBit (bit h c r) = true) →
      (∀ c, (c = i ∨ c = j) → ∀ r, r < (b c).length → b'.Has p.other c r → theirs.testBit (bit h c r) = true) →
      ∀ c r, b'.Has p.other c r → all.testBit (bit h c r) = true := by
    intro b' hf h1 h2 c r hh
    have hlt := (hf.has hh).2
    by_cases k : c = i ∨ c = j
    · by_cases k' : r < (b c).length
      · exact sub_all _ (h2 c k r k' hh)
      · by_cases o : Odd h r
        · exact sub_all _ (fst k r (by omega) hlt o)
        · exact snd k r (by omega) hlt o
    · exact sub_all _ (h1 c r k hh)
  have hplan : Plan w h win p b (InPair l) (fun c => c = i ∨ c = j)
      (fun b' => Rules h p b i j b' ∧ Rules h p b j i b')
      (fun b' => Final h p b i j b' ∨ Final h p b j i b') mine low all := by
    refine { out := out, pair_out := fun hh => hX (hcol hh).1,
             symm := InPair.symm, unique := pair_unique hndl, irrefl := pair_irrefl hndl,
             legal := fun hh => (hcol hh).2, room := room, apart := apart, goes_on := goes_on,
             first := fun {c d} hh hi => ?_, second := fun {c d} hh hlt => ?_, mem := fun i hi => sub_all _ (their_low _ hi),
             cell := fun hh => sub_all _ (their_cell hh), safe := fun b' hf hin hone hm hab hp4 hrules h4 => ?_,
             line := fun hwin b' hf hfin hm hab hone => ?_ }
    · have := above c _ (hs.fits.height c) hi
      rw [ite_eq_left (hcol hh).1] at this
      omega
    · refine start_low _ ((start_iff c _ (by omega)).2 ⟨⟨⟨(hcol hh).2.1, ?_⟩, hlt⟩, hX (hcol hh).1⟩)
      rw [ite_eq_left (hcol hh).1]
    · -- a line of the opponent
      -- it isn't in a column
      have hcolumn : ∀ n, (∀ k, k < 4 → all.testBit (n + k) = true ∧
          ∃ c r, r ≤ h ∧ n + k = bit h c r ∧ b'.Has p.other c r) → False := by
        intro n hh
        refine no_vertical (P := fun _ => True) hvert n fun k hk => ⟨?_, trivial⟩
        obtain ⟨_, c, r, hr, e, hh'⟩ := hh k hk
        rw [e]
        have hlt := (hf.has hh').2
        have hin' := hin c r hh'
        rw [← ha, Nat.testBit_or, Bool.or_eq_true] at hin'
        refine hin'.resolve_right fun k' => ?_
        -- the cell is one from after the switch, and the opponent has the one above it or below it, too
        have : (c = i ∨ c = j) ∧ (b c).length ≤ r ∧ ¬Odd h r := by
          rw [Nat.testBit_or, Bool.or_eq_true, ← hsi, ← hsj, testBit_seconds hs hli hr, testBit_seconds hs hlj hr] at k'
          rcases k' with ⟨rfl, h1, _, h3⟩ | ⟨rfl, h1, _, h3⟩
          · exact ⟨.inl rfl, h1, h3⟩
          · exact ⟨.inr rfl, h1, h3⟩
        obtain ⟨hc, h1, h3⟩ := this
        have ap : ∀ r, (b c).length ≤ r → r + 1 < h → b'.Has p.other c r → ¬b'.Has p.other c (r + 1) := by
          rcases hc with rfl | rfl
          · exact hrules.1.apart
          · exact hrules.2.apart
        by_cases hk3 : k + 1 < 4
        · obtain ⟨_, c₁, r₁, hr₁, e₁, hh₁⟩ := hh (k + 1) hk3
          have hlt₁ := (hf.has hh₁).2
          have : bit h c₁ r₁ = bit h c (r + 1) := by rw [bit_up]; omega
          obtain ⟨rfl, rfl⟩ := (bit_inj hr₁ (by omega)).1 this
          exact ap r h1 hlt₁ hh' hh₁
        · obtain ⟨_, c₁, r₁, hr₁, e₁, hh₁⟩ := hh (k - 1) (by omega)
          have hlt₁ := (hf.has hh₁).2
          have : bit h c r = bit h c₁ (r₁ + 1) := by rw [bit_up]; omega
          obtain ⟨rfl, rfl⟩ := (bit_inj hr (by omega)).1 this
          refine ap r₁ ?_ hlt hh₁ hh'
          have o : Odd h (b c).length := by
            rcases hc with rfl | rfl
            · exact oi
            · exact oj
          refine Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h1 fun e => h3 ?_)
          have e : (b c).length = r₁ + 1 := e
          rw [← e]; exact o
      obtain ⟨d, n, s, hr, hi, hall⟩ := line_not_blocked (n := w) (q := q / 1024) (theirs := all)
        (rest := fun d => every (lateSwitch h mine low fi si fj sj d) 64) hs hf (by rw [hl]; exact hlegal')
        hcolumn hb₁ hb₂ hb₃ hin (by rw [hl]; exact hone) h4
      exact lateSwitch_sound hs hli hlj hij hfi hsi hfj hsj room hf hm hab hrules hp4 hall (every_sound _ _ hr n hi)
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
      simp only [pick_iff, both_iff, hwin, true_and, and_true, Bool.true_eq_false, or_false] at hline
      rcases hline with hline | ⟨_, hx, hy⟩
      · exact board_of_four hf hours hline
      · subst hfi hsi hfj hsj
        rcases hfin with hfin | hfin
        · exact lineAnyway_sound hs hli hlj hx hf hours hfin
        · exact lineAnyway_sound hs hlj hli hy hf hours hfin
  have hstate : State h p b i j b := .inl
    ⟨⟨fun r h1 h2 => by omega, Nat.le_refl _, hli.2, oi⟩, ⟨fun r h1 h2 => by omega, Nat.le_refl _, hlj.2, oj⟩⟩
  -- the opponent's old discs in the two columns
  refine Running.holds (S := fun b' => State h p b i j b' ∧
      ∀ c, (c = i ∨ c = j) → ∀ r, r < (b c).length → b'.Has p.other c r → theirs.testBit (bit h c r) = true)
    hplan (fun b' hS full => hS.1.final (full i hli.1) (full j hlj.1)) (fun b' c hS hc => ?_)
    (fun b' c d hS hc hd => ?_) (fun b' c hS hr hc hx => ?_) _ b rfl
    ⟨hs.fits, fun c r hr hm => (hs.mine c r hr).1 hm, fun c r hh => ?_,
    fun c r hr hi => .inr ?_, fun c d _ => .inl ⟨rfl, rfl⟩, fun c hx hc => ?_⟩ ⟨hstate, fun c _ r _ hh => ?_⟩ h4
  · have e1 : (b'.drop p.other c) i = b' i := Board.drop_ne _ _ fun e => hc (.inl e.symm)
    have e2 : (b'.drop p.other c) j = b' j := Board.drop_ne _ _ fun e => hc (.inr e.symm)
    exact ⟨hS.1.rules.1.congr e1 e2, hS.1.rules.2.congr e2 e1⟩
  · have e : ∀ x, (x = i ∨ x = j) → ((b'.drop p.other c).drop p d) x = b' x := fun x hx => by
      have h1 : x ≠ d := fun e => hd (e ▸ hx)
      have h2 : x ≠ c := fun e => hc (e ▸ hx)
      rw [Board.drop_ne _ _ h1, Board.drop_ne _ _ h2]
    refine ⟨hS.1.congr (e i (.inl rfl)) (e j (.inr rfl)), fun x hx r hr hh => hS.2 x hx r hr ?_⟩
    unfold Board.Has at hh ⊢
    rwa [e x hx] at hh
  · obtain ⟨hrules, d, hd, hld, hS'⟩ := hS.1.move hij hlj.1 hli.1 hc hx
    have hle := hS.1.le (hs.fits.height i) (hs.fits.height j)
    have hlen : (b c).length ≤ (b' c).length := by
      rcases hx with rfl | rfl
      · exact hle.1
      · exact hle.2
    refine ⟨?_, hrules, d, hd, hld, .inr ⟨hS', fun x hx' r hr hh => hS.2 x hx' r hr ?_⟩⟩
    · by_cases o : Odd h (b' c).length
      · exact sub_all _ (fst hx _ hlen hc.2 o)
      · exact snd hx _ hlen hc.2 o
    · rcases has_theirs.1 hh with hh | ⟨rfl, rfl⟩
      · exact hh
      · omega
  · rw [← ha, ← ht, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
      (hs.opp c r (by have := hs.fits.has hh; omega)).2 hh]
    simp
  · have := above c r hr hi
    split at this <;> omega
  · by_cases k : c ∈ cols l
    · obtain ⟨d, hd⟩ := inPair_of_mem_cols k
      exact .inr ⟨d, hd, rfl⟩
    · refine .inl (start_low _ ((start_iff c _ (hs.fits.height c)).2 ⟨⟨⟨hc.1, ?_⟩, hc.2⟩, hx⟩))
      rw [ite_eq_right k]
  · rw [← ht, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
      (hs.opp c r (by have := hs.fits.has hh; omega)).2 hh]
    simp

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
  obtain ⟨_, i, s, hr, hi, _⟩ := line_not_blocked (rest := fun _ s => Nat.beq s 0) hs hf hlegal (fun i hh => no_vertical hvert i hh) hb₁ hb₂ hb₃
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
  | 3 =>
    obtain ⟨hm, hr⟩ := both_iff.1 hr
    obtain ⟨hw, hd⟩ := both_iff.1 hr
    rw [Bool.not_eq_true'] at hw
    subst hw
    exact go (some?_iff.1 hm) fun _ _ hs' _ _ => safe_pairs_holds hs' hd
  | 4 =>
    obtain ⟨hm, hr⟩ := both_iff.1 hr
    exact go (some?_iff.1 hm) fun k4 _ hs' _ _ => switches_holds hs' hr k4
  | 5 =>
    obtain ⟨hm, hr⟩ := both_iff.1 hr
    exact go (some?_iff.1 hm) fun k4 _ hs' _ _ => groups_holds hs' hr k4
  | kind + 6 =>
    obtain ⟨hm, hr⟩ := both_iff.1 hr
    exact go (some?_iff.1 hm) fun k4 _ hs' k _ => steady_holds hs' hr k4 k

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
