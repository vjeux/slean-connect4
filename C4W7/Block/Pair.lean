import C4W7.Block.Leaf

/-!
# 中心对 (`C4W7.Block.Pair`)

白在中柱落子，黑在它正上方应一子之后，实盘中柱多了两行。把这两行算进重复块，块就加长两行（`k` 变 `k+1`），
别的列在块上方的部分在模型盘上降两行。换过写法的状态如果在表里，就用表里的结论：

* `H ≥ LOW + 2(k+1)`：用本阶段的表（空格数已经少了两格，归纳得到）；
* `H = LOW + 2k`：这时 `H = CAP + 2(k+1)`，用第一阶段（顶已知、`T = CAP`）的表。

`ColM.lower` 是逐列的引理，`openW_pair` 是整个应手。
-/

namespace C4W7.Block

open C4W7

/-- 一列的降两行（`check12` 的 `loweredCol12`）。 -/
def LowC (R CAP : Nat) (Bc : Nat → Nat) (h f m : Nat) (Bc' : Nat → Nat) (h' f' m' : Nat) : Prop :=
  (f ≠ 1 ∧ h ≤ R + 1 ∧ h' = h ∧ f' = f ∧ m' = m ∧ ∀ r, Bc' r = 1 ↔ Bc r = 1) ∨
  (R + 6 ≤ h ∧ m' = m ∧
    (((m ≠ 0 ∨ Bc R = 1) ∧ Bc (R + 4) = 1 ∧ Bc (R + 5) ≠ 1) ∨ (m = 0 ∧ Bc R ≠ 1 ∧ Bc (R + 4) ≠ 1 ∧ Bc (R + 5) = 1)) ∧
    ((f = 1 ∧ f' = 1 ∧ (h - 2 ≤ CAP → h' = CAP) ∧ (CAP ≤ h - 2 → h' = h - 2) ∧
        ∀ r, Bc' r = 1 ↔ (r < R + 4 ∧ Bc r = 1) ∨ (R + 4 ≤ r ∧ r < h - 2 ∧ Bc (r + 2) = 1) ∨ (h - 2 ≤ r ∧ r < h' ∧ r % 2 = 0)) ∨
     (f ≠ 1 ∧ ((m ≠ 0 ∨ Bc R = 1) → R + 7 ≤ h ∧ Bc (R + 6) = 1) ∧ ((CAP ≤ h ∧ f = 0 ∧ f' = 3) ∨ (¬ (CAP ≤ h ∧ f = 0) ∧ f' = f)) ∧
        ((h' = R + 1 ∧ h = R + 7 ∧ (m ≠ 0 ∨ Bc R = 1) ∧ ∀ r, Bc' r = 1 ↔ r < h' ∧ Bc r = 1) ∨
         (h' = R ∧ h = R + 6 ∧ ¬ (m ≠ 0 ∨ Bc R = 1) ∧ ∀ r, Bc' r = 1 ↔ r < h' ∧ Bc r = 1) ∨
         (h' = h - 2 ∧ (¬ (m ≠ 0 ∨ Bc R = 1) → R + 7 ≤ h) ∧ ((m ≠ 0 ∨ Bc R = 1) → R + 8 ≤ h) ∧
            ∀ r, Bc' r = 1 ↔ (r < R + 4 ∧ Bc r = 1) ∨ (R + 4 ≤ r ∧ r < h - 2 ∧ Bc (r + 2) = 1))))))

/-- 换到块加长两行的写法时，两套参数的关系。 -/
structure LowG (g g' : BCfg) (k k' H : Nat) : Prop where
  ok : g.Ok
  ok' : g'.Ok
  un : g.known = false
  nf : g.free = false
  R : g'.R = g.R
  C : g'.CAP = g.CAP
  blk : g.R + 6 ≤ g.CAP
  hH : HOk g k H
  hH' : HOk g' k' H
  k : k' = k + 1

theorem LowG.num {g g' : BCfg} {k k' H : Nat} (L : LowG g g' k k' H) :
    g.R % 2 = 0 ∧ g.CAP % 2 = 0 ∧ 2 ≤ g.R ∧ g.LOW = g.CAP + 2 ∧ g.CAP + 2 + 2 * k ≤ H ∧
      ((g'.known = true ∧ g'.T = g.CAP ∧ H = g.CAP + 2 * k') ∨ (g'.known = false ∧ g.CAP + 2 + 2 * k' ≤ H)) := by
  have h1 := L.ok.R2; have h2 := L.ok.C2; have h3 := L.ok.Rpos
  have h4 := L.ok.un L.un
  have h5 := L.hH.un L.un
  have h6 := L.C
  refine ⟨h1, h2, h3, h4.1, by omega, ?_⟩
  cases hk : g'.known
  · have a := L.ok'.un hk; have b := L.hH'.un hk
    exact Or.inr ⟨rfl, by omega⟩
  · have a := L.ok'.kn hk; have b := L.hH'.kn hk
    exact Or.inl ⟨rfl, by omega, by omega⟩

variable {g g' : BCfg} {k k' H : Nat} {Bc Bc' : Nat → Nat} {h f m h' f' m' : Nat} {col : List Player} {e fr G0 : Nat}

/-- 停在块口以下（或刚到块里）的列：写法不变。 -/
theorem ColM.lower1 (L : LowG g g' k k' H) (M : ColM g k H Bc h f m col e fr G0) (hf1 : f ≠ 1) (hh : h ≤ g.R + 1)
    (hB : ∀ r, Bc' r = 1 ↔ Bc r = 1) : ColMatch g' k' H Bc' h f m col := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.num
  have eR := L.R
  have eC := L.C
  have ek := L.k
  have hblk := L.blk
  have hs := shape_num M.shape
  have hlo := M.lo
  have hnf := M.nf L.nf
  refine ⟨e, 5 + 2 * k', G0, ⟨?_, ?_, ?_, ?_, ?_, hlo, M.hi, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hs' := M.shape
    unfold Shape at hs' ⊢
    rw [eR]
    rcases hs' with a | ⟨a1, a2, a3⟩ | a | a
    · exact Or.inl a
    · refine Or.inr (Or.inl ⟨a1, a2, ?_⟩)
      rcases a3 with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2⟩
      · exact Or.inl ⟨b1, b2, rfl, (hB _).mpr b4⟩
      · refine Or.inr ⟨b1, ?_⟩
        rcases b2 with ⟨c1, c2, c3, c4, _⟩ | c | c
        · exact Or.inl ⟨c1, c2, c3, by omega, rfl⟩
        · omega
        · omega
    · omega
    · omega
  · intro r hr h9; exact M.occ r hr ((hB r).mp h9)
  · intro hm j hj h9; rw [eR] at h9; exact M.mx hm j hj ((hB _).mp h9)
  · split
    · rename_i hk
      rcases n6 with a | a
      · omega
      · rw [hk] at a; cases a.1
    · exact ⟨by omega, fun h => by omega⟩
  · intro _ h2 _; omega
  · intro y h1 h2; rw [eR] at h2; rw [hB]; exact M.base y h1 h2
  · intro h1 y h2 h3 h4
    rw [eR] at h1 h2 ⊢
    rw [M.blk h1 y h2 h3 (by omega)]
    unfold blkB
    have := hnf.2 h1
    omega
  · intro h2; omega
  · rcases M.tail with ⟨hf, h1, h2, h3⟩ | ⟨hf, h1, q, q1, q2, q3, q4, h2⟩ | ⟨hf, h1, h2, h3⟩
    · refine Or.inl ⟨hf, h1, h2, fun hf0 => ⟨fun hib => ?_, fun hnb hC => ?_⟩⟩
      · rw [eR] at hib
        have := (h3 hf0).1 hib
        rw [eR]; omega
      · rw [eR] at hnb; rw [eC] at hC; exact (h3 hf0).2 hnb hC
    · exact Or.inr (Or.inl ⟨hf, h1, q, q1, q2, q3, q4, h2⟩)
    · exact absurd hf hf1
  · intro _; rw [eR]; exact ⟨by omega, fun _ => rfl⟩

/-- 出了块的列在新写法里的块形参数。 -/
theorem lower_e (L : LowG g g' k k' H) (M : ColM g k H Bc h f m col e fr G0) (hh : g.R + 6 ≤ h)
    (hp : ((m ≠ 0 ∨ Bc g.R = 1) ∧ Bc (g.R + 4) = 1 ∧ Bc (g.R + 5) ≠ 1) ∨ (m = 0 ∧ Bc g.R ≠ 1 ∧ Bc (g.R + 4) ≠ 1 ∧ Bc (g.R + 5) = 1)) :
    G0 = h + 2 * k ∧ fr = 5 + 2 * k ∧ ∃ e', ((m = 0 ∧ e = 4 + 2 * k ∧ e' = 4 + 2 * k' ∧ Bc g.R ≠ 1) ∨ (m = 0 ∧ e = 0 ∧ e' = 0 ∧ Bc g.R = 1) ∨
      (m = 1 ∧ 0 < e ∧ e % 2 = 0 ∧ e + 2 ≤ 4 + 2 * k ∧ e' = e)) ∧
      ∀ y, g.R ≤ y → y < g.R + 4 + 2 * k' → (cl col y = 2 ↔ blkB e' (5 + 2 * k') (y - g.R)) := by
  have ek := L.k
  have hs := shape_num M.shape
  have hnf := (M.nf L.nf).2 (by omega)
  have hG : G0 = h + 2 * k := by omega
  have hs' := M.shape
  unfold Shape at hs'
  have a4 : (cl col (g.R + 4 + 2 * k) = 2 ↔ Bc (g.R + 4) = 1) := by
    have := M.up (by omega) (g.R + 4 + 2 * k) (Nat.le_refl _) (by omega)
    rwa [show g.R + 4 + 2 * k - 2 * k = g.R + 4 by omega] at this
  have a5 : (cl col (g.R + 5 + 2 * k) = 2 ↔ Bc (g.R + 5) = 1) := by
    have := M.up (by omega) (g.R + 5 + 2 * k) (by omega) (by omega)
    rwa [show g.R + 5 + 2 * k - 2 * k = g.R + 5 by omega] at this
  have key : ∀ e', ((m = 0 ∧ e = 4 + 2 * k ∧ e' = 4 + 2 * k' ∧ Bc g.R ≠ 1) ∨ (m = 0 ∧ e = 0 ∧ e' = 0 ∧ Bc g.R = 1) ∨
      (m = 1 ∧ 0 < e ∧ e % 2 = 0 ∧ e + 2 ≤ 4 + 2 * k ∧ e' = e)) →
      ∀ y, g.R ≤ y → y < g.R + 4 + 2 * k' → (cl col y = 2 ↔ blkB e' (5 + 2 * k') (y - g.R)) := by
    intro e' he y h1 h2
    by_cases c1 : y < g.R + 4 + 2 * k
    · rw [M.blk (by omega) y h1 (by omega) c1]
      unfold blkB
      rcases he with he | he | he <;> omega
    · have hon : e' = 4 + 2 * k' ∨ (e' + 2 ≤ 4 + 2 * k ∧ e' % 2 = 0) := by omega
      by_cases c2 : y = g.R + 4 + 2 * k
      · rw [c2, a4]
        rcases hp with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3, p4⟩
        · refine ⟨fun _ => ?_, fun _ => p2⟩
          unfold blkB
          rcases he with he | he | he
          · exact absurd he.1 (fun h0 => by rcases p1 with p1 | p1; exact p1 h0; exact he.2.2.2 p1)
          · omega
          · omega
        · refine ⟨fun h => absurd h p3, fun h => ?_⟩
          exfalso
          unfold blkB at h
          rcases he with he | he | he
          · omega
          · exact p2 he.2.2.2
          · omega
      · have c2 : y = g.R + 5 + 2 * k := by omega
        rw [c2, a5]
        rcases hp with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3, p4⟩
        · refine ⟨fun h => absurd h p3, fun h => ?_⟩
          exfalso
          unfold blkB at h
          rcases he with he | he | he
          · rcases p1 with p1 | p1
            · exact p1 he.1
            · exact he.2.2.2 p1
          · omega
          · omega
        · refine ⟨fun _ => ?_, fun _ => p4⟩
          unfold blkB
          rcases he with he | he | he
          · omega
          · exact absurd he.2.2.2 p2
          · omega
  refine ⟨hG, hnf, ?_⟩
  rcases hs' with a | a | a | ⟨_, _, a⟩
  · omega
  · omega
  · omega
  · rcases a with ⟨m0, a1, a2⟩ | a
    · have b0 := a2 0 (by omega)
      unfold blkB at b0
      rw [Nat.add_zero] at b0
      rcases a1 with a1 | a1 | a1
      · have he : (m = 0 ∧ e = 4 + 2 * k ∧ 4 + 2 * k' = 4 + 2 * k' ∧ Bc g.R ≠ 1) := ⟨m0, a1.1, rfl, fun h => by have := b0.mp h; omega⟩
        exact ⟨_, Or.inl he, key _ (Or.inl he)⟩
      · have he : (m = 0 ∧ e = 0 ∧ 0 = 0 ∧ Bc g.R = 1) := ⟨m0, a1.1, rfl, b0.mpr (by omega)⟩
        exact ⟨_, Or.inr (Or.inl he), key _ (Or.inr (Or.inl he))⟩
      · omega
    · rcases a with ⟨c1, c2, c3, c4, _⟩ | c | c
      · have he : (m = 1 ∧ 0 < e ∧ e % 2 = 0 ∧ e + 2 ≤ 4 + 2 * k ∧ e = e) := ⟨c1, c2, c3, c4, rfl⟩
        exact ⟨_, Or.inr (Or.inr he), key _ (Or.inr (Or.inr he))⟩
      · omega
      · omega

/-- 出了块的列：块加长两行，模型盘降两行。 -/
theorem ColM.lower2 (L : LowG g g' k k' H) (M : ColM g k H Bc h f m col e fr G0) (hh : g.R + 6 ≤ h)
    (hp : ((m ≠ 0 ∨ Bc g.R = 1) ∧ Bc (g.R + 4) = 1 ∧ Bc (g.R + 5) ≠ 1) ∨ (m = 0 ∧ Bc g.R ≠ 1 ∧ Bc (g.R + 4) ≠ 1 ∧ Bc (g.R + 5) = 1))
    (hR : f ≠ 1 → (m ≠ 0 ∨ Bc g.R = 1) → Bc (g.R + 6) = 1)
    (hh' : (f = 1 ∧ h' = g.CAP) ∨ (f ≠ 1 ∧ h' = h - 2 ∧ g.R + 7 ≤ h))
    (hf' : (f = 1 ∧ f' = 1) ∨ (f ≠ 1 ∧ ((g.CAP ≤ h ∧ f = 0 ∧ f' = 3) ∨ (¬ (g.CAP ≤ h ∧ f = 0) ∧ f' = f))))
    (hB : ∀ r, Bc' r = 1 ↔ (r < g.R + 4 ∧ Bc r = 1) ∨ (g.R + 4 ≤ r ∧ r < h - 2 ∧ Bc (r + 2) = 1) ∨ (h - 2 ≤ r ∧ r < h' ∧ r % 2 = 0)) :
    ColMatch g' k' H Bc' h' f' m col := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.num
  have eR := L.R
  have eC := L.C
  have ek := L.k
  have hblk := L.blk
  have hlo := M.lo
  have hhi := M.hi
  have hhT : h ≤ g.CAP + 1 := by have := M.hT; rw [L.un] at this; simp only [Bool.false_eq_true, ite_false] at this; exact this.1
  obtain ⟨hG, hfr, e', he, hb⟩ := lower_e L M hh hp
  have hh5 : g.R + 5 ≤ h' := by omega
  have hf1 := M.tail
  have hlast : f = 1 → col.length = H ∧ g.CAP ≤ h ∧ ∀ y, G0 ≤ y → y < H → (cl col y = 2 ↔ y % 2 = 0) := by
    intro hf
    rcases M.tail with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2, h3⟩
    · omega
    · omega
    · exact ⟨h1, h2, fun y a b => h3 y a (by omega)⟩
  have hGH : G0 ≤ h' + 2 * k' ∧ h' + 2 * k' ≤ col.length := by
    rcases hh' with ⟨a, b⟩ | ⟨a, b, c⟩
    · have := (hlast a).1; omega
    · omega
  refine ⟨e', 5 + 2 * k', h' + 2 * k', ⟨?_, ?_, ?_, ?_, ?_, hGH.2, hhi, ?_, ?_, ?_, ?_, ?_⟩⟩
  · unfold Shape
    rw [eR]
    refine Or.inr (Or.inr (Or.inr ⟨hh5, rfl, ?_⟩))
    rcases he with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩
    · refine Or.inl ⟨a1, Or.inl ⟨a3, rfl⟩, fun j hj => ?_⟩
      rw [hB]
      have := M.blk (by omega) (g.R + j) (by omega) (by omega) (by omega)
      have h2 := hb (g.R + j) (by omega) (by omega)
      rw [show g.R + j - g.R = j by omega] at this h2
      have hs' := M.shape
      unfold Shape at hs'
      rcases hs' with b | b | b | ⟨_, _, b⟩
      · omega
      · omega
      · omega
      · rcases b with ⟨_, _, b⟩ | b
        · have b := b j hj
          rw [show (Bc (g.R + j) = 1) ↔ blkB e' (5 + 2 * k') j from b.trans (this.symm.trans h2)] 
          constructor
          · rintro (c | c | c)
            · exact c.2
            · omega
            · omega
          · intro c; exact Or.inl ⟨by omega, c⟩
        · unfold MixPar at b; omega
    · refine Or.inl ⟨a1, Or.inr (Or.inl ⟨a3, rfl⟩), fun j hj => ?_⟩
      rw [hB]
      have := M.blk (by omega) (g.R + j) (by omega) (by omega) (by omega)
      have h2 := hb (g.R + j) (by omega) (by omega)
      rw [show g.R + j - g.R = j by omega] at this h2
      have hs' := M.shape
      unfold Shape at hs'
      rcases hs' with b | b | b | ⟨_, _, b⟩
      · omega
      · omega
      · omega
      · rcases b with ⟨_, _, b⟩ | b
        · have b := b j hj
          rw [show (Bc (g.R + j) = 1) ↔ blkB e' (5 + 2 * k') j from b.trans (this.symm.trans h2)]
          constructor
          · rintro (c | c | c)
            · exact c.2
            · omega
            · omega
          · intro c; exact Or.inl ⟨by omega, c⟩
        · unfold MixPar at b; omega
    · exact Or.inr (Or.inl ⟨a1, by omega, by omega, by omega, rfl⟩)
  · intro r hr h9
    rcases (hB r).mp h9 with a | a | a
    · omega
    · omega
    · omega
  · intro hm j hj h9
    rw [eR] at h9
    rcases (hB _).mp h9 with a | a | a
    · exact M.mx hm j hj a.2
    · omega
    · omega
  · split
    · rename_i hk
      rcases n6 with a | a
      · omega
      · rw [hk] at a; cases a.1
    · refine ⟨by omega, fun h => by omega⟩
  · intro h1 _ h3
    rw [eR]
    have hf : f ≠ 1 := by omega
    exact (hB _).mpr (Or.inr (Or.inl ⟨by omega, by omega, hR hf (Or.inl (by omega))⟩))
  · intro y h1 h2
    rw [eR] at h2
    rw [hB, M.base y (by omega) h2]
    constructor
    · intro a; exact Or.inl ⟨by omega, a⟩
    · rintro (a | a | a)
      · exact a.2
      · omega
      · omega
  · intro _ y h1 _ h3
    rw [eR] at h1 h3 ⊢
    exact hb y h1 h3
  · intro _ y h1 h2
    rw [eR] at h1
    rw [hB]
    by_cases c : y < G0
    · rw [M.up (by omega) y (by omega) (by omega), show y - 2 * k = y - 2 * k' + 2 by omega]
      constructor
      · intro a; exact Or.inr (Or.inl ⟨by omega, by omega, a⟩)
      · rintro (a | a | a)
        · omega
        · exact a.2.2
        · omega
    · have hf : f = 1 := by omega
      rw [(hlast hf).2.2 y (by omega) (by omega)]
      constructor
      · intro a; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
      · rintro (a | a | a)
        · omega
        · omega
        · omega
  · rcases M.tail with ⟨hf, h1, h2, h3⟩ | ⟨hf, h1, q, q1, q2, q3, q4, h2⟩ | ⟨hf, h1, h2, h3⟩
    · have hG' : h' + 2 * k' = G0 := by omega
      rw [hG']
      refine Or.inl ⟨by omega, h1, h2, fun hf0 => ⟨fun hib => ?_, fun hnb hC => ?_⟩⟩
      · unfold InB at hib; omega
      · refine (h3 (by omega)).2 (fun h => by unfold InB at h; omega) (by omega)
    · have hG' : h' + 2 * k' = G0 := by omega
      rw [hG']
      exact Or.inr (Or.inl ⟨by omega, by omega, q, q1, q2, q3, q4, h2⟩)
    · exact Or.inr (Or.inr ⟨by omega, h1, by omega, fun y a b => (hlast hf).2.2 y (by omega) (by omega)⟩)
  · intro _; rw [eR]; exact ⟨by omega, fun _ => rfl⟩

/-- 刚出块的列在新写法里的尾段起点。 -/
theorem lower3_pre {R e e' : Nat} {G0 : Nat} (n1 : R % 2 = 0) (ek : k' = k + 1)
    (hG : G0 = h + 2 * k)
    (he : (m = 0 ∧ e = 4 + 2 * k ∧ e' = 4 + 2 * k' ∧ Bc R ≠ 1) ∨ (m = 0 ∧ e = 0 ∧ e' = 0 ∧ Bc R = 1) ∨
      (m = 1 ∧ 0 < e ∧ e % 2 = 0 ∧ e + 2 ≤ 4 + 2 * k ∧ e' = e))
    (hh' : (h' = R + 1 ∧ h = R + 7 ∧ (m ≠ 0 ∨ Bc R = 1) ∧ Bc (R + 6) = 1) ∨ (h' = R ∧ h = R + 6 ∧ m = 0 ∧ Bc R ≠ 1)) :
    ∃ G, ((h' = R ∧ G = R ∧ m = 0 ∧ e' = 4 + 2 * k') ∨ (h' = R + 1 ∧ G = R + e' + 1 ∧
        ((m = 0 ∧ e' = 0 ∧ Bc R = 1) ∨ (m = 1 ∧ 0 < e' ∧ e' % 2 = 0 ∧ e' + 2 ≤ 4 + 2 * k')))) ∧ G ≤ G0 ∧ (G0 - G) % 2 = 0 ∧ R ≤ G := by
  rcases hh' with ⟨a, b, c, _⟩ | ⟨a, b, c, d⟩
  · rcases he with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4, e5⟩
    · exact absurd c (fun c => c.elim (fun c => c e1) e4)
    · exact ⟨R + e' + 1, Or.inr ⟨a, rfl, Or.inl ⟨e1, e3, e4⟩⟩, by omega, by omega, by omega⟩
    · exact ⟨R + e' + 1, Or.inr ⟨a, rfl, Or.inr ⟨e1, by omega, by omega, by omega⟩⟩, by omega, by omega, by omega⟩
  · rcases he with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, _⟩
    · exact ⟨R, Or.inl ⟨a, rfl, c, e3⟩, by omega, by omega, Nat.le_refl _⟩
    · exact absurd e4 d
    · omega

theorem blk_alt {e' k' j G R : Nat} (n1 : R % 2 = 0) (h0 : (G = R ∧ e' = 4 + 2 * k') ∨ (G = R + e' + 1 ∧ e' % 2 = 0)) (h1 : G ≤ R + j) (h2 : j < 4 + 2 * k') :
    blkB e' (5 + 2 * k') j ↔ (R + j - G) % 2 = 1 := by
  unfold blkB; omega

/-- 刚出块的列：换成停在块里的写法（尾段）。 -/
theorem lower3_tail {G : Nat} {c : Nat → Nat} {n : Nat} (hT : Tail g k H h f G0 n c) (hf1 : f ≠ 1)
    (hf' : (g.CAP ≤ h ∧ f = 0 ∧ f' = 3) ∨ (¬ (g.CAP ≤ h ∧ f = 0) ∧ f' = f)) (eR : g'.R = g.R)
    (hlim : G0 ≤ g.R + 4 + 2 * k' + (if h' = g.R + 1 then 1 else 0)) (hpp : h % 2 = h' % 2) (hin : InB g'.R h') (hnin : ¬ InB g.R h)
    (hGG : G ≤ G0) (hpar : (G0 - G) % 2 = 0) (hlo : G0 ≤ n) (hmid : ∀ y, G ≤ y → y < G0 → (c y = 2 ↔ (y - G) % 2 = 1)) :
    Tail g' k' H h' f' G n c := by
  have hfa : (f = 0 ∨ f = 3) → (f' = 0 ∨ f' = 3) := fun h => by omega
  have hfb : f = 2 → f' = 2 := fun h => by omega
  have hf00 : f' = 0 → f = 0 ∧ h < g.CAP := fun h => by omega
  rcases hT with ⟨hf, h1, h2, h3⟩ | ⟨hf, h1, q, q1, q2, q3, q4, h2⟩ | ⟨hf, h1, h2, h3⟩
  · refine Or.inl ⟨hfa hf, by omega, fun y y1 y2 => ?_, fun hf0 => ⟨fun hib => ?_, fun hnb hC => ?_⟩⟩
    · by_cases c : y < G0
      · exact hmid y y1 c
      · rw [h2 y (Nat.le_of_not_lt c) y2]; omega
    · obtain ⟨f0, hC⟩ := hf00 hf0
      have := (h3 f0).2 hnin hC
      rw [this, eR]; exact hlim
    · exact absurd hin hnb
  · refine Or.inr (Or.inl ⟨hfb hf, by omega, q, Nat.le_trans hGG q1, q2, by omega, q4, fun y y1 y2 => ?_⟩)
    by_cases c : y < G0
    · rw [hmid y y1 c]; omega
    · rw [h2 y (Nat.le_of_not_lt c) y2]; omega
  · exact absurd hf hf1

/-- 刚出块的列：换成停在块里的写法。 -/
theorem ColM.lower3 (L : LowG g g' k k' H) (M : ColM g k H Bc h f m col e fr G0) (hf1 : f ≠ 1)
    (hp : ((m ≠ 0 ∨ Bc g.R = 1) ∧ Bc (g.R + 4) = 1 ∧ Bc (g.R + 5) ≠ 1) ∨ (m = 0 ∧ Bc g.R ≠ 1 ∧ Bc (g.R + 4) ≠ 1 ∧ Bc (g.R + 5) = 1))
    (hh' : (h' = g.R + 1 ∧ h = g.R + 7 ∧ (m ≠ 0 ∨ Bc g.R = 1) ∧ Bc (g.R + 6) = 1) ∨ (h' = g.R ∧ h = g.R + 6 ∧ m = 0 ∧ Bc g.R ≠ 1))
    (hf' : (g.CAP ≤ h ∧ f = 0 ∧ f' = 3) ∨ (¬ (g.CAP ≤ h ∧ f = 0) ∧ f' = f))
    (hB : ∀ r, Bc' r = 1 ↔ r < h' ∧ Bc r = 1) : ColMatch g' k' H Bc' h' f' m col := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := L.num
  have eR := L.R
  have eC := L.C
  have ek := L.k
  have hblk := L.blk
  have hlo := M.lo
  have hhi := M.hi
  have hn : (h = g.R + 7 ∧ h' = g.R + 1) ∨ (h = g.R + 6 ∧ h' = g.R) := by omega
  obtain ⟨hG, hfr, e', he, hb⟩ := lower_e L M (by omega) hp
  obtain ⟨G, hx, hGG, hpar, hRG⟩ := lower3_pre n1 ek hG he hh'
  have a6 : h = g.R + 7 → cl col (g.R + 6 + 2 * k) = 2 := by
    intro h
    have h1 := M.up (by omega) (g.R + 6 + 2 * k) (by omega) (by omega)
    rw [show g.R + 6 + 2 * k - 2 * k = g.R + 6 by omega] at h1
    rcases hh' with a | a
    · exact h1.mpr a.2.2.2
    · omega
  have hx0 : (G = g.R ∧ e' = 4 + 2 * k') ∨ (G = g.R + e' + 1 ∧ e' % 2 = 0) := by omega
  clear he hp hh'
  have hmid : ∀ y, G ≤ y → y < G0 → (cl col y = 2 ↔ (y - G) % 2 = 1) := by
    intro y h1 h2
    by_cases c : y < g.R + 4 + 2 * k'
    · rw [hb y (by omega) c, blk_alt n1 hx0 (by omega) (by omega), show g.R + (y - g.R) = y by omega]
    · have c1 : h = g.R + 7 ∧ y = g.R + 6 + 2 * k := by omega
      rw [c1.2]
      exact ⟨fun _ => by omega, fun _ => a6 c1.1⟩
  have hin : InB g'.R h' := by unfold InB; omega
  refine ⟨e', 5 + 2 * k', G, ⟨?_, ?_, ?_, ?_, ?_, by omega, hhi, ?_, ?_, ?_, ?_, ?_⟩⟩
  · unfold Shape
    rw [eR]
    rcases hx with ⟨a1, a2, a3, _⟩ | ⟨a1, a2, a3⟩
    · exact Or.inl ⟨by omega, a3, by omega⟩
    · refine Or.inr (Or.inl ⟨a1, a2, ?_⟩)
      rcases a3 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3, b4⟩
      · exact Or.inl ⟨b1, b2, rfl, (hB _).mpr ⟨by omega, b3⟩⟩
      · exact Or.inr ⟨b1, Or.inl ⟨b1, b2, b3, b4, rfl⟩⟩
  · intro r hr h9; have := ((hB r).mp h9).1; omega
  · intro hm j hj h9; rw [eR] at h9; exact M.mx hm j hj ((hB _).mp h9).2
  · clear hx hx0
    split
    · rename_i hk
      rcases n6 with a | a
      · omega
      · rw [hk] at a; cases a.1
    · exact ⟨by omega, fun h => by omega⟩
  · clear hx hx0; intro _ h2 _; omega
  · intro y h1 h2; rw [eR] at h2; rw [hB, M.base y (by omega) h2]
    exact ⟨fun a => ⟨h1, a⟩, fun a => a.2⟩
  · intro h1 y h2 h3 h4
    rw [eR] at h2 h4 ⊢
    exact hb y h2 h4
  · clear hx hx0; intro h2; omega
  · have hT := M.tail
    clear hb hx hx0 M
    exact lower3_tail hT hf1 hf' eR (by split <;> omega) (by omega) hin (fun h => by unfold InB at h; omega) hGG hpar hlo hmid
  · clear hx hx0; intro _; rw [eR]; exact ⟨by omega, fun _ => rfl⟩

/-- **一列降两行。** -/
theorem ColMatch.lower (L : LowG g g' k k' H) (M : ColMatch g k H Bc h f m col) (hL : LowC g.R g.CAP Bc h f m Bc' h' f' m') :
    ColMatch g' k' H Bc' h' f' m' col := by
  obtain ⟨e, fr, G0, M⟩ := M
  have hhT : h ≤ g.CAP + 1 := by have := M.hT; rw [L.un] at this; simp only [Bool.false_eq_true, ite_false] at this; exact this.1
  have hblk := L.blk
  rcases hL with ⟨a1, a2, a3, a4, a5, a6⟩ | ⟨a1, a2, a3, a4⟩
  · subst a3; subst a4; subst a5; exact M.lower1 L a1 a2 a6
  · rw [a2]
    have a3' := a3.imp id (fun h => (⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩ : m = 0 ∧ Bc g.R ≠ 1 ∧ Bc (g.R + 4) ≠ 1 ∧ Bc (g.R + 5) = 1))
    rcases a4 with ⟨b1, b2, b3, _, b4⟩ | ⟨b1, b2, b3, b4⟩
    · exact M.lower2 L a1 a3' (fun h => absurd b1 h) (Or.inl ⟨b1, b3 (by omega)⟩) (Or.inl ⟨b1, b2⟩) b4
    · rcases b4 with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
      · exact M.lower3 L b1 a3' (Or.inl ⟨c1, c2, c3, (b2 c3).2⟩) b3 c4
      · refine M.lower3 L b1 a3' (Or.inr ⟨c1, c2, ?_, fun h => c3 (Or.inr h)⟩) b3 c4
        exact Classical.byContradiction fun h => c3 (Or.inl h)
      · refine M.lower2 L a1 a3' (fun _ h => (b2 h).2) (Or.inr ⟨b1, c1, ?_⟩) (Or.inr ⟨b1, b3⟩) fun r => ?_
        · by_cases h : m ≠ 0 ∨ Bc g.R = 1
          · exact (b2 h).1
          · exact c2 h
        · rw [c4]
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · rintro (h | h | h)
            · exact Or.inl h
            · exact Or.inr h
            · omega

end C4W7.Block
