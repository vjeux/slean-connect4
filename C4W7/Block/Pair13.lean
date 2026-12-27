import C4W7.Block.Br13b

/-!
# `check13` 的中心对 (`C4W7.Block.Pair13`)

中柱高 11 时白落子、黑正上方应，中柱变成 13，花纹 `B W B W …`。这时把第 6 到 9 行看成重复块（长度为 0），整盘换写成
第一、二阶段（`R = 6`，`CAP = 14`）的状态。实盘没变，`k = 0`，只是记号变了。
-/

namespace C4W7.Block

open C4W7

/-- 换写之后的模型参数。 -/
structure G14 (g' : BCfg) (H : Nat) : Prop where
  R : g'.R = 6
  C : g'.CAP = 14
  md : (g'.known = true ∧ g'.T = 14 ∧ H = 14) ∨ (g'.known = false ∧ 16 ≤ H)

section
variable {g' : BCfg} {H : Nat} {Bc Bc' : Nat → Nat} {h f h' f' m' : Nat} {col : List Player} {e fr G0 : Nat}

/-- 四行花纹：两种没有自由着的块。 -/
def Pat4 (Bc : Nat → Nat) : Prop :=
  (Bc 6 ≠ 1 ∧ Bc 7 = 1 ∧ Bc 8 ≠ 1 ∧ Bc 9 = 1) ∨ (Bc 6 = 1 ∧ Bc 7 ≠ 1 ∧ Bc 8 = 1 ∧ Bc 9 ≠ 1)

/-- `inBlockModelCol13` 的各个分支。 -/
inductive Low13 (Bc : Nat → Nat) (h f : Nat) (Bc' : Nat → Nat) : Nat → Nat → Nat → Prop
  | a (hf : f ≠ 1) (hh : h ≤ 6) (hB : ∀ r, Bc' r = 1 ↔ Bc r = 1) : Low13 Bc h f Bc' h f 0
  | b (hf : f ≠ 1) (hh : h = 7 ∨ h = 9 ∨ h = 11) (h6 : Bc 6 = 1) (h9 : 9 ≤ h → Bc 7 ≠ 1 ∧ Bc 8 = 1) (h11 : 11 ≤ h → Bc 9 ≠ 1 ∧ Bc 10 = 1)
      (hB : ∀ r, Bc' r = 1 ↔ r < 7 ∧ Bc r = 1) : Low13 Bc h f Bc' 7 f 0
  | c (hf : f ≠ 1) (hh : h = 8 ∨ h = 10) (h6 : Bc 6 ≠ 1) (h7 : Bc 7 = 1) (h10 : 10 ≤ h → Bc 8 ≠ 1 ∧ Bc 9 = 1)
      (hB : ∀ r, Bc' r = 1 ↔ r < 6 ∧ Bc r = 1) : Low13 Bc h f Bc' 6 f 0
  | d (hf : f ≠ 1) (hh : h = 9 ∨ h = 11) (h6 : Bc 6 ≠ 1) (h7 : Bc 7 = 1) (h8 : Bc 8 = 1) (h11 : 11 ≤ h → Bc 9 ≠ 1 ∧ Bc 10 = 1)
      (hB : ∀ r, Bc' r = 1 ↔ r < 6 ∧ Bc r = 1) : Low13 Bc h f Bc' 7 f 1
  | e (f' : Nat) (hf : f ≠ 1) (hh : 11 ≤ h) (hf' : (h = 11 ∧ f' = f) ∨ (12 ≤ h ∧ ((f = 0 ∧ f' = 3) ∨ (f ≠ 0 ∧ f' = f)))) (hp : Pat4 Bc)
      (hB : ∀ r, Bc' r = 1 ↔ Bc r = 1) : Low13 Bc h f Bc' h f' 0
  | f (f' : Nat) (hf : f ≠ 1) (hh : 12 ≤ h) (hf' : (f = 0 ∧ f' = 3) ∨ (f ≠ 0 ∧ f' = f))
      (h6 : Bc 6 ≠ 1) (h7 : Bc 7 = 1) (h8 : Bc 8 = 1) (h9 : Bc 9 ≠ 1) (h10 : Bc 10 = 1)
      (hB : ∀ r, Bc' r = 1 ↔ Bc r = 1 ∧ ¬ (6 ≤ r ∧ r < 10)) : Low13 Bc h f Bc' h f' 1
  | g (hf : f = 1) (hp : Pat4 Bc) (hB : ∀ r, Bc' r = 1 ↔ Bc r = 1 ∨ (h ≤ 12 ∧ r = 12)) : Low13 Bc h f Bc' 14 1 0

/-- `check13` 一列的数据。 -/
structure Sim13 (H : Nat) (Bc : Nat → Nat) (h f : Nat) (col : List Player) : Prop where
  h13 : h ≤ 13
  top : h = 13 → Bc 12 = 1
  occ : ∀ r, h ≤ r → Bc r ≠ 1
  lo : h ≤ col.length
  hi : col.length ≤ H
  base : ∀ y, y < h → (cl col y = 2 ↔ Bc y = 1)
  tail : ((f = 0 ∨ f = 3) ∧ (col.length - h) % 2 = 0 ∧ (∀ y, h ≤ y → y < col.length → (cl col y = 2 ↔ (y - h) % 2 = 1)) ∧
      (f = 0 → h < 12 → col.length = h)) ∨
    (f = 2 ∧ h % 2 = 1 ∧ ∃ q, h ≤ q ∧ q < col.length ∧ (q - h) % 2 = 0 ∧ (col.length - q) % 2 = 1 ∧
      (∀ y, h ≤ y → y < col.length → (cl col y = 2 ↔ ((y < q ∧ (y - h) % 2 = 1) ∨ (q ≤ y ∧ (y - q) % 2 = 0))))) ∨
    (f = 1 ∧ col.length = H ∧ 12 ≤ h ∧ (∀ y, h ≤ y → y < col.length → (cl col y = 2 ↔ y % 2 = 0)))

theorem sim13 (M : ColM g13 0 H Bc h f 0 col e fr G0) : Sim13 H Bc h f col := by
  have eR : g13.R = 18 := rfl
  have eC : g13.CAP = 12 := rfl
  have hT : h ≤ 12 + 1 ∧ (h = 12 + 1 → Bc 12 = 1) := M.hT
  have hG : G0 = h := by
    rcases shape_num M.shape with a | a | a | a <;> omega
  have hnb : ¬ InB g13.R h := nib13 hT.1
  refine ⟨hT.1, hT.2, M.occ, by have := M.lo; omega, M.hi, fun y hy => M.base y hy (by omega), ?_⟩
  rcases M.tail with ⟨a, b, d, i⟩ | ⟨a, b, q, d⟩ | ⟨a, b, d, i⟩
  · rw [hG] at b d
    exact Or.inl ⟨a, b, d, fun hf hh => ((i hf).2 hnb hh).trans hG⟩
  · rw [hG] at d
    exact Or.inr (Or.inl ⟨a, b, q, d⟩)
  · rw [hG] at i
    exact Or.inr (Or.inr ⟨a, b, d, i⟩)

/-- 尾段的起点往下挪偶数行。 -/
theorem tail_down {n G : Nat} {c : Nat → Nat} (hg : g'.R = 6) (hC : g'.CAP = 14) (hG : G ≤ h) (hp : (h - G) % 2 = 0) (ho : h' % 2 = 1 ∨ f ≠ 2)
    (hd : ∀ y, G ≤ y → y < h → (c y = 2 ↔ (y - G) % 2 = 1)) (hn : h ≤ n) (hf1 : f ≠ 1)
    (h0 : f = 0 → (InB 6 h' → n ≤ 6 + 4 + 2 * 0 + (if h' = 6 + 1 then 1 else 0)) ∧ (¬ InB 6 h' → h' < 14 → n = G))
    (ht : ((f = 0 ∨ f = 3) ∧ (n - h) % 2 = 0 ∧ (∀ y, h ≤ y → y < n → (c y = 2 ↔ (y - h) % 2 = 1))) ∨
      (f = 2 ∧ h % 2 = 1 ∧ ∃ q, h ≤ q ∧ q < n ∧ (q - h) % 2 = 0 ∧ (n - q) % 2 = 1 ∧
        (∀ y, h ≤ y → y < n → (c y = 2 ↔ ((y < q ∧ (y - h) % 2 = 1) ∨ (q ≤ y ∧ (y - q) % 2 = 0)))))) :
    Tail g' 0 H h' f G n c := by
  unfold Tail
  rw [hg, hC]
  rcases ht with ⟨a, b, d⟩ | ⟨a, b, q, q1, q2, q3, q4, q5⟩
  · refine Or.inl ⟨a, by omega, fun y h1 h2 => ?_, h0⟩
    by_cases hy : y < h
    · exact hd y h1 hy
    · rw [d y (by omega) h2]; omega
  · refine Or.inr (Or.inl ⟨a, ho.resolve_right (fun h => h a), q, by omega, q2, by omega, q4, fun y h1 h2 => ?_⟩)
    by_cases hy : y < h
    · rw [hd y h1 hy]; omega
    · rw [q5 y (by omega) h2]; omega

/-- 用尽列：起点往下挪。 -/
theorem tail_full (hC : g'.CAP = 14) {n : Nat} {c : Nat → Nat} (hn : n = H) (hc : ∀ y, 14 ≤ y → y < n → (c y = 2 ↔ y % 2 = 0)) :
    Tail g' 0 H 14 1 14 n c := by
  unfold Tail
  rw [hC]
  exact Or.inr (Or.inr ⟨rfl, hn, by omega, hc⟩)

theorem low13_a (L : G14 g' H) (S : Sim13 H Bc h f col) (hf : f ≠ 1) (hh : h ≤ 6) (hB : ∀ r, Bc' r = 1 ↔ Bc r = 1) :
    ColMatch g' 0 H Bc' h f 0 col := by
  obtain ⟨eR, eC, hm⟩ := L
  refine ⟨0, 5, h, ?_, fun r hr h1 => S.occ r hr ((hB r).mp h1), fun h => absurd rfl h, ?_, fun h => (by cases h), S.lo, S.hi,
    fun y h1 h2 => ?_, fun h' => (by omega), fun h' => (by omega), ?_, fun _ => ⟨by omega, fun h' => by omega⟩⟩
  · exact Or.inl ⟨by omega, rfl, rfl⟩
  · rcases hm with ⟨a, b, _⟩ | ⟨a, _⟩
    · rw [a]; simp only [ite_true]; omega
    · rw [a]; simp only [Bool.false_eq_true, ite_false]; exact ⟨by omega, fun h => by omega⟩
  · rw [hB]; exact S.base y h1
  · refine tail_down eR eC (Nat.le_refl _) (by omega) ?_ (fun y a b => by omega) S.lo hf (fun h0 => ?_) ?_
    · rcases S.tail with a | a | a
      · right; omega
      · left; exact a.2.1
      · exact absurd a.1 hf
    · have hn : col.length = h := by
        rcases S.tail with a | a | a
        · exact a.2.2.2 h0 (by omega)
        · omega
        · omega
      exact ⟨fun h => by split <;> omega, fun _ _ => hn⟩
    · rcases S.tail with a | a | a
      · exact Or.inl ⟨a.1, a.2.1, a.2.2.1⟩
      · exact Or.inr a
      · exact absurd a.1 hf

/-- 开放列在 `h < 12` 时没有未知尾段。 -/
theorem Sim13.open_len (S : Sim13 H Bc h f col) (h0 : f = 0) (hh : h < 12) : col.length = h := by
  rcases S.tail with a | a | a
  · exact a.2.2.2 h0 hh
  · omega
  · omega

theorem Sim13.t2 (S : Sim13 H Bc h f col) (hf : f ≠ 1) :
    ((f = 0 ∨ f = 3) ∧ (col.length - h) % 2 = 0 ∧ (∀ y, h ≤ y → y < col.length → (cl col y = 2 ↔ (y - h) % 2 = 1))) ∨
      (f = 2 ∧ h % 2 = 1 ∧ ∃ q, h ≤ q ∧ q < col.length ∧ (q - h) % 2 = 0 ∧ (col.length - q) % 2 = 1 ∧
        (∀ y, h ≤ y → y < col.length → (cl col y = 2 ↔ ((y < q ∧ (y - h) % 2 = 1) ∨ (q ≤ y ∧ (y - q) % 2 = 0))))) := by
  rcases S.tail with a | a | a
  · exact Or.inl ⟨a.1, a.2.1, a.2.2.1⟩
  · exact Or.inr a
  · exact absurd a.1 hf

theorem G14.hT (L : G14 g' H) {a : Nat} (ha : a ≤ 14) : if g'.known then a ≤ g'.T else a ≤ g'.CAP + 1 ∧ (a = g'.CAP + 1 → Bc' g'.CAP = 1) := by
  rcases L.md with ⟨b, d, _⟩ | ⟨b, _⟩
  · rw [b]; simp only [ite_true]; omega
  · rw [b, L.C]; simp only [Bool.false_eq_true, ite_false]; exact ⟨by omega, fun h => by omega⟩

theorem low13_b (L : G14 g' H) (S : Sim13 H Bc h f col) (hf : f ≠ 1) (hh : h = 7 ∨ h = 9 ∨ h = 11) (h6 : Bc 6 = 1)
    (h9 : 9 ≤ h → Bc 7 ≠ 1 ∧ Bc 8 = 1) (h11 : 11 ≤ h → Bc 9 ≠ 1 ∧ Bc 10 = 1) (hB : ∀ r, Bc' r = 1 ↔ r < 7 ∧ Bc r = 1) :
    ColMatch g' 0 H Bc' 7 f 0 col := by
  have eR := L.R
  have eC := L.C
  have hlo := S.lo
  have hd : ∀ y, 7 ≤ y → y < h → (cl col y = 2 ↔ (y - 7) % 2 = 1) := by
    intro y a b
    rw [S.base y b]
    have : y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd h (h9 (by omega)).1, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => (h9 (by omega)).2⟩
    · exact ⟨fun h => absurd h (h11 (by omega)).1, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => (h11 (by omega)).2⟩
  refine ⟨0, 5, 7, ?_, fun r hr h1 => (by have := ((hB r).mp h1).1; omega), fun h => absurd rfl h, L.hT (by omega), fun h => (by cases h), by omega, S.hi,
    fun y h1 h2 => ?_, fun _ y a b _ => ?_, fun h' => (by omega), ?_, fun _ => ⟨by omega, fun _ => rfl⟩⟩
  · unfold Shape; rw [eR]
    exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl, (hB 6).mpr ⟨by omega, h6⟩⟩⟩)
  · rw [hB]; rw [S.base y (by omega)]; exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
  · rw [eR] at a ⊢
    have : y = 6 := by omega
    subst this
    rw [S.base 6 (by omega)]
    exact ⟨fun _ => Or.inr (Or.inl ⟨by omega, by omega, by decide⟩), fun _ => h6⟩
  · refine tail_down (h' := 7) eR eC (by omega) (by omega) (Or.inl (by decide)) hd hlo hf (fun h0 => ?_) (S.t2 hf)
    have := S.open_len h0 (by omega)
    exact ⟨fun _ => by simp only [ite_true]; omega, fun h => absurd (Or.inr (Or.inl rfl)) h⟩

theorem low13_c (L : G14 g' H) (S : Sim13 H Bc h f col) (hf : f ≠ 1) (hh : h = 8 ∨ h = 10) (h6 : Bc 6 ≠ 1) (h7 : Bc 7 = 1)
    (h10 : 10 ≤ h → Bc 8 ≠ 1 ∧ Bc 9 = 1) (hB : ∀ r, Bc' r = 1 ↔ r < 6 ∧ Bc r = 1) : ColMatch g' 0 H Bc' 6 f 0 col := by
  have eR := L.R
  have eC := L.C
  have hlo := S.lo
  have hf2 : f ≠ 2 := by rcases S.t2 hf with a | a <;> omega
  have hd : ∀ y, 6 ≤ y → y < h → (cl col y = 2 ↔ (y - 6) % 2 = 1) := by
    intro y a b
    rw [S.base y b]
    have : y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd h h6, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => h7⟩
    · exact ⟨fun h => absurd h (h10 (by omega)).1, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => (h10 (by omega)).2⟩
  refine ⟨0, 5, 6, ?_, fun r hr h1 => (by have := ((hB r).mp h1).1; omega), fun h => absurd rfl h, L.hT (by omega), fun h => (by cases h), by omega, S.hi,
    fun y h1 h2 => ?_, fun h' => (by omega), fun h' => (by omega), ?_, fun _ => ⟨by omega, fun _ => rfl⟩⟩
  · unfold Shape; rw [eR]; exact Or.inl ⟨by omega, rfl, rfl⟩
  · rw [hB]; rw [S.base y (by omega)]; exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
  · refine tail_down (h' := 6) eR eC (by omega) (by omega) (Or.inr hf2) hd hlo hf (fun h0 => ?_) (S.t2 hf)
    have := S.open_len h0 (by omega)
    exact ⟨fun _ => by split <;> omega, fun h => absurd (Or.inl rfl) h⟩

theorem low13_d (L : G14 g' H) (S : Sim13 H Bc h f col) (hf : f ≠ 1) (hh : h = 9 ∨ h = 11) (h6 : Bc 6 ≠ 1) (h7 : Bc 7 = 1) (h8 : Bc 8 = 1)
    (h11 : 11 ≤ h → Bc 9 ≠ 1 ∧ Bc 10 = 1) (hB : ∀ r, Bc' r = 1 ↔ r < 6 ∧ Bc r = 1) : ColMatch g' 0 H Bc' 7 f 1 col := by
  have eR := L.R
  have eC := L.C
  have hlo := S.lo
  have hd : ∀ y, 9 ≤ y → y < h → (cl col y = 2 ↔ (y - 9) % 2 = 1) := by
    intro y a b
    rw [S.base y b]
    have : y = 9 ∨ y = 10 := by omega
    rcases this with rfl | rfl
    · exact ⟨fun h => absurd h (h11 (by omega)).1, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => (h11 (by omega)).2⟩
  refine ⟨2, 5, 9, ?_, fun r hr h1 => (by have := ((hB r).mp h1).1; omega), fun _ j _ h1 => (by have := ((hB _).mp h1).1; omega), L.hT (by omega),
    fun _ h => (by omega), by omega, S.hi,
    fun y h1 h2 => ?_, fun _ y a b _ => ?_, fun h' => (by omega), ?_, fun _ => ⟨by omega, fun _ => rfl⟩⟩
  · unfold Shape; rw [eR]
    exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr ⟨rfl, Or.inl ⟨rfl, by omega, by omega, by omega, rfl⟩⟩⟩)
  · rw [hB]; rw [S.base y (by omega)]; exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  · rw [eR] at a ⊢
    rw [S.base y (by omega)]
    have : y = 6 ∨ y = 7 ∨ y = 8 := by omega
    unfold blkB
    rcases this with rfl | rfl | rfl
    · exact ⟨fun h => absurd h h6, fun h => by omega⟩
    · exact ⟨fun _ => Or.inl ⟨by omega, by omega⟩, fun _ => h7⟩
    · exact ⟨fun _ => Or.inr (Or.inl ⟨by omega, by omega, by omega⟩), fun _ => h8⟩
  · refine tail_down (h' := 7) eR eC (by omega) (by omega) (Or.inl (by decide)) hd hlo hf (fun h0 => ?_) (S.t2 hf)
    have := S.open_len h0 (by omega)
    exact ⟨fun _ => by simp only [ite_true]; omega, fun h => absurd (Or.inr (Or.inl rfl)) h⟩

/-- 四行花纹对应的 `e`。 -/
theorem pat4_e (hp : Pat4 Bc) : ∃ e, (e = 4 ∨ e = 0) ∧ ∀ j, j < 4 → (Bc (6 + j) = 1 ↔ blkB e 5 j) := by
  have fin4 : ∀ {P : Nat → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ j, j < 4 → P j := by
    intro P a b c d j hj
    match j, hj with
    | 0, _ => exact a
    | 1, _ => exact b
    | 2, _ => exact c
    | 3, _ => exact d
    | _ + 4, h => omega
  rcases hp with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · refine ⟨4, Or.inl rfl, fin4 ?_ ?_ ?_ ?_⟩
    · exact ⟨fun h => absurd h a, fun h => by unfold blkB at h; omega⟩
    · exact ⟨fun _ => by unfold blkB; omega, fun _ => b⟩
    · exact ⟨fun h => absurd h c, fun h => by unfold blkB at h; omega⟩
    · exact ⟨fun _ => by unfold blkB; omega, fun _ => d⟩
  · refine ⟨0, Or.inr rfl, fin4 ?_ ?_ ?_ ?_⟩
    · exact ⟨fun _ => by unfold blkB; omega, fun _ => a⟩
    · exact ⟨fun h => absurd h b, fun h => by unfold blkB at h; omega⟩
    · exact ⟨fun _ => by unfold blkB; omega, fun _ => c⟩
    · exact ⟨fun h => absurd h d, fun h => by unfold blkB at h; omega⟩

/-- 封列之后尾段照旧（`h ≥ 11`）。 -/
theorem tail_seal (hR : g'.R = 6) (hC : g'.CAP = 14) (S : Sim13 H Bc h f col) (hf : f ≠ 1) (hh : 11 ≤ h) {f' : Nat}
    (hf' : (h = 11 ∧ f' = f) ∨ (12 ≤ h ∧ ((f = 0 ∧ f' = 3) ∨ (f ≠ 0 ∧ f' = f)))) : Tail g' 0 H h f' h col.length (cl col) := by
  have hhi := S.h13
  have hf1 : f' ≠ 1 := by omega
  refine tail_down hR hC (Nat.le_refl _) (by omega) ?_ (fun y a b => by omega) S.lo hf1 (fun h0 => ?_) ?_
  · rcases S.t2 hf with a | a
    · right; omega
    · left; exact a.2.1
  · have h11 : h = 11 := by omega
    have hn := S.open_len (by omega) (by omega)
    exact ⟨fun h => by unfold InB at h; omega, fun _ _ => hn⟩
  · rcases S.t2 hf with a | a
    · refine Or.inl ⟨by omega, a.2⟩
    · refine Or.inr ⟨by omega, a.2⟩

theorem low13_e (L : G14 g' H) (S : Sim13 H Bc h f col) {f' : Nat} (hf : f ≠ 1) (hh : 11 ≤ h)
    (hf' : (h = 11 ∧ f' = f) ∨ (12 ≤ h ∧ ((f = 0 ∧ f' = 3) ∨ (f ≠ 0 ∧ f' = f)))) (hp : Pat4 Bc) (hB : ∀ r, Bc' r = 1 ↔ Bc r = 1) :
    ColMatch g' 0 H Bc' h f' 0 col := by
  have eR := L.R
  have eC := L.C
  have hlo := S.lo
  have h13 := S.h13
  obtain ⟨e, he, hbl⟩ := pat4_e hp
  refine ⟨e, 5, h, ?_, fun r hr h1 => S.occ r hr ((hB r).mp h1), fun h => absurd rfl h, L.hT (by omega), fun h => (by cases h), by omega, S.hi,
    fun y h1 h2 => ?_, fun _ y a b d => ?_, fun _ y a b => ?_, tail_seal eR eC S hf hh hf', fun _ => ⟨by omega, fun _ => rfl⟩⟩
  · unfold Shape; rw [eR]
    refine Or.inr (Or.inr (Or.inr ⟨by omega, rfl, Or.inl ⟨rfl, ?_, fun j hj => ?_⟩⟩))
    · rcases he with he | he
      · exact Or.inl ⟨he, rfl⟩
      · exact Or.inr (Or.inl ⟨he, rfl⟩)
    · rw [hB]; exact hbl j hj
  · rw [hB]; exact S.base y h1
  · rw [eR] at a d ⊢
    rw [S.base y b]
    have := hbl (y - 6) (by omega)
    rwa [show 6 + (y - 6) = y by omega] at this
  · rw [hB, show y - 2 * 0 = y by omega]; exact S.base y (by omega)

theorem low13_f (L : G14 g' H) (S : Sim13 H Bc h f col) {f' : Nat} (hf : f ≠ 1) (hh : 12 ≤ h) (hf' : (f = 0 ∧ f' = 3) ∨ (f ≠ 0 ∧ f' = f))
    (h6 : Bc 6 ≠ 1) (h7 : Bc 7 = 1) (h8 : Bc 8 = 1) (h9 : Bc 9 ≠ 1) (h10 : Bc 10 = 1)
    (hB : ∀ r, Bc' r = 1 ↔ Bc r = 1 ∧ ¬ (6 ≤ r ∧ r < 10)) : ColMatch g' 0 H Bc' h f' 1 col := by
  have eR := L.R
  have eC := L.C
  have hlo := S.lo
  have h13 := S.h13
  refine ⟨2, 5, h, ?_, fun r hr h1 => S.occ r hr ((hB r).mp h1).1, fun _ j hj h1 => (by rw [eR] at h1; exact ((hB _).mp h1).2 ⟨by omega, by omega⟩),
    L.hT (by omega), fun _ _ _ => (by rw [eR]; exact (hB 10).mpr ⟨h10, by omega⟩), by omega, S.hi,
    fun y h1 h2 => ?_, fun _ y a b d => ?_, fun _ y a b => ?_, tail_seal eR eC S hf (by omega) (Or.inr ⟨hh, hf'⟩), fun _ => ⟨by omega, fun _ => rfl⟩⟩
  · unfold Shape; rw [eR]
    exact Or.inr (Or.inr (Or.inr ⟨by omega, rfl, Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega, rfl⟩)⟩))
  · rw [hB, S.base y h1]; exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩
  · rw [eR] at a d ⊢
    rw [S.base y b]
    have : y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 := by omega
    unfold blkB
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd h h6, fun h => by omega⟩
    · exact ⟨fun _ => Or.inl ⟨by omega, by omega⟩, fun _ => h7⟩
    · exact ⟨fun _ => Or.inr (Or.inl ⟨by omega, by omega, by omega⟩), fun _ => h8⟩
    · exact ⟨fun h => absurd h h9, fun h => by omega⟩
  · rw [eR] at a
    rw [hB, show y - 2 * 0 = y by omega, S.base y (by omega)]; exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩

theorem low13_g (L : G14 g' H) (S : Sim13 H Bc h f col) (hf : f = 1) (hp : Pat4 Bc) (hB : ∀ r, Bc' r = 1 ↔ Bc r = 1 ∨ (h ≤ 12 ∧ r = 12)) :
    ColMatch g' 0 H Bc' 14 1 0 col := by
  have eR := L.R
  have eC := L.C
  have h13 := S.h13
  obtain ⟨hn, hh, ht⟩ : col.length = H ∧ 12 ≤ h ∧ (∀ y, h ≤ y → y < col.length → (cl col y = 2 ↔ y % 2 = 0)) := by
    rcases S.tail with a | a | a
    · omega
    · omega
    · exact a.2
  have hH : 14 ≤ H := by rcases L.md with a | a <;> omega
  obtain ⟨e, he, hbl⟩ := pat4_e hp
  have hocc := S.occ
  have hup : ∀ y, y < 14 → (cl col y = 2 ↔ Bc' y = 1) := by
    intro y hy
    rw [hB]
    by_cases h1 : y < h
    · rw [S.base y h1]
      constructor
      · exact Or.inl
      · rintro (h | h)
        · exact h
        · omega
    · rw [ht y (by omega) (by omega)]
      have ho := hocc y (by omega)
      constructor
      · intro h2; right; omega
      · rintro (h | h)
        · exact absurd h ho
        · omega
  refine ⟨e, 5, 14, ?_, fun r hr h1 => ?_, fun h => absurd rfl h, L.hT (by omega), fun h => (by cases h), by omega, S.hi,
    fun y h1 h2 => hup y h1, fun _ y a b d => ?_, fun _ y a b => ?_, tail_full eC hn (fun y a b => ht y (by omega) b), fun _ => ⟨by omega, fun _ => rfl⟩⟩
  · unfold Shape; rw [eR]
    refine Or.inr (Or.inr (Or.inr ⟨by omega, rfl, Or.inl ⟨rfl, ?_, fun j hj => ?_⟩⟩))
    · rcases he with he | he
      · exact Or.inl ⟨he, rfl⟩
      · exact Or.inr (Or.inl ⟨he, rfl⟩)
    · rw [← hbl j hj, hB]; exact ⟨fun h => h.resolve_right (by omega), Or.inl⟩
  · rcases (hB r).mp h1 with h | h
    · exact hocc r (by omega) h
    · omega
  · rw [eR] at a d ⊢
    rw [S.base y (by omega)]
    have := hbl (y - 6) (by omega)
    rwa [show 6 + (y - 6) = y by omega] at this
  · rw [show y - 2 * 0 = y by omega]; exact hup y (by omega)

theorem colLow13 (L : G14 g' H) (M : ColMatch g13 0 H Bc h f 0 col) (hL : Low13 Bc h f Bc' h' f' m') : ColMatch g' 0 H Bc' h' f' m' col := by
  obtain ⟨e, fr, G0, M⟩ := M
  have S := sim13 M
  cases hL with
  | a hf hh hB => exact low13_a L S hf hh hB
  | b hf hh h6 h9 h11 hB => exact low13_b L S hf hh h6 h9 h11 hB
  | c hf hh h6 h7 h10 hB => exact low13_c L S hf hh h6 h7 h10 hB
  | d hf hh h6 h7 h8 h11 hB => exact low13_d L S hf hh h6 h7 h8 h11 hB
  | e _ hf hh hf' hp hB => exact low13_e L S hf hh hf' hp hB
  | f _ hf hh hf' h6 h7 h8 h9 h10 hB => exact low13_f L S hf hh hf' h6 h7 h8 h9 h10 hB
  | g hf hp hB => exact low13_g L S hf hp hB

/-- 中柱落一对之后的写法。 -/
theorem center13 (L : G14 g' H) (S : Sim13 H Bc 11 0 col) (hB : ∀ r, Bc r = 1 ↔ r < 11 ∧ r % 2 = 0) (hB' : ∀ r, Bc' r = 1 ↔ r < 13 ∧ r % 2 = 0) (hH : 13 ≤ H) :
    col.length = 11 ∧ ColMatch g' 0 H Bc' 13 0 0 ((col ++ [.white]) ++ [.black]) := by
  have eR := L.R
  have eC := L.C
  have hn := S.open_len rfl (by omega)
  have hL : ((col ++ [Player.white]) ++ [Player.black]).length = col.length + 2 := by simp
  have hc : ∀ y, y < 13 → (cl ((col ++ [Player.white]) ++ [Player.black]) y = 2 ↔ Bc' y = 1) := by
    intro y hy
    rw [hB']
    by_cases h1 : y < 11
    · rw [cl_app_lt (by rw [len_app]; omega), cl_app_lt (by omega), S.base y h1, hB]; omega
    · by_cases h2 : y = 11
      · subst h2
        have : cl ((col ++ [Player.white]) ++ [Player.black]) 11 = 1 := by
          rw [cl_app_lt (by rw [len_app]; omega), cl_app_eq (by omega)]; rfl
        rw [this]; omega
      · have h3 : y = 12 := by omega
        subst h3
        have : cl ((col ++ [Player.white]) ++ [Player.black]) 12 = 2 := by
          rw [cl_app_eq (by rw [len_app]; omega)]; rfl
        rw [this]; omega
  refine ⟨hn, 0, 5, 13, ?_, fun r hr h1 => (by have := ((hB' r).mp h1).1; omega), fun h => absurd rfl h, L.hT (by omega), fun h => (by cases h), by omega, by omega,
    fun y h1 h2 => hc y h1, fun _ y a b d => ?_, fun _ y a b => ?_, ?_, fun _ => ⟨by omega, fun _ => rfl⟩⟩
  · unfold Shape; rw [eR]
    refine Or.inr (Or.inr (Or.inr ⟨by omega, rfl, Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), fun j hj => ?_⟩⟩))
    rw [hB']; unfold blkB; omega
  · rw [eR] at a d ⊢
    rw [hc y b, hB']; unfold blkB; omega
  · rw [show y - 2 * 0 = y by omega]; exact hc y (by omega)
  · unfold Tail
    rw [eR, hL, hn]
    exact Or.inl ⟨Or.inl rfl, by omega, fun y h2 h3 => by omega, fun _ => ⟨fun h2 => by unfold InB at h2; omega, fun _ _ => rfl⟩⟩

end

/-- 中心对前后两个状态的关系。 -/
structure LowS13 (s s' : ASt) : Prop where
  h3 : s.h 3 = 11
  f3 : s.f 3 = 0
  m0 : ∀ c, s.m c = 0
  B3 : ∀ r, s.B 3 r = 1 ↔ r < 11 ∧ r % 2 = 0
  h3' : s'.h 3 = 13
  f3' : s'.f 3 = 0
  m3' : s'.m 3 = 0
  B3' : ∀ r, s'.B 3 r = 1 ↔ r < 13 ∧ r % 2 = 0
  oth : ∀ c, c < 7 → c ≠ 3 → Low13 (s.B c) (s.h c) (s.f c) (s'.B c) (s'.h c) (s'.f c) (s'.m c)

/-- **`check13` 的中心对。** -/
theorem openW_pair13 {N : Nat} {s s' : ASt} (hS : LowS13 s s')
    (hA : ∃ g', g'.Ok ∧ g'.known = false ∧ g'.CAP = 14 ∧ g'.R = 6 ∧ ∀ N', WinN g' N' s')
    (hB : ∃ g', g'.Ok ∧ g'.known = true ∧ g'.T = 14 ∧ g'.R = 6 ∧ ∀ N', WinN g' N' s') : OpenW g13 N s 3 := by
  intro k H b h7 hH hM ht hl hnw1 hnb hN
  obtain ⟨hk, hH14⟩ := g13_k hH
  subst hk
  have H2 := hH.H2
  have hv := hM.valid
  have e3 : (⟨3, h7⟩ : Fin 7) = 3 := rfl
  rw [e3] at hl hnw1 ⊢
  have fin : ∀ g', G14 g' H → HOk g' 0 H → (∀ N', WinN g' N' s') → Won H (play b 3 .white) := by
    intro g' L hH' hW
    have hc := hM 3 (by omega)
    rw [hS.h3, hS.f3, hS.m0] at hc
    obtain ⟨e, fr, G0, M⟩ := hc
    obtain ⟨hlen, hc'⟩ := center13 (Bc' := s'.B 3) L (sim13 M) hS.B3 hS.B3' (by omega)
    have hM' : Matches g' 0 H s' (play (play b 3 .white) 3 .black) := by
      intro c hc
      by_cases h3 : c = 3
      · subst h3
        have e1 : colN (play (play b 3 .white) 3 .black) 3 = (colN b 3 ++ [.white]) ++ [.black] := by
          have a := colN_play_eq (b := play b 3 .white) (c0 := 3) (p := .black)
          have b' := colN_play_eq (b := b) (c0 := 3) (p := .white)
          exact a.trans (by rw [show colN (play b 3 .white) (3 : Fin 7).val = _ from b']; rfl)
        rw [e1, hS.h3', hS.f3', hS.m3']; exact hc'
      · rw [colN_play_ne h3, colN_play_ne h3]
        have := hM c hc
        rw [hS.m0] at this
        exact colLow13 L this (hS.oth c hc h3)
    have hv1 := valid_play (p := .white) hv hl
    have ht1 := black_move (c := 3) ht
    have hlen : (b 3).length = 11 := hlen
    have hl1 : Legal H (play b 3 .white) 3 := by
      unfold Legal; rw [play_eq, List.length_append, List.length_singleton]; omega
    refine won_step_black ht1 hnw1 hl1 ?_
    exact hW (empties H (play (play b 3 .white) 3 .black)) 0 H _ hH' hM' (white_move ht1) (no_white_play_black hnw1) (Nat.le_refl _)
  by_cases hcase : H = 14
  · obtain ⟨g', a1, a2, a3, a4, a5⟩ := hB
    have h1 := a1.kn a2
    exact fin g' ⟨a4, by omega, Or.inl ⟨a2, a3, hcase⟩⟩ ⟨H2, fun _ => by omega, fun h => (by rw [a2] at h; cases h), fun _ => rfl⟩ a5
  · obtain ⟨g', a1, a2, a3, a4, a5⟩ := hA
    have h1 := a1.un a2
    exact fin g' ⟨a4, a3, Or.inr ⟨a2, by omega⟩⟩ ⟨H2, fun h => (by rw [a2] at h; cases h), fun _ => by omega, fun _ => rfl⟩ a5

end C4W7.Block
