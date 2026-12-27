import C4W7.Block.Br78f

/-!
# 接检查器（七）：`checkReply78` 通过 ⇒ 黑有应手 (`C4W7.Block.Br78g`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core

variable {g : BCfg} {dag : C78Dag} {limit tB tH fresh : Nat}

theorem cs_add {B c0 r0 c r : Nat} (h : r0 < 19) :
    Cs (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c0) r0))) c r ↔ Cs B c r ∨ (c = c0 ∧ r = r0) := by
  rw [cs_lor, cs_bit h]

theorem add_ne {B c0 r0 : Nat} (h : r0 < 19) : ∀ d r, d ≠ c0 → (Cs (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c0) r0))) d r ↔ Cs B d r) :=
  fun d r hne => by rw [cs_add h]; exact ⟨fun h => h.resolve_right fun h => hne h.1, Or.inl⟩

theorem add_eq {B c0 r0 : Nat} (h : r0 < 19) : ∀ r, Cs (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c0) r0))) c0 r ↔ Cs B c0 r ∨ r = r0 :=
  fun r => by rw [cs_add h]; exact ⟨fun h => h.imp id And.right, fun h => h.imp id fun h => ⟨rfl, h⟩⟩

/-- 本节共用的假设。 -/
structure RH (g : BCfg) (dag : C78Dag) (limit tB tH fresh : Nat) : Prop where
  ok : g.Ok
  c : CfgR g dag.cfg
  k : g.known = true
  t : TV g dag.cfg tB tH fresh
  l : limit ≤ dag.numNodes

abbrev QD (g : BCfg) (dag : C78Dag) : ASt → Prop := QT g dag.chunkLog dag.stateDepth dag.stateTree dag.numNodes

theorem drop_ok (H : RH g dag limit tB tH fresh) {sealM r ps ps' : Nat} (hr : r < 7) (h : dropF dag limit tB tH fresh sealM r ps = some ps') :
    Reply g (QD g dag) (dec tB tH) fresh := by
  have hC := (H.ok.kn H.k).1
  have h18 := H.c.T18
  unfold dropF at h
  split at h
  · cases h
  · rename_i ho
    rw [Bool.not_eq_true', Bool.not_eq_false] at ho
    obtain ⟨o1, o2, o3, o4⟩ := open_ok H.c hC H.t hr ho
    split at h
    · cases h
    · rename_i uH hs
      obtain ⟨s1, s2, s3⟩ := set_seal (by show colH9 tH r + 1 < 32; omega) (by omega) (colM9_lt _ _) hs
      refine .drop r _ o1 (mkUpd hr (add_ne (by omega)) (fun r' => ?_) s1 s2 s3) (child_ok H.l (bd_lor H.t.bd (bd_bit hr (by omega))) h)
      rw [add_eq (by omega), dec_B]; exact Iff.rfl

theorem flip_ok (H : RH g dag limit tB tH fresh) {sealM d ps ps' : Nat} (hd : d < 7) (h : flipF dag limit tB tH fresh sealM d ps = some ps') :
    Reply g (QD g dag) (dec tB tH) fresh := by
  unfold flipF at h
  split at h
  · cases h
  · rename_i ho
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at ho
    obtain ⟨⟨⟨_, o1⟩, o2⟩, _⟩ := ho
    have o1 := live_t.mp o1
    have o2 := odd_t.mp o2
    split at h
    · cases h
    · rename_i uH hs
      obtain ⟨s1, s2, s3⟩ := set_seal (colH9_lt _ _) (by omega) (colM9_lt _ _) hs
      refine .flip d _ hd o1.1 o2 (mkUpd hd (fun _ _ _ => Iff.rfl) (fun r' => ?_) s1 s2 s3) (child_ok H.l H.t.bd h)
      rw [dec_B]

theorem fourChild_ok (H : RH g dag limit tB tH fresh) {cB cH ps ps' : Nat} (hB : Bd cB) (h : fourChild dag limit cB cH ps = some ps') :
    QD g dag (dec cB cH) := four_or_child H.c H.l hB h

/-- 封列之后连改两次同一列。 -/
theorem seal_set2 {tH bH c h1 h' m' mask : Nat} (_hc : c < 7) (h0 : colF9 tH c = 0) (hh1 : h1 < 32) (hh : h' < 32) (hm : m' < 4)
    (h : applySealMask9 tH mask = some bH) : ∀ d, d < 7 →
    (colH9 (setColHFM (setColHFM bH c h1 (colF9 bH c) (colM9 bH c)) c h' (colF9 bH c) m') d = if d = c then h' else colH9 tH d) ∧
    (FS (if d = c then 0 else colF9 tH d) (colF9 (setColHFM (setColHFM bH c h1 (colF9 bH c) (colM9 bH c)) c h' (colF9 bH c) m') d)) ∧
    (colM9 (setColHFM (setColHFM bH c h1 (colF9 bH c) (colM9 bH c)) c h' (colF9 bH c) m') d = if d = c then m' else colM9 tH d) := by
  intro d hd
  have hf := colF9_lt bH c
  have hm1 := colM9_lt bH c
  rw [colH9_set hh hf hm, colH9_set hh1 hf hm1, colF9_set hh hf hm, colF9_set hh1 hf hm1, colM9_set hh hf hm, colM9_set hh1 hf hm1]
  by_cases hdd : d = c
  · subst hdd
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    have := (seal_ok h d hd).2.2; rw [h0] at this; exact ⟨rfl, this, rfl⟩
  · simp only [hdd, ite_false]
    exact ⟨(seal_ok h d hd).1, (seal_ok h d hd).2.2, (seal_ok h d hd).2.1⟩

theorem late_ok (H : RH g dag limit tB tH fresh) {sealM d ps ps' : Nat} (hd : d < 7) (h : lateF dag limit tB tH fresh sealM d ps = some ps') :
    Reply g (QD g dag) (dec tB tH) fresh := by
  have hR := H.c.R12
  have h18 := H.c.T18
  unfold lateF at h
  dsimp only at h
  split at h
  · cases h
  · rename_i ho
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at ho
    obtain ⟨⟨⟨_, o1⟩, o2⟩, o3⟩ := ho
    have o0 := (ib_ok H.c o1).1
    have o2 := beq_t.mp o2
    have o3 := beq_t.mp o3
    have eR := H.c.R
    rw [eR] at h o2
    split at h
    · cases h
    · rename_i bH hs
      have hsd := seal_ok hs d hd
      have e1 : Nat.add g.R 1 = g.R + 1 := rfl
      have e3 : Nat.add g.R 3 = g.R + 3 := rfl
      have e4 : Nat.add g.R 4 = g.R + 4 := rfl
      have e5 : Nat.add g.R 5 = g.R + 5 := rfl
      rw [e1, e3, e4, e5] at h
      split at h
      · cases h
      · rename_i ps3 q1
        split at h
        · cases h
        · rename_i ps4 q2
          have k1 := fourChild_ok H (bd_lor H.t.bd (bd_bit hd (by omega))) q1
          have k3 := child_ok (g := g) H.l H.t.bd h
          obtain ⟨a, ea, ba, ca⟩ := climb_spec (B := tB) (x := bH) (R := g.R) (c := d) (last := g.R + 3) (by omega) (by omega) hd
          rw [ea] at q2; dsimp only at q2
          have k2 := fourChild_ok H (bd_lor (bd_lor H.t.bd ba) (bd_bit hd (by omega))) q2
          rw [hsd.1, hsd.2.1, o2, o3] at ca
          obtain ⟨s1, s2, s3⟩ := seal_set (h' := g.R + 1) (m' := 0) hd o0 (by omega) (by omega) hs
          obtain ⟨t1, t2, t3⟩ := seal_set (h' := g.R + 1) (m' := 1) hd o0 (by omega) (by omega) hs
          have u2 := seal_set2 (h1 := g.R + 3 + 1) (h' := g.R + 5) (m' := 0) hd o0 (by omega) (by omega) (by omega) hs
          refine .late d _ _ _ hd o0 o2 (mkUpd hd (add_ne (by omega)) (fun r' => ?_) s1 s2 s3) k1
            ((dec (Nat.lor (Nat.lor tB a) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) (g.R + 4)))) 0).B d) ?_
            (mkUpd hd ?_ (fun r' => ?_) ?_ ?_ ?_) k2 (mkUpd hd (fun _ _ _ => Iff.rfl) (fun r' => ?_) t1 t2 t3) k3
          · rw [add_eq (by omega), dec_B]
          · intro r'
            rw [dec_B, add_eq (by omega), cs_lor, ca]
            have eh : (dec tB tH).h d = colH9 tH d := rfl
            have em : (dec tB tH).m d = colM9 tH d := rfl
            rw [dec_B, eh, em, o2, o3]
            constructor
            · rintro ((h | h) | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨h.2.1, by omega, h.2.2.2.1, h.2.2.2.2⟩)
              · exact Or.inr (Or.inr ⟨by omega, h, rfl⟩)
            · rintro (h | h | h)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr ⟨rfl, h.1, by omega, h.2.2.1, h.2.2.2⟩)
              · exact Or.inr h.2.1
          · intro d' r' hne
            rw [add_ne (by omega) d' r' hne, cs_lor, ca]
            exact ⟨fun h => h.resolve_right fun h => hne h.1, Or.inl⟩
          · rw [dec_B]
          · exact fun d' hd' => (u2 d' hd').1
          · exact fun d' hd' => (u2 d' hd').2.1
          · exact fun d' hd' => (u2 d' hd').2.2
          · rw [dec_B]

theorem free_ok (H : RH g dag limit tB tH fresh) {sealM d ps ps' : Nat} (hd : d < 7) (hfr : g.free = true)
    (h : freeF dag limit tB tH fresh sealM d ps = some ps') : Reply g (QD g dag) (dec tB tH) fresh := by
  have hR := H.c.R12
  have h18 := H.c.T18
  unfold freeF at h
  dsimp only at h
  split at h
  · cases h
  · rename_i ho
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at ho
    obtain ⟨⟨_, o1⟩, o2⟩ := ho
    have o0 := (ib_ok H.c o1).1
    have o2 := beq_t.mp o2
    have eR := H.c.R
    have e1 : Nat.add g.R 1 = g.R + 1 := rfl
    have e2 : Nat.add g.R 2 = g.R + 2 := rfl
    have e4 : Nat.add g.R 4 = g.R + 4 := rfl
    have e5 : Nat.add g.R 5 = g.R + 5 := rfl
    have e6 : Nat.add g.R 6 = g.R + 6 := rfl
    rw [eR, e1] at o2
    rw [eR, e1, e2, e4, e5, e6] at h
    have m2 : colM9 tH d ≤ 1 := by have := H.t.m2 d hd; omega
    split at h
    · cases h
    · rename_i bH hs
      have hsd := seal_ok hs d hd
      split at h
      · cases h
      · rename_i ps3 q1
        split at h
        · cases h
        · rename_i ps4 q2
          have k3 := child_ok (g := g) H.l (bd_sub H.t.bd) h
          obtain ⟨a, ea, ba, ca⟩ := climb_spec (B := tB) (x := bH) (R := g.R) (c := d) (last := g.R + 4) (by omega) (by omega) hd
          rw [ea] at q2; dsimp only at q2
          have k2 := fourChild_ok H (bd_lor (bd_lor H.t.bd ba) (bd_bit hd (by omega))) q2
          rw [hsd.1, hsd.2.1, o2] at ca
          have hm4 := colM9_lt tH d
          have em3 : Nat.lor (colM9 tH d) 2 = colM9 tH d + 2 := by
            rcases (by omega : colM9 tH d = 0 ∨ colM9 tH d = 1) with h | h <;> rw [h] <;> rfl
          rw [em3] at k3
          obtain ⟨s1, s2, s3⟩ := seal_set (h' := g.R + 2) (m' := 0) hd o0 (by omega) (by omega) hs
          obtain ⟨t1, t2, t3⟩ := seal_set (h' := g.R + 2) (m' := colM9 tH d + 2) hd o0 (by omega) (by omega) hs
          have u2 := seal_set2 (h1 := g.R + 4 + 1) (h' := g.R + 6) (m' := colM9 tH d) hd o0 (by omega) (by omega) hm4 hs
          refine .free d (dec (Nat.lor tB (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) (g.R + 1)))) (setColHFM bH d (g.R + 2) (colF9 bH d) 0)) _ _
            hfr hd o0 o2 (fun hm0 => ⟨mkUpd hd (add_ne (by omega)) (fun r' => ?_) s1 s2 s3, ?_⟩)
            ((dec (Nat.lor (Nat.lor tB a) (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 d) (g.R + 5)))) 0).B d) ?_
            (mkUpd hd ?_ (fun r' => ?_) ?_ ?_ ?_) k2 (mkUpd hd (fun d' r' hne => ?_) (fun r' => ?_) t1 t2 t3) k3
          · rw [add_eq (by omega), dec_B]
          · have hm0 : colM9 tH d = 0 := hm0
            rw [ite_eq_right (by rw [hm0]; decide)] at q1
            exact fourChild_ok H (bd_lor H.t.bd (bd_bit hd (by omega))) q1
          · intro r'
            rw [dec_B, add_eq (by omega), cs_lor, ca]
            have eh : (dec tB tH).h d = colH9 tH d := rfl
            have em : (dec tB tH).m d = colM9 tH d := rfl
            rw [dec_B, eh, em, o2]
            constructor
            · rintro ((h | h) | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨h.2.1, by omega, h.2.2.2.1, h.2.2.2.2⟩)
              · exact Or.inr (Or.inr ⟨by omega, h, rfl⟩)
            · rintro (h | h | h)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr ⟨rfl, h.1, by omega, h.2.2.1, h.2.2.2⟩)
              · exact Or.inr h.2.1
          · intro d' r' hne
            rw [add_ne (by omega) d' r' hne, cs_lor, ca]
            exact ⟨fun h => h.resolve_right fun h => hne h.1, Or.inl⟩
          · rw [dec_B]
          · exact fun d' hd' => (u2 d' hd').1
          · exact fun d' hd' => (u2 d' hd').2.1
          · exact fun d' hd' => (u2 d' hd').2.2
          · rw [cs_sub_land, cs_bit (by omega)]
            exact ⟨And.left, fun h => ⟨h, fun h' => hne h'.1⟩⟩
          · rw [cs_sub_land, cs_bit (by omega), dec_B]
            exact ⟨fun h => ⟨h.1, fun h' => h.2 ⟨rfl, h'⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.2⟩⟩

/-- **黑的应手检查通过 ⇒ `Reply`。** -/
theorem reply_ok (H : RH g dag limit tB tH fresh) {chg : Bool} {earlyIn ps ps' : Nat}
    (hE : chg = false → earlyIn = earlyF dag.cfg tB (colH9 tH))
    (h : checkReply78 dag limit chg earlyIn tB tH fresh ps = some ps') : Reply g (QD g dag) (dec tB tH) fresh := by
  have hC := (H.ok.kn H.k).1
  rw [reply_eq] at h
  unfold replyF at h
  have eE : (if !chg then earlyIn else earlyF dag.cfg tB (colH9 tH)) = earlyF dag.cfg tB (colH9 tH) := by
    cases chg
    · exact hE rfl
    · rfl
  dsimp only at h
  rw [eE] at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · rename_i ho
        simp only [Bool.or_eq_true, not_or, ble_t, Bool.not_eq_true', Bool.not_eq_false] at ho
        have hd := Nat.lt_of_not_le ho.1
        obtain ⟨o1, o2, o3, o4⟩ := open_ok H.c hC H.t hd ho.2
        split at h
        · cases h
        · rename_i hv
          exact .imm _ o1 (vNow H.c H.t.bd hd hv o2).2.2
    · split at h
      · rename_i hr
        exact drop_ok H (ble_t.mp hr) h
      · rename_i hr1
        split at h
        · rename_i hr
          have hr : Nat.land ps 31 + 1 ≤ 14 := ble_t.mp hr
          exact flip_ok H (by show Nat.land ps 31 - 7 < 7; omega) h
        · split at h
          · rename_i hr
            have hr : Nat.land ps 31 + 1 ≤ 21 := ble_t.mp hr
            exact late_ok H (by show Nat.land ps 31 - 14 < 7; omega) h
          · split at h
            · rename_i hr
              rw [Bool.and_eq_true, H.c.free] at hr
              have hr' : Nat.land ps 31 + 1 ≤ 28 := ble_t.mp hr.2
              exact free_ok H (by show Nat.land ps 31 - 21 < 7; omega) hr.1 h
            · cases h

end C4W7.Block
