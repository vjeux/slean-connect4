import C4W7.Block.PlanB
import C4W7.Block.Node

/-!
# 计划（三）：每一列对“白子安全”的贡献 (`C4W7.Block.PlanC`)
-/

namespace C4W7.Block

open C4W7

variable {g : BCfg} {k H : Nat} {s : ASt} {pa pl : Nat → Nat} {mm y : Nat}

/-- `Yr - 1` 这一子加进 `mm_csafe`。 -/
theorem marm_csafe (hg : g.Ok) (hH : HOk g k H) (hm : PM g s mm y) (hmm : mm < 7) {e fr G0 : Nat} {col' : List Player}
    (M : ColM g k H (s.B mm) (s.h mm) 3 (s.m mm) col' e fr G0) (hn : col'.length + 2 = Yr g k y)
    {P E : Nat → Prop} {p : Prop} (hP : ∀ r, WX (s.B mm) (s.h mm) r ∨ MineC (s.h mm) y r → P r) (hE : ∀ r, E r → r = g.R) :
    CSafe g k (XX g mm y) P (C2 g s mm y mm) E (WhN p (col' ++ [.white])) (fun z => cl (col' ++ [.white]) z = 2) := by
  have hyr := (yr_facts hg hH hm).1
  have S := mm_csafe (p := True) hg hH hm M (by omega) (by omega) hP hE
  obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := yr1_csafe (k := k) hg hm hmm (fun r h => hP r (Or.inr h))
  have hw : ∀ z, WhN p (col' ++ [.white]) z → WhN True col' z ∨ z = Yr g k y - 1 := by
    intro z hz
    rcases hz with h | ⟨_, h⟩
    · rw [cl_append_white] at h
      by_cases hc : z = col'.length
      · exact Or.inl (Or.inr ⟨trivial, hc⟩)
      · rw [ite_eq_right hc] at h; exact Or.inl (Or.inl h)
    · rw [len_app] at h; right; omega
  have hb : ∀ z, cl col' z = 2 → cl (col' ++ [Player.white]) z = 2 := by
    intro z h
    have := cl_cases col' z
    rw [cl_app_lt (by omega)]; exact h
  constructor
  · intro z r h hi
    rcases hw z h with a | rfl
    · exact S.img z r a hi
    · exact y1 r hi
  · intro z h h1 h2
    rcases hw z h with a | rfl
    · have := S.lo z a h1 h2; exact ⟨this.1, hb _ this.2⟩
    · exact absurd h2 (y2 h1)
  · intro z h h1 h2
    rcases hw z h with a | rfl
    · rcases S.bk z a h1 h2 with d | d
      · exact Or.inl (hb _ d)
      · exact Or.inr d
    · exact Or.inr (y3 h1 h2)
  · intro z h h1 h2
    rcases hw z h with a | rfl
    · exact hb _ (S.hi z a h1 h2)
    · exact absurd h2 (y4 h1)
  · intro z h h1
    rcases hw z h with a | rfl
    · exact S.topK z a h1
    · exact y5 h1
  · intro z h h1 h2
    rcases hw z h with a | rfl
    · exact hb _ (S.topU z a h1 h2)
    · exact absurd h2 (y6 h1)
  · intro hX hk h
    rcases hw _ h with a | a
    · exact S.ex hX hk a
    · exact (y7 hk a.symm).elim
  · exact hE

/-- 模式二那一列被翻过以后。 -/
theorem mflip_csafe (hg : g.Ok) (hH : HOk g k H) (hm : PM g s mm y) {e fr G0 : Nat} {col' col : List Player}
    (M : ColM g k H (s.B mm) (s.h mm) 3 (s.m mm) col' e fr G0)
    (hq : col'.length + 2 ≤ Yr g k y) (hqn : col'.length < col.length) (hn : col.length + 1 ≤ Yr g k y)
    (hpar : (col.length - col'.length) % 2 = 1)
    (hold : ∀ z, z < col'.length → cl col z = cl col' z)
    (hnew : ∀ z, col'.length ≤ z → z < col.length → (cl col z = 2 ↔ (z - col'.length) % 2 = 0))
    {P E : Nat → Prop} {p : Prop} (hP : ∀ r, WX (s.B mm) (s.h mm) r ∨ MineC (s.h mm) y r ∨ UmC (s.h mm) y r → P r)
    (hE : ∀ r, E r → r = g.R) :
    CSafe g k (XX g mm y) P (C2 g s mm y mm) E (WhN p col) (fun z => cl col z = 2) := by
  have hyr := (yr_facts hg hH hm).1
  have S := mm_csafe (p := False) hg hH hm M hq (by omega) (fun r h => hP r (h.elim Or.inl fun h => Or.inr (Or.inl h))) hE
  have hw : ∀ z, WhN p col z → (WhN False col' z ∧ z < col'.length) ∨
      (col'.length < z ∧ z ≤ col.length ∧ cl col (z - 1) = 2) := by
    intro z hz
    have hle := whN_le hz
    by_cases hc : z < col'.length
    · left
      rcases hz with h | ⟨_, h⟩
      · rw [hold z hc] at h; exact ⟨Or.inl h, hc⟩
      · omega
    · right
      have h1 : (z - col'.length) % 2 = 1 := by
        rcases hz with h | ⟨_, h⟩
        · have hlt : z < col.length := by have := cl_cases col z; omega
          have := hnew z (by omega) hlt
          omega
        · omega
      exact ⟨by omega, hle, (hnew (z - 1) (by omega) (by omega)).mpr (by omega)⟩
  have hb : ∀ z, z < col'.length → cl col' z = 2 → cl col z = 2 := fun z h1 h => by rw [hold z h1]; exact h
  have hs := shape_num M.shape
  have hnb := hm.nb
  have hy := hm.hy
  have hyr := hm.yr
  have hlo := M.lo
  have R2 := hg.R2
  have he := hm.he
  have yc := yr_cases g k y
  unfold InB at hnb
  constructor
  · intro z r h hi
    rcases hw z h with ⟨a, _⟩ | ⟨a, b, _⟩
    · exact S.img z r a hi
    · refine hP r (Or.inr (Or.inr ?_))
      obtain ⟨_, hi⟩ := hi
      unfold UmC; omega
  · intro z h h1 h2
    rcases hw z h with ⟨a, a2⟩ | ⟨a, _, c⟩
    · have := S.lo z a h1 h2; exact ⟨this.1, hb _ (by omega) this.2⟩
    · exact ⟨by omega, c⟩
  · intro z h h1 h2
    rcases hw z h with ⟨a, a2⟩ | ⟨a, _, c⟩
    · rcases S.bk z a h1 h2 with d | d
      · exact Or.inl (hb _ (by omega) d)
      · exact Or.inr d
    · exact Or.inl c
  · intro z h h1 h2
    rcases hw z h with ⟨a, a2⟩ | ⟨a, _, c⟩
    · exact hb _ (by omega) (S.hi z a h1 h2)
    · exact c
  · intro z h h1
    rcases hw z h with ⟨a, a2⟩ | ⟨a, b, c⟩
    · exact S.topK z a h1
    · have := hH.kn h1; omega
  · intro z h h1 h2
    rcases hw z h with ⟨a, a2⟩ | ⟨a, _, c⟩
    · exact hb _ (by omega) (S.topU z a h1 h2)
    · exact c
  · intro hX _ _
    have := hX.2
    exact Or.inl (hP _ (Or.inr (Or.inr ⟨by omega, by omega⟩)))
  · exact hE

theorem last_par (hH : HOk g k H) (hR : g.R % 2 = 0) {Bc : Nat → Nat} {h f m n e fr G0 : Nat} {c : Nat → Nat}
    (hs : Shape g.R k Bc h m e fr G0) (ht : Tail g k H h f G0 n c) (hf : f = 0 ∨ f = 3) (hlo : G0 ≤ n) :
    (n % 2 = h % 2) ∧ (n + 1 = H → h % 2 = 1) := by
  have H2 := hH.H2
  have hs := shape_num hs
  have h1 : (n - G0) % 2 = 0 := by
    rcases ht with ⟨_, a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩
    · exact a
    · omega
    · omega
  omega

variable {both bo : Nat → Prop} {P V E : Nat → Nat → Prop} {c : Nat} {col : List Player}

theorem C2_cov {c r : Nat} (h : C2 g s mm y c r) : CovC g (s.B c) (s.h c) (s.m c) r := h.1

/-- 计划里每一列都给出 `CSafe`；`p` 为真时把白刚下的一子也算上。 -/
theorem ColI.csafe (hg : g.Ok) (hH : HOk g k H) (hm : mm < 7 → PM g s mm y) (hc7 : c < 7)
    (I : ColI g k H s pa pl mm y both bo P V E c col)
    (hPo : ∀ e fr G0, ColM g k H (s.B c) (s.h c) 3 (s.m c) col e fr G0 → PoiL g k (pa c) (pl c) (s.h c) 3 (s.m c) col.length)
    (hE : ∀ r, E c r → r = g.R)
    {p : Prop} (hp : p → col.length < H) (hTop : p → col.length + 1 = H → c ≠ mm → g.known = true → ∀ r, r + 1 = g.T → P c r) :
    CSafe g k (XX g mm y) (P c) (C2 g s mm y c) (E c) (WhN p col) (fun z => cl col z = 2) := by
  cases I with
  | live hc hf M hP hV hV2 hEc hb ho hbo =>
    have hPL := hPo _ _ _ M
    refine CSafe.mono (csafe_col (pa := pa c) (pl := pl c) (fin := True) (X := XX g mm y) (P := P c) (E := E c) hg hH M hPL hp
      ?_ ?_ ?_ hE) (fun _ h => h) (fun _ h => C2_cov h) (fun _ h => h) hE (fun _ h => h) (fun _ h => h)
    · rintro r (h | ⟨_, h⟩)
      · exact hP r (Or.inl h)
      · exact hP r (Or.inr h)
    · intro hp' r hr
      by_cases hk : g.known = true
      · by_cases hl : col.length + 1 = H
        · exact hTop hp' hl hc hk r (white_new_close hg hH hk hl hr)
        · have := hp hp'
          exact hP r (Or.inr (white_new_stay hg hH M hPL True (hp hp') (Or.inl trivial) (fun _ _ _ => by omega) hr))
      · exact hP r (Or.inr (white_new_stay hg hH M hPL True (hp hp') (Or.inl trivial) (fun h => absurd h hk) hr))
    · intro _ hk hw
      rcases ex_col hg hH M hPL hk hp hw with h | h | h
      · exact Or.inl (hP _ h)
      · omega
      · exact Or.inr (hEc h)
  | flipd hc M hP hEc nb =>
    have h0 := poiL_zero g k (s.h c) 2 (s.m c) col.length
    have hown : ∀ r, OwnC g (s.h c) 2 (s.m c) 0 0 True r → P c r := by
      intro r h
      refine hP r (Or.inr ⟨h.1, h.2.1, ?_⟩)
      rcases h.2.2 with h | ⟨_, h⟩ | ⟨h, _⟩
      · omega
      · exact h
      · omega
    refine CSafe.mono (csafe_col (pa := 0) (pl := 0) (fin := True) (X := XX g mm y) (P := P c) (E := E c) hg hH M h0 hp
      ?_ ?_ ?_ hE) (fun _ h => h) (fun _ h => C2_cov h) (fun _ h => h) hE (fun _ h => h) (fun _ h => h)
    · rintro r (h | ⟨_, h⟩)
      · exact hP r (Or.inl h)
      · exact hown r h
    · intro hp' r hr
      exact hown r (white_new_stay hg hH M h0 True (hp hp') (Or.inl trivial) (fun _ h => by omega) hr)
    · intro _ hk hw
      rcases ex_col hg hH M h0 hk hp hw with (h | h) | h | h
      · exact Or.inl (hP _ (Or.inl h))
      · exact Or.inl (hown _ h)
      · exact Or.inr (hEc (Or.inr h.2))
      · exact Or.inr (hEc (Or.inl h))
  | @shut hc col' φ e fr G0 M hx hP hPt hEc nb =>
    have h0 := poiL_zero g k (s.h c) φ (s.m c) col'.length
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hl⟩
    · have hfull : col.length = H := by
        rcases M.tail with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩
        · omega
        · omega
        · exact h
      refine CSafe.mono (csafe_col (pa := 0) (pl := 0) (fin := True) (X := XX g mm y) (P := P c) (E := E c) hg hH M h0 hp
        ?_ ?_ ?_ hE) (fun _ h => h) (fun _ h => C2_cov h) (fun _ h => h) hE (fun _ h => h) (fun _ h => h)
      · rintro r (h | ⟨_, h⟩)
        · exact hP r (Or.inl h)
        · exact hP r (Or.inr h)
      · intro hp' r hr; have := hp hp'; omega
      · intro _ hk hw
        rcases ex_col hg hH M h0 hk hp hw with h | h | h
        · exact Or.inl (hP _ h)
        · omega
        · exact Or.inr (hEc h)
    · have hnp : ¬ p := fun h => by have := hp h; rw [len_app] at this; omega
      have hlt : True → col'.length < H := fun _ => by omega
      have S : CSafe g k (XX g mm y) (P c) (CovC g (s.B c) (s.h c) (s.m c)) (E c) (WhN True col') (fun z => cl col' z = 2) := by
        refine csafe_col (pa := 0) (pl := 0) (fin := True) hg hH M h0 hlt ?_ ?_ ?_ hE
        · rintro r (h | ⟨_, h⟩)
          · exact hP r (Or.inl h)
          · exact hP r (Or.inr h)
        · intro _ r hr; exact hPt rfl r hr
        · intro _ hk hw
          rcases ex_col hg hH M h0 hk hlt hw with h | h | h
          · exact Or.inl (hP _ h)
          · omega
          · exact Or.inr (hEc h)
      refine S.mono (fun _ h => h) (fun _ h => C2_cov h) (fun _ h => h) hE ?_ ?_
      · intro z h
        rcases h with h | ⟨h, _⟩
        · rw [cl_append_white] at h
          by_cases hz : z = col'.length
          · exact Or.inr ⟨trivial, hz⟩
          · rw [ite_eq_right hz] at h; exact Or.inl h
        · exact absurd h hnp
      · intro z h
        have := cl_cases col' z
        rw [cl_app_lt (by omega)]; exact h
  | mlive hc M hn hP hV hV2 hV3 hb hbo =>
    subst hc
    have hpm := hm hc7
    have := (yr_facts hg hH hpm).1
    exact mm_csafe hg hH hpm M hn (by omega) hP hE
  | mflip hc M hq hqn hn hpar hold hnew hP nb =>
    subst hc
    exact mflip_csafe hg hH (hm hc7) M hq hqn hn hpar hold hnew hP hE
  | marm hc M hx hn hP hV hV2 hV3 nb =>
    subst hc; subst hx
    exact marm_csafe hg hH (hm hc7) hc7 M hn hP hE

theorem clear_two (hg : g.Ok) {Bc : Nat → Nat} {h m : Nat} {col : List Player} {e fr G0 : Nat}
    (M : ColM g k H Bc h 3 m col e fr G0) (hb : ¬ InB g.R h) (he : h % 2 = 0) (_hn : col.length = G0) (h2 : 2 ≤ G0)
    (w1 : cl col (G0 - 1) = 1) (w2 : cl col (G0 - 2) = 1) : 2 ≤ h ∧ WW g Bc h m (h - 1) ∧ WW g Bc h m (h - 2) := by
  have hs := shape_num M.shape
  have R2 := hg.R2
  unfold InB at hb
  unfold WW
  have hx : (h < g.R ∧ G0 = h ∧ m = 0) ∨ (g.R + 6 ≤ h ∧ G0 = h + 2 * k) := by omega
  rcases hx with ⟨a, b, c⟩ | ⟨a, b⟩
  · have e1 := M.base (h - 1) (by omega) (by omega)
    have e2 := M.base (h - 2) (by omega) (by omega)
    rw [b] at w1 w2
    exact ⟨by omega, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩
  · have e1 := M.up (by omega) (G0 - 1) (by omega) (by omega)
    have e2 := M.up (by omega) (G0 - 2) (by omega) (by omega)
    have a1 : G0 - 1 - 2 * k = h - 1 := by omega
    have a2 : G0 - 2 - 2 * k = h - 2 := by omega
    rw [a1] at e1; rw [a2] at e2
    exact ⟨by omega, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩

theorem vert_absurd {V : Nat → Nat → Prop} (hV : VertOK V) (hc : c < 7) {h : Nat} (h3 : 3 ≤ h) (v0 : V c h) (v1 : V c (h - 1))
    (v2 : V c (h - 2)) (v3 : V c (h - 3)) : False := by
  refine hV c (h - 3) hc v3 ?_ ?_ ?_
  · have e : h - 3 + 1 = h - 2 := by omega
    rw [e]; exact v2
  · have e : h - 3 + 2 = h - 1 := by omega
    rw [e]; exact v1
  · have e : h - 3 + 3 = h := by omega
    rw [e]; exact v0

/-- 刚下的白子不会成竖四。 -/
theorem ColI.vert (hg : g.Ok) (hH : HOk g k H) (hm : mm < 7 → PM g s mm y) (hc7 : c < 7)
    (I : ColI g k H s pa pl mm y both bo P V E c col)
    (hPo : ∀ e fr G0, ColM g k H (s.B c) (s.h c) 3 (s.m c) col e fr G0 → PoiL g k (pa c) (pl c) (s.h c) 3 (s.m c) col.length)
    (hl : col.length < H) (hV : VertOK V)
    (hTop : col.length + 1 = H → c ≠ mm → g.known = true → s.h c + 1 = g.T → V c (s.h c))
    (h3 : 3 ≤ col.length) (w1 : cl col (col.length - 1) = 1) (w2 : cl col (col.length - 2) = 1)
    (w3 : cl col (col.length - 3) = 1) : False := by
  cases I with
  | live hc hf M hP hV1 hV2 hEc hb ho hbo =>
    obtain ⟨n0, a3, v1, v2, v3, a4⟩ := vert_new hg M hl h3 w1 w2 w3
    refine vert_absurd hV hc7 a3 ?_ (hV1 _ v1) (hV1 _ v2) (hV1 _ v3)
    have hr := img_G0 hg hH M (by omega) a4
    rw [← n0] at hr
    have hPL := hPo _ _ _ M
    by_cases hx : g.known = true ∧ s.h c % 2 = 1 ∧ col.length + 1 = H
    · have := white_new_close hg hH hx.1 hx.2.2 hr
      exact hTop hx.2.2 hc hx.1 this
    · refine hV2 a4 (white_new_stay hg hH M hPL True hl (Or.inl trivial) ?_ hr)
      intro hk _ ho
      by_cases h : col.length + 1 = H
      · exact absurd ⟨hk, ho, h⟩ hx
      · omega
  | flipd hc M hP hEc nb =>
    obtain ⟨n0, _⟩ := vert_new hg M hl h3 w1 w2 w3
    rcases M.tail with ⟨h, _⟩ | ⟨_, _, q, h1, h2, _⟩ | ⟨h, _⟩ <;> omega
  | @shut hc col' φ e fr G0 M hx hP hPt hEc nb =>
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hl'⟩
    · rcases M.tail with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
    · rw [len_app] at hl; omega
  | mlive hc M hn hP hV1 hV2 hV3 hb hbo =>
    obtain ⟨n0, a3, v1, v2, v3, a4⟩ := vert_new hg M hl h3 w1 w2 w3
    exact vert_absurd hV hc7 a3 hV2 (hV1 _ v1) (hV1 _ v2) (hV1 _ v3)
  | mflip hc M hq hqn hn hpar hold hnew hP nb =>
    have := (hnew (col.length - 1) (by omega) (by omega)).mpr (by omega)
    omega
  | @marm hc col' e fr G0 M hx hn hP hV1 hV2 hV3 nb =>
    subst hc; subst hx
    have hpm := hm hc7
    rw [len_app] at h3 w1 w2 w3 hl
    rw [cl_app_lt (by omega)] at w2 w3
    have e2 : col'.length + 1 - 2 = col'.length - 1 := by omega
    have e3 : col'.length + 1 - 3 = col'.length - 2 := by omega
    rw [e2] at w2; rw [e3] at w3
    have hlo := M.lo
    have hG : col'.length = G0 := by
      refine Classical.byContradiction fun hne => ?_
      have := cov_tail (p := True) hg M (fun _ => by omega) (by omega : G0 < col'.length) (Or.inr ⟨trivial, rfl⟩)
      omega
    rw [hG] at w2 w3
    obtain ⟨b1, b2, b3⟩ := clear_two hg M hpm.nb hpm.he hG (by omega) w2 w3
    have hy : s.h c + 2 = y := by
      have hs := shape_num M.shape
      have yc := yr_cases g k y
      have h1 := hpm.nb
      have h2 := hpm.yr
      have h3 := hpm.hy
      unfold InB at h1
      omega
    refine hV c (s.h c - 2) hc7 (hV1 _ b3) ?_ ?_ ?_
    · have e : s.h c - 2 + 1 = s.h c - 1 := by omega
      rw [e]; exact hV1 _ b2
    · have e : s.h c - 2 + 2 = s.h c := by omega
      rw [e]; exact hV2
    · have e : s.h c - 2 + 3 = s.h c + 1 := by omega
      rw [e]; exact hV3 hy

end C4W7.Block
