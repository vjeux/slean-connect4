import C4W7.Check78Core
import C4W7.Block.Lines

/-!
# 位运算与格子集合的对照 (`C4W7.Block.Bits`)

`Cs x c r`：133 位数 `x`（每列 19 位）里第 `c` 列第 `r` 行那一位是 1。
前半部分的逐位引理与 `C4W7.Check5Sound` 里的私有引理同文。
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core

theorem nat_ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

theorem nat_ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a :=
  Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h)

theorem testBit_pow2_sub_one' (n i : Nat) :
    (Nat.sub (Nat.shiftLeft 1 n) 1).testBit i = decide (i < n) := by
  have h1 : Nat.shiftLeft 1 n = 2 ^ n := by
    change 1 <<< n = 2 ^ n
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h2 : Nat.sub (2 ^ n) 1 = 2 ^ n - 1 := rfl
  rw [h1, h2]
  exact Nat.testBit_two_pow_sub_one n i

theorem testBit_pow2 (n i : Nat) :
    (Nat.shiftLeft 1 n).testBit i = decide (i = n) := by
  rw [testBit_shiftLeft]
  by_cases hle : n ≤ i
  · simp only [hle, decide_true, Bool.true_and]
    by_cases heq : i = n
    · subst heq; simp
    · cases hsub : i - n with
      | zero => omega
      | succ k => simp [Nat.testBit_succ, heq]
  · have hne : i ≠ n := by omega
    simp [hle, hne]

theorem testBit_mask_pow2 (k n i : Nat) (hk : k = 2 ^ n - 1) :
    k.testBit i = decide (i < n) := by
  rw [hk]; exact Nat.testBit_two_pow_sub_one n i

theorem testBit_mask19 (i : Nat) : mask19.testBit i = decide (i < 19) :=
  testBit_mask_pow2 mask19 19 i rfl

theorem testBit_mask133 (i : Nat) : mask133.testBit i = decide (i < 133) :=
  testBit_mask_pow2 mask133 133 i rfl

theorem testBit_3 (i : Nat) : (3 : Nat).testBit i = decide (i < 2) :=
  testBit_mask_pow2 3 2 i rfl

theorem testBit_15 (i : Nat) : (15 : Nat).testBit i = decide (i < 4) :=
  testBit_mask_pow2 15 4 i rfl

theorem testBit_63 (i : Nat) : (63 : Nat).testBit i = decide (i < 6) :=
  testBit_mask_pow2 63 6 i rfl

theorem testBit_evenColMask (i : Nat) :
    evenColMask.testBit i = decide (i < 18 ∧ i % 2 = 0) := by
  by_cases hi : i < 18
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
    | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ => decide
    | _ + 18, h => omega
  · have hlt : evenColMask < 2 ^ 18 := by decide
    have hlt' : evenColMask < 2 ^ i := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt']
    simp [hi]

theorem testBit_oddColMask (i : Nat) :
    oddColMask.testBit i = decide (i < 18 ∧ i % 2 = 1) := by
  by_cases hi : i < 18
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
    | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ => decide
    | _ + 18, h => omega
  · have hlt : oddColMask < 2 ^ 18 := by decide
    have hlt' : oddColMask < 2 ^ i := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt']
    simp [hi]

theorem testBit_rangeMask (lo hi i : Nat) :
    (rangeMask lo hi).testBit i = decide (lo ≤ i ∧ i < hi) := by
  unfold rangeMask
  cases hle : Nat.ble hi lo
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : lo < hi := nat_ble_false hle
    have h1 : Nat.shiftLeft 1 hi = 2 ^ hi := by
      change 1 <<< hi = 2 ^ hi; rw [Nat.shiftLeft_eq, Nat.one_mul]
    have h2 : Nat.shiftLeft 1 lo = 2 ^ lo := by
      change 1 <<< lo = 2 ^ lo; rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hsub : Nat.sub (Nat.shiftLeft 1 hi) (Nat.shiftLeft 1 lo) =
        (2 ^ (hi - lo) - 1) <<< lo := by
      rw [h1, h2, Nat.shiftLeft_eq]
      change 2 ^ hi - 2 ^ lo = (2 ^ (hi - lo) - 1) * 2 ^ lo
      rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [hsub, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases hge : lo ≤ i
    · by_cases hi' : i < hi <;> simp [hge, hi', show (i - lo < hi - lo) ↔ i < hi by omega]
    · simp [hge]
  · simp only [↓reduceIte, Nat.zero_testBit]
    have hge : hi ≤ lo := nat_ble_true hle
    have : ¬ (lo ≤ i ∧ i < hi) := by omega
    simp [this]

theorem nat_land_self_iff {a b : Nat} :
    Nat.land a b = a ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  constructor
  · intro heq i ha
    have hi := congrArg (fun x => x.testBit i) heq
    simp only [testBit_land, ha, Bool.true_and] at hi
    exact hi
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_land]
    cases ha : a.testBit i
    · rfl
    · simp [h i ha]

theorem nat_add_eq_xor_of_disjoint : ∀ (s a b : Nat), a + b ≤ s →
    (∀ i, (a.testBit i && b.testBit i) = false) → a + b = Nat.xor a b := by
  intro s
  induction s with
  | zero =>
      intro a b hle _
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; rfl
  | succ s ih =>
      intro a b hle hdisj
      by_cases hz : a = 0 ∧ b = 0
      · rcases hz with ⟨rfl, rfl⟩; rfl
      · have h0 := hdisj 0
        rw [Nat.testBit_zero, Nat.testBit_zero] at h0
        have hlt : a / 2 + b / 2 ≤ s := by omega
        have hdisj' : ∀ i, ((a / 2).testBit i && (b / 2).testBit i) = false := by
          intro i
          have hi := hdisj (i + 1)
          rw [Nat.testBit_succ, Nat.testBit_succ] at hi
          exact hi
        have hrec := ih (a / 2) (b / 2) hlt hdisj'
        have hcarry : a % 2 + b % 2 < 2 := by
          by_cases ha1 : a % 2 = 1
          · by_cases hb1 : b % 2 = 1
            · simp [ha1, hb1] at h0
            · omega
          · omega
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero =>
            rw [testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
            have hmod : (a + b) % 2 = (a % 2 + b % 2) % 2 := by omega
            have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
            have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
            rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp_all
        | succ i' =>
            rw [testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
            have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
            rw [hdiv, hrec, testBit_xor]

theorem testBit_sub_of_subset {a b : Nat}
    (hsub : ∀ i, b.testBit i = true → a.testBit i = true) (i : Nat) :
    (Nat.sub a b).testBit i = (a.testBit i && !(b.testBit i)) := by
  have hdisj : ∀ j, ((Nat.xor a b).testBit j && b.testBit j) = false := by
    intro j
    rw [testBit_xor]
    cases hb : b.testBit j
    · simp
    · simp [hsub j hb]
  have hsum : Nat.xor a b + b = a := by
    rw [nat_add_eq_xor_of_disjoint (Nat.xor a b + b) (Nat.xor a b) b (Nat.le_refl _) hdisj]
    apply Nat.eq_of_testBit_eq; intro j
    rw [testBit_xor, testBit_xor]
    cases a.testBit j <;> cases b.testBit j <;> rfl
  have hsub_eq : Nat.sub a b = Nat.xor a b := by change a - b = Nat.xor a b; omega
  rw [hsub_eq, testBit_xor]
  cases hb : b.testBit i
  · simp
  · simp [hsub i hb]

theorem testBit_sub_land (a b i : Nat) :
    (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  have hsub : ∀ j, (Nat.land a b).testBit j = true → a.testBit j = true := by
    intro j hj; rw [testBit_land, Bool.and_eq_true] at hj; exact hj.1
  rw [testBit_sub_of_subset hsub, testBit_land]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem testBit_add_of_disjoint {a b : Nat}
    (hdisj : ∀ i, (a.testBit i && b.testBit i) = false) (i : Nat) :
    (Nat.add a b).testBit i = (a.testBit i || b.testBit i) := by
  have heq : Nat.add a b = Nat.xor a b :=
    nat_add_eq_xor_of_disjoint (a + b) a b (Nat.le_refl _) hdisj
  rw [heq, testBit_xor]
  have hi := hdisj i
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem testBit_land_xor_land (a b i : Nat) :
    (Nat.land a (Nat.xor a (Nat.land a b))).testBit i = (a.testBit i && !(b.testBit i)) := by
  simp only [testBit_land, testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem isOddN_eq_mod (x : Nat) : isOddN x = decide (x % 2 = 1) := by
  unfold isOddN
  have h1 : Nat.land x 1 = x % 2 := by
    change x &&& 1 = x % 2
    rw [Nat.and_one_is_mod]
  rw [h1]
  by_cases hx : x % 2 = 1
  · simp [hx]
  · have hx0 : x % 2 = 0 := by omega
    rw [hx0]; rfl

theorem land_one_eq_mod (x : Nat) : Nat.land x 1 = x % 2 := by
  change x &&& 1 = x % 2
  exact Nat.and_one_is_mod x


theorem testBit_mask26 (i : Nat) : mask26.testBit i = decide (i < 26) := testBit_mask_pow2 mask26 26 i rfl
theorem testBit_mask63 (i : Nat) : mask63.testBit i = decide (i < 63) := testBit_mask_pow2 mask63 63 i rfl
theorem testBit_mask196 (i : Nat) : mask196.testBit i = decide (i < 196) := testBit_mask_pow2 mask196 196 i rfl
theorem testBit_31 (i : Nat) : (31 : Nat).testBit i = decide (i < 5) := testBit_mask_pow2 31 5 i rfl
theorem testBit_511 (i : Nat) : (511 : Nat).testBit i = decide (i < 9) := testBit_mask_pow2 511 9 i rfl

/-! ## 格子集合 -/

def Cs (x c r : Nat) : Prop := r < 19 ∧ x.testBit (19 * c + r) = true

theorem cs_lor {a b c r : Nat} : Cs (Nat.lor a b) c r ↔ Cs a c r ∨ Cs b c r := by
  unfold Cs; rw [testBit_lor]; simp only [Bool.or_eq_true]
  constructor
  · rintro ⟨h, h1 | h1⟩
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr ⟨h, h1⟩
  · rintro (h | h)
    · exact ⟨h.1, Or.inl h.2⟩
    · exact ⟨h.1, Or.inr h.2⟩

theorem cs_land {a b c r : Nat} : Cs (Nat.land a b) c r ↔ Cs a c r ∧ Cs b c r := by
  unfold Cs; rw [testBit_land]; simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨h, h1, h2⟩; exact ⟨⟨h, h1⟩, h, h2⟩
  · rintro ⟨h, h1⟩; exact ⟨h.1, h.2, h1.2⟩

theorem cs_zero {c r : Nat} : ¬ Cs 0 c r := by
  unfold Cs; rw [Nat.zero_testBit]; simp

theorem cs_xor {a b c r : Nat} : Cs (Nat.xor a b) c r ↔ (Cs a c r ∧ ¬ Cs b c r) ∨ (¬ Cs a c r ∧ Cs b c r) := by
  unfold Cs; rw [testBit_xor]
  by_cases h : r < 19
  · cases a.testBit (19 * c + r) <;> cases b.testBit (19 * c + r) <;> simp [h]
  · simp [h]

theorem cs_sub_land {a b c r : Nat} : Cs (Nat.sub a (Nat.land a b)) c r ↔ Cs a c r ∧ ¬ Cs b c r := by
  unfold Cs; rw [testBit_sub_land]
  by_cases h : r < 19
  · cases a.testBit (19 * c + r) <;> cases b.testBit (19 * c + r) <;> simp [h]
  · simp [h]

/-- 单格。 -/
theorem cs_bit {c0 r0 c r : Nat} (h0 : r0 < 19) : Cs (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c0) r0)) c r ↔ c = c0 ∧ r = r0 := by
  unfold Cs
  have h : (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c0) r0)).testBit (19 * c + r) = decide (19 * c + r = 19 * c0 + r0) :=
    testBit_pow2 _ _
  rw [h, decide_eq_true_iff]
  constructor
  · rintro ⟨a, b⟩; omega
  · rintro ⟨rfl, rfl⟩; exact ⟨h0, rfl⟩

/-- 列内的位都在 19 位以内。 -/
def Low19 (cm : Nat) : Prop := ∀ i, cm.testBit i = true → i < 19

theorem cs_col {cm c0 c r : Nat} (hl : Low19 cm) : Cs (Nat.shiftLeft cm (Nat.mul 19 c0)) c r ↔ c = c0 ∧ cm.testBit r = true := by
  unfold Cs
  rw [testBit_shiftLeft]
  have e : Nat.mul 19 c0 = 19 * c0 := rfl
  rw [e]
  simp only [Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨a, b, d⟩
    have := hl _ d
    have h1 : c = c0 := by omega
    subst h1
    have h2 : 19 * c + r - 19 * c = r := by omega
    rw [h2] at d; exact ⟨rfl, d⟩
  · rintro ⟨rfl, d⟩
    have h2 : 19 * c + r - 19 * c = r := by omega
    rw [h2]; exact ⟨hl _ d, by omega, d⟩

theorem low_range {lo hi : Nat} (h : hi ≤ 19) : Low19 (rangeMask lo hi) := by
  intro i hi'; rw [testBit_rangeMask, decide_eq_true_iff] at hi'; omega

theorem low_land {a b : Nat} (h : Low19 a) : Low19 (Nat.land a b) := by
  intro i hi; rw [testBit_land, Bool.and_eq_true] at hi; exact h i hi.1

theorem low_land' {a b : Nat} (h : Low19 b) : Low19 (Nat.land a b) := by
  intro i hi; rw [testBit_land, Bool.and_eq_true] at hi; exact h i hi.2

theorem low_lor {a b : Nat} (h : Low19 a) (h' : Low19 b) : Low19 (Nat.lor a b) := by
  intro i hi; rw [testBit_lor, Bool.or_eq_true] at hi; exact hi.elim (h i) (h' i)

theorem low_zero : Low19 0 := by intro i hi; rw [Nat.zero_testBit] at hi; cases hi

theorem low_sub {a b : Nat} (h : Low19 a) : Low19 (Nat.sub a (Nat.land a b)) := by
  intro i hi; rw [testBit_sub_land, Bool.and_eq_true] at hi; exact h i hi.1

theorem low_bit {r : Nat} (h : r < 19) : Low19 (Nat.shiftLeft 1 r) := by
  intro i hi; rw [testBit_pow2, decide_eq_true_iff] at hi; omega

/-- 七列合起来。 -/
def or7 (a : Nat → Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.lor (a 0) (a 1)) (Nat.lor (a 2) (a 3))) (Nat.lor (Nat.lor (a 4) (a 5)) (a 6))

def and7 (p : Nat → Bool) : Bool := p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6

theorem and7_iff {p : Nat → Bool} : and7 p = true ↔ ∀ c, c < 7 → p c = true := by
  unfold and7
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ i hi
    match i, hi with
    | 0, _ => exact a
    | 1, _ => exact b
    | 2, _ => exact c
    | 3, _ => exact d
    | 4, _ => exact e
    | 5, _ => exact f
    | 6, _ => exact g
    | _ + 7, h => omega
  · intro h
    exact ⟨⟨⟨⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩, h 4 (by omega)⟩, h 5 (by omega)⟩, h 6 (by omega)⟩

theorem or7_testBit {a : Nat → Nat} {i : Nat} : (or7 a).testBit i = true ↔ ∃ c, c < 7 ∧ (a c).testBit i = true := by
  unfold or7
  simp only [testBit_lor, Bool.or_eq_true]
  constructor
  · rintro (((h | h) | (h | h)) | ((h | h) | h))
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
    · exact ⟨3, by omega, h⟩
    · exact ⟨4, by omega, h⟩
    · exact ⟨5, by omega, h⟩
    · exact ⟨6, by omega, h⟩
  · rintro ⟨c, hc, h⟩
    match c, hc with
    | 0, _ => exact Or.inl (Or.inl (Or.inl h))
    | 1, _ => exact Or.inl (Or.inl (Or.inr h))
    | 2, _ => exact Or.inl (Or.inr (Or.inl h))
    | 3, _ => exact Or.inl (Or.inr (Or.inr h))
    | 4, _ => exact Or.inr (Or.inl (Or.inl h))
    | 5, _ => exact Or.inr (Or.inl (Or.inr h))
    | 6, _ => exact Or.inr (Or.inr h)
    | _ + 7, h => omega

theorem cs_or7 {a : Nat → Nat} {c r : Nat} : Cs (or7 a) c r ↔ ∃ i, i < 7 ∧ Cs (a i) c r := by
  unfold Cs
  rw [or7_testBit]
  constructor
  · rintro ⟨h, i, hi, h1⟩; exact ⟨i, hi, h, h1⟩
  · rintro ⟨i, hi, h, h1⟩; exact ⟨h, i, hi, h1⟩

/-- 第 `i` 项只在第 `i` 列有格子时，合起来逐列看。 -/
theorem cs_or7' {a : Nat → Nat} {S : Nat → Nat → Prop} (h : ∀ i, i < 7 → ∀ c r, Cs (a i) c r ↔ c = i ∧ S i r) {c r : Nat} :
    Cs (or7 a) c r ↔ c < 7 ∧ S c r := by
  rw [cs_or7]
  constructor
  · rintro ⟨i, hi, h1⟩; obtain ⟨rfl, h2⟩ := (h i hi c r).mp h1; exact ⟨hi, h2⟩
  · rintro ⟨hc, h1⟩; exact ⟨c, hc, (h c hc c r).mpr ⟨rfl, h1⟩⟩

theorem cs_or7_col {cm : Nat → Nat} (h : ∀ i, i < 7 → Low19 (cm i)) {c r : Nat} :
    Cs (or7 fun i => Nat.shiftLeft (cm i) (Nat.mul 19 i)) c r ↔ c < 7 ∧ (cm c).testBit r = true :=
  cs_or7' (S := fun i r => (cm i).testBit r = true) fun i hi _ _ => cs_col (h i hi)

theorem cs_rows {lo hi c r : Nat} (h : hi ≤ 19) : Cs (rowsMask19 lo hi) c r ↔ c < 7 ∧ lo ≤ r ∧ r < hi := by
  have gen : Cs (or7 fun i => Nat.shiftLeft (rangeMask lo hi) (Nat.mul 19 i)) c r ↔ c < 7 ∧ lo ≤ r ∧ r < hi := by
    rw [cs_or7_col fun i _ => low_range h, testBit_rangeMask, decide_eq_true_iff]
  have e : rowsMask19 lo hi = or7 fun i => Nat.shiftLeft (rangeMask lo hi) (Nat.mul 19 i) := by
    have hb : ∀ a b : Nat, (Nat.beq lo a && Nat.beq hi b) = true → lo = a ∧ hi = b := by
      intro a b h; rw [Bool.and_eq_true] at h; exact ⟨Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2⟩
    unfold rowsMask19
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := hb _ _ h; decide
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := hb _ _ h; decide
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := hb _ _ h; decide
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := hb _ _ h; decide
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := hb _ _ h; decide
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := hb _ _ h; decide
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := hb _ _ h; decide
    rfl
  rw [e]; exact gen

/-! ## 四连检查 -/

theorem cs_idx {x c r : Nat} (hr : r < 19) : Cs x c r ↔ x.testBit (idx19 c r) = true := by
  unfold Cs idx19; exact ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩

theorem all4 {p : Nat → Prop} (h : ∀ i, i < 4 → p i) : p 0 ∧ p 1 ∧ p 2 ∧ p 3 :=
  ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)⟩

theorem of4 {p : Nat → Prop} (h : p 0 ∧ p 1 ∧ p 2 ∧ p 3) : ∀ i, i < 4 → p i := by
  intro i hi
  match i, hi with
  | 0, _ => exact h.1
  | 1, _ => exact h.2.1
  | 2, _ => exact h.2.2.1
  | 3, _ => exact h.2.2.2
  | _ + 4, h => omega

theorem flat_ok {P C T : Nat} (hf : flatLit P C = false) : FlatOK T (Cs P) (Cs C) := by
  rw [flatLit_eq] at hf
  intro d c r _ _ hP
  have h4 := all4 (p := fun i => Cs P (c + i) (rowOf d r i)) hP
  refine of4 (p := fun i => Cs C (c + i) (rowOf d r i)) ?_
  obtain ⟨h0, h1, h2, h3⟩ := h4
  unfold rowOf at h0 h1 h2 h3 ⊢
  by_cases d0 : d = 0
  · simp only [d0, ite_true] at h0 h1 h2 h3 ⊢
    have hr := h0.1
    have := flatBitPar19_false_horiz_covered hf h0.2 h1.2 h2.2 h3.2
    exact ⟨⟨hr, this.1⟩, ⟨hr, this.2.1⟩, ⟨hr, this.2.2.1⟩, ⟨hr, this.2.2.2⟩⟩
  · by_cases d1 : d = 1
    · subst d1
      simp only [show (1 : Nat) ≠ 0 by omega, ite_false, ite_true] at h0 h1 h2 h3 ⊢
      have := flatBitPar19_false_diagUp_covered hf h0.2 h1.2 h2.2 h3.2
      exact ⟨⟨h0.1, this.1⟩, ⟨h1.1, this.2.1⟩, ⟨h2.1, this.2.2.1⟩, ⟨h3.1, this.2.2.2⟩⟩
    · simp only [d0, d1, ite_false] at h0 h1 h2 h3 ⊢
      have := flatBitPar19_false_diagDown_covered hf (c := c) (r := r + 3) (by omega) h0.2 h1.2 h2.2 h3.2
      exact ⟨⟨h0.1, this.1⟩, ⟨h1.1, this.2.1⟩, ⟨h2.1, this.2.2.1⟩, ⟨h3.1, this.2.2.2⟩⟩

theorem can_ok {P V C T : Nat} (h : canLit P V C = false) : FlatOK T (Cs P) (Cs C) ∧ VertOK (Cs V) := by
  rw [canLit_eq] at h
  refine ⟨flat_ok (by rw [flatLit_eq]; exact canBitPar19_false_flatBitPar19 h), ?_⟩
  intro c r _ h0 h1 h2 h3
  exact canBitPar19_false_no_vert h c r ⟨h0.2, h1.2, h2.2, h3.2⟩

/-- 所有的位都落在 7 列、每列前 18 行里。 -/
def Bd (x : Nat) : Prop := ∀ p, x.testBit p = true → p / 19 < 7 ∧ p % 19 < 18

theorem bd_cs {x : Nat} (h : Bd x) {c r : Nat} (hc : Cs x c r) : c < 7 ∧ r < 18 := by
  have := h _ hc.2
  have := hc.1; omega

theorem fa_ne {x : Nat} (h : x ≠ 0) : ∃ q, x.testBit q = true :=
  Classical.byContradiction fun hall => h (Nat.eq_of_testBit_eq fun q => by
    rw [Nat.zero_testBit]
    cases hq : x.testBit q
    · rfl
    · exact absurd ⟨q, hq⟩ hall)

theorem bd_cell {x p : Nat} (h : x.testBit p = true) {c r : Nat} (hr : r < 19) (e : p = 19 * c + r) : Cs x c r :=
  ⟨hr, by rw [← e]; exact h⟩

/-- 四个等距的位给出一条线。 -/
theorem four_of_step {x : Nat} {A : Nat → Nat → Prop} (hb : ∀ p, x.testBit p = true → p / 19 < 7 ∧ p % 19 < 18)
    (hA : ∀ c r, c < 7 → Cs x c r → A c r) {d q : Nat} (hd : d = 1 ∨ d = 19 ∨ d = 20 ∨ d = 18)
    (h0 : x.testBit q = true) (h1 : x.testBit (q + d) = true) (h2 : x.testBit (q + 2 * d) = true)
    (h3 : x.testBit (q + 3 * d) = true) : Four A := by
  have b0 := hb _ h0
  have b1 := hb _ h1
  have b2 := hb _ h2
  have b3 := hb _ h3
  have key : ∀ {p c r : Nat}, x.testBit p = true → r < 19 → p = 19 * c + r → c < 7 → A c r := fun h hr e hc => hA _ _ hc (bd_cell h hr e)
  rcases hd with rfl | rfl | rfl | rfl
  · refine Or.inl ⟨q / 19, q % 19, b0.1, of4 (p := fun i => A (q / 19) (q % 19 + i)) ⟨?_, ?_, ?_, ?_⟩⟩
    · exact key h0 (by omega) (by omega) b0.1
    · exact key h1 (by omega) (by omega) b0.1
    · exact key h2 (by omega) (by omega) b0.1
    · exact key h3 (by omega) (by omega) b0.1
  · refine Or.inr ⟨0, q / 19, q % 19, by omega, of4 (p := fun i => A (q / 19 + i) (rowOf 0 (q % 19) i)) ?_⟩
    unfold rowOf; simp only [ite_true]
    exact ⟨key h0 (by omega) (by omega) (by omega), key h1 (by omega) (by omega) (by omega),
      key h2 (by omega) (by omega) (by omega), key h3 (by omega) (by omega) (by omega)⟩
  · refine Or.inr ⟨1, q / 19, q % 19, by omega, of4 (p := fun i => A (q / 19 + i) (rowOf 1 (q % 19) i)) ?_⟩
    unfold rowOf; simp only [show (1 : Nat) ≠ 0 by omega, ite_false, ite_true]
    exact ⟨key h0 (by omega) (by omega) (by omega), key h1 (by omega) (by omega) (by omega),
      key h2 (by omega) (by omega) (by omega), key h3 (by omega) (by omega) (by omega)⟩
  · refine Or.inr ⟨2, q / 19, q % 19 - 3, by omega, of4 (p := fun i => A (q / 19 + i) (rowOf 2 (q % 19 - 3) i)) ?_⟩
    unfold rowOf; simp only [show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, ite_false]
    exact ⟨key h0 (by omega) (by omega) (by omega), key h1 (by omega) (by omega) (by omega),
      key h2 (by omega) (by omega) (by omega), key h3 (by omega) (by omega) (by omega)⟩

theorem four_true {x : Nat} (hb : Bd x) (h : realFourLit x = true) : Four (Cs x) := by
  rw [realFourLit_eq] at h
  unfold realFour19 at h
  simp only [Bool.not_eq_true'] at h
  have hne : Nat.lor (Nat.lor (fa19 x 1) (fa19 x 19)) (Nat.lor (fa19 x 20) (fa19 x 18)) ≠ 0 := by
    intro he; rw [he] at h; cases h
  obtain ⟨q, hq⟩ := fa_ne hne
  simp only [testBit_lor, Bool.or_eq_true, fa19_testBit, Bool.and_eq_true] at hq
  rcases hq with (hq | hq) | (hq | hq)
  · exact four_of_step hb (fun _ _ _ h => h) (d := 1) (by omega) hq.1.1.1 hq.1.1.2 hq.1.2 hq.2
  · exact four_of_step hb (fun _ _ _ h => h) (d := 19) (by omega) hq.1.1.1 hq.1.1.2 hq.1.2 hq.2
  · exact four_of_step hb (fun _ _ _ h => h) (d := 20) (by omega) hq.1.1.1 hq.1.1.2 hq.1.2 hq.2
  · exact four_of_step hb (fun _ _ _ h => h) (d := 18) (by omega) hq.1.1.1 hq.1.1.2 hq.1.2 hq.2

theorem bd_lor {a b : Nat} (h : Bd a) (h' : Bd b) : Bd (Nat.lor a b) := by
  intro p hp; rw [testBit_lor, Bool.or_eq_true] at hp; exact hp.elim (h p) (h' p)

theorem bd_land {a b : Nat} (h : Bd a) : Bd (Nat.land a b) := by
  intro p hp; rw [testBit_land, Bool.and_eq_true] at hp; exact h p hp.1

theorem bd_bit {c r : Nat} (hc : c < 7) (hr : r < 18) : Bd (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) r)) := by
  intro p hp
  have h : (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c) r)).testBit p = decide (p = 19 * c + r) := testBit_pow2 _ _
  rw [h, decide_eq_true_iff] at hp; omega

theorem bd_or7 {a : Nat → Nat} (h : ∀ i, i < 7 → Bd (a i)) : Bd (or7 a) := by
  intro p hp; obtain ⟨i, hi, h1⟩ := or7_testBit.mp hp; exact h i hi p h1

theorem bd_zero : Bd 0 := by intro p hp; rw [Nat.zero_testBit] at hp; cases hp

theorem bd_sub {a b : Nat} (h : Bd a) : Bd (Nat.sub a (Nat.land a b)) := by
  intro i hi; rw [testBit_sub_land, Bool.and_eq_true] at hi; exact h i hi.1

/-- 三位证据：`M` 里已有的三格加上 `p`。 -/
theorem check3 {M c0 r0 dir off : Nat} (hb : Bd M) (hc : c0 < 7) (hr : r0 < 18)
    (h : checkAt3 M (Nat.add (Nat.mul 19 c0) r0) dir off = true) : Four (fun c r => Cs M c r ∨ Cell c0 r0 c r) := by
  let x := Nat.lor M (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c0) r0))
  have hbx : Bd x := bd_lor hb (bd_bit hc hr)
  have hA : ∀ c r, c < 7 → Cs x c r → Cs M c r ∨ Cell c0 r0 c r := by
    intro c r _ h
    rcases cs_lor.mp h with h | h
    · exact Or.inl h
    · exact Or.inr ((cs_bit (by omega)).mp h)
  have key : ∀ d, (d = 1 ∨ d = 19 ∨ d = 20 ∨ d = 18) →
      (if Nat.ble (Nat.mul off d) (Nat.add (Nat.mul 19 c0) r0) then
        let q := Nat.sub (Nat.add (Nat.mul 19 c0) r0) (Nat.mul off d)
        let full4 := Nat.lor (Nat.lor (Nat.shiftLeft 1 q) (Nat.shiftLeft 1 (Nat.add q d)))
                         (Nat.lor (Nat.shiftLeft 1 (Nat.add q (Nat.mul 2 d)))
                                  (Nat.shiftLeft 1 (Nat.add q (Nat.mul 3 d))))
        let mask3 := Nat.xor full4 (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c0) r0))
        Nat.beq (Nat.land M mask3) mask3
      else false) = true → Four (fun c r => Cs M c r ∨ Cell c0 r0 c r) := by
    intro d hd h
    split at h
    · dsimp only at h
      have h := Nat.eq_of_beq_eq_true h
      generalize Nat.sub (Nat.add (Nat.mul 19 c0) r0) (Nat.mul off d) = q at h
      have cell : ∀ p, (Nat.lor (Nat.lor (Nat.shiftLeft 1 q) (Nat.shiftLeft 1 (Nat.add q d)))
                         (Nat.lor (Nat.shiftLeft 1 (Nat.add q (Nat.mul 2 d)))
                                  (Nat.shiftLeft 1 (Nat.add q (Nat.mul 3 d))))).testBit p = true → x.testBit p = true := by
        intro p hp
        show (Nat.lor M _).testBit p = true
        rw [testBit_lor, Bool.or_eq_true]
        by_cases hp0 : (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c0) r0)).testBit p = true
        · exact Or.inr hp0
        · left
          have h1 := congrArg (fun z => z.testBit p) h
          rw [testBit_land, testBit_xor, hp] at h1
          simp only [Bool.not_eq_true] at hp0
          rw [hp0] at h1
          simpa using h1
      simp only [testBit_lor, Bool.or_eq_true, testBit_pow2, decide_eq_true_iff] at cell
      exact four_of_step hbx hA hd (cell _ (Or.inl (Or.inl rfl))) (cell _ (Or.inl (Or.inr rfl)))
        (cell _ (Or.inr (Or.inl rfl))) (cell _ (Or.inr (Or.inr rfl)))
    · cases h
  unfold checkAt3 at h
  by_cases d0 : Nat.beq dir 0 = true
  · rw [ite_eq_left d0] at h; exact key 1 (by omega) h
  · rw [ite_eq_right d0] at h
    by_cases d1 : Nat.beq dir 1 = true
    · rw [ite_eq_left d1] at h; exact key 19 (by omega) h
    · rw [ite_eq_right d1] at h
      by_cases d2 : Nat.beq dir 2 = true
      · rw [ite_eq_left d2] at h; exact key 20 (by omega) h
      · rw [ite_eq_right d2] at h; exact key 18 (by omega) h

end C4W7.Block
