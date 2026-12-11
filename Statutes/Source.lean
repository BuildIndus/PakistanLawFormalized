namespace Statutes

/-- Verbatim statutory text anchored to an official primary-source PDF in `src-data/`. -/
structure StatutoryText where
  act      : String
  citation : String
  pdfFile  : String
  pdfPage  : Nat
  verbatim : String
  deriving Repr, DecidableEq

/-! ### Constructive zero-axiom `Nat` arithmetic lemmas
Several Lean 4.23 `Init` lemmas (`Nat.mul_assoc`, `Nat.add_mul`, `Nat.div_le_div_right`,
`Nat.le_max_left`, etc.) internally invoke `simp` and therefore depend on `propext`.
These elementary inductive proofs keep every hand-written theorem in `Statutes.*`
strictly axiom-free. -/

theorem z_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem z_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem z_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

theorem z_add_left_cancel {a b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

theorem z_sub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero => rw [Nat.sub_zero, Nat.add_zero]
  | succ b ih =>
    cases a with
    | zero => exact absurd h (Nat.not_succ_le_zero b)
    | succ a =>
      have hba : b ≤ a := Nat.le_of_succ_le_succ h
      rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ]
      exact congrArg Nat.succ (ih hba)

theorem z_le_max_left (a b : Nat) : a ≤ max a b := by
  rw [Nat.max_def]
  by_cases h : a ≤ b
  · rw [if_pos h]; exact h
  · rw [if_neg h]; exact Nat.le_refl a

theorem z_le_max_right (a b : Nat) : b ≤ max a b := by
  rw [Nat.max_def]
  by_cases h : a ≤ b
  · rw [if_pos h]; exact Nat.le_refl b
  · rw [if_neg h]; exact Nat.le_of_lt (Nat.lt_of_not_ge h)

theorem z_min_le_left (a b : Nat) : min a b ≤ a := by
  rw [Nat.min_def]
  by_cases h : a ≤ b
  · rw [if_pos h]; exact Nat.le_refl a
  · rw [if_neg h]; exact Nat.le_of_lt (Nat.lt_of_not_ge h)

theorem z_min_le_right (a b : Nat) : min a b ≤ b := by
  rw [Nat.min_def]
  by_cases h : a ≤ b
  · rw [if_pos h]; exact h
  · rw [if_neg h]; exact Nat.le_refl b

private theorem z_div_go_mono (k : Nat) (hk : 0 < k) :
    ∀ f1 f2 a b (ha : a < f1) (hb : b < f2), a ≤ b →
      Nat.div.go k hk f1 a ha ≤ Nat.div.go k hk f2 b hb := by
  intro f1
  induction f1 with
  | zero => intro f2 a b ha; exact absurd ha (Nat.not_lt_zero a)
  | succ f1 ih =>
    intro f2 a b ha hb hab
    cases f2 with
    | zero => exact absurd hb (Nat.not_lt_zero b)
    | succ f2 =>
      change (if h : k ≤ a then Nat.div.go k hk f1 (a - k) _ + 1 else 0) ≤
             (if h : k ≤ b then Nat.div.go k hk f2 (b - k) _ + 1 else 0)
      by_cases hka : k ≤ a
      · have hkb : k ≤ b := Nat.le_trans hka hab
        rw [dif_pos hka, dif_pos hkb]
        exact Nat.add_le_add_right (ih f2 (a - k) (b - k) _ _ (Nat.sub_le_sub_right hab k)) 1
      · rw [dif_neg hka]
        exact Nat.zero_le _

theorem z_div_le_div_right {a b : Nat} (k : Nat) (h : a ≤ b) : a / k ≤ b / k := by
  change a.div k ≤ b.div k
  rw [Nat.div.eq_def a k, Nat.div.eq_def b k]
  by_cases hk : 0 < k
  · rw [dif_pos hk, dif_pos hk]
    exact z_div_go_mono k hk (a + 1) (b + 1) a b (Nat.lt_succ_self a) (Nat.lt_succ_self b) h
  · rw [dif_neg hk, dif_neg hk]
    exact Nat.le_refl 0

end Statutes
