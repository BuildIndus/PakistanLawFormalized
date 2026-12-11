import Statutes.Source

/-! # Muslim Family Laws Ordinance, 1961 (Ordinance VIII of 1961)
Formalization of Section 4 (Succession, amended through Act XXVIII of 2021) using
exact rational arithmetic (`Frac`, zero Mathlib, zero floating-point rounding):
1. Section 4(1) — Per-stirpes representation of orphaned grandchildren of a predeceased son/daughter
   (applying the standard 2:1 Islamic-law internal split inside the predeceased child's branch)
2. Section 4(2)–(3) — Ahl-e-Teshih widow share (`1/4` without child, `1/8` with child, equal split)
3. Section 4(6) — Fiqah-e-Jafri husband share (`1/2` without child, `1/4` with child)
4. Classical Sunni proportional *Awl* (abatement) normalization helper preserving exact estate conservation (`= 1`)

Every statutory MFLO rule in Sections 1–2 sits beside its verbatim `StatutoryText` from
the official Pakistan Code PDF (`src-data/pdfs/`); Section 3 is a general rational-arithmetic
conservation theorem for classical *Awl* abatement (not enacted in MFLO text). All
hand-written theorems are kernel-checked with zero axioms. -/

namespace Statutes.Succession

private def mfloPdf : String :=
  "pdfs/administratoreecaf3b490e2d43d2e3b50c0c068b5d7-f59e46af41b9.pdf"

/-! ## Exact Positive-Denominator Rational Arithmetic (Zero Axioms) -/

structure Frac where
  num    : Nat
  den    : Nat
  denPos : 0 < den
  deriving Repr

/-- Exact mathematical equality of fractions `a.num / a.den = b.num / b.den`. -/
def Frac.eq (a b : Frac) : Prop :=
  a.num * b.den = b.num * a.den

instance (a b : Frac) : Decidable (Frac.eq a b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

def Frac.zero : Frac := ⟨0, 1, Nat.zero_lt_one⟩
def Frac.one  : Frac := ⟨1, 1, Nat.zero_lt_one⟩

def Frac.add (a b : Frac) : Frac :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

def Frac.scaleNum (k : Nat) (a : Frac) : Frac :=
  ⟨k * a.num, a.den, a.denPos⟩

def Frac.divPos (a : Frac) (k : Nat) (hk : 0 < k) : Frac :=
  ⟨a.num, a.den * k, Nat.mul_pos a.denPos hk⟩

def Frac.sum : List Frac → Frac
  | []      => Frac.zero
  | x :: xs => Frac.add x (Frac.sum xs)

theorem Frac.eq_refl (a : Frac) : Frac.eq a a := rfl

theorem Frac.eq_symm {a b : Frac} (h : Frac.eq a b) : Frac.eq b a := h.symm

theorem Frac.eq_trans {a b c : Frac} (hab : Frac.eq a b) (hbc : Frac.eq b c) :
    Frac.eq a c := by
  dsimp only [Frac.eq] at hab hbc ⊢
  have h1 : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc
      (a.num * c.den) * b.den = (a.num * b.den) * c.den := by
        rw [z_mul_assoc, Nat.mul_comm c.den b.den, ← z_mul_assoc]
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by
        rw [z_mul_assoc, Nat.mul_comm a.den c.den, ← z_mul_assoc]
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = (c.num * a.den) * b.den := by
        rw [z_mul_assoc, Nat.mul_comm b.den a.den, ← z_mul_assoc]
  exact Nat.eq_of_mul_eq_mul_right b.denPos h1

theorem Frac.add_congr {a1 a2 b1 b2 : Frac} (ha : Frac.eq a1 a2) (hb : Frac.eq b1 b2) :
    Frac.eq (Frac.add a1 b1) (Frac.add a2 b2) := by
  dsimp only [Frac.eq, Frac.add] at ha hb ⊢
  rw [z_add_mul, z_add_mul]
  have h1 : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
    calc
      a1.num * b1.den * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.den * b2.den) := by
          rw [z_mul_assoc, ← z_mul_assoc b1.den a2.den b2.den,
              Nat.mul_comm b1.den a2.den, z_mul_assoc a2.den b1.den b2.den, ← z_mul_assoc]
      _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
      _ = a2.num * b2.den * (a1.den * b1.den) := by
          rw [z_mul_assoc, Nat.mul_comm b1.den b2.den,
              ← z_mul_assoc a1.den b2.den b1.den, Nat.mul_comm a1.den b2.den,
              z_mul_assoc b2.den a1.den b1.den, ← z_mul_assoc]
  have h2 : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
    calc
      b1.num * a1.den * (a2.den * b2.den)
        = (b1.num * b2.den) * (a1.den * a2.den) := by
          rw [z_mul_assoc, Nat.mul_comm a2.den b2.den,
              ← z_mul_assoc a1.den b2.den a2.den, Nat.mul_comm a1.den b2.den,
              z_mul_assoc b2.den a1.den a2.den, ← z_mul_assoc]
      _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
      _ = b2.num * a2.den * (a1.den * b1.den) := by
          rw [z_mul_assoc, Nat.mul_comm a1.den a2.den,
              ← z_mul_assoc b1.den a2.den a1.den, Nat.mul_comm b1.den a2.den,
              z_mul_assoc a2.den b1.den a1.den, Nat.mul_comm b1.den a1.den, ← z_mul_assoc]
  rw [h1, h2]

theorem Frac.sum_replicate (k : Nat) (x : Frac) :
    Frac.eq (Frac.sum (List.replicate k x)) (Frac.scaleNum k x) := by
  induction k with
  | zero =>
    dsimp only [List.replicate, Frac.sum, Frac.zero, Frac.scaleNum, Frac.eq]
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ k ih =>
    dsimp only [List.replicate, Frac.sum]
    have hstep := Frac.add_congr (Frac.eq_refl x) ih
    apply Frac.eq_trans hstep
    dsimp only [Frac.eq, Frac.add, Frac.scaleNum]
    rw [z_add_mul, Nat.succ_mul]
    have h1 : x.num * x.den * x.den + k * x.num * x.den * x.den =
              (x.num + k * x.num) * (x.den * x.den) := by
      rw [z_add_mul, z_mul_assoc, z_mul_assoc]
    rw [h1, Nat.add_comm x.num (k * x.num)]

/-! ## 1. Section 4(2)–(3) & Section 4(6) — Spousal Shares (Widow & Husband) -/

def sec4Sub2And3Text : StatutoryText :=
  { act := "Muslim Family Laws Ordinance, 1961 (VIII of 1961)"
    citation := "Section 4(2)–(3) (added by Act XXVIII of 2021)"
    pdfFile := mfloPdf
    pdfPage := 3
    verbatim := "(2) If a Muslim male from Ahl-e-Teshih dies, the share of a widow in the immovable property left behind by her deceased husband shall be as follows:― (a) one-fourth share of the fixed price or value of the property, if there is no child left behind the deceased husband; and (b) one-eighth share, if there is child left behind. (3) If there are two or more widows, the share, as mentioned in sub-section (2), shall be divided equally among them." }

def sec4Sub6Text : StatutoryText :=
  { act := "Muslim Family Laws Ordinance, 1961 (VIII of 1961)"
    citation := "Section 4(6) (added by Act XXVIII of 2021)"
    pdfFile := mfloPdf
    pdfPage := 4
    verbatim := "(6) Fiqah-e-Jafri recognizes right of a husband to get his share from the property left by his deceased wife, either movable or immovable, as follows:⸺ (a) one-half share, if there is no child left behind; and (b) one-fourth share of the property, if there is child left behind." }

def widowTotalShare (hasChild : Bool) : Frac :=
  if hasChild then ⟨1, 8, by decide⟩ else ⟨1, 4, by decide⟩

def eachWidowShare (hasChild : Bool) (nWidows : Nat) (hn : 0 < nWidows) : Frac :=
  Frac.divPos (widowTotalShare hasChild) nWidows hn

def husbandShare (hasChild : Bool) : Frac :=
  if hasChild then ⟨1, 4, by decide⟩ else ⟨1, 2, by decide⟩

/-- **Exact Widow-Pool Conservation (Section 4(2)–(3)):** For ANY positive number of
widows `n > 0` and whether or not the deceased left children, summing all `n` equal
widow shares recovers the exact statutory pool (`1/4` or `1/8`) with zero rounding error. -/
theorem widows_sum_equals_statutory_share (hasChild : Bool) (n : Nat) (hn : 0 < n) :
    Frac.eq (Frac.sum (List.replicate n (eachWidowShare hasChild n hn)))
            (widowTotalShare hasChild) := by
  apply Frac.eq_trans (Frac.sum_replicate n (eachWidowShare hasChild n hn))
  dsimp only [Frac.eq, Frac.scaleNum, eachWidowShare, Frac.divPos]
  calc
    n * (widowTotalShare hasChild).num * (widowTotalShare hasChild).den
      = (widowTotalShare hasChild).num * n * (widowTotalShare hasChild).den := by
        rw [Nat.mul_comm n (widowTotalShare hasChild).num]
    _ = (widowTotalShare hasChild).num * (n * (widowTotalShare hasChild).den) := by
        rw [z_mul_assoc]
    _ = (widowTotalShare hasChild).num * ((widowTotalShare hasChild).den * n) := by
        rw [Nat.mul_comm n (widowTotalShare hasChild).den]

/-- **Section 4(2) vs. Section 4(6) Spousal Ratio:** Regardless of whether a child
survives, the husband's statutory share is exactly double the widow's total share. -/
theorem husband_share_double_widow (hasChild : Bool) :
    Frac.eq (husbandShare hasChild) (Frac.scaleNum 2 (widowTotalShare hasChild)) := by
  cases hasChild <;> decide +kernel

/-! ## 2. Section 4(1) — Per-Stirpes Representation of Orphaned Grandchildren -/

def sec4Sub1Text : StatutoryText :=
  { act := "Muslim Family Laws Ordinance, 1961 (VIII of 1961)"
    citation := "Section 4(1)"
    pdfFile := mfloPdf
    pdfPage := 3
    verbatim := "In the event of the death of any son or daughter of the propositus before the opening of succession, the children of such son or daughter, if any, living at the time the succession opens, shall per stripes receive a share equivalent to the share which such son or daughter, as the case may be, would have received if alive." }

def branchUnits (nSons nDaughters : Nat) : Nat :=
  2 * nSons + nDaughters

def perStirpesGrandsonShare (parentShare : Frac) (nSons nDaughters : Nat)
    (hpos : 0 < branchUnits nSons nDaughters) : Frac :=
  ⟨2 * parentShare.num, parentShare.den * branchUnits nSons nDaughters,
   Nat.mul_pos parentShare.denPos hpos⟩

def perStirpesGranddaughterShare (parentShare : Frac) (nSons nDaughters : Nat)
    (hpos : 0 < branchUnits nSons nDaughters) : Frac :=
  ⟨parentShare.num, parentShare.den * branchUnits nSons nDaughters,
   Nat.mul_pos parentShare.denPos hpos⟩

def mfloBranchShares (parentShare : Frac) (nSons nDaughters : Nat)
    (hpos : 0 < branchUnits nSons nDaughters) : List Frac :=
  List.replicate nSons (perStirpesGrandsonShare parentShare nSons nDaughters hpos) ++
  List.replicate nDaughters (perStirpesGranddaughterShare parentShare nSons nDaughters hpos)

private theorem Frac.sum_append (xs ys : List Frac) :
    Frac.eq (Frac.sum (xs ++ ys)) (Frac.add (Frac.sum xs) (Frac.sum ys)) := by
  induction xs with
  | nil =>
    dsimp only [List.nil_append, Frac.sum, Frac.add, Frac.zero, Frac.eq]
    rw [Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.one_mul]
  | cons x xs ih =>
    dsimp only [List.cons_append, Frac.sum]
    apply Frac.eq_trans (Frac.add_congr (Frac.eq_refl x) ih)
    dsimp only [Frac.eq, Frac.add]
    rw [z_add_mul, z_add_mul, z_add_mul, z_add_mul, ← Nat.add_assoc]
    have h1 : x.num * ((Frac.sum xs).den * (Frac.sum ys).den) * (x.den * (Frac.sum xs).den * (Frac.sum ys).den) =
              x.num * (Frac.sum xs).den * (Frac.sum ys).den * (x.den * ((Frac.sum xs).den * (Frac.sum ys).den)) := by
      rw [z_mul_assoc x.den, ← z_mul_assoc x.num]
    have h2 : (Frac.sum xs).num * (Frac.sum ys).den * x.den * (x.den * (Frac.sum xs).den * (Frac.sum ys).den) =
              (Frac.sum xs).num * x.den * (Frac.sum ys).den * (x.den * ((Frac.sum xs).den * (Frac.sum ys).den)) := by
      rw [z_mul_assoc x.den, z_mul_assoc (Frac.sum xs).num (Frac.sum ys).den x.den,
          Nat.mul_comm (Frac.sum ys).den x.den, ← z_mul_assoc (Frac.sum xs).num x.den (Frac.sum ys).den]
    have h3 : (Frac.sum ys).num * (Frac.sum xs).den * x.den * (x.den * (Frac.sum xs).den * (Frac.sum ys).den) =
              (Frac.sum ys).num * (x.den * (Frac.sum xs).den) * (x.den * ((Frac.sum xs).den * (Frac.sum ys).den)) := by
      rw [z_mul_assoc x.den, z_mul_assoc (Frac.sum ys).num (Frac.sum xs).den x.den,
          Nat.mul_comm (Frac.sum xs).den x.den]
    rw [h1, h2, h3, z_add_mul, z_add_mul]

/-- **Section 4(1) Exact Per-Stirpes Conservation Theorem:**
For ANY hypothetical share `parentShare` of a predeceased son or daughter and ANY
non-empty set of living grandchildren (`nSons` grandsons, `nDaughters` granddaughters)
divided under the 2:1 Islamic-law branch split, the exact rational sum of their
per-stirpes shares equals `parentShare` (as mandated by s. 4(1)). -/
theorem mflo_s4_1_per_stirpes_conservation (s : Frac) (nS nD : Nat)
    (hpos : 0 < branchUnits nS nD) :
    Frac.eq (Frac.sum (mfloBranchShares s nS nD hpos)) s := by
  dsimp only [mfloBranchShares]
  apply Frac.eq_trans (Frac.sum_append _ _)
  have hS := Frac.sum_replicate nS (perStirpesGrandsonShare s nS nD hpos)
  have hD := Frac.sum_replicate nD (perStirpesGranddaughterShare s nS nD hpos)
  apply Frac.eq_trans (Frac.add_congr hS hD)
  dsimp only [Frac.eq, Frac.add, Frac.scaleNum,
              perStirpesGrandsonShare, perStirpesGranddaughterShare, branchUnits]
  have hterm : nS * (2 * s.num) + nD * s.num = s.num * (2 * nS + nD) := by
    calc
      nS * (2 * s.num) + nD * s.num
        = (2 * nS) * s.num + nD * s.num := by
          rw [← z_mul_assoc, Nat.mul_comm nS 2]
      _ = (2 * nS + nD) * s.num := by rw [z_add_mul]
      _ = s.num * (2 * nS + nD) := by rw [Nat.mul_comm]
  calc
    (nS * (2 * s.num) * (s.den * (2 * nS + nD)) + nD * s.num * (s.den * (2 * nS + nD))) * s.den
      = ((nS * (2 * s.num) + nD * s.num) * (s.den * (2 * nS + nD))) * s.den := by rw [← z_add_mul]
    _ = ((s.num * (2 * nS + nD)) * (s.den * (2 * nS + nD))) * s.den := by rw [hterm]
    _ = (s.num * (2 * nS + nD)) * (s.den * (s.den * (2 * nS + nD))) := by
        rw [z_mul_assoc, Nat.mul_comm (s.den * (2 * nS + nD)) s.den]
    _ = s.num * ((2 * nS + nD) * s.den) * (s.den * (2 * nS + nD)) := by
        rw [z_mul_assoc s.num (2 * nS + nD), ← z_mul_assoc (2 * nS + nD) s.den, ← z_mul_assoc s.num]
    _ = s.num * (s.den * (2 * nS + nD)) * (s.den * (2 * nS + nD)) := by
        rw [Nat.mul_comm (2 * nS + nD) s.den]
    _ = s.num * (s.den * (2 * nS + nD) * (s.den * (2 * nS + nD))) := by rw [z_mul_assoc]

/-- **Constructive Divergence from Classical Exclusion (MFLO s. 4(1)):**
When a propositus leaves 1 living son and 1 orphaned grandchild of a predeceased son:
- Under MFLO s. 4(1) (`per stirpes`), the predeceased son's hypothetical `1/2` share
  passes to the orphaned grandchild, leaving the living son with `1/2` and the
  grandchild with `1/2` (`sum = 1`).
- Under classical Hanafi exclusion (nearer degree excludes remoter), the living son
  takes `1` and the orphaned grandchild takes `0`. -/
theorem mflo_s4_1_diverges_from_classical_exclusion :
    let mfloLivingSon : Frac := ⟨1, 2, by decide⟩
    let mfloOrphanedGrandchild : Frac :=
      perStirpesGrandsonShare ⟨1, 2, by decide⟩ 1 0 (by decide)
    let classicalLivingSon : Frac := Frac.one
    let classicalOrphanedGrandchild : Frac := Frac.zero
    Frac.eq mfloOrphanedGrandchild ⟨1, 2, by decide⟩ ∧
    Frac.eq (Frac.add mfloLivingSon mfloOrphanedGrandchild) Frac.one ∧
    Frac.eq (Frac.add classicalLivingSon classicalOrphanedGrandchild) Frac.one ∧
    ¬ Frac.eq mfloOrphanedGrandchild classicalOrphanedGrandchild := by
  decide +kernel

/-! ## 3. Exact *Awl* (Proportional Abatement) Conservation Theorem -/

/-- Scale a single share `x` by `1 / total` (the exact *Awl* adjustment factor). -/
def awlScale (total : Frac) (ht : 0 < total.num) (x : Frac) : Frac :=
  ⟨x.num * total.den, x.den * total.num, Nat.mul_pos x.denPos ht⟩

private theorem Frac.sum_map_awlScale (total : Frac) (ht : 0 < total.num) (xs : List Frac) :
    Frac.eq (Frac.sum (xs.map (awlScale total ht)))
            (awlScale total ht (Frac.sum xs)) := by
  induction xs with
  | nil =>
    dsimp only [List.map, Frac.sum, Frac.zero, awlScale, Frac.eq]
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | cons x xs ih =>
    dsimp only [List.map, Frac.sum]
    apply Frac.eq_trans (Frac.add_congr (Frac.eq_refl _) ih)
    dsimp only [Frac.eq, Frac.add, awlScale]
    rw [z_add_mul, z_add_mul, z_add_mul]
    have h1 : x.num * total.den * ((Frac.sum xs).den * total.num) * (x.den * (Frac.sum xs).den * total.num) =
              x.num * (Frac.sum xs).den * total.den * (x.den * total.num * ((Frac.sum xs).den * total.num)) := by
      calc
        x.num * total.den * ((Frac.sum xs).den * total.num) * (x.den * (Frac.sum xs).den * total.num)
          = ((x.num * (Frac.sum xs).den) * total.den) * ((total.num * x.den) * ((Frac.sum xs).den * total.num)) := by
            rw [z_mul_assoc x.num total.den,
                ← z_mul_assoc total.den (Frac.sum xs).den total.num, Nat.mul_comm total.den (Frac.sum xs).den,
                z_mul_assoc (Frac.sum xs).den total.den total.num, ← z_mul_assoc x.num (Frac.sum xs).den,
                ← z_mul_assoc (x.num * (Frac.sum xs).den) total.den total.num,
                z_mul_assoc ((x.num * (Frac.sum xs).den) * total.den) total.num,
                z_mul_assoc x.den (Frac.sum xs).den total.num,
                ← z_mul_assoc total.num x.den ((Frac.sum xs).den * total.num)]
        _ = x.num * (Frac.sum xs).den * total.den * (x.den * total.num * ((Frac.sum xs).den * total.num)) := by
            rw [Nat.mul_comm total.num x.den]
    have h2 : (Frac.sum xs).num * total.den * (x.den * total.num) * (x.den * (Frac.sum xs).den * total.num) =
              (Frac.sum xs).num * x.den * total.den * (x.den * total.num * ((Frac.sum xs).den * total.num)) := by
      calc
        (Frac.sum xs).num * total.den * (x.den * total.num) * (x.den * (Frac.sum xs).den * total.num)
          = (((Frac.sum xs).num * x.den) * total.den) * ((total.num * x.den) * ((Frac.sum xs).den * total.num)) := by
            rw [z_mul_assoc (Frac.sum xs).num total.den,
                ← z_mul_assoc total.den x.den total.num, Nat.mul_comm total.den x.den,
                z_mul_assoc x.den total.den total.num, ← z_mul_assoc (Frac.sum xs).num x.den,
                ← z_mul_assoc ((Frac.sum xs).num * x.den) total.den total.num,
                z_mul_assoc (((Frac.sum xs).num * x.den) * total.den) total.num,
                z_mul_assoc x.den (Frac.sum xs).den total.num,
                ← z_mul_assoc total.num x.den ((Frac.sum xs).den * total.num)]
        _ = (Frac.sum xs).num * x.den * total.den * (x.den * total.num * ((Frac.sum xs).den * total.num)) := by
            rw [Nat.mul_comm total.num x.den]
    rw [h1, h2]

/-- **Universal *Awl* Conservation Theorem:** For ANY list of fixed Quranic/statutory shares
whose raw sum `T` is positive, proportionally normalizing each share by `T` sums to
EXACTLY `1/1` of the estate (zero surplus, zero loss). -/
theorem awl_conserves_whole_estate (xs : List Frac) (ht : 0 < (Frac.sum xs).num) :
    Frac.eq (Frac.sum (xs.map (awlScale (Frac.sum xs) ht))) Frac.one := by
  apply Frac.eq_trans (Frac.sum_map_awlScale (Frac.sum xs) ht xs)
  dsimp only [Frac.eq, awlScale, Frac.one]
  rw [Nat.mul_one, Nat.one_mul, Nat.mul_comm]

/-- Classic *Awl* case (husband `1/2` + two full sisters `2/3` = `7/6` → `3/7` and `4/7`). -/
theorem awl_classic_husband_two_sisters :
    let raw : List Frac := [⟨1, 2, by decide⟩, ⟨2, 3, by decide⟩]
    let tot := Frac.sum raw
    Frac.eq tot ⟨7, 6, by decide⟩ ∧
    Frac.eq (awlScale tot (by decide) ⟨1, 2, by decide⟩) ⟨3, 7, by decide⟩ ∧
    Frac.eq (awlScale tot (by decide) ⟨2, 3, by decide⟩) ⟨4, 7, by decide⟩ ∧
    Frac.eq (Frac.sum (raw.map (awlScale tot (by decide)))) Frac.one := by
  decide +kernel

end Statutes.Succession
