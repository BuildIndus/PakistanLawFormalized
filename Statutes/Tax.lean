import Statutes.Source

/-! # Income Tax Ordinance, 2001 (Ordinance XLIX of 2001)
Formalization of exact statutory rate schedules and surcharges from the FBR
consolidated text (amended through the Finance Act, 2026):
1. First Schedule, Part I, Division I(1) — Non-salaried individuals & AOPs (incl. professional AOP proviso)
2. First Schedule, Part I, Division I(2) — Salaried individuals (>75% salary) & Pension proviso
3. Section 4AB — 10% Surcharge above Rs. 10,000,000 (and salaried exemption)
4. First Schedule, Part I, Division IIB (Section 4C) — Super Tax on high-earning persons

Every formalized schedule sits immediately beside its verbatim `StatutoryText`
from the official PDF in `src-data/pdfs/`. All theorems are kernel-checked
with zero axioms. -/

namespace Statutes.Tax

private def itoPdf : String :=
  "pdfs/administratorc09ecd376211abe32a7e44510f3fd719-01b08101ac52.pdf"

/-! ## Constructive zero-axiom arithmetic helpers -/

private theorem nat_le_of_not_le {a b : Nat} (h : ¬ a ≤ b) : b ≤ a :=
  Nat.le_of_lt (Nat.lt_of_not_ge h)

private theorem nat_sub_add_cancel {a b : Nat} (h : b ≤ a) : b + (a - b) = a := by
  rw [Nat.add_comm]; exact z_sub_add_cancel h

private theorem nat_sub_eq_add_sub {x a b : Nat} (hab : a ≤ b) (hbx : b ≤ x) :
    x - a = (b - a) + (x - b) := by
  have h1 : a + (x - a) = x := nat_sub_add_cancel (Nat.le_trans hab hbx)
  have h2 : a + ((b - a) + (x - b)) = x := by
    rw [← Nat.add_assoc, nat_sub_add_cancel hab, nat_sub_add_cancel hbx]
  exact z_add_left_cancel (h1.trans h2.symm)

private theorem affine_mono {base lo r x y : Nat} (hxy : x ≤ y) :
    base + (x - lo) * r ≤ base + (y - lo) * r :=
  Nat.add_le_add_left (Nat.mul_le_mul_right r (Nat.sub_le_sub_right hxy lo)) base

private theorem affine_le_affine {b1 b2 r1 r2 d : Nat} (hb : b1 ≤ b2) (hr : r1 ≤ r2) :
    b1 + d * r1 ≤ b2 + d * r2 :=
  Nat.add_le_add hb (Nat.mul_le_mul_left d hr)

private theorem affine_rebase {base lo mid r x : Nat} (hlm : lo ≤ mid) (hmx : mid ≤ x) :
    base + (x - lo) * r = (base + (mid - lo) * r) + (x - mid) * r := by
  rw [nat_sub_eq_add_sub hlm hmx, z_add_mul, Nat.add_assoc]

/-! ## 1. First Schedule, Part I, Division I(1) — Non-salaried individuals & AOPs -/

def div1NonSalariedText : StatutoryText :=
  { act := "Income Tax Ordinance, 2001 (XLIX of 2001)"
    citation := "First Schedule, Part I, Division I(1)"
    pdfFile := itoPdf
    pdfPage := 525
    verbatim := "Where taxable income does not exceed Rs. 600,000/- | 0% | Where taxable income exceeds Rs. 600,000 but does not exceed Rs. 1,200,000 | 15% of the amount exceeding Rs. 600,000 | Where taxable income exceeds Rs. 1,200,000 but does not exceed Rs. 1,600,000 | Rs. 90,000 + 20% of the amount exceeding Rs. 1,200,000 | Where taxable income exceeds Rs. 1,600,000 but does not exceed Rs. 3,200,000 | Rs. 170,000 + 30% of the amount exceeding Rs. 1,600,000 | Where taxable income exceeds Rs. 3,200,000 but does not exceed Rs. 5,600,000 | Rs. 650,000 + 40% of the amount exceeding Rs. 3,200,000 | Where taxable income exceeds Rs. 5,600,000 | Rs. 1,610,000 + 45% of the amount exceeding Rs. 5,600,000:" }

def div1ProfAOPProvisoText : StatutoryText :=
  { act := "Income Tax Ordinance, 2001 (XLIX of 2001)"
    citation := "First Schedule, Part I, Division I(1) Proviso"
    pdfFile := itoPdf
    pdfPage := 526
    verbatim := "body regulating their profession, the 45% rate of tax mentioned against serial number 6 of the Table shall be 40%." }

/-- Tax in paisa (100 × exact Rupees) under First Schedule, Part I, Div I(1).
When `isProfAOP = true`, the top slab above Rs. 5,600,000 is 40% instead of 45%. -/
def nonSalariedTaxX100 (isProfAOP : Bool) (income : Nat) : Nat :=
  if income ≤ 600000 then
    0
  else if income ≤ 1200000 then
    (income - 600000) * 15
  else if income ≤ 1600000 then
    9000000 + (income - 1200000) * 20
  else if income ≤ 3200000 then
    17000000 + (income - 1600000) * 30
  else if income ≤ 5600000 then
    65000000 + (income - 3200000) * 40
  else
    161000000 + (income - 5600000) * (if isProfAOP then 40 else 45)

def nonSalariedTax (isProfAOP : Bool) (income : Nat) : Nat :=
  nonSalariedTaxX100 isProfAOP income / 100

theorem nonSalaried_slab_continuity :
    (1200000 - 600000) * 15 = 9000000 ∧
    9000000 + (1600000 - 1200000) * 20 = 17000000 ∧
    17000000 + (3200000 - 1600000) * 30 = 65000000 ∧
    65000000 + (5600000 - 3200000) * 40 = 161000000 := by
  decide +kernel

private theorem nonSalaried_slab1_le (p : Bool) (x : Nat) (h : x ≤ 600000) :
    nonSalariedTaxX100 p x = 0 := by
  dsimp only [nonSalariedTaxX100]; rw [if_pos h]

private theorem nonSalaried_le_1200k (p : Bool) (x : Nat) (h : x ≤ 1200000) :
    nonSalariedTaxX100 p x ≤ 9000000 := by
  dsimp only [nonSalariedTaxX100]
  by_cases h1 : x ≤ 600000
  · rw [if_pos h1]; exact Nat.zero_le _
  · rw [if_neg h1, if_pos h]
    have hm : (x - 600000) * 15 ≤ (1200000 - 600000) * 15 :=
      Nat.mul_le_mul_right 15 (Nat.sub_le_sub_right h 600000)
    exact Nat.le_trans hm (by decide : (1200000 - 600000) * 15 ≤ 9000000)

private theorem nonSalaried_ge_1200k (p : Bool) (x : Nat) (h : 1200000 ≤ x) :
    9000000 ≤ nonSalariedTaxX100 p x := by
  dsimp only [nonSalariedTaxX100]
  by_cases h1 : x ≤ 600000
  · exact absurd (Nat.le_trans h h1) (by decide)
  · rw [if_neg h1]
    by_cases h2 : x ≤ 1200000
    · rw [if_pos h2]
      have heq : x = 1200000 := Nat.le_antisymm h2 h
      rw [heq]; decide
    · rw [if_neg h2]
      by_cases h3 : x ≤ 1600000
      · rw [if_pos h3]; exact Nat.le_add_right _ _
      · rw [if_neg h3]
        by_cases h4 : x ≤ 3200000
        · rw [if_pos h4]; exact Nat.le_trans (by decide : 9000000 ≤ 17000000) (Nat.le_add_right _ _)
        · rw [if_neg h4]
          by_cases h5 : x ≤ 5600000
          · rw [if_pos h5]; exact Nat.le_trans (by decide : 9000000 ≤ 65000000) (Nat.le_add_right _ _)
          · rw [if_neg h5]; exact Nat.le_trans (by decide : 9000000 ≤ 161000000) (Nat.le_add_right _ _)

private theorem nonSalaried_le_1600k (p : Bool) (x : Nat) (h : x ≤ 1600000) :
    nonSalariedTaxX100 p x ≤ 17000000 := by
  by_cases h2 : x ≤ 1200000
  · exact Nat.le_trans (nonSalaried_le_1200k p x h2) (by decide)
  · dsimp only [nonSalariedTaxX100]
    have h1 : ¬ x ≤ 600000 := fun hle => h2 (Nat.le_trans hle (by decide))
    rw [if_neg h1, if_neg h2, if_pos h]
    exact Nat.le_trans (affine_mono h) (by decide : 9000000 + (1600000 - 1200000) * 20 ≤ 17000000)

private theorem nonSalaried_ge_1600k (p : Bool) (x : Nat) (h : 1600000 ≤ x) :
    17000000 ≤ nonSalariedTaxX100 p x := by
  dsimp only [nonSalariedTaxX100]
  have h1 : ¬ x ≤ 600000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h2 : ¬ x ≤ 1200000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  rw [if_neg h1, if_neg h2]
  by_cases h3 : x ≤ 1600000
  · rw [if_pos h3]; rw [Nat.le_antisymm h3 h]; decide
  · rw [if_neg h3]
    by_cases h4 : x ≤ 3200000
    · rw [if_pos h4]; exact Nat.le_add_right _ _
    · rw [if_neg h4]
      by_cases h5 : x ≤ 5600000
      · rw [if_pos h5]; exact Nat.le_trans (by decide : 17000000 ≤ 65000000) (Nat.le_add_right _ _)
      · rw [if_neg h5]; exact Nat.le_trans (by decide : 17000000 ≤ 161000000) (Nat.le_add_right _ _)

private theorem nonSalaried_le_3200k (p : Bool) (x : Nat) (h : x ≤ 3200000) :
    nonSalariedTaxX100 p x ≤ 65000000 := by
  by_cases h3 : x ≤ 1600000
  · exact Nat.le_trans (nonSalaried_le_1600k p x h3) (by decide)
  · dsimp only [nonSalariedTaxX100]
    have h1 : ¬ x ≤ 600000 := fun hle => h3 (Nat.le_trans hle (by decide))
    have h2 : ¬ x ≤ 1200000 := fun hle => h3 (Nat.le_trans hle (by decide))
    rw [if_neg h1, if_neg h2, if_neg h3, if_pos h]
    exact Nat.le_trans (affine_mono h) (by decide : 17000000 + (3200000 - 1600000) * 30 ≤ 65000000)

private theorem nonSalaried_ge_3200k (p : Bool) (x : Nat) (h : 3200000 ≤ x) :
    65000000 ≤ nonSalariedTaxX100 p x := by
  dsimp only [nonSalariedTaxX100]
  have h1 : ¬ x ≤ 600000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h2 : ¬ x ≤ 1200000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h3 : ¬ x ≤ 1600000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  rw [if_neg h1, if_neg h2, if_neg h3]
  by_cases h4 : x ≤ 3200000
  · rw [if_pos h4]; rw [Nat.le_antisymm h4 h]; decide
  · rw [if_neg h4]
    by_cases h5 : x ≤ 5600000
    · rw [if_pos h5]; exact Nat.le_add_right _ _
    · rw [if_neg h5]; exact Nat.le_trans (by decide : 65000000 ≤ 161000000) (Nat.le_add_right _ _)

private theorem nonSalaried_le_5600k (p : Bool) (x : Nat) (h : x ≤ 5600000) :
    nonSalariedTaxX100 p x ≤ 161000000 := by
  by_cases h4 : x ≤ 3200000
  · exact Nat.le_trans (nonSalaried_le_3200k p x h4) (by decide)
  · dsimp only [nonSalariedTaxX100]
    have h1 : ¬ x ≤ 600000 := fun hle => h4 (Nat.le_trans hle (by decide))
    have h2 : ¬ x ≤ 1200000 := fun hle => h4 (Nat.le_trans hle (by decide))
    have h3 : ¬ x ≤ 1600000 := fun hle => h4 (Nat.le_trans hle (by decide))
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h]
    exact Nat.le_trans (affine_mono h) (by decide : 65000000 + (5600000 - 3200000) * 40 ≤ 161000000)

private theorem nonSalaried_ge_5600k (p : Bool) (x : Nat) (h : 5600000 ≤ x) :
    161000000 ≤ nonSalariedTaxX100 p x := by
  dsimp only [nonSalariedTaxX100]
  have h1 : ¬ x ≤ 600000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h2 : ¬ x ≤ 1200000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h3 : ¬ x ≤ 1600000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h4 : ¬ x ≤ 3200000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  by_cases h5 : x ≤ 5600000
  · rw [if_pos h5]; rw [Nat.le_antisymm h5 h]; decide
  · rw [if_neg h5]; exact Nat.le_add_right _ _

theorem nonSalariedTaxX100_mono (p : Bool) {x y : Nat} (hxy : x ≤ y) :
    nonSalariedTaxX100 p x ≤ nonSalariedTaxX100 p y := by
  by_cases hx1 : x ≤ 600000
  · rw [nonSalaried_slab1_le p x hx1]; exact Nat.zero_le _
  · by_cases hy2 : y ≤ 1200000
    · have hx2 : x ≤ 1200000 := Nat.le_trans hxy hy2
      have hy1 : ¬ y ≤ 600000 := fun h => hx1 (Nat.le_trans hxy h)
      dsimp only [nonSalariedTaxX100]
      rw [if_neg hx1, if_pos hx2, if_neg hy1, if_pos hy2]
      exact Nat.mul_le_mul_right 15 (Nat.sub_le_sub_right hxy 600000)
    · by_cases hx2 : x ≤ 1200000
      · exact Nat.le_trans (nonSalaried_le_1200k p x hx2) (nonSalaried_ge_1200k p y (nat_le_of_not_le hy2))
      · by_cases hy3 : y ≤ 1600000
        · have hx3 : x ≤ 1600000 := Nat.le_trans hxy hy3
          have hy1 : ¬ y ≤ 600000 := fun h => hx1 (Nat.le_trans hxy h)
          dsimp only [nonSalariedTaxX100]
          rw [if_neg hx1, if_neg hx2, if_pos hx3, if_neg hy1, if_neg hy2, if_pos hy3]
          exact affine_mono hxy
        · by_cases hx3 : x ≤ 1600000
          · exact Nat.le_trans (nonSalaried_le_1600k p x hx3) (nonSalaried_ge_1600k p y (nat_le_of_not_le hy3))
          · by_cases hy4 : y ≤ 3200000
            · have hx4 : x ≤ 3200000 := Nat.le_trans hxy hy4
              have hy1 : ¬ y ≤ 600000 := fun h => hx1 (Nat.le_trans hxy h)
              dsimp only [nonSalariedTaxX100]
              rw [if_neg hx1, if_neg hx2, if_neg hx3, if_pos hx4, if_neg hy1, if_neg hy2, if_neg hy3, if_pos hy4]
              exact affine_mono hxy
            · by_cases hx4 : x ≤ 3200000
              · exact Nat.le_trans (nonSalaried_le_3200k p x hx4) (nonSalaried_ge_3200k p y (nat_le_of_not_le hy4))
              · by_cases hy5 : y ≤ 5600000
                · have hx5 : x ≤ 5600000 := Nat.le_trans hxy hy5
                  have hy1 : ¬ y ≤ 600000 := fun h => hx1 (Nat.le_trans hxy h)
                  dsimp only [nonSalariedTaxX100]
                  rw [if_neg hx1, if_neg hx2, if_neg hx3, if_neg hx4, if_pos hx5,
                      if_neg hy1, if_neg hy2, if_neg hy3, if_neg hy4, if_pos hy5]
                  exact affine_mono hxy
                · by_cases hx5 : x ≤ 5600000
                  · exact Nat.le_trans (nonSalaried_le_5600k p x hx5) (nonSalaried_ge_5600k p y (nat_le_of_not_le hy5))
                  · have hy1 : ¬ y ≤ 600000 := fun h => hx1 (Nat.le_trans hxy h)
                    dsimp only [nonSalariedTaxX100]
                    rw [if_neg hx1, if_neg hx2, if_neg hx3, if_neg hx4, if_neg hx5,
                        if_neg hy1, if_neg hy2, if_neg hy3, if_neg hy4, if_neg hy5]
                    exact affine_mono hxy

theorem nonSalariedTax_mono (p : Bool) {x y : Nat} (hxy : x ≤ y) :
    nonSalariedTax p x ≤ nonSalariedTax p y :=
  z_div_le_div_right 100 (nonSalariedTaxX100_mono p hxy)

theorem profAOP_le_general (x : Nat) :
    nonSalariedTaxX100 true x ≤ nonSalariedTaxX100 false x := by
  dsimp only [nonSalariedTaxX100]
  by_cases h1 : x ≤ 600000
  · rw [if_pos h1, if_pos h1]; exact Nat.le_refl _
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : x ≤ 1200000
    · rw [if_pos h2, if_pos h2]; exact Nat.le_refl _
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : x ≤ 1600000
      · rw [if_pos h3, if_pos h3]; exact Nat.le_refl _
      · rw [if_neg h3, if_neg h3]
        by_cases h4 : x ≤ 3200000
        · rw [if_pos h4, if_pos h4]; exact Nat.le_refl _
        · rw [if_neg h4, if_neg h4]
          by_cases h5 : x ≤ 5600000
          · rw [if_pos h5, if_pos h5]; exact Nat.le_refl _
          · rw [if_neg h5, if_neg h5]
            exact affine_le_affine (Nat.le_refl _) (by decide)

/-! ## 2. First Schedule, Part I, Division I(2) — Salaried individuals (Finance Act, 2026) & Pension -/

def div1SalariedLeadText : StatutoryText :=
  { act := "Income Tax Ordinance, 2001 (XLIX of 2001)"
    citation := "First Schedule, Part I, Division I(2)"
    pdfFile := itoPdf
    pdfPage := 526
    verbatim := "Where the income of an individual chargeable under the head “salary” exceeds seventy-five per cent of his taxable income, the rates of tax to be applied shall be as set out in the following table, namely:—" }

def div1SalariedSlabs1To3Text : StatutoryText :=
  { act := "Income Tax Ordinance, 2001 (XLIX of 2001)"
    citation := "First Schedule, Part I, Division I(2) Slabs 1-3 (Finance Act, 2026)"
    pdfFile := itoPdf
    pdfPage := 527
    verbatim := "Where taxable income does not exceed Rs. 600,000/- | 0% | Where taxable income exceeds Rs. 600,000 but does not exceed Rs. 1,200,000/- | 1% of the amount exceeding Rs. 600,000/- | Where taxable income exceeds Rs. 1,200,000/- but does not exceed Rs. 2,200,000/- | Rs. 6,000 + 11% of the amount exceeding Rs. 1,200,000/-" }

def div1SalariedSlabs4To8Text : StatutoryText :=
  { act := "Income Tax Ordinance, 2001 (XLIX of 2001)"
    citation := "First Schedule, Part I, Division I(2) Slabs 4-8 (Finance Act, 2026)"
    pdfFile := itoPdf
    pdfPage := 528
    verbatim := "Where taxable income exceeds Rs. 2,200,000/- but does not exceed Rs. 3,200,000/- | Rs. 116,000 + 20% of the amount exceeding Rs. 2,200,000/- | Where taxable income exceeds Rs. 3,200,000/- but does not exceed Rs. 4,100,000/- | Rs. 316,000 + 25% of the amount exceeding Rs. 3,200,000/- | Where taxable income exceeds Rs. 4,100,000/- but does not exceed Rs. 5,600,000/- | Rs. 541,000 + 29% of the amount exceeding Rs. 4,100,000/- | Where taxable income exceeds Rs. 5,600,000/- but does not exceed Rs. 7,000,000/- | Rs. 976,000 + 32% of the amount exceeding Rs. 5,600,000/- | Where taxable income exceeds Rs. 7,000,000/- | Rs. 1,424,000/- + 35% of the amount exceeding Rs. 7,000,000/-:" }

def div1PensionProvisoText : StatutoryText :=
  { act := "Income Tax Ordinance, 2001 (XLIX of 2001)"
    citation := "First Schedule, Part I, Division I(2) Pension Proviso"
    pdfFile := itoPdf
    pdfPage := 528
    verbatim := "Provided that pension received by an individual from a former employer in a tax year, the rate of tax on such income shall be set out in the following Table namely: — S. No. Description (1) (2) 1. Where the amount of pension received does not exceed rupees ten million 2. Where the amount of pension received exceeds rupees ten million Rate of Tax (3) 0% of the amount 5% of the amount exceeding rupees ten million" }

/-- Whether an individual qualifies for the Division I(2) salaried table
(`salary > 75% of taxableIncome`, i.e., `4 * salary > 3 * taxableIncome`). -/
def isSalariedTaxpayer (salary taxableIncome : Nat) : Bool :=
  decide (3 * taxableIncome < 4 * salary)

/-- Tax in paisa (100 × exact Rupees) under First Schedule, Part I, Div I(2) (Finance Act, 2026). -/
def salariedTaxX100 (income : Nat) : Nat :=
  if income ≤ 600000 then
    0
  else if income ≤ 1200000 then
    (income - 600000) * 1
  else if income ≤ 2200000 then
    600000 + (income - 1200000) * 11
  else if income ≤ 3200000 then
    11600000 + (income - 2200000) * 20
  else if income ≤ 4100000 then
    31600000 + (income - 3200000) * 25
  else if income ≤ 5600000 then
    54100000 + (income - 4100000) * 29
  else if income ≤ 7000000 then
    97600000 + (income - 5600000) * 32
  else
    142400000 + (income - 7000000) * 35

def salariedTax (income : Nat) : Nat :=
  salariedTaxX100 income / 100

/-- Pension tax under the First Schedule, Part I, Division I(2) Proviso (rate schedule only;
under s. 12(2A) as inserted by Finance Act 2025, an individual aged 70+ is exempt from tax
on pension income and an individual continuing to work for the former employer or its
associate is taxed under the ordinary Div I(1)/(2) tables instead). -/
def pensionTaxX100 (pension : Nat) : Nat :=
  if pension ≤ 10000000 then 0 else (pension - 10000000) * 5

/-- Full Section 12(2A) + Division I(2) Proviso pension tax (whole rupees):
exempt when `age ≥ 70`; applies the Div I(2) pension proviso table when `age < 70` and
not continuing to work for the former employer or its associate. -/
def pensionTaxWithSec12_2A (age : Nat) (continuesForFormerEmployer : Bool)
    (usesSalariedTable isProfAOP : Bool) (pension : Nat) : Nat :=
  if 70 ≤ age then
    0
  else if continuesForFormerEmployer then
    if usesSalariedTable then salariedTax pension else nonSalariedTax isProfAOP pension
  else
    pensionTaxX100 pension / 100

theorem pension_exempt_at_age_70 (c s p : Bool) (pension : Nat) (age : Nat) (h : 70 ≤ age) :
    pensionTaxWithSec12_2A age c s p pension = 0 := by
  dsimp only [pensionTaxWithSec12_2A]
  rw [if_pos h]

def pensionTax (pension : Nat) : Nat :=
  pensionTaxX100 pension / 100

theorem salaried_slab_continuity :
    (1200000 - 600000) * 1 = 600000 ∧
    600000 + (2200000 - 1200000) * 11 = 11600000 ∧
    11600000 + (3200000 - 2200000) * 20 = 31600000 ∧
    31600000 + (4100000 - 3200000) * 25 = 54100000 ∧
    54100000 + (5600000 - 4100000) * 29 = 97600000 ∧
    97600000 + (7000000 - 5600000) * 32 = 142400000 := by
  decide +kernel

private theorem salaried_le_1200k (x : Nat) (h : x ≤ 1200000) : salariedTaxX100 x ≤ 600000 := by
  dsimp only [salariedTaxX100]
  by_cases h1 : x ≤ 600000
  · rw [if_pos h1]; exact Nat.zero_le _
  · rw [if_neg h1, if_pos h]
    exact Nat.le_trans (Nat.mul_le_mul_right 1 (Nat.sub_le_sub_right h 600000)) (by decide)

private theorem salaried_ge_1200k (x : Nat) (h : 1200000 ≤ x) : 600000 ≤ salariedTaxX100 x := by
  dsimp only [salariedTaxX100]
  have h1 : ¬ x ≤ 600000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  rw [if_neg h1]
  by_cases h2 : x ≤ 1200000
  · rw [if_pos h2, Nat.le_antisymm h2 h]; decide
  · rw [if_neg h2]
    by_cases h3 : x ≤ 2200000
    · rw [if_pos h3]; exact Nat.le_add_right _ _
    · rw [if_neg h3]
      by_cases h4 : x ≤ 3200000
      · rw [if_pos h4]; exact Nat.le_trans (by decide : 600000 ≤ 11600000) (Nat.le_add_right _ _)
      · rw [if_neg h4]
        by_cases h5 : x ≤ 4100000
        · rw [if_pos h5]; exact Nat.le_trans (by decide : 600000 ≤ 31600000) (Nat.le_add_right _ _)
        · rw [if_neg h5]
          by_cases h6 : x ≤ 5600000
          · rw [if_pos h6]; exact Nat.le_trans (by decide : 600000 ≤ 54100000) (Nat.le_add_right _ _)
          · rw [if_neg h6]
            by_cases h7 : x ≤ 7000000
            · rw [if_pos h7]; exact Nat.le_trans (by decide : 600000 ≤ 97600000) (Nat.le_add_right _ _)
            · rw [if_neg h7]; exact Nat.le_trans (by decide : 600000 ≤ 142400000) (Nat.le_add_right _ _)

private theorem salaried_le_2200k (x : Nat) (h : x ≤ 2200000) : salariedTaxX100 x ≤ 11600000 := by
  by_cases h2 : x ≤ 1200000
  · exact Nat.le_trans (salaried_le_1200k x h2) (by decide)
  · dsimp only [salariedTaxX100]
    have h1 : ¬ x ≤ 600000 := fun hle => h2 (Nat.le_trans hle (by decide))
    rw [if_neg h1, if_neg h2, if_pos h]
    exact Nat.le_trans (affine_mono h) (by decide : 600000 + (2200000 - 1200000) * 11 ≤ 11600000)

private theorem salaried_ge_2200k (x : Nat) (h : 2200000 ≤ x) : 11600000 ≤ salariedTaxX100 x := by
  dsimp only [salariedTaxX100]
  have h1 : ¬ x ≤ 600000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h2 : ¬ x ≤ 1200000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  rw [if_neg h1, if_neg h2]
  by_cases h3 : x ≤ 2200000
  · rw [if_pos h3, Nat.le_antisymm h3 h]; decide
  · rw [if_neg h3]
    by_cases h4 : x ≤ 3200000
    · rw [if_pos h4]; exact Nat.le_add_right _ _
    · rw [if_neg h4]
      by_cases h5 : x ≤ 4100000
      · rw [if_pos h5]; exact Nat.le_trans (by decide : 11600000 ≤ 31600000) (Nat.le_add_right _ _)
      · rw [if_neg h5]
        by_cases h6 : x ≤ 5600000
        · rw [if_pos h6]; exact Nat.le_trans (by decide : 11600000 ≤ 54100000) (Nat.le_add_right _ _)
        · rw [if_neg h6]
          by_cases h7 : x ≤ 7000000
          · rw [if_pos h7]; exact Nat.le_trans (by decide : 11600000 ≤ 97600000) (Nat.le_add_right _ _)
          · rw [if_neg h7]; exact Nat.le_trans (by decide : 11600000 ≤ 142400000) (Nat.le_add_right _ _)

private theorem salaried_le_3200k (x : Nat) (h : x ≤ 3200000) : salariedTaxX100 x ≤ 31600000 := by
  by_cases h3 : x ≤ 2200000
  · exact Nat.le_trans (salaried_le_2200k x h3) (by decide)
  · dsimp only [salariedTaxX100]
    have h1 : ¬ x ≤ 600000 := fun hle => h3 (Nat.le_trans hle (by decide))
    have h2 : ¬ x ≤ 1200000 := fun hle => h3 (Nat.le_trans hle (by decide))
    rw [if_neg h1, if_neg h2, if_neg h3, if_pos h]
    exact Nat.le_trans (affine_mono h) (by decide : 11600000 + (3200000 - 2200000) * 20 ≤ 31600000)

private theorem salaried_ge_3200k (x : Nat) (h : 3200000 ≤ x) : 31600000 ≤ salariedTaxX100 x := by
  dsimp only [salariedTaxX100]
  have h1 : ¬ x ≤ 600000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h2 : ¬ x ≤ 1200000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h3 : ¬ x ≤ 2200000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  rw [if_neg h1, if_neg h2, if_neg h3]
  by_cases h4 : x ≤ 3200000
  · rw [if_pos h4, Nat.le_antisymm h4 h]; decide
  · rw [if_neg h4]
    by_cases h5 : x ≤ 4100000
    · rw [if_pos h5]; exact Nat.le_add_right _ _
    · rw [if_neg h5]
      by_cases h6 : x ≤ 5600000
      · rw [if_pos h6]; exact Nat.le_trans (by decide : 31600000 ≤ 54100000) (Nat.le_add_right _ _)
      · rw [if_neg h6]
        by_cases h7 : x ≤ 7000000
        · rw [if_pos h7]; exact Nat.le_trans (by decide : 31600000 ≤ 97600000) (Nat.le_add_right _ _)
        · rw [if_neg h7]; exact Nat.le_trans (by decide : 31600000 ≤ 142400000) (Nat.le_add_right _ _)

private theorem salaried_le_4100k (x : Nat) (h : x ≤ 4100000) : salariedTaxX100 x ≤ 54100000 := by
  by_cases h4 : x ≤ 3200000
  · exact Nat.le_trans (salaried_le_3200k x h4) (by decide)
  · dsimp only [salariedTaxX100]
    have h1 : ¬ x ≤ 600000 := fun hle => h4 (Nat.le_trans hle (by decide))
    have h2 : ¬ x ≤ 1200000 := fun hle => h4 (Nat.le_trans hle (by decide))
    have h3 : ¬ x ≤ 2200000 := fun hle => h4 (Nat.le_trans hle (by decide))
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h]
    exact Nat.le_trans (affine_mono h) (by decide : 31600000 + (4100000 - 3200000) * 25 ≤ 54100000)

private theorem salaried_ge_4100k (x : Nat) (h : 4100000 ≤ x) : 54100000 ≤ salariedTaxX100 x := by
  dsimp only [salariedTaxX100]
  have h1 : ¬ x ≤ 600000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h2 : ¬ x ≤ 1200000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h3 : ¬ x ≤ 2200000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h4 : ¬ x ≤ 3200000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  by_cases h5 : x ≤ 4100000
  · rw [if_pos h5, Nat.le_antisymm h5 h]; decide
  · rw [if_neg h5]
    by_cases h6 : x ≤ 5600000
    · rw [if_pos h6]; exact Nat.le_add_right _ _
    · rw [if_neg h6]
      by_cases h7 : x ≤ 7000000
      · rw [if_pos h7]; exact Nat.le_trans (by decide : 54100000 ≤ 97600000) (Nat.le_add_right _ _)
      · rw [if_neg h7]; exact Nat.le_trans (by decide : 54100000 ≤ 142400000) (Nat.le_add_right _ _)

private theorem salaried_le_5600k (x : Nat) (h : x ≤ 5600000) : salariedTaxX100 x ≤ 97600000 := by
  by_cases h5 : x ≤ 4100000
  · exact Nat.le_trans (salaried_le_4100k x h5) (by decide)
  · dsimp only [salariedTaxX100]
    have h1 : ¬ x ≤ 600000 := fun hle => h5 (Nat.le_trans hle (by decide))
    have h2 : ¬ x ≤ 1200000 := fun hle => h5 (Nat.le_trans hle (by decide))
    have h3 : ¬ x ≤ 2200000 := fun hle => h5 (Nat.le_trans hle (by decide))
    have h4 : ¬ x ≤ 3200000 := fun hle => h5 (Nat.le_trans hle (by decide))
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h]
    exact Nat.le_trans (affine_mono h) (by decide : 54100000 + (5600000 - 4100000) * 29 ≤ 97600000)

private theorem salaried_ge_5600k (x : Nat) (h : 5600000 ≤ x) : 97600000 ≤ salariedTaxX100 x := by
  dsimp only [salariedTaxX100]
  have h1 : ¬ x ≤ 600000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h2 : ¬ x ≤ 1200000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h3 : ¬ x ≤ 2200000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h4 : ¬ x ≤ 3200000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h5 : ¬ x ≤ 4100000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
  by_cases h6 : x ≤ 5600000
  · rw [if_pos h6, Nat.le_antisymm h6 h]; decide
  · rw [if_neg h6]
    by_cases h7 : x ≤ 7000000
    · rw [if_pos h7]; exact Nat.le_add_right _ _
    · rw [if_neg h7]; exact Nat.le_trans (by decide : 97600000 ≤ 142400000) (Nat.le_add_right _ _)

private theorem salaried_le_7000k (x : Nat) (h : x ≤ 7000000) : salariedTaxX100 x ≤ 142400000 := by
  by_cases h6 : x ≤ 5600000
  · exact Nat.le_trans (salaried_le_5600k x h6) (by decide)
  · dsimp only [salariedTaxX100]
    have h1 : ¬ x ≤ 600000 := fun hle => h6 (Nat.le_trans hle (by decide))
    have h2 : ¬ x ≤ 1200000 := fun hle => h6 (Nat.le_trans hle (by decide))
    have h3 : ¬ x ≤ 2200000 := fun hle => h6 (Nat.le_trans hle (by decide))
    have h4 : ¬ x ≤ 3200000 := fun hle => h6 (Nat.le_trans hle (by decide))
    have h5 : ¬ x ≤ 4100000 := fun hle => h6 (Nat.le_trans hle (by decide))
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h]
    exact Nat.le_trans (affine_mono h) (by decide : 97600000 + (7000000 - 5600000) * 32 ≤ 142400000)

private theorem salaried_ge_7000k (x : Nat) (h : 7000000 ≤ x) : 142400000 ≤ salariedTaxX100 x := by
  dsimp only [salariedTaxX100]
  have h1 : ¬ x ≤ 600000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h2 : ¬ x ≤ 1200000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h3 : ¬ x ≤ 2200000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h4 : ¬ x ≤ 3200000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h5 : ¬ x ≤ 4100000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  have h6 : ¬ x ≤ 5600000 := fun hle => absurd (Nat.le_trans h hle) (by decide)
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]
  by_cases h7 : x ≤ 7000000
  · rw [if_pos h7, Nat.le_antisymm h7 h]; decide
  · rw [if_neg h7]; exact Nat.le_add_right _ _

theorem salariedTaxX100_mono {x y : Nat} (hxy : x ≤ y) :
    salariedTaxX100 x ≤ salariedTaxX100 y := by
  by_cases hx1 : x ≤ 600000
  · dsimp only [salariedTaxX100]; rw [if_pos hx1]; exact Nat.zero_le _
  · by_cases hy2 : y ≤ 1200000
    · have hx2 : x ≤ 1200000 := Nat.le_trans hxy hy2
      have hy1 : ¬ y ≤ 600000 := fun h => hx1 (Nat.le_trans hxy h)
      dsimp only [salariedTaxX100]
      rw [if_neg hx1, if_pos hx2, if_neg hy1, if_pos hy2]
      exact Nat.mul_le_mul_right 1 (Nat.sub_le_sub_right hxy 600000)
    · by_cases hx2 : x ≤ 1200000
      · exact Nat.le_trans (salaried_le_1200k x hx2) (salaried_ge_1200k y (nat_le_of_not_le hy2))
      · by_cases hy3 : y ≤ 2200000
        · have hx3 : x ≤ 2200000 := Nat.le_trans hxy hy3
          have hy1 : ¬ y ≤ 600000 := fun h => hx1 (Nat.le_trans hxy h)
          dsimp only [salariedTaxX100]
          rw [if_neg hx1, if_neg hx2, if_pos hx3, if_neg hy1, if_neg hy2, if_pos hy3]
          exact affine_mono hxy
        · by_cases hx3 : x ≤ 2200000
          · exact Nat.le_trans (salaried_le_2200k x hx3) (salaried_ge_2200k y (nat_le_of_not_le hy3))
          · by_cases hy4 : y ≤ 3200000
            · have hx4 : x ≤ 3200000 := Nat.le_trans hxy hy4
              have hy1 : ¬ y ≤ 600000 := fun h => hx1 (Nat.le_trans hxy h)
              dsimp only [salariedTaxX100]
              rw [if_neg hx1, if_neg hx2, if_neg hx3, if_pos hx4, if_neg hy1, if_neg hy2, if_neg hy3, if_pos hy4]
              exact affine_mono hxy
            · by_cases hx4 : x ≤ 3200000
              · exact Nat.le_trans (salaried_le_3200k x hx4) (salaried_ge_3200k y (nat_le_of_not_le hy4))
              · by_cases hy5 : y ≤ 4100000
                · have hx5 : x ≤ 4100000 := Nat.le_trans hxy hy5
                  have hy1 : ¬ y ≤ 600000 := fun h => hx1 (Nat.le_trans hxy h)
                  dsimp only [salariedTaxX100]
                  rw [if_neg hx1, if_neg hx2, if_neg hx3, if_neg hx4, if_pos hx5,
                      if_neg hy1, if_neg hy2, if_neg hy3, if_neg hy4, if_pos hy5]
                  exact affine_mono hxy
                · by_cases hx5 : x ≤ 4100000
                  · exact Nat.le_trans (salaried_le_4100k x hx5) (salaried_ge_4100k y (nat_le_of_not_le hy5))
                  · by_cases hy6 : y ≤ 5600000
                    · have hx6 : x ≤ 5600000 := Nat.le_trans hxy hy6
                      have hy1 : ¬ y ≤ 600000 := fun h => hx1 (Nat.le_trans hxy h)
                      dsimp only [salariedTaxX100]
                      rw [if_neg hx1, if_neg hx2, if_neg hx3, if_neg hx4, if_neg hx5, if_pos hx6,
                          if_neg hy1, if_neg hy2, if_neg hy3, if_neg hy4, if_neg hy5, if_pos hy6]
                      exact affine_mono hxy
                    · by_cases hx6 : x ≤ 5600000
                      · exact Nat.le_trans (salaried_le_5600k x hx6) (salaried_ge_5600k y (nat_le_of_not_le hy6))
                      · by_cases hy7 : y ≤ 7000000
                        · have hx7 : x ≤ 7000000 := Nat.le_trans hxy hy7
                          have hy1 : ¬ y ≤ 600000 := fun h => hx1 (Nat.le_trans hxy h)
                          dsimp only [salariedTaxX100]
                          rw [if_neg hx1, if_neg hx2, if_neg hx3, if_neg hx4, if_neg hx5, if_neg hx6, if_pos hx7,
                              if_neg hy1, if_neg hy2, if_neg hy3, if_neg hy4, if_neg hy5, if_neg hy6, if_pos hy7]
                          exact affine_mono hxy
                        · by_cases hx7 : x ≤ 7000000
                          · exact Nat.le_trans (salaried_le_7000k x hx7) (salaried_ge_7000k y (nat_le_of_not_le hy7))
                          · have hy1 : ¬ y ≤ 600000 := fun h => hx1 (Nat.le_trans hxy h)
                            dsimp only [salariedTaxX100]
                            rw [if_neg hx1, if_neg hx2, if_neg hx3, if_neg hx4, if_neg hx5, if_neg hx6, if_neg hx7,
                                if_neg hy1, if_neg hy2, if_neg hy3, if_neg hy4, if_neg hy5, if_neg hy6, if_neg hy7]
                            exact affine_mono hxy

theorem salariedTax_mono {x y : Nat} (hxy : x ≤ y) :
    salariedTax x ≤ salariedTax y :=
  z_div_le_div_right 100 (salariedTaxX100_mono hxy)

theorem pensionTax_mono {x y : Nat} (hxy : x ≤ y) :
    pensionTax x ≤ pensionTax y := by
  apply z_div_le_div_right 100
  dsimp only [pensionTaxX100]
  by_cases hx : x ≤ 10000000
  · rw [if_pos hx]; exact Nat.zero_le _
  · have hy : ¬ y ≤ 10000000 := fun h => hx (Nat.le_trans hxy h)
    rw [if_neg hx, if_neg hy]
    exact Nat.mul_le_mul_right 5 (Nat.sub_le_sub_right hxy 10000000)

/-- At EVERY income level `x`, salaried base tax never exceeds non-salaried tax
(including the lower 40% professional AOP table). -/
theorem salariedTaxX100_le_nonSalariedTaxX100 (p : Bool) (x : Nat) :
    salariedTaxX100 x ≤ nonSalariedTaxX100 p x := by
  have hstep : salariedTaxX100 x ≤ nonSalariedTaxX100 true x := by
    dsimp only [salariedTaxX100, nonSalariedTaxX100]
    by_cases h600 : x ≤ 600000
    · rw [if_pos h600, if_pos h600]; exact Nat.le_refl _
    · rw [if_neg h600, if_neg h600]
      by_cases h1200 : x ≤ 1200000
      · rw [if_pos h1200, if_pos h1200]
        exact Nat.mul_le_mul_left (x - 600000) (by decide)
      · rw [if_neg h1200, if_neg h1200]
        by_cases h1600 : x ≤ 1600000
        · have h2200 : x ≤ 2200000 := Nat.le_trans h1600 (by decide)
          rw [if_pos h2200, if_pos h1600]
          exact affine_le_affine (by decide) (by decide)
        · rw [if_neg h1600]
          have h1600ge : 1600000 ≤ x := nat_le_of_not_le h1600
          by_cases h2200 : x ≤ 2200000
          · have h3200 : x ≤ 3200000 := Nat.le_trans h2200 (by decide)
            rw [if_pos h2200, if_pos h3200]
            rw [affine_rebase (by decide : 1200000 ≤ 1600000) h1600ge]
            exact affine_le_affine (by decide : 600000 + (1600000 - 1200000) * 11 ≤ 17000000) (by decide)
          · rw [if_neg h2200]
            have h2200ge : 2200000 ≤ x := nat_le_of_not_le h2200
            by_cases h3200 : x ≤ 3200000
            · rw [if_pos h3200, if_pos h3200]
              rw [affine_rebase (by decide : 1600000 ≤ 2200000) h2200ge]
              exact affine_le_affine (by decide : 11600000 ≤ 17000000 + (2200000 - 1600000) * 30) (by decide)
            · rw [if_neg h3200, if_neg h3200]
              have h3200ge : 3200000 ≤ x := nat_le_of_not_le h3200
              by_cases h4100 : x ≤ 4100000
              · have h5600 : x ≤ 5600000 := Nat.le_trans h4100 (by decide)
                rw [if_pos h4100, if_pos h5600]
                exact affine_le_affine (by decide) (by decide)
              · rw [if_neg h4100]
                have h4100ge : 4100000 ≤ x := nat_le_of_not_le h4100
                by_cases h5600 : x ≤ 5600000
                · rw [if_pos h5600, if_pos h5600]
                  rw [affine_rebase (by decide : 3200000 ≤ 4100000) h4100ge]
                  exact affine_le_affine (by decide : 54100000 ≤ 65000000 + (4100000 - 3200000) * 40) (by decide)
                · rw [if_neg h5600, if_neg h5600]
                  have h5600ge : 5600000 ≤ x := nat_le_of_not_le h5600
                  by_cases h7000 : x ≤ 7000000
                  · rw [if_pos h7000]
                    exact affine_le_affine (by decide) (by decide)
                  · rw [if_neg h7000]
                    have h7000ge : 7000000 ≤ x := nat_le_of_not_le h7000
                    rw [affine_rebase (by decide : 5600000 ≤ 7000000) h7000ge]
                    exact affine_le_affine (by decide : 142400000 ≤ 161000000 + (7000000 - 5600000) * 40) (by decide)
  cases p with
  | true => exact hstep
  | false => exact Nat.le_trans hstep (profAOP_le_general x)

theorem salariedTax_le_nonSalariedTax (p : Bool) (x : Nat) :
    salariedTax x ≤ nonSalariedTax p x :=
  z_div_le_div_right 100 (salariedTaxX100_le_nonSalariedTaxX100 p x)

/-! ## 3. Section 4AB — 10% Surcharge Cliff at Rs. 10,000,000 -/

def sec4ABSurchargeText : StatutoryText :=
  { act := "Income Tax Ordinance, 2001 (XLIX of 2001)"
    citation := "Section 4AB (amended by Finance Act, 2026)"
    pdfFile := itoPdf
    pdfPage := 53
    verbatim := "Subject to this Ordinance, a surcharge shall be payable by every individual and association of persons at the rate of ten percent of the income tax imposed under Division I of Part I of the First Schedule where the taxable income exceeds rupees ten million : Provided that in case of an individual deriving income chargeable under the head “Salary”, no surcharge shall be payable." }

/-- Surcharge under Section 4AB: 10% of the ENTIRE Division I tax (not merely the
tax on income exceeding Rs. 10,000,000) whenever `income > 10,000,000` and the
taxpayer does NOT derive income chargeable under the head "Salary" (`hasSalaryIncome = false`).
Note: Division I(2) uses a `> 75%` salary test (`usesSalariedTable`), whereas the s. 4AB
proviso literally exempts any individual deriving income under the head "Salary" (`hasSalaryIncome`). -/
def surcharge4AB (hasSalaryIncome usesSalariedTable isProfAOP : Bool) (income : Nat) : Nat :=
  if hasSalaryIncome then
    0
  else if income ≤ 10000000 then
    0
  else
    (if usesSalariedTable then salariedTax income else nonSalariedTax isProfAOP income) * 10 / 100

def totalPersonalTax (hasSalaryIncome usesSalariedTable isProfAOP : Bool) (income : Nat) : Nat :=
  (if usesSalariedTable then salariedTax income else nonSalariedTax isProfAOP income) +
  surcharge4AB hasSalaryIncome usesSalariedTable isProfAOP income

def netAfterPersonalTax (hasSalaryIncome usesSalariedTable isProfAOP : Bool) (income : Nat) : Nat :=
  income - totalPersonalTax hasSalaryIncome usesSalariedTable isProfAOP income

/-- **Section 4AB Cliff Theorem (Non-Salaried, no Salary head income):** Earning Rs. 1 more
above Rs. 10,000,000 triggers the 10% surcharge on the ENTIRE Rs. 3,590,000 base tax, jumping
total tax by Rs. 359,000 and **reducing after-tax net income by Rs. 358,999**
(from Rs. 6,410,000 down to Rs. 6,051,001). -/
theorem surcharge4AB_cliff_at_10M :
    totalPersonalTax false false false 10000000 = 3590000 ∧
    totalPersonalTax false false false 10000001 = 3949000 ∧
    netAfterPersonalTax false false false 10000000 = 6410000 ∧
    netAfterPersonalTax false false false 10000001 = 6051001 ∧
    netAfterPersonalTax false false false 10000000 - netAfterPersonalTax false false false 10000001 = 358999 := by
  decide +kernel

/-- **Section 4AB Cliff Theorem (Professional AOP):** Earning Rs. 1 more above Rs. 10,000,000
reduces a professional AOP's after-tax net income by Rs. 336,999. -/
theorem surcharge4AB_cliff_profAOP_at_10M :
    netAfterPersonalTax false false true 10000000 = 6630000 ∧
    netAfterPersonalTax false false true 10000001 = 6293001 ∧
    netAfterPersonalTax false false true 10000000 - netAfterPersonalTax false false true 10000001 = 336999 := by
  decide +kernel

/-- **Mixed-Income Literal Reading (Div I(1) table + s. 4AB Salary proviso):**
An individual with 60% salary (`≤ 75%`) uses the Div I(1) non-salaried table yet is
literally exempt from the s. 4AB surcharge under the proviso. -/
theorem mixed_salary_no_4AB_surcharge :
    isSalariedTaxpayer 6000000 10000001 = false ∧
    totalPersonalTax true false false 10000001 = 3590000 := by
  decide +kernel

/-- Non-salaried after-tax net income is provably NOT monotone in gross income. -/
theorem nonSalaried_net_not_monotone :
    ¬ (∀ x y : Nat, x ≤ y →
        netAfterPersonalTax false false false x ≤ netAfterPersonalTax false false false y) := by
  intro hmono
  have hle : netAfterPersonalTax false false false 10000000 ≤
      netAfterPersonalTax false false false 10000001 :=
    hmono 10000000 10000001 (by decide)
  have hgt : netAfterPersonalTax false false false 10000001 <
      netAfterPersonalTax false false false 10000000 := by
    decide +kernel
  exact Nat.not_lt_of_ge hle hgt

/-- Any individual deriving income under the head "Salary" is exempt from Section 4AB surcharge. -/
theorem salaried_exempt_from_4AB (u p : Bool) (x : Nat) :
    surcharge4AB true u p x = 0 := rfl

theorem salaried_no_cliff_at_10M :
    netAfterPersonalTax true true false 10000000 = 7526000 ∧
    netAfterPersonalTax true true false 10000001 = 7526001 := by
  decide +kernel

/-! ## 4. First Schedule, Part I, Division IIB (Section 4C) — Super Tax Cliffs -/

def div2BSuperTaxText : StatutoryText :=
  { act := "Income Tax Ordinance, 2001 (XLIX of 2001)"
    citation := "First Schedule, Part I, Division IIB (Section 4C, Finance Act, 2026)"
    pdfFile := itoPdf
    pdfPage := 533
    verbatim := "Income of a banking company exceeding Rs. 150 million | 10% of the income | Income of a person, which is computed as per Part I of the Fifth Schedule, exceeding Rs. 150 million, so far as it does not exceed the limit specified in rule 4 of that Part | 10% of the income | Income of a person, engaged in deriving income from sale of any kind of fertilizer, exceeding Rs. 150 million. | 10% of the income | Income of a person other than those mentioned in S. No. 1, 2 and 3, exceeding Rs. 500 million | 8% of the income" }

inductive SuperTaxCategory where
  | banking
  | fifthSchedulePartI
  | fertilizer
  | other
  deriving DecidableEq, Repr

/-- Section 4C Super Tax (Finance Act, 2026 Division IIB, ongoing regime): levied as a flat
percentage of **total** income (not merely the excess above the threshold).
Note: For `fifthSchedulePartI`, row 2 expressly subjects the 10% rate to the petroleum-agreement
aggregate limit in Rule 4 of Part I of the Fifth Schedule; the non-monotonicity theorem below
is therefore stated for the three uncapped categories (`banking`, `fertilizer`, `other`). -/
def superTax4C (cat : SuperTaxCategory) (income : Nat) : Nat :=
  match cat with
  | .banking | .fifthSchedulePartI | .fertilizer =>
    if income ≤ 150000000 then 0 else income * 10 / 100
  | .other =>
    if income ≤ 500000000 then 0 else income * 8 / 100

def netAfterSuperTax (cat : SuperTaxCategory) (income : Nat) : Nat :=
  income - superTax4C cat income

/-- **Section 4C Cliff Theorem (Banking / Fertilizer):**
Because Division IIB levies `10% of the income` (not the excess), earning Rs. 1 above
Rs. 150,000,000 jumps Super Tax from Rs. 0 to Rs. 15,000,000, crashing net income by
**Rs. 14,999,999**. -/
theorem superTax4C_cliff_150M :
    superTax4C .banking 150000000 = 0 ∧
    superTax4C .banking 150000001 = 15000000 ∧
    netAfterSuperTax .banking 150000000 = 150000000 ∧
    netAfterSuperTax .banking 150000001 = 135000001 ∧
    netAfterSuperTax .banking 150000000 - netAfterSuperTax .banking 150000001 = 14999999 := by
  decide +kernel

/-- **Section 4C Cliff Theorem (General Persons > Rs. 500M):**
Because Division IIB levies `8% of the income` (not the excess), earning Rs. 1 above
Rs. 500,000,000 jumps Super Tax from Rs. 0 to Rs. 40,000,000, crashing net income by
**Rs. 39,999,999**. -/
theorem superTax4C_cliff_500M :
    superTax4C .other 500000000 = 0 ∧
    superTax4C .other 500000001 = 40000000 ∧
    netAfterSuperTax .other 500000000 = 500000000 ∧
    netAfterSuperTax .other 500000001 = 460000001 ∧
    netAfterSuperTax .other 500000000 - netAfterSuperTax .other 500000001 = 39999999 := by
  decide +kernel

theorem superTax4C_net_not_monotone (cat : SuperTaxCategory) (huncapped : cat ≠ .fifthSchedulePartI) :
    ¬ (∀ x y : Nat, x ≤ y → netAfterSuperTax cat x ≤ netAfterSuperTax cat y) := by
  intro hmono
  cases cat with
  | banking =>
    exact Nat.not_lt_of_ge (hmono 150000000 150000001 (by decide)) (by decide +kernel)
  | fifthSchedulePartI =>
    exact absurd rfl huncapped
  | fertilizer =>
    exact Nat.not_lt_of_ge (hmono 150000000 150000001 (by decide)) (by decide +kernel)
  | other =>
    exact Nat.not_lt_of_ge (hmono 500000000 500000001 (by decide)) (by decide +kernel)

end Statutes.Tax
