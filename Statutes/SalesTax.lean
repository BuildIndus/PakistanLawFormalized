import Statutes.Source

/-! # Sales Tax Act, 1990

Core arithmetic from the FBR text amended through 30 June 2026. Rates are exact:
`X100` results are in hundredths of the input amount's unit. Period accounting
uses nonnegative whole amounts in a common unit chosen by the caller. This
module does not determine legal eligibility, special rates, notified exceptions,
or a statutory rounding policy.
-/

namespace Statutes.SalesTax

private def salesTaxPdf : String :=
  "pdfs/administratorf6d20932403661e059756ab223d8542b-acfeadcfe7c3.pdf"

/-! ## Section 3 — Standard and further tax -/

def standardTaxText : StatutoryText :=
  { act := "Sales Tax Act, 1990 (VII of 1990)"
    citation := "Section 3(1)"
    pdfFile := salesTaxPdf
    pdfPage := 28
    verbatim := "Subject to the provisions of this Act, there shall be charged, levied and paid a tax known as sales tax at the rate of eighteen per cent of the value of–" }

/-- Standard-rate tax on a value falling under section 3(1). -/
def standardTaxX100 (value : Nat) : Nat :=
  value * 18

def furtherTaxText : StatutoryText :=
  { act := "Sales Tax Act, 1990 (VII of 1990)"
    citation := "Section 3(1A)"
    pdfFile := salesTaxPdf
    pdfPage := 28
    verbatim := "Subject to the provision of sub section (6) of section 8 or any notification issued thereunder, where taxable supplies are made to a person who has not obtained registration number or he is not an active taxpayer, there shall be charged, levied and paid a further tax at the rate of four percent of the value In addition to the rate specified in sub sections (1), (1B), (2), (5), (6) and section 4 provided that the Federal Govt. may, by notification in the official Gazette, specify the taxable supplies in respect of which the further tax shall not be charged, levied and paid." }

/-- Further tax by recipient status, for supplies within section 3(1A) and not
excluded by section 8(6) or applicable notifications. -/
def furtherTaxX100 (hasRegistrationNumber isActiveTaxpayer : Bool) (value : Nat) : Nat :=
  if hasRegistrationNumber && isActiveTaxpayer then 0 else value * 4

/-- The combined amount when the underlying supply is both standard-rated and
within the scope of the further-tax rule. -/
def supplyTaxX100 (hasRegistrationNumber isActiveTaxpayer : Bool) (value : Nat) : Nat :=
  standardTaxX100 value + furtherTaxX100 hasRegistrationNumber isActiveTaxpayer value

theorem supplyTax_registered_active (value : Nat) :
    supplyTaxX100 true true value = value * 18 := rfl

theorem supplyTax_unregistered (isActiveTaxpayer : Bool) (value : Nat) :
    supplyTaxX100 false isActiveTaxpayer value = value * 22 := by
  change value * 18 + value * 4 = value * 22
  exact (Nat.mul_add value 18 4).symm

theorem supplyTax_registered_inactive (value : Nat) :
    supplyTaxX100 true false value = value * 22 := by
  change value * 18 + value * 4 = value * 22
  exact (Nat.mul_add value 18 4).symm

theorem supplyTax_unregistered_difference (isActiveTaxpayer : Bool) (value : Nat) :
    supplyTaxX100 false isActiveTaxpayer value =
      supplyTaxX100 true true value + value * 4 := rfl

theorem supplyTax_mono (hasRegistrationNumber isActiveTaxpayer : Bool) {x y : Nat}
    (h : x ≤ y) :
    supplyTaxX100 hasRegistrationNumber isActiveTaxpayer x ≤
      supplyTaxX100 hasRegistrationNumber isActiveTaxpayer y := by
  cases hasRegistrationNumber
  · rw [supplyTax_unregistered, supplyTax_unregistered]
    exact Nat.mul_le_mul_right 22 h
  · cases isActiveTaxpayer
    · rw [supplyTax_registered_inactive, supplyTax_registered_inactive]
      exact Nat.mul_le_mul_right 22 h
    · rw [supplyTax_registered_active, supplyTax_registered_active]
      exact Nat.mul_le_mul_right 18 h

/-! ## Section 7 — Period liability -/

def netTaxDueEntitlementText : StatutoryText :=
  { act := "Sales Tax Act, 1990 (VII of 1990)"
    citation := "Section 7(1)"
    pdfFile := salesTaxPdf
    pdfPage := 37
    verbatim := "Subject to the provisions of section 8 and 8B, for the purpose of determining his tax liability in respect of taxable supplies made during a tax period, a registered person shall , subject to the provisions of section 73, be entitled to deduct input tax paid or payable during the tax period for the" }

def netTaxDueText : StatutoryText :=
  { act := "Sales Tax Act, 1990 (VII of 1990)"
    citation := "Section 7(1) (continued)"
    pdfFile := salesTaxPdf
    pdfPage := 38
    verbatim := "purpose of taxable supplies made, or to be made, by him from the output tax excluding the amount of further tax under sub-section (1A) of section 3." }

/-- Nonnegative payable amount before any separate section 9 adjustments.
`outputTax` excludes `furtherTaxDue`. Only the former can be offset by admissible
input; any excess input is accounted for separately, not as a negative payment.
The caller supplies input satisfying the applicable eligibility provisions. -/
def netTaxDue (outputTax admissible furtherTaxDue : Nat) : Nat :=
  (outputTax - admissible) + furtherTaxDue

theorem furtherTax_le_netTaxDue (outputTax admissible furtherTaxDue : Nat) :
    furtherTaxDue ≤ netTaxDue outputTax admissible furtherTaxDue :=
  Nat.le_add_left _ _

/-! ## Section 8B — Ordinary input tax adjustment cap -/

def supplyOutputTaxText : StatutoryText :=
  { act := "Sales Tax Act, 1990 (VII of 1990)"
    citation := "Section 2(20)(a)"
    pdfFile := salesTaxPdf
    pdfPage := 16
    verbatim := "(20) “output tax”, in relation to a registered person, means – (a) tax levied under this Act on a supply of goods, made by the person;" }

def admissibleInputText : StatutoryText :=
  { act := "Sales Tax Act, 1990 (VII of 1990)"
    citation := "Section 8B(1) (continued)"
    pdfFile := salesTaxPdf
    pdfPage := 43
    verbatim := "shall not be allowed to adjust input tax in excess of ninety per cent of the output tax for that tax period:" }

/-- The largest whole unit amount not exceeding 90% of the period's output tax. -/
def inputAdjustmentCap (outputTax : Nat) : Nat :=
  outputTax * 90 / 100

/-- Adjustment of otherwise eligible period input tax when the ordinary 8B cap
applies. `outputTax` is the component excluding `furtherTaxDue`. Section 8B
caps adjustment by output tax; section 7(1) separately prevents adjustment
against the further-tax component. This rule does not model special limits
or exceptions (e.g. capital goods, fixed assets, or notified limits). -/
def admissibleInput (outputTax inputTax furtherTaxDue : Nat) : Nat :=
  min inputTax (min (inputAdjustmentCap (outputTax + furtherTaxDue)) outputTax)

/-- Section 7 payable amount when the ordinary section 8B cap applies. -/
def cappedTaxDue (outputTax inputTax furtherTaxDue : Nat) : Nat :=
  netTaxDue outputTax (admissibleInput outputTax inputTax furtherTaxDue) furtherTaxDue

private theorem div_go_mul_le (k : Nat) (hk : 0 < k) :
    ∀ f n (hn : n < f), Nat.div.go k hk f n hn * k ≤ n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    exact absurd hn (Nat.not_lt_zero n)
  | succ f ih =>
    intro n hn
    change (if h : k ≤ n then Nat.div.go k hk f (n - k) _ + 1 else 0) * k ≤ n
    by_cases h : k ≤ n
    · rw [dif_pos h, z_add_mul, Nat.one_mul]
      exact Nat.le_trans (Nat.add_le_add_right (ih (n - k) _) k)
        (Nat.le_of_eq (z_sub_add_cancel h))
    · rw [dif_neg h, Nat.zero_mul]
      exact Nat.zero_le n

private theorem div_mul_le (n k : Nat) (hk : 0 < k) : n / k * k ≤ n := by
  change n.div k * k ≤ n
  rw [Nat.div.eq_def, dif_pos hk]
  exact div_go_mul_le k hk (n + 1) n (Nat.lt_succ_self n)

theorem inputAdjustmentCap_mono {x y : Nat} (h : x ≤ y) :
    inputAdjustmentCap x ≤ inputAdjustmentCap y :=
  z_div_le_div_right 100 (Nat.mul_le_mul_right 90 h)

theorem admissibleInput_le_input (outputTax inputTax furtherTaxDue : Nat) :
    admissibleInput outputTax inputTax furtherTaxDue ≤ inputTax :=
  z_min_le_left _ _

theorem admissibleInput_le_ninety_percent (outputTax inputTax furtherTaxDue : Nat) :
    admissibleInput outputTax inputTax furtherTaxDue * 100 ≤ (outputTax + furtherTaxDue) * 90 :=
  Nat.le_trans
    (Nat.mul_le_mul_right 100 (Nat.le_trans (z_min_le_right _ _) (z_min_le_left _ _)))
    (div_mul_le ((outputTax + furtherTaxDue) * 90) 100 (by decide +kernel))

theorem admissibleInput_mono (outputTax furtherTaxDue : Nat) {x y : Nat} (h : x ≤ y) :
    admissibleInput outputTax x furtherTaxDue ≤ admissibleInput outputTax y furtherTaxDue := by
  dsimp only [admissibleInput]
  rw [Nat.min_def (n := y)]
  by_cases hy : y ≤ min (inputAdjustmentCap (outputTax + furtherTaxDue)) outputTax
  · rw [if_pos hy]
    exact Nat.le_trans (z_min_le_left _ _) h
  · rw [if_neg hy]
    exact z_min_le_right _ _

theorem admissibleInput_saturates_of_output_le_input {outputTax inputTax furtherTaxDue : Nat}
    (h : outputTax ≤ inputTax) :
    admissibleInput outputTax inputTax furtherTaxDue =
      min (inputAdjustmentCap (outputTax + furtherTaxDue)) outputTax := by
  have hcap := Nat.le_trans (z_min_le_right (inputAdjustmentCap (outputTax + furtherTaxDue)) _) h
  dsimp only [admissibleInput]
  rw [Nat.min_def]
  by_cases hinput : inputTax ≤ min (inputAdjustmentCap (outputTax + furtherTaxDue)) outputTax
  · rw [if_pos hinput]
    exact Nat.le_antisymm hinput hcap
  · rw [if_neg hinput]

theorem cappedTaxDue_add_admissibleInput (outputTax inputTax furtherTaxDue : Nat) :
    cappedTaxDue outputTax inputTax furtherTaxDue +
      admissibleInput outputTax inputTax furtherTaxDue = outputTax + furtherTaxDue := by
  have hadj : admissibleInput outputTax inputTax furtherTaxDue ≤ outputTax :=
    Nat.le_trans (z_min_le_right _ _) (z_min_le_right _ _)
  dsimp only [cappedTaxDue, netTaxDue]
  rw [Nat.add_right_comm, z_sub_add_cancel hadj]

/-- The payable amount is at least the exact 10% of period output tax,
even if eligible input equals or exceeds output tax. -/
theorem cash_floor (outputTax inputTax furtherTaxDue : Nat) :
    (outputTax + furtherTaxDue) * 10 ≤ cappedTaxDue outputTax inputTax furtherTaxDue * 100 := by
  apply z_le_of_add_le_add_right (c := admissibleInput outputTax inputTax furtherTaxDue * 100)
  calc
    (outputTax + furtherTaxDue) * 10 + admissibleInput outputTax inputTax furtherTaxDue * 100
        ≤ (outputTax + furtherTaxDue) * 10 + (outputTax + furtherTaxDue) * 90 :=
      Nat.add_le_add_left (admissibleInput_le_ninety_percent outputTax inputTax furtherTaxDue) _
    _ = (outputTax + furtherTaxDue) * 100 := (Nat.mul_add (outputTax + furtherTaxDue) 10 90).symm
    _ = (cappedTaxDue outputTax inputTax furtherTaxDue +
          admissibleInput outputTax inputTax furtherTaxDue) * 100 :=
      congrArg (· * 100) (cappedTaxDue_add_admissibleInput outputTax inputTax furtherTaxDue).symm
    _ = _ := z_add_mul _ _ _

/-- Positive period output tax forces a positive payment even when eligible
input tax equals or exceeds output tax. -/
theorem positive_cash_payment (outputTax inputTax furtherTaxDue : Nat)
    (h : 0 < outputTax + furtherTaxDue) : 0 < cappedTaxDue outputTax inputTax furtherTaxDue := by
  have hfloor := cash_floor outputTax inputTax furtherTaxDue
  have hpos : 0 < (outputTax + furtherTaxDue) * 10 := Nat.mul_pos h (by decide +kernel)
  by_cases hn : 0 < cappedTaxDue outputTax inputTax furtherTaxDue
  · exact hn
  · rw [Nat.eq_zero_of_not_pos hn, Nat.zero_mul] at hfloor
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hpos hfloor))

/-! ## Section 10 — Carry-forward for eligible supplies -/

def carryForwardText : StatutoryText :=
  { act := "Sales Tax Act, 1990 (VII of 1990)"
    citation := "Section 10(1), first proviso"
    pdfFile := salesTaxPdf
    pdfPage := 45
    verbatim := "Provided that in case of excess input tax against supplies other than zero-rated or exports, such excess input tax may be carried forward to the next tax period, along with the input tax as is not adjustable in terms of sub-section (1) of section 8B, and shall be treated as input tax for that period" }

/-- Unadjusted input available for carry-forward where section 10(1)'s first
proviso applies. This does not confer a refund or an unconditional entitlement
to carry forward input tax outside that provision. -/
def carryForward (outputTax inputTax furtherTaxDue : Nat) : Nat :=
  inputTax - admissibleInput outputTax inputTax furtherTaxDue

theorem admissibleInput_add_carryForward (outputTax inputTax furtherTaxDue : Nat) :
    admissibleInput outputTax inputTax furtherTaxDue +
      carryForward outputTax inputTax furtherTaxDue = inputTax := by
  dsimp only [carryForward]
  rw [Nat.add_comm]
  exact z_sub_add_cancel (admissibleInput_le_input outputTax inputTax furtherTaxDue)

/-- Direct example of the sharp cash floor despite excess eligible input:
output tax of 100 and input tax of 120 result in 10 payable and 30 unadjusted. -/
theorem cash_floor_sharp_example :
    cappedTaxDue 100 120 0 = 10 ∧ carryForward 100 120 0 = 30 := by
  decide +kernel

/-! ## Section 34 — Fixed-rate surcharge for tax fraud

Section 34(1)(a)'s ordinary rate is not formalized: it is the higher of
12% per annum and KIBOR plus 3 percentage points per annum.
-/

def fraudSurchargeText : StatutoryText :=
  { act := "Sales Tax Act, 1990 (VII of 1990)"
    citation := "Section 34(1)(c)"
    pdfFile := salesTaxPdf
    pdfPage := 92
    verbatim := "in case, the default is on account of tax fraud, the person who has committed tax fraud shall pay default surcharge at the rate of two per cent per month, of the amount of tax evaded or the amount of refund fraudulently claimed, till such time the entire liability including the amount of default surcharge is paid." }

/-- The fixed-rate amount for a supplied count of chargeable whole months.
`base` is the amount of tax evaded or refund fraudulently claimed. The
calculation does not determine the chargeable period or treat partial months. -/
def fraudSurchargeX100 (base months : Nat) : Nat :=
  base * 2 * months

theorem fraudSurcharge_succ_month (base months : Nat) :
    fraudSurchargeX100 base (months + 1) = fraudSurchargeX100 base months + base * 2 :=
  Nat.mul_succ (base * 2) months

end Statutes.SalesTax
