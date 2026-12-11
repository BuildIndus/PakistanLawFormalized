import Statutes.Source

/-! # Federal levies, cesses and the ICT tax on services

Exact rate schedules and numeric rules read directly from five official PDFs in
`src-data/pdfs/`:

1. Islamabad Capital Territory (Tax on Services) Ordinance, 2001 (FBR text
   amended up to 30 June 2025): Table-1 / Table-2 rates and printed thresholds.
2. Petroleum Products (Petroleum Levy) and Climate Support Levy Ordinance, 1961
   (text dated 31-07-2025): section 3(4) Climate Support Levy.
3. Gas Infrastructure Development Cess Act, 2015 (updated till 12.11.2021):
   Second Schedule maximum rates, section 3(3) mark-up, section 8(3) CNG rule.
4. Agricultural Produce Cess Act, 1940 (text dated 21.03.2024): section 3 duty.
5. Cotton Cess Act, 1923: scope, return/payment clocks and assessment limit.

Unit conventions: `X100` results are hundredths of the input rupee amount,
`X1000` results are thousandths, `Paisa` results are in paisa (1/100 rupee),
`Bps` values are basis points (1/100 of a percentage point).

Deliberately **not** formalized (not stated as a number in these PDFs, or
delegated to notifications/rules):
* Petroleum Levy rates: section 3(1) leaves them to Gazette notification, and the
  Fifth Schedule (formerly the statutory cap) is printed as omitted by the
  Finance Act, 2025; there is therefore no statutory petroleum-levy cap to encode.
* Climate Support Levy for any fiscal year other than 2025-26 and 2026-27, and a
  per-tonne furnace-oil figure for 2026-27 (the PDF gives Rs. 2,665/MT only for
  2025-26).
* Section 3A exemptions/refunds of both levies (by rules or special order).
* GIDC: the rate actually notified below each Second Schedule maximum, the
  KIBOR value, day-count and "prescribed time" for mark-up, and the commencement
  date of the 2018 Amendment Act; the section 8(2) provisos on past collection.
* Agricultural Produce Cess: Gazette variations of the rate (s. 3(1) second
  proviso), tariff values (s. 3(2)), exclusions by notification (s. 4), and
  refund/land-export rules (s. 5), which the Federal Board of Revenue "may make".
* Cotton Cess: the cess rate itself, which section 3(1) leaves entirely to
  notification (the cited 1957 Gazette notification is not in the PDF); and the
  section 8(2) refund rules for cotton exported by land and re-imported.
* ICT services: entries other than those below, the non-numeric exclusions in
  Table-1 entries, Table-3 negative list (Board notification), and the Sales Tax
  Act provisions applied by section 3(2A)/(3).
-/

namespace Statutes.LeviesAndCesses

private def ictServicesPdf : String :=
  "pdfs/administrator6089190acfb84ad95257a57767bb7828-4792cf232a29.pdf"

private def petroleumLevyPdf : String :=
  "pdfs/administrator1bc3ad732b91e47508abf826f2840d15-14ab1753b891.pdf"

private def gidcPdf : String :=
  "pdfs/administratoraca07ce23bf6bde3d2bce2e352b2730f-2504fc0b5e86.pdf"

private def agriCessPdf : String :=
  "pdfs/administratorde527088a6cc7f384f4beebfc32ab87e-bea3a7c5e018.pdf"

private def cottonCessPdf : String :=
  "pdfs/administrator22a7cbe4feb13c97121968c20d606d55-fc5294abffe9.pdf"

/-! ## 1. Islamabad Capital Territory (Tax on Services) Ordinance, 2001 -/

def ictScopeText : StatutoryText :=
  { act := "Islamabad Capital Territory (Tax on Services) Ordinance, 2001 (XLII of 2001)"
    citation := "Section 3(1) and first proviso"
    pdfFile := ictServicesPdf
    pdfPage := 4
    verbatim := "Subject to the provisions of this Ordinance, there shall be charged, levied and paid a tax known as sales tax at rates specified in column (4) of Table-1 of the Schedule to this Ordinance of the value of the taxable services rendered or provided in the Islamabad Capital Territory: | Provided that the services specified in Table-2 of the Schedule shall be charged to tax at such rates and subject to such conditions and limitations as specified therein:" }

def ictExportZeroText : StatutoryText :=
  { act := "Islamabad Capital Territory (Tax on Services) Ordinance, 2001 (XLII of 2001)"
    citation := "Section 3(1A)"
    pdfFile := ictServicesPdf
    pdfPage := 4
    verbatim := "Notwithstanding the provision of sub-section (1), the export of services shall be charged at the rate of zero per cent." }

def ictRegulatoryExclusionText : StatutoryText :=
  { act := "Islamabad Capital Territory (Tax on Services) Ordinance, 2001 (XLII of 2001)"
    citation := "Section 3(2B)"
    pdfFile := ictServicesPdf
    pdfPage := 5
    verbatim := "The tax levied under sub-section (1) shall not be applicable to regulatory and licensing services rendered or provided by an organization established by or under a Federal statute" }

/-- Tax at the uniform Table-1 "Fifteen percent" rate (every Table-1 entry
except S. No. 1(ii)(a) and S. No. 6 prints that rate) on the value of a Table-1
service. Exports are zero-rated (s. 3(1A)); regulatory/licensing services of a
federal statutory organization are outside s. 3(1) (s. 3(2B)). The caller decides
whether the service is a Table-1 service not instead governed by Table-2. -/
def table1StandardTaxX100 (isExport isFederalRegulatoryService : Bool) (value : Nat) : Nat :=
  match isExport || isFederalRegulatoryService with
  | true => 0
  | false => value * 15

theorem table1Standard_domestic (value : Nat) :
    table1StandardTaxX100 false false value = value * 15 := rfl

theorem table1Standard_export_zero (isFederalRegulatoryService : Bool) (value : Nat) :
    table1StandardTaxX100 true isFederalRegulatoryService value = 0 := rfl

theorem table1Standard_regulatory_zero (isExport : Bool) (value : Nat) :
    table1StandardTaxX100 isExport true value = 0 := by
  cases isExport <;> rfl

theorem table1Standard_mono (isExport isFederalRegulatoryService : Bool) {x y : Nat}
    (h : x ≤ y) :
    table1StandardTaxX100 isExport isFederalRegulatoryService x ≤
      table1StandardTaxX100 isExport isFederalRegulatoryService y := by
  dsimp only [table1StandardTaxX100]
  cases isExport || isFederalRegulatoryService
  · exact Nat.mul_le_mul_right 15 h
  · exact Nat.le_refl 0

def ictItServicesText : StatutoryText :=
  { act := "Islamabad Capital Territory (Tax on Services) Ordinance, 2001 (XLII of 2001)"
    citation := "Schedule, Table-1, S. No. 11"
    pdfFile := ictServicesPdf
    pdfPage := 8
    verbatim := "11. IT services and IT-enabled services. | “IT services” include but not limited to software development, software maintenance, system integration, web design, web development, web hosting and network design; and | Respective headings Fifteen percent" }

/-- Table-1 S. No. 11: IT and IT-enabled (digital) services at fifteen percent. -/
def itServicesTaxX100 (isExport : Bool) (value : Nat) : Nat :=
  table1StandardTaxX100 isExport false value

theorem itServices_domestic (value : Nat) :
    itServicesTaxX100 false value = value * 15 := rfl

theorem itServices_export_zero (value : Nat) :
    itServicesTaxX100 true value = 0 := rfl

def ictSoftwareConsultantsText : StatutoryText :=
  { act := "Islamabad Capital Territory (Tax on Services) Ordinance, 2001 (XLII of 2001)"
    citation := "Schedule, Table-2, S. No. 11"
    pdfFile := ictServicesPdf
    pdfPage := 15
    verbatim := "11. Services provided by software or IT-based system development consultants. 9815.6000 Five percent subject to the conditions that no input tax adjustment or refund shall be admissible." }

/-- Table-2 S. No. 11: five percent for domestic services (with no input tax
adjustment or refund); zero-rated on export under s. 3(1A), which overrides
s. 3(1) including Table-2. -/
def softwareConsultantTable2TaxX100 (isExport : Bool) (value : Nat) : Nat :=
  if isExport then 0 else value * 5

theorem softwareConsultantTable2_domestic (value : Nat) :
    softwareConsultantTable2TaxX100 false value = value * 5 := rfl

theorem softwareConsultantTable2_export_zero (value : Nat) :
    softwareConsultantTable2TaxX100 true value = 0 := rfl

/-- For domestic services, the Table-2 software-consultant rate is exactly ten
points below Table-1 IT services. -/
theorem itServices_eq_softwareConsultant_add_ten (value : Nat) :
    itServicesTaxX100 false value = softwareConsultantTable2TaxX100 false value + value * 10 :=
  Nat.mul_add value 5 10

def ictRestaurantText : StatutoryText :=
  { act := "Islamabad Capital Territory (Tax on Services) Ordinance, 2001 (XLII of 2001)"
    citation := "Schedule, Table-1, S. No. 1(ii)"
    pdfFile := ictServicesPdf
    pdfPage := 6
    verbatim := "(ii) Services provided or rendered by restaurants including cafes, food (including ice-cream) parlors, coffee house, coffee shops, deras, food huts, eateries, resorts and similar cooked, prepared or ready-to-eat food service outlets etc. | (ii) (a) Five percent where payment against services is received through debit or credit cards, mobile wallets or QR scanning subject to the condition that no input tax adjustment or refund shall be admissible; and (b) Fifteen percent where payment received in cash." }

/-- Payment channel for restaurant services under Table-1 S. No. 1(ii). -/
inductive RestaurantPayment where
  | cardWalletOrQR
  | cash
  deriving DecidableEq, Repr

/-- Table-1 S. No. 1(ii): 5% for card/mobile-wallet/QR payments (no input tax
adjustment or refund), 15% for cash. -/
def restaurantTaxX100 : RestaurantPayment → Nat → Nat
  | .cardWalletOrQR, value => value * 5
  | .cash, value => value * 15

theorem restaurant_cash_eq_digital_add_ten (value : Nat) :
    restaurantTaxX100 .cash value = restaurantTaxX100 .cardWalletOrQR value + value * 10 :=
  Nat.mul_add value 5 10

theorem restaurant_digital_le_cash (value : Nat) :
    restaurantTaxX100 .cardWalletOrQR value ≤ restaurantTaxX100 .cash value :=
  Nat.mul_le_mul_left value (by decide +kernel)

theorem restaurant_cash_eq_table1Standard (value : Nat) :
    restaurantTaxX100 .cash value = table1StandardTaxX100 false false value := rfl

def ictConstructionText : StatutoryText :=
  { act := "Islamabad Capital Territory (Tax on Services) Ordinance, 2001 (XLII of 2001)"
    citation := "Schedule, Table-1, S. No. 5(i) and (vi)"
    pdfFile := ictServicesPdf
    pdfPage := 7
    verbatim := "5. Construction services, excluding: (i) construction projects (industrial and commercial) of the value (excluding actual and documented cost of land) not exceeding Rs. 50 million per annum. | (vi) Residential construction projects where the covered area does not exceed 10,000 square feet for houses and 20,000 square feet for apartments. 9824.0000 and 9814.2000 Fifteen percent" }

/-- Table-1 S. No. 5(i): an industrial/commercial project whose annual value in
rupees (excluding documented land cost) does not exceed Rs. 50 million is excluded. -/
def constructionValueExcluded (annualValueRupees : Nat) : Bool :=
  decide (annualValueRupees ≤ 50000000)

/-- Kind of residential project for Table-1 S. No. 5(vi). -/
inductive ResidentialKind where
  | house
  | apartment
  deriving DecidableEq, Repr

/-- Covered-area ceiling, in square feet, for the S. No. 5(vi) exclusion. -/
def residentialAreaCapSqFt : ResidentialKind → Nat
  | .house => 10000
  | .apartment => 20000

def residentialAreaExcluded (kind : ResidentialKind) (coveredAreaSqFt : Nat) : Bool :=
  decide (coveredAreaSqFt ≤ residentialAreaCapSqFt kind)

theorem constructionValue_threshold :
    constructionValueExcluded 50000000 = true ∧ constructionValueExcluded 50000001 = false := by
  decide +kernel

theorem residentialArea_thresholds :
    residentialAreaExcluded .house 10000 = true ∧
    residentialAreaExcluded .house 10001 = false ∧
    residentialAreaExcluded .apartment 20000 = true ∧
    residentialAreaExcluded .apartment 20001 = false := by
  decide +kernel

theorem apartmentCap_eq_twice_houseCap :
    residentialAreaCapSqFt .apartment = 2 * residentialAreaCapSqFt .house := rfl

def ictPropertyDeveloperText : StatutoryText :=
  { act := "Islamabad Capital Territory (Tax on Services) Ordinance, 2001 (XLII of 2001)"
    citation := "Schedule, Table-1, S. No. 6"
    pdfFile := ictServicesPdf
    pdfPage := 8
    verbatim := "6. Services provided by property developers and promoters (including allied services) excluding the actual purchase value or documented cost of land. 9807.0000 and respective sub-headings of heading 98.14 Rs.100 per square yard for land development, and Rs.50 per square feet for building construction" }

def ictPropertyDeveloperLowCostText : StatutoryText :=
  { act := "Islamabad Capital Territory (Tax on Services) Ordinance, 2001 (XLII of 2001)"
    citation := "Schedule, Table-2, S. No. 12"
    pdfFile := ictServicesPdf
    pdfPage := 15
    verbatim := "12. Services provided by property developers and promoters (including allied services) relating to low cost housing schemes sponsored or approved by Naya Pakistan Housing and Development Authority or under Government’s Ehsaas programme. 9807.0000 and respective sub-headings of heading 98.14 Zero per cent subject to the condition that no input tax adjustment or refund shall be admissible." }

/-- Table-1 S. No. 6 fixed tax in rupees: Rs. 100 per square yard of land
development plus Rs. 50 per square foot of building construction. By the first
proviso to s. 3(1), Table-2 S. No. 12 takes precedence and zero-rates low-cost
housing schemes sponsored or approved by Naya Pakistan Housing and Development
Authority (NAPHDA) or under the Government's Ehsaas programme (no input tax
adjustment or refund admissible). -/
def propertyDeveloperTaxRupees (landDevSqYards buildingSqFt : Nat)
    (isNaphdaOrEhsaasLowCost : Bool := false) : Nat :=
  if isNaphdaOrEhsaasLowCost then 0 else landDevSqYards * 100 + buildingSqFt * 50

theorem propertyDeveloper_example :
    propertyDeveloperTaxRupees 1000 2000 = 200000 := by
  decide +kernel

theorem propertyDeveloper_lowCost_zero (landDevSqYards buildingSqFt : Nat) :
    propertyDeveloperTaxRupees landDevSqYards buildingSqFt true = 0 := rfl

def ictContractualAndBeautyText : StatutoryText :=
  { act := "Islamabad Capital Territory (Tax on Services) Ordinance, 2001 (XLII of 2001)"
    citation := "Schedule, Table-1, S. Nos. 7 and 8"
    pdfFile := ictServicesPdf
    pdfPage := 8
    verbatim := "7. Services provided by persons engaged in contractual execution of work, excluding: (i) annual total value of the contractual works or supplies does not exceed Rs.50 million; (ii) the contract involving printing or supplies of books. 9809.0000 Fifteen percent | 8. Services provided for personal care by beauty parlours, clinics and slimming clinics, body massage centres, pedicure centres; including cosmetic and plastic surgery by such parlours/clinics, but excluding: (i) annual turnover does not exceed Rs.3.6 million; or (ii) the facility of air-conditioning is not installed or available in the premises. 9810.0000 9821.4000 and 9821.5000 Fifteen percent" }

/-- Table-1 S. No. 7(i): contractual works of annual value up to Rs. 50 million are excluded. -/
def contractualWorkExcluded (annualValueRupees : Nat) : Bool :=
  decide (annualValueRupees ≤ 50000000)

/-- Table-1 S. No. 8: a personal-care service is within the entry only if annual
turnover exceeds Rs. 3.6 million **and** air-conditioning is installed or available. -/
def beautyParlourWithinEntry (annualTurnoverRupees : Nat) (airConditioned : Bool) : Bool :=
  match airConditioned with
  | false => false
  | true => decide (3600000 < annualTurnoverRupees)

theorem contractualWork_threshold :
    contractualWorkExcluded 50000000 = true ∧ contractualWorkExcluded 50000001 = false := by
  decide +kernel

theorem beautyParlour_no_airConditioning (annualTurnoverRupees : Nat) :
    beautyParlourWithinEntry annualTurnoverRupees false = false := rfl

theorem beautyParlour_turnover_threshold :
    beautyParlourWithinEntry 3600000 true = false ∧
    beautyParlourWithinEntry 3600001 true = true := by
  decide +kernel

def ictFreightForwardingText : StatutoryText :=
  { act := "Islamabad Capital Territory (Tax on Services) Ordinance, 2001 (XLII of 2001)"
    citation := "Schedule, Table-2, S. No. 3"
    pdfFile := ictServicesPdf
    pdfPage := 13
    verbatim := "3. Services provided by freight forwarding agents, and packers and movers. 9805.3000 and 9819.1400 Five percent or Rs.1000 per bill of lading, whichever is higher subject to" }

/-- Table-2 S. No. 3, in hundredths of a rupee: zero-rated on export under
s. 3(1A) (which overrides s. 3(1) including Table-2), and otherwise the higher
of 5% of value and Rs. 1,000 per bill of lading (no input tax adjustment or
refund). Note that this function applies `max(5%, Rs. 1,000 × bills)` in
aggregate across `billsOfLading`, whereas per-bill assessment could yield higher
totals when bill values vary. -/
def freightForwardingTaxX100 (isExport : Bool) (valueRupees billsOfLading : Nat) : Nat :=
  if isExport then 0 else max (valueRupees * 5) (billsOfLading * 100000)

theorem freightForwarding_export_zero (valueRupees billsOfLading : Nat) :
    freightForwardingTaxX100 true valueRupees billsOfLading = 0 := rfl

theorem freightForwarding_ge_fivePercent (valueRupees billsOfLading : Nat) :
    valueRupees * 5 ≤ freightForwardingTaxX100 false valueRupees billsOfLading :=
  z_le_max_left _ _

theorem freightForwarding_ge_perBillMinimum (valueRupees billsOfLading : Nat) :
    billsOfLading * 100000 ≤ freightForwardingTaxX100 false valueRupees billsOfLading :=
  z_le_max_right _ _

/-- A domestic Rs. 10,000 single-bill job pays the Rs. 1000 floor, not Rs. 500. -/
theorem freightForwarding_floor_example :
    freightForwardingTaxX100 false 10000 1 = 100000 := by
  decide +kernel

/-! ## 2. Petroleum Products (Petroleum Levy) and Climate Support Levy Ordinance, 1961 -/

def petroleumLevyChargeText : StatutoryText :=
  { act := "Petroleum Products (Petroleum Levy) and Climate Support Levy Ordinance, 1961 (XXV of 1961)"
    citation := "Section 3(1) and (2)"
    pdfFile := petroleumLevyPdf
    pdfPage := 4
    verbatim := "(1) Every company, refinery and licensee shall pay to the Federal Government, a petroleum levy and climate support levy on petroleum products at such rates as may respectively be notified by the Federal Government in the official Gazette, from time to time. | (2) Nothing in sub-section (1) shall apply to a petroleum product produced by a refinery or, as the case may be, purchased by a company, for export." }

/-- Section 3(2): the notified levies under section 3(1) do not apply to a
product produced by a refinery or purchased by a company for export. -/
def notifiedLevyApplies (forExport : Bool) : Bool :=
  !forExport

theorem notifiedLevy_export_exempt : notifiedLevyApplies true = false := rfl

def fifthScheduleOmittedText : StatutoryText :=
  { act := "Petroleum Products (Petroleum Levy) and Climate Support Levy Ordinance, 1961 (XXV of 1961)"
    citation := "Fifth Schedule (omitted)"
    pdfFile := petroleumLevyPdf
    pdfPage := 9
    verbatim := "THE FIFTH SCEHDULE | Omitted by the Finance Act, 2025 (Act No. XIX of 2025), s.3." }

/-- The Fifth Schedule (formerly the statutory petroleum-levy schedule) is
printed as omitted in this text, so no statutory per-litre cap is in force here. -/
def fifthScheduleInForce : Bool := false

def cslProductsFirstScheduleText : StatutoryText :=
  { act := "Petroleum Products (Petroleum Levy) and Climate Support Levy Ordinance, 1961 (XXV of 1961)"
    citation := "First Schedule, S. Nos. 5 and 9"
    pdfFile := petroleumLevyPdf
    pdfPage := 6
    verbatim := "5. Motor Spirit. 79 Octane. | 9. High Speed Diesel. 48/52 Diesel Index." }

def furnaceOilFirstScheduleText : StatutoryText :=
  { act := "Petroleum Products (Petroleum Levy) and Climate Support Levy Ordinance, 1961 (XXV of 1961)"
    citation := "First Schedule, S. No. 26"
    pdfFile := petroleumLevyPdf
    pdfPage := 7
    verbatim := "26 Furnace Oil Bunker ‘C’." }

/-- Products relevant to the section 3(4) Climate Support Levy; `other` covers
every other petroleum product (including CNG and LPG). -/
inductive PetroleumProduct where
  | motorSpirit
  | highSpeedDiesel
  | furnaceOil
  | other
  deriving DecidableEq, Repr

def climateSupportLevyText : StatutoryText :=
  { act := "Petroleum Products (Petroleum Levy) and Climate Support Levy Ordinance, 1961 (XXV of 1961)"
    citation := "Section 3(4)"
    pdfFile := petroleumLevyPdf
    pdfPage := 4
    verbatim := "A Climate Support Levy shall be levied at the rate of two rupees and fifty paisa (Rs. 2.5) per liter on Motor Spirit and High Speed Diesel for Financial Year 2025-26, which shall be enhanced to five rupees per liter for Financial Year 2026-27. The Climate Support Levy on Furnace Oil shall be levied at the rate of two rupees and fifty paisa (Rs. 2.5) per liter (Rs. 2,665/MT) for Financial Year 2025-26, which shall be enhanced to five rupees per liter for Financial Year 2026-27 in addition to the Petroleum Levy at the rate notified by the Federal Government from time to time." }

/-- Section 3(4) rate in paisa per litre, keyed by the fiscal year's starting
calendar year (2025 = FY 2025-26). Years not named in section 3(4) give `none`. -/
def cslScheduledPaisaPerLitre (fyStart : Nat) : Option Nat :=
  if fyStart = 2025 then some 250
  else if fyStart = 2026 then some 500
  else none

def climateSupportLevyPaisaPerLitre (product : PetroleumProduct) (fyStart : Nat) : Option Nat :=
  match product with
  | .other => none
  | _ => cslScheduledPaisaPerLitre fyStart

/-- Section 3(4) levy in paisa on a quantity in whole litres. -/
def climateSupportLevyPaisa (product : PetroleumProduct) (fyStart litres : Nat) : Option Nat :=
  (climateSupportLevyPaisaPerLitre product fyStart).map (litres * ·)

/-- Section 3(4)'s parenthetical per-metric-tonne furnace-oil figure (rupees),
printed only for FY 2025-26. -/
def furnaceOilCslRupeesPerMetricTon (fyStart : Nat) : Option Nat :=
  if fyStart = 2025 then some 2665 else none

theorem csl_fy2025 (product : PetroleumProduct) (h : product ≠ .other) :
    climateSupportLevyPaisaPerLitre product 2025 = some 250 := by
  cases product
  · rfl
  · rfl
  · rfl
  · exact absurd rfl h

theorem csl_fy2026 (product : PetroleumProduct) (h : product ≠ .other) :
    climateSupportLevyPaisaPerLitre product 2026 = some 500 := by
  cases product
  · rfl
  · rfl
  · rfl
  · exact absurd rfl h

/-- The FY 2026-27 rate is exactly double the FY 2025-26 rate. -/
theorem csl_fy2026_doubles (product : PetroleumProduct) :
    climateSupportLevyPaisaPerLitre product 2026 =
      (climateSupportLevyPaisaPerLitre product 2025).map (2 * ·) := by
  cases product <;> rfl

/-- Motor spirit, high speed diesel and furnace oil carry the same per-litre rate. -/
theorem csl_uniform_across_products (fyStart : Nat) :
    climateSupportLevyPaisaPerLitre .motorSpirit fyStart =
      climateSupportLevyPaisaPerLitre .highSpeedDiesel fyStart ∧
    climateSupportLevyPaisaPerLitre .highSpeedDiesel fyStart =
      climateSupportLevyPaisaPerLitre .furnaceOil fyStart :=
  ⟨rfl, rfl⟩

theorem csl_other_product_none (fyStart : Nat) :
    climateSupportLevyPaisaPerLitre .other fyStart = none := rfl

theorem csl_unspecified_year_none (product : PetroleumProduct) {fyStart : Nat}
    (h25 : fyStart ≠ 2025) (h26 : fyStart ≠ 2026) :
    climateSupportLevyPaisaPerLitre product fyStart = none := by
  cases product
  all_goals first
    | rfl
    | (dsimp only [climateSupportLevyPaisaPerLitre, cslScheduledPaisaPerLitre]
       rw [if_neg h25, if_neg h26])

/-- 1,000 litres of high speed diesel: Rs. 2,500 in FY 2025-26, Rs. 5,000 in FY 2026-27. -/
theorem csl_thousand_litres_example :
    climateSupportLevyPaisa .highSpeedDiesel 2025 1000 = some 250000 ∧
    climateSupportLevyPaisa .highSpeedDiesel 2026 1000 = some 500000 := by
  decide +kernel

theorem furnaceOilPerTon_fy2025 : furnaceOilCslRupeesPerMetricTon 2025 = some 2665 := by
  decide +kernel

/-! ## 3. Gas Infrastructure Development Cess Act, 2015 -/

def gidcCessDefinitionText : StatutoryText :=
  { act := "Gas Infrastructure Development Cess Act, 2015 (IV of 2015)"
    citation := "Section 2(a)"
    pdfFile := gidcPdf
    pdfPage := 2
    verbatim := "“cess” means the gas infrastructure development cess levied and chargeable from gas consumers, other than the domestic sector consumer, of the company over and above the sale price and payable under section 3;" }

def gidcCapProvisoText : StatutoryText :=
  { act := "Gas Infrastructure Development Cess Act, 2015 (IV of 2015)"
    citation := "Section 3(2) and proviso"
    pdfFile := gidcPdf
    pdfPage := 3
    verbatim := "(2) The company shall collect and pay cess at the rates specified in the Second Schedule and in such manner as the Federal Government may prescribe. Provided that the Federal Government may decide to levy any rate of cess on any category of gas consumers subject to maximum rate provided in the Second Schedule." }

def gidcSecondScheduleText : StatutoryText :=
  { act := "Gas Infrastructure Development Cess Act, 2015 (IV of 2015)"
    citation := "Second Schedule"
    pdfFile := gidcPdf
    pdfPage := 5
    verbatim := "THE SECOND SCHEDULE | S. No. Sector Maximum Rate of Cess (Rs./MMBTU) | 1. Fertilizer-Feed (Old) 300.00 2. Fertilizer-Feed (New) 300.00 3. Fertilizer-Fuel 150.00 4. Captive Power 200.00 5. Industry 100.00 6. KESC/GENCO 100.00 7. IPPs 100.00 8. CNG Region-1 263.56 9. CNG Region-2 200.00" }

/-- The nine sectors of the Second Schedule. -/
inductive GidcSector where
  | fertilizerFeedOld
  | fertilizerFeedNew
  | fertilizerFuel
  | captivePower
  | industry
  | kescGenco
  | ipps
  | cngRegion1
  | cngRegion2
  deriving DecidableEq, Repr

/-- Second Schedule maximum rate, in paisa per MMBTU (Rs. 263.56 = 26356 paisa). -/
def gidcMaxRatePaisaPerMMBTU : GidcSector → Nat
  | .fertilizerFeedOld => 30000
  | .fertilizerFeedNew => 30000
  | .fertilizerFuel => 15000
  | .captivePower => 20000
  | .industry => 10000
  | .kescGenco => 10000
  | .ipps => 10000
  | .cngRegion1 => 26356
  | .cngRegion2 => 20000

/-- A gas consumer: domestic-sector consumers are outside the cess (s. 2(a), s. 3(1)). -/
inductive GasConsumer where
  | domestic
  | sector (s : GidcSector)
  deriving DecidableEq, Repr

/-- Section 3(2) proviso: a notified rate is lawful only up to the scheduled maximum. -/
def gidcRateWithinCap (s : GidcSector) (ratePaisaPerMMBTU : Nat) : Bool :=
  decide (ratePaisaPerMMBTU ≤ gidcMaxRatePaisaPerMMBTU s)

/-- Cess in paisa for `mmbtu` units at a notified rate (paisa/MMBTU). -/
def gidcCessPaisa : GasConsumer → Nat → Nat → Nat
  | .domestic, _, _ => 0
  | .sector _, ratePaisaPerMMBTU, mmbtu => mmbtu * ratePaisaPerMMBTU

theorem gidc_domestic_zero (rate mmbtu : Nat) : gidcCessPaisa .domestic rate mmbtu = 0 := rfl

theorem gidc_cess_le_cap (s : GidcSector) {rate : Nat} (mmbtu : Nat)
    (h : gidcRateWithinCap s rate = true) :
    gidcCessPaisa (.sector s) rate mmbtu ≤ mmbtu * gidcMaxRatePaisaPerMMBTU s :=
  Nat.mul_le_mul_left mmbtu (of_decide_eq_true h)

theorem gidc_maxRate_at_scheduled_max (s : GidcSector) :
    gidcRateWithinCap s (gidcMaxRatePaisaPerMMBTU s) = true :=
  decide_eq_true (Nat.le_refl _)

theorem gidc_maxRate_le_300 (s : GidcSector) : gidcMaxRatePaisaPerMMBTU s ≤ 30000 := by
  cases s <;> decide +kernel

theorem gidc_maxRate_ge_100 (s : GidcSector) : 10000 ≤ gidcMaxRatePaisaPerMMBTU s := by
  cases s <;> decide +kernel

theorem gidc_fertilizerFeed_old_eq_new :
    gidcMaxRatePaisaPerMMBTU .fertilizerFeedOld = gidcMaxRatePaisaPerMMBTU .fertilizerFeedNew :=
  rfl

theorem gidc_fertilizerFuel_half_feed :
    2 * gidcMaxRatePaisaPerMMBTU .fertilizerFuel = gidcMaxRatePaisaPerMMBTU .fertilizerFeedOld :=
  rfl

theorem gidc_cngRegion1_minus_region2 :
    gidcMaxRatePaisaPerMMBTU .cngRegion1 = gidcMaxRatePaisaPerMMBTU .cngRegion2 + 6356 := rfl

theorem gidc_cngRegion1_rate_example :
    gidcRateWithinCap .cngRegion1 26356 = true ∧ gidcRateWithinCap .cngRegion1 26357 = false := by
  decide +kernel

def gidcMarkupText : StatutoryText :=
  { act := "Gas Infrastructure Development Cess Act, 2015 (IV of 2015)"
    citation := "Section 3(3) and proviso"
    pdfFile := gidcPdf
    pdfPage := 3
    verbatim := "(3) A mark up at the rate of four percent above three months KIBOR prescribed by the Federal Government shall be payable by the gas consumer or the company on any amount due under sub-section (1), if the said amount is not paid by the said gas consumer or by the said company respectively within the prescribed time, | Provided that the said mark up shall be payable from the date of commencement of the Gas Infrastructure Development Cess (Amendment) Act, 2018." }

/-- Section 3(3) mark-up rate in basis points: three-month KIBOR + 400 bps. -/
def gidcMarkupRateBps (kiborBps : Nat) : Nat :=
  kiborBps + 400

/-- Annualised mark-up in units of 1/10000 of the amount due; zero if paid
within the prescribed time or before the commencement of the Gas Infrastructure
Development Cess (Amendment) Act, 2018 (s. 3(3) final proviso). Day-count and
period are not modelled. -/
def gidcAnnualMarkupX10000 (after2018AmendmentCommencement paidWithinPrescribedTime : Bool)
    (amountDue kiborBps : Nat) : Nat :=
  match after2018AmendmentCommencement, paidWithinPrescribedTime with
  | false, _ => 0
  | true, true => 0
  | true, false => amountDue * gidcMarkupRateBps kiborBps

theorem gidcMarkup_before_2018_zero (paidWithinPrescribedTime : Bool) (amountDue kiborBps : Nat) :
    gidcAnnualMarkupX10000 false paidWithinPrescribedTime amountDue kiborBps = 0 := rfl

theorem gidcMarkup_timely_zero (after2018AmendmentCommencement : Bool) (amountDue kiborBps : Nat) :
    gidcAnnualMarkupX10000 after2018AmendmentCommencement true amountDue kiborBps = 0 := by
  cases after2018AmendmentCommencement <;> rfl

theorem gidcMarkup_late_split (amountDue kiborBps : Nat) :
    gidcAnnualMarkupX10000 true false amountDue kiborBps = amountDue * kiborBps + amountDue * 400 :=
  Nat.mul_add amountDue kiborBps 400

theorem gidcMarkupRate_example : gidcMarkupRateBps 1100 = 1500 := rfl

def gidcPastRecoveryText : StatutoryText :=
  { act := "Gas Infrastructure Development Cess Act, 2015 (IV of 2015)"
    citation := "Section 8(2)"
    pdfFile := gidcPdf
    pdfPage := 4
    verbatim := "(2) Where any cess referred to in sub-section (1) has not been paid or realized before the coming into force of this Act or if so paid or realized, has been refunded to or adjusted against other fees or taxes or charges payable by the gas consumers or the company, the same shall be recoverable in accordance with the provisions of this Act:" }

def gidcCngSettlementText : StatutoryText :=
  { act := "Gas Infrastructure Development Cess Act, 2015 (IV of 2015)"
    citation := "Section 8(3) and provisos"
    pdfFile := gidcPdf
    pdfPage := 4
    verbatim := "For CNG sector, half of cess levied or charged from the first day of January, 2012 to the twenty-first day of May, 2015 (both days inclusive) in accordance with notifications issued by the Federal Government, from time to time, shall be paid by CNG stations who enter into an agreement with Sui Northern Gas Pipelines Limited or Sui-Southern Gas Company Limited, as the case may be, in prescribed manner: | Provided that the amount shall be recovered in two tranches, first within one month and second within three months from commencement of the Gas Infrastructure Development Cess (Amendment) Act, | Provided further that the dispensation made in this sub-section shall not be available to those CNG stations who fail to enter into an agreement with Sui-Northern Gas Pipelines Limited or Sui-Southern Gas Company Limited, as the case may be, within thirty days of the commencement of the Gas Infrastructure Development Cess (Amendment) Act, 2018." }

/-- Section 8(3) second proviso: the half-cess dispensation is available only to a
CNG station that entered into a qualifying agreement in the prescribed manner
with the applicable gas company (Sui Northern Gas Pipelines Limited or
Sui-Southern Gas Company Limited, as the case may be) within thirty days of the
2018 Amendment Act's commencement (`some d` = qualifying agreement signed `d`
days after commencement; `none` = no qualifying agreement). -/
def cngDispensationAvailable : Option Nat → Bool
  | none => false
  | some daysAfterCommencement => decide (daysAfterCommencement ≤ 30)

/-- Twice the amount payable for cess levied in the 1-Jan-2012 to 21-May-2015
window (halves are kept exact). The base input `recoverableInWindow` is the
**unpaid/unrealized or refunded/adjusted** cess recoverable under section 8(2)
(not re-collecting cess already collected and retained under s. 8(1)): half is
payable with a qualifying agreement signed in the prescribed manner with the
applicable gas company (SNGPL or SSGCL) within 30 days, otherwise the full
section 8(2) recoverable amount. -/
def cngWindowPayableX2 (agreement : Option Nat) (recoverableInWindow : Nat) : Nat :=
  match cngDispensationAvailable agreement with
  | true => recoverableInWindow
  | false => recoverableInWindow * 2

/-- First proviso: tranche deadlines in months from the 2018 Act's commencement. -/
def cngTrancheDeadlineMonths : Nat × Nat := (1, 3)

theorem cngDispensation_thirty_day_boundary :
    cngDispensationAvailable (some 30) = true ∧ cngDispensationAvailable (some 31) = false ∧
    cngDispensationAvailable none = false := by
  decide +kernel

/-- With a timely qualifying agreement signed in the prescribed manner with the
applicable gas company (SNGPL/SSGCL), twice the payable amount equals the
unpaid/unrealized or refunded/adjusted cess recoverable under s. 8(2), i.e.,
exactly half is payable. -/
theorem cngWindow_dispensation_half (d recoverableInWindow : Nat) (h : d ≤ 30) :
    cngWindowPayableX2 (some d) recoverableInWindow = recoverableInWindow := by
  change (match decide (d ≤ 30) with
    | true => recoverableInWindow
    | false => recoverableInWindow * 2) = recoverableInWindow
  rw [decide_eq_true h]

/-- With an agreement signed after the 30-day window, the full unpaid/unrealized
or refunded/adjusted cess recoverable under s. 8(2) remains payable. -/
theorem cngWindow_late_agreement_full (d recoverableInWindow : Nat) (h : 30 < d) :
    cngWindowPayableX2 (some d) recoverableInWindow = recoverableInWindow * 2 := by
  change (match decide (d ≤ 30) with
    | true => recoverableInWindow
    | false => recoverableInWindow * 2) = recoverableInWindow * 2
  rw [decide_eq_false (Nat.not_le_of_lt h)]

/-- Without a qualifying agreement signed in the prescribed manner with the
applicable gas company (SNGPL/SSGCL), the full unpaid/unrealized or
refunded/adjusted cess recoverable under s. 8(2) (not cess already collected
and retained under s. 8(1)) remains payable. -/
theorem cngWindow_no_agreement_full (recoverableInWindow : Nat) :
    cngWindowPayableX2 none recoverableInWindow = recoverableInWindow * 2 := rfl

/-! ## 4. Agricultural Produce Cess Act, 1940 -/

def agriCessText : StatutoryText :=
  { act := "Agricultural Produce Cess Act, 1940 (XXVII of 1940)"
    citation := "Section 3(1) and provisos"
    pdfFile := agriCessPdf
    pdfPage := 2
    verbatim := "A customs duty at the rate of one-half of one per cent. ad valorem shall be levied on all articles included in the Schedule which are exported from Pakistan: | Provided that the said duty shall not be levied on articles proved to the satisfaction of the Collector not to have been produced in Pakistan: | Provided further that the Federal Government may, by notification in the Official Gazette, vary the rate at which customs duty shall be levied." }

def agriScheduleText : StatutoryText :=
  { act := "Agricultural Produce Cess Act, 1940 (XXVII of 1940)"
    citation := "The Schedule (see section 3)"
    pdfFile := agriCessPdf
    pdfPage := 4
    verbatim := "1. BONES. 2. BRISTLES. 3. BUTTER. 4. CEREALS, other than Rice and Wheat. 5. DRUGS. 6. FIBRE for brushes. 7. FISH. 8. FRUITS. 9. GHEE. 10. HIDES, raw. 11. MANURES. 12. OILCAKES. 13. PULSES. 14. SEEDS. 15. SKINS, raw. 16. SPICES. 17. TOBACCO, unmanufactured. 18. VEGETABLES. 19. WHEAT. 20. WHEAT FLOUR. 21. WOOL, raw." }

/-- The 21 articles of the Schedule. -/
inductive ScheduledArticle where
  | bones | bristles | butter | cerealsOtherThanRiceAndWheat | drugs | fibreForBrushes
  | fish | fruits | ghee | hidesRaw | manures | oilcakes | pulses | seeds | skinsRaw
  | spices | tobaccoUnmanufactured | vegetables | wheat | wheatFlour | woolRaw
  deriving DecidableEq, Repr

def scheduledArticles : List ScheduledArticle :=
  [.bones, .bristles, .butter, .cerealsOtherThanRiceAndWheat, .drugs, .fibreForBrushes,
   .fish, .fruits, .ghee, .hidesRaw, .manures, .oilcakes, .pulses, .seeds, .skinsRaw,
   .spices, .tobaccoUnmanufactured, .vegetables, .wheat, .wheatFlour, .woolRaw]

theorem scheduledArticles_count : scheduledArticles.length = 21 := rfl

/-- An export transaction; `article = none` means the article is not in the Schedule. -/
structure AgriExport where
  article : Option ScheduledArticle
  exportedFromPakistan : Bool
  provedNotProducedInPakistan : Bool
  valueRupees : Nat
  deriving DecidableEq, Repr

/-- Section 3(1) at the statutory rate of one-half of one percent, in thousandths
of a rupee (`value * 5` thousandths = 0.5% of value). Notified rate variations,
tariff values and section 4 exclusions are not modelled. -/
def agriProduceCessX1000 (e : AgriExport) : Nat :=
  match e.article, e.exportedFromPakistan, e.provedNotProducedInPakistan with
  | some _, true, false => e.valueRupees * 5
  | _, _, _ => 0

theorem agriCess_scheduled_export (a : ScheduledArticle) (v : Nat) :
    agriProduceCessX1000 ⟨some a, true, false, v⟩ = v * 5 := rfl

theorem agriCess_unscheduled_zero (exported proved : Bool) (v : Nat) :
    agriProduceCessX1000 ⟨none, exported, proved, v⟩ = 0 := by
  cases exported <;> cases proved <;> rfl

theorem agriCess_not_exported_zero (a : Option ScheduledArticle) (proved : Bool) (v : Nat) :
    agriProduceCessX1000 ⟨a, false, proved, v⟩ = 0 := by
  cases a <;> cases proved <;> rfl

theorem agriCess_foreign_produce_zero (a : Option ScheduledArticle) (exported : Bool) (v : Nat) :
    agriProduceCessX1000 ⟨a, exported, true, v⟩ = 0 := by
  cases a <;> cases exported <;> rfl

/-- Rs. 1,000,000 of exported wheat bears Rs. 5,000 cess. -/
theorem agriCess_wheat_example :
    agriProduceCessX1000 ⟨some .wheat, true, false, 1000000⟩ = 5000 * 1000 := by
  decide +kernel

/-! ## 5. Cotton Cess Act, 1923 -/

def cottonDefinitionText : StatutoryText :=
  { act := "Cotton Cess Act, 1923 (XIV of 1923)"
    citation := "Section 2(c)"
    pdfFile := cottonCessPdf
    pdfPage := 2
    verbatim := "“cotton” means raw cotton, whether baled or loose, which has been ginned;" }

def cottonCessText : StatutoryText :=
  { act := "Cotton Cess Act, 1923 (XIV of 1923)"
    citation := "Section 3(1)"
    pdfFile := cottonCessPdf
    pdfPage := 3
    verbatim := "There shall be levied and collected on all cotton either exported from the Provinces of Pakistan to any place outside Pakistan or consumed in any mill in the Provinces of Pakistan a cess at such rate as the Federal Government may fix by notification," }

/-- Section 2(c) and 3(1) scope: qualifying ginned raw cotton
(`isGinnedRawCotton`) that is either exported from the Provinces of Pakistan to
a place outside Pakistan (`exportedFromProvincesAbroad`) or consumed in a mill
in the Provinces of Pakistan (`consumedInProvincialMill`). -/
def cottonCessChargeable (isGinnedRawCotton exportedFromProvincesAbroad
    consumedInProvincialMill : Bool) : Bool :=
  isGinnedRawCotton && (exportedFromProvincesAbroad || consumedInProvincialMill)

/-- Cess at a caller-supplied notified rate (the Act fixes no number). -/
def cottonCess (notifiedRatePerUnit quantity : Nat)
    (isGinnedRawCotton exportedFromProvincesAbroad consumedInProvincialMill : Bool) : Nat :=
  match cottonCessChargeable isGinnedRawCotton exportedFromProvincesAbroad
      consumedInProvincialMill with
  | true => quantity * notifiedRatePerUnit
  | false => 0

theorem cottonCess_not_ginned_zero (rate quantity : Nat)
    (exportedFromProvincesAbroad consumedInProvincialMill : Bool) :
    cottonCess rate quantity false exportedFromProvincesAbroad consumedInProvincialMill = 0 := rfl

theorem cottonCess_outside_scope_zero (rate quantity : Nat) (isGinnedRawCotton : Bool) :
    cottonCess rate quantity isGinnedRawCotton false false = 0 := by
  cases isGinnedRawCotton <;> rfl

theorem cottonCess_export (rate quantity : Nat) (consumedInProvincialMill : Bool) :
    cottonCess rate quantity true true consumedInProvincialMill = quantity * rate := rfl

theorem cottonCess_mill (rate quantity : Nat) (exportedFromProvincesAbroad : Bool) :
    cottonCess rate quantity true exportedFromProvincesAbroad true = quantity * rate := by
  cases exportedFromProvincesAbroad <;> rfl

def cottonMonthlyReturnText : StatutoryText :=
  { act := "Cotton Cess Act, 1923 (XIV of 1923)"
    citation := "Section 6(1)"
    pdfFile := cottonCessPdf
    pdfPage := 3
    verbatim := "The owner of every mill shall furnish to the Collector, on or before the seventh day of each month, a return stating the total amount of cotton consumed or brought under process in the mill during the preceding month, together with such further information in regard thereto as may be prescribed:" }

/-- Section 6(1): a return for the preceding month filed on day `dayOfMonth`
(1-based; day `0` is invalid) of the following month is timely iff
`1 ≤ dayOfMonth ∧ dayOfMonth ≤ 7`. -/
def monthlyReturnTimely (dayOfMonth : Nat) : Bool :=
  decide (1 ≤ dayOfMonth ∧ dayOfMonth ≤ 7)

theorem monthlyReturn_boundary :
    monthlyReturnTimely 0 = false ∧ monthlyReturnTimely 1 = true ∧
    monthlyReturnTimely 7 = true ∧ monthlyReturnTimely 8 = false := by
  decide +kernel

def cottonPaymentNoticeText : StatutoryText :=
  { act := "Cotton Cess Act, 1923 (XIV of 1923)"
    citation := "Section 7(1) and 7(2) proviso"
    pdfFile := cottonCessPdf
    pdfPage := 4
    verbatim := "On receiving any return made under section 6, the Collector shall assess the cotton cess payable in respect of the period to which the return relates, and if the amount has not already been paid shall cause a notice to be served upon the owner of the mill requiring him to make payment of the amount assessed within ten days of the service of the notice. | Provided that, in the case of a return which he has reason to believe is incorrect or defective, the Collector shall not assess the cess at an amount higher than that at which it is assessable on the basis of the return without giving to the owner a reasonable opportunity of proving the correctness and completeness of the return." }

/-- Section 7(1): payment on day `paymentDay` is within ten days of service on
`serviceDay` (both as day numbers; the service day itself is not counted). -/
def cessPaymentTimely (serviceDay paymentDay : Nat) : Bool :=
  decide (paymentDay ≤ serviceDay + 10)

/-- Section 7(2) proviso: for a return believed incorrect or defective, the
Collector may assess above the return basis only after giving the owner a
reasonable opportunity of proving the return. -/
def collectorAssessmentPermitted (returnBasis assessed : Nat) (opportunityGiven : Bool) : Bool :=
  match opportunityGiven with
  | true => true
  | false => decide (assessed ≤ returnBasis)

theorem cessPayment_ten_day_boundary (serviceDay : Nat) :
    cessPaymentTimely serviceDay (serviceDay + 10) = true ∧
    cessPaymentTimely serviceDay (serviceDay + 11) = false :=
  ⟨decide_eq_true (Nat.le_refl _),
   decide_eq_false (Nat.not_le_of_lt (Nat.lt_succ_self (serviceDay + 10)))⟩

theorem collectorAssessment_within_return (returnBasis assessed : Nat) (opportunityGiven : Bool)
    (h : assessed ≤ returnBasis) :
    collectorAssessmentPermitted returnBasis assessed opportunityGiven = true := by
  cases opportunityGiven
  · exact decide_eq_true h
  · rfl

theorem collectorAssessment_above_return_needs_opportunity {returnBasis assessed : Nat}
    (h : returnBasis < assessed) :
    collectorAssessmentPermitted returnBasis assessed false = false :=
  decide_eq_false (Nat.not_le_of_lt h)

def cottonChallengeRecoveryText : StatutoryText :=
  { act := "Cotton Cess Act, 1923 (XIV of 1923)"
    citation := "Section 9(2)-(3)"
    pdfFile := cottonCessPdf
    pdfPage := 4
    verbatim := "Any owner of a mill who is aggrieved by an assessment made under section 7 may, within three months of service of the notice referred to in sub-section (1) of that section, apply to the Federal Government for the cancellation or modification of the assessment | (3) Any sum recoverable under section 7 may be recovered as an arrear of land revenue." }

/-- Section 9(2): months from service of the section 7(1) notice to apply. -/
def assessmentChallengeWindowMonths : Nat := 3

def cottonConfidentialityText : StatutoryText :=
  { act := "Cotton Cess Act, 1923 (XIV of 1923)"
    citation := "Section 11(2)"
    pdfFile := cottonCessPdf
    pdfPage := 5
    verbatim := "If the Collector or any such officer discloses to any person other than a superior officer any such information as aforesaid without the Previous sanction of the Federal Government, he shall be punishable with imprisonment which may extend to six months and shall also be liable to fine :" }

/-- Section 11(2): maximum imprisonment (months) for unauthorised disclosure. -/
def maxDisclosureImprisonmentMonths : Nat := 6

theorem cotton_clocks :
    assessmentChallengeWindowMonths = 3 ∧ maxDisclosureImprisonmentMonths = 6 :=
  ⟨rfl, rfl⟩

end Statutes.LeviesAndCesses
