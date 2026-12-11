import Statutes.Source

/-! # Zakat & Ushr, EOBI Old-Age Benefits, and Standing Order 12(6) Gratuity
Formalization of exact statutory financial / benefit formulas from three enactments in the
federal Pakistan Code corpus — two federal enactments and one West Pakistan Ordinance —
read directly from their official primary-source PDFs in `src-data/pdfs/`:

1. **Zakat and Ushr Ordinance, 1980 (XVIII of 1980)** (federal) — `s. 1(3)` *fiqh* declaration
   proviso, `s. 2(xva)` *Nisab* (612.32 g silver / 87.48 g gold), `s. 2(xxiii)` *sahib-e-nisab*,
   `s. 3(1)` charge and provisos, First Schedule S. No. 1 column 4 (2.5% on savings accounts +
   notified threshold), First Schedule Notes 1–2 (2.5% cap & rupee rounding; the two Notes
   conflict on their literal terms, see below), `s. 5(1)–(2)` Ushr
   (5% of the assessee's share; 948 kg five-*wasq* exemption on the land's produce; ¼-acre
   secondary-crop proviso), `s. 5(5)` cash collection, `s. 6(2)` lease apportionment, Second
   Schedule item 9 (10% *barani* vs 5% non-*barani*; ¼ production-expense allowance).
2. **Employees' Old-Age Benefits Act, 1976 (XIV of 1976)** (federal) — `s. 2(q)` insurable year,
   `s. 9(1)` employer 5%, `s. 9B` insured person 1%, `s. 22(1)` age 60 / 55 (woman) & 15-year
   vesting, mining proviso, contribution-protection provisos, `s. 22(2)` legacy 7 / 5-year
   vesting, `s. 22(2C)–(2D)` early-retirement reduction, `s. 22A` old-age grant, and the Schedule
   (pension formula, six-month rounding, post-entitlement exclusion, 12-month wage base,
   Rs. 2,000 floor, 15% increase). `s. 2(p)` defines "wages" as the rates of wages declared
   under the Minimum Wages for Unskilled Workers Ordinance, 1969 (W.P. Ordinance XX of 1969);
   every `wages` / `monthlyWages` argument below is that statutory wage figure, supplied as an
   input, not the worker's actual pay.
3. **Industrial and Commercial Employment (Standing Orders) Ordinance, 1968 (West Pakistan
   Ordinance No. VI of 1968)** — *not* originally a federal Act: a Governor's Ordinance of the
   Province of West Pakistan, extended to "the whole of Pakistan" by the Federal Adaptation of
   Laws Order, 1975 (P.O. 4 of 1975) and carried in the federal Pakistan Code corpus —
   `s. 1(4)` coverage and Standing Order 12(6) gratuity (30 days' wages per completed year or
   part in excess of six months).

**Primary-source findings that differ from commonly-quoted figures**
* The EOBI Schedule, as printed in the official PDF, reads
  `"* monthly wages x Number of years of insurable employment."` — the leading `*` is an
  editorial *omission* marker (footnote 2: "Added, ins. & omitted by Finance Act IV of 07").
  The PDF contains **no** `/ 50` divisor and **no** `2%` coefficient. The pension formula is
  therefore formalized with the omitted multiplier as an explicit parameter
  (`OmittedCoefficient`); every theorem about it holds for *any* coefficient.
* Zakat First Schedule Note 1 forbids deduction at source "exceeding two and one-half per
  cent" of an asset's value, while Note 2 says that a fraction of "fifty paisas and more shall
  be treated as the next higher rupee". Read literally, the two Notes conflict: on a Rs. 60
  balance, 2.5% is Rs. 1.50, which Note 2 rounds up to Rs. 2, i.e. 3.33%. `roundZakat`
  implements Note 2's rounding rule as written and does **not** clamp the result against
  Note 1's 2.5% cap.
* The Ordinance's Ushr rate split is expressed as *barani* (rain-fed, i.e. non-irrigated)
  10% vs non-*barani* 5% (Second Schedule item 9); the words "irrigated" / "non-irrigated" do
  not appear in the PDF.
* EOBI pension rounding counts "six months **or more**" as a full year, whereas both EOBI
  `s. 22A` and Standing Order 12(6) require a part "**in excess of** six months": exactly six
  residual whole months flip the EOBI pension year but not the gratuity / old-age-grant year,
  while six months *and any further day* (`extraDays := true`) is "in excess of six months".

Ages are measured in completed years (or completed months where the statute counts months).
"Over *N* years of age" is read as "has completed *N* years" (`N ≤ ageYears`), consistently with
the Act's parallel phrasing "attained the age of sixty years" (`s. 9(1)` proviso, `s. 22A`).

Every formalized rule sits immediately beside its verbatim `StatutoryText`. All hand-written
theorems are kernel-checked with zero axioms. (Lean's auto-generated `injEq` lemmas for the
structures here are not hand-written and do depend on `propext`.) -/

namespace Statutes.LabourAndZakat

private def zakatPdf : String :=
  "pdfs/administratorfd19eec0a97080f151dac2a8406dea88-b081f91c8570.pdf"

private def eobiPdf : String :=
  "pdfs/administratorf3be1ec8d21dfebb9c5d1733f43cffe6-35c7c544453f.pdf"

private def standingOrdersPdf : String :=
  "pdfs/administrator5b5a573f3bc475ac52eaf06c3dba6c45-3b5ea35573f7.pdf"

/-! ## Constructive zero-axiom helpers -/

private theorem z_sub_le_sub_left (n : Nat) {k m : Nat} (h : k ≤ m) : n - m ≤ n - k := by
  induction m with
  | zero =>
    rw [Nat.eq_zero_of_le_zero h]; exact Nat.le_refl _
  | succ m ih =>
    cases Nat.eq_or_lt_of_le h with
    | inl heq => rw [heq]; exact Nat.le_refl _
    | inr hlt =>
      show Nat.pred (n - m) ≤ n - k
      exact Nat.le_trans (Nat.pred_le (n - m)) (ih (Nat.le_of_lt_succ hlt))

private theorem max_mono_right (c : Nat) {a b : Nat} (h : a ≤ b) : max c a ≤ max c b := by
  rw [Nat.max_def]
  by_cases hca : c ≤ a
  · rw [if_pos hca]; exact Nat.le_trans h (z_le_max_right c b)
  · rw [if_neg hca]; exact z_le_max_left c b

private theorem not_lt_of_le' {a b : Nat} (h : a ≤ b) : ¬ b < a :=
  fun hlt => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt h)

private theorem not_le_of_lt' {a b : Nat} (h : a < b) : ¬ b ≤ a :=
  fun hle => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h hle)

/-! ## Length of service: completed years plus residual completed months -/

/-- A period of service / insurable employment: completed years and residual months `< 12`.
The bound is discharged automatically (`by decide`) for numerals, keeping every statement
free of `Fin` numeral instances (whose `Nat.mod` proofs would import `propext`). -/
structure Service where
  years     : Nat
  months    : Nat
  months_lt : months < 12 := by decide
  deriving DecidableEq, Repr

/-- `svc y m` = `y` completed years and `m` residual months (bound checked by `decide`). -/
def svc (y m : Nat) (h : m < 12 := by decide) : Service := ⟨y, m, h⟩

def Service.totalMonths (s : Service) : Nat := s.years * 12 + s.months

/-- Completed years, plus one extra full year iff the residual months strictly exceed `t`.
* `t = 5`: "six months or more ... treated as one full year" (EOBI Schedule).
* `t = 6`: "any part thereof in excess of six months" (EOBI `s. 22A`, Standing Order 12(6)). -/
def roundedYears (t : Nat) (s : Service) : Nat :=
  s.years + (if t < s.months then 1 else 0)

private theorem bump_le_one (t m : Nat) : (if t < m then 1 else 0) ≤ 1 := by
  by_cases h : t < m
  · rw [if_pos h]; exact Nat.le_refl 1
  · rw [if_neg h]; exact Nat.zero_le 1

private theorem bump_mono (t : Nat) {m1 m2 : Nat} (h : m1 ≤ m2) :
    (if t < m1 then 1 else 0) ≤ (if t < m2 then 1 else 0) := by
  by_cases h1 : t < m1
  · rw [if_pos h1, if_pos (Nat.lt_of_lt_of_le h1 h)]; exact Nat.le_refl 1
  · rw [if_neg h1]; exact Nat.zero_le _

private theorem years_le_of_totalMonths_le {s1 s2 : Service}
    (h : s1.totalMonths ≤ s2.totalMonths) : s1.years ≤ s2.years := by
  apply Nat.le_of_not_lt
  intro hlt
  have h1 : (s2.years + 1) * 12 ≤ s1.years * 12 := Nat.mul_le_mul_right 12 hlt
  have h4 : (s2.years + 1) * 12 = s2.years * 12 + 12 := Nat.succ_mul _ _
  rw [h4] at h1
  have h2 : s1.years * 12 ≤ s1.totalMonths := Nat.le_add_right _ _
  have h3 : s2.totalMonths < s2.years * 12 + 12 := Nat.add_lt_add_left s2.months_lt _
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_trans h2 h)) h3)

/-- Rounded service years are monotone in total service length (for every threshold `t`). -/
theorem roundedYears_mono (t : Nat) {s1 s2 : Service}
    (h : s1.totalMonths ≤ s2.totalMonths) : roundedYears t s1 ≤ roundedYears t s2 := by
  have hy := years_le_of_totalMonths_le h
  dsimp only [roundedYears]
  cases Nat.eq_or_lt_of_le hy with
  | inl heq =>
    have hm : s1.months ≤ s2.months := by
      dsimp only [Service.totalMonths] at h
      rw [heq] at h
      apply z_le_of_add_le_add_right (c := s2.years * 12)
      rw [Nat.add_comm s1.months, Nat.add_comm s2.months]
      exact h
    rw [heq]
    exact Nat.add_le_add_left (bump_mono t hm) _
  | inr hlt =>
    exact Nat.le_trans (Nat.add_le_add_left (bump_le_one t s1.months) _)
      (Nat.le_trans hlt (Nat.le_add_right _ _))

/-- Completed years plus one for "any part thereof **in excess of** six months" (EOBI `s. 22A`,
Standing Order 12(6)), exact at day granularity. `Service` counts whole completed months only;
`extraDays` records whether the period also has residual *days* beyond those whole months.
Thus `5y 6m 0d` (`extraDays = false`) has no part in excess of six months, while `5y 6m 1d`
(`extraDays = true`) does. With `extraDays = false` this is `roundedYears 6`. -/
def yearsInExcessOfSixMonths (s : Service) (extraDays : Bool) : Nat :=
  s.years + (if 6 < s.months ∨ (s.months = 6 ∧ extraDays = true) then 1 else 0)

theorem yearsInExcessOfSixMonths_whole_months (s : Service) :
    yearsInExcessOfSixMonths s false = roundedYears 6 s := by
  dsimp only [yearsInExcessOfSixMonths, roundedYears]
  by_cases h : 6 < s.months
  · rw [if_pos (Or.inl h), if_pos h]
  · rw [if_neg (fun hc => hc.elim h (fun h2 => Bool.false_ne_true h2.2)), if_neg h]

/-- Residual days matter at exactly six residual months, and nowhere else. -/
theorem extraDays_matter_only_at_six :
    ∀ m, (hm : m < 12) →
      (yearsInExcessOfSixMonths ⟨0, m, hm⟩ true ≠ yearsInExcessOfSixMonths ⟨0, m, hm⟩ false ↔
        m = 6) := by
  decide +kernel

/-! ## 1. Zakat and Ushr Ordinance, 1980 — *fiqh* declaration, *Nisab*, charge -/

def zakatFiqhDeclarationText : StatutoryText :=
  { act := "Zakat and Ushr Ordinance, 1980 (XVIII of 1980)"
    citation := "Section 1(3), first proviso, clause (a)"
    pdfFile := zakatPdf
    pdfPage := 4
    verbatim := "Provided that— (a) no Zakat or Ushr shall be charged or collected on compulsory basis in respect of the assets or the produce of a person who, not less than thirty days preceding the Valuation Date in the case of Zakat, and at any time before the Valuation Date in the case of Ushr, files with the Deducting Agency, or with the Local Committee in the case of Ushr, a declaration, or an attested copy thereof, in the prescribed form, sworn by him before a magistrate, on Oath Commissioner, a notary public, or any other person authorised to administer oath, in the presence of two witnesses who identify him, to the effect that he is a Muslim and a follower of one of the recognised fiqhs, which he shall specify in the declaration, and that his faith and the said fiqh do not oblige him to pay the whole or any part of Zakat or Ushr in the manner laid down in this Ordinance" }

def zakatNisabText : StatutoryText :=
  { act := "Zakat and Ushr Ordinance, 1980 (XVIII of 1980)"
    citation := "Section 2(xva)"
    pdfFile := zakatPdf
    pdfPage := 6
    verbatim := "(xva) ‘nisab’, in relation to assets liable to Zakat, except agricultural produce and animals fed free in pastures, means 612.32 grams of silver, or cash or gold, or goods for trade, or any assets liable to Zakat under Shariah, the aggregate value of which is equal to the value of 612.32 grams of silver, as notified by the Administrator-General for each Zakat year or, in the case of a person whose assets liable to Zakat consist only of gold, 87.48 grams of gold;" }

def zakatSahibENisabText : StatutoryText :=
  { act := "Zakat and Ushr Ordinance, 1980 (XVIII of 1980)"
    citation := "Section 2(xxiii)"
    pdfFile := zakatPdf
    pdfPage := 7
    verbatim := "(xxiii) ‘sahib-e-nisab’ means a person who owns or possesses assets not less than nisab" }

/-- `s. 2(xva)`: silver *Nisab* = 612.32 grams = 61,232 centigrams. -/
def nisabSilverCentigrams : Nat := 61232

/-- `s. 2(xva)`: gold-only *Nisab* = 87.48 grams = 8,748 centigrams. -/
def nisabGoldCentigrams : Nat := 8748

/-- `s. 2(xxiii)`: a person whose aggregate zakatable assets (in paisa) are "not less than"
the value of 612.32 g of silver, at the silver price (paisa per gram) underlying the value
"notified by the Administrator-General for each Zakat year" (`s. 2(xva)`).
`61232 cg × price / 100 ≤ assets` is stated division-free as `61232 × price ≤ assets × 100`.

The price must be **positive** (`0 < silverPaisaPerGram`): a zero price would make the *Nisab*
value zero and every person — even one owning nothing — *sahib-e-nisab*, which is not a
notification the statute contemplates. The degenerate case is therefore excluded by the
definition itself (see `silverNisab_requires_positive_price`). -/
def MeetsSilverNisab (assetsPaisa silverPaisaPerGram : Nat) : Prop :=
  0 < silverPaisaPerGram ∧ nisabSilverCentigrams * silverPaisaPerGram ≤ assetsPaisa * 100

instance (a p : Nat) : Decidable (MeetsSilverNisab a p) := inferInstanceAs (Decidable (_ ∧ _))

/-- `s. 2(xva)`: a person whose zakatable assets consist only of gold (in centigrams). -/
def MeetsGoldOnlyNisab (goldCentigrams : Nat) : Prop :=
  nisabGoldCentigrams ≤ goldCentigrams

instance (g : Nat) : Decidable (MeetsGoldOnlyNisab g) := Nat.decLe _ _

theorem nisab_statutory_weights :
    nisabSilverCentigrams = 61232 ∧ nisabGoldCentigrams = 8748 ∧
    7 * nisabGoldCentigrams = nisabSilverCentigrams + 4 := by
  decide +kernel

/-- More assets never lose *sahib-e-nisab* status. -/
theorem silverNisab_mono_assets {a a' p : Nat} (h : MeetsSilverNisab a p) (ha : a ≤ a') :
    MeetsSilverNisab a' p :=
  ⟨h.1, Nat.le_trans h.2 (Nat.mul_le_mul_right 100 ha)⟩

/-- A fall in the (still positive) silver price never removes *sahib-e-nisab* status. -/
theorem silverNisab_antitone_price {a p p' : Nat} (h : MeetsSilverNisab a p) (hp : p' ≤ p)
    (hp0 : 0 < p') : MeetsSilverNisab a p' :=
  ⟨hp0, Nat.le_trans (Nat.mul_le_mul_left nisabSilverCentigrams hp) h.2⟩

/-- The degenerate zero-price case never yields *sahib-e-nisab* status. -/
theorem silverNisab_requires_positive_price (a : Nat) : ¬ MeetsSilverNisab a 0 :=
  fun h => Nat.lt_irrefl 0 h.1

/-- *Nisab* cliff at an illustrative silver price of Rs. 250/gram (25,000 paisa):
Nisab = 612.32 × 250 = Rs. 153,080. One paisa less is below Nisab. -/
theorem silverNisab_cliff_at_Rs250 :
    MeetsSilverNisab 15308000 25000 ∧ ¬ MeetsSilverNisab 15307999 25000 := by
  decide +kernel

theorem goldOnlyNisab_cliff :
    MeetsGoldOnlyNisab 8748 ∧ ¬ MeetsGoldOnlyNisab 8747 := by
  decide +kernel

def zakatChargeText : StatutoryText :=
  { act := "Zakat and Ushr Ordinance, 1980 (XVIII of 1980)"
    citation := "Section 3(1)"
    pdfFile := zakatPdf
    pdfPage := 9
    verbatim := "Zakat in respect of assets mentioned in the First Schedule shall be charged and collected, on compulsory basis, for each Zakat year, at the rates and in the manner specified therein, and as may be prescribed, from every person who is on the Valuation Date, and has for the preceding Zakat year been, sahib-e-nisab" }

def zakatChargeProvisosText : StatutoryText :=
  { act := "Zakat and Ushr Ordinance, 1980 (XVIII of 1980)"
    citation := "Section 3(1), third, fourth and fifth provisos"
    pdfFile := zakatPdf
    pdfPage := 9
    verbatim := "Provided further that, if a person proves in the prescribed manner to the satisfaction of the Local Committee of the locality where he ordinarily resides that he was not a sahib-e-nisab on the Valuation Date or was not in ownership or possession of assets of the value of nisab for the whole of the preceding Zakat year, Zakat shall not be so charged and collected from him, or if collected shall be refunded to him in the prescribed manner : | Provided further that no Zakat shall be charged and collected from the assets of a person who died on or before the Deduction Date | Provided further that no Zakat shall be charged or collected on compulsory basis in respect of any of the assets mentioned in the First Schedule which— (a) have been acquired against payment in foreign currency ; or" }

def zakatSahibENisabExclusionsText : StatutoryText :=
  { act := "Zakat and Ushr Ordinance, 1980 (XVIII of 1980)"
    citation := "Section 2(xxiii), exclusions (a), (f) and (h)"
    pdfFile := zakatPdf
    pdfPage := 7
    verbatim := "but does not include— (a) the Federal Government, a Provincial Government or a local authority; | (f) a recognised Provident Fund ; | (h) a Zakat Fund ;" }

/-! ## 2. First Schedule — 2.5% deduction at source, notified threshold, rounding -/

def zakatSavingsAccountText : StatutoryText :=
  { act := "Zakat and Ushr Ordinance, 1980 (XVIII of 1980)"
    citation := "First Schedule, S. No. 1 (Savings Bank Accounts), column 4"
    pdfFile := zakatPdf
    pdfPage := 32
    verbatim := "2.5% of the amount standing to the credit of an account at the commencement of the day on the Valuation Date. No deduction shall be made in case the amount standing to the credit of an account does not exceed the amount notified by the Administrator-General" }

def zakatScheduleNotesText : StatutoryText :=
  { act := "Zakat and Ushr Ordinance, 1980 (XVIII of 1980)"
    citation := "First Schedule, Notes 1 and 2"
    pdfFile := zakatPdf
    pdfPage := 36
    verbatim := "Note.—1. Deduction at source exceeding two and one-half per cent of the value of an asset specified in this Schedule, shall not be made in respect of that asset within the same Zakat year. | 2. If the amount to be deducted at source as Zakat, in a particular case, is less than a rupee, it shall not be charged, and, if it is more than a rupee but has a fraction of a rupee, fifty paisas and more shall be treated as the next higher rupee and less than fifty paisas shall not be charged." }

/-- 2.5% expressed per mille. -/
def zakatRatePerMille : Nat := 25

/-- Exact 2.5% Zakat on a balance of Rs. `balance`, in milli-rupees (no rounding). -/
def zakatMilliRupees (balance : Nat) : Nat := balance * zakatRatePerMille

/-- First Schedule Note 2: less than a rupee is not charged; otherwise a fraction of
≥ 50 paisa rounds up and < 50 paisa is dropped. Input and output: milli-rupees → rupees.

This implements Note 2's rounding rule as written and does **not** clamp against Note 1's
2.5% cap on deduction at source. On their literal terms the two Notes conflict: on Rs. 60,
2.5% = Rs. 1.50, which Note 2 rounds up to Rs. 2 (3.33% of the balance), above Note 1's cap
(see `zakat_rounding_examples`). -/
def roundZakat (milli : Nat) : Nat :=
  if milli < 1000 then 0 else (milli + 500) / 1000

/-- Statutory preconditions for compulsory deduction from one savings account under
`ss. 1(3)` and `3(1)`. The Ordinance's application to Muslim citizens and Muslim-owned bodies
(`s. 1(2)`) is assumed. -/
structure ZakatAccountCase where
  /-- `s. 3(1)`: the holder **is** *sahib-e-nisab* on the Valuation Date **and has been** so for
  the whole preceding Zakat year. `false` also covers a holder who proves the contrary to the
  Local Committee under the third proviso to `s. 3(1)`. -/
  sahibENisabFullYear : Bool
  /-- The account is outside the compulsory levy for a statutory reason other than a *fiqh*
  declaration: the holder died on or before the Deduction Date (`s. 3(1)`, fourth proviso); the
  asset was acquired against payment in, or is maintained in, foreign currency (`s. 3(1)`, fifth
  proviso, cl. (a)–(b)); the holder is an entity excluded from *sahib-e-nisab* by
  `s. 2(xxiii)(a)–(n)` (e.g. a Government, a recognised Provident Fund, a Zakat Fund); or the
  asset belongs to a class exempted by notification (`s. 3(1)`, sixth proviso). -/
  statutorilyExemptAsset : Bool
  /-- A valid `s. 1(3)` *fiqh* declaration covering **this** asset: sworn in the prescribed form
  and filed with the Deducting Agency **not less than thirty days before the Valuation Date**
  (first proviso, cl. (a)), still valid under cl. (b) (declaration and asset remain in the
  Agency's custody), and not held invalid by the Federal Shariat Court under `s. 1(3A)`.
  A late or invalidated declaration is `false` (a late filing can at most ground a refund claim
  under the second proviso to `s. 1(3)`, which is not modelled). -/
  hasValidFiqhDeclaration : Bool
  deriving DecidableEq, Repr

/-- `true` iff the compulsory levy can reach this account at all:
`sahibENisabFullYear && !statutorilyExemptAsset && !hasValidFiqhDeclaration`. -/
def ZakatAccountCase.compulsorilyLiable (c : ZakatAccountCase) : Bool :=
  c.sahibENisabFullYear && !c.statutorilyExemptAsset && !c.hasValidFiqhDeclaration

/-- The ordinary liable case: full-year *sahib-e-nisab*, no statutory exemption, no valid
*fiqh* declaration. -/
def ZakatAccountCase.liable : ZakatAccountCase := ⟨true, false, false⟩

/-- Compulsory Zakat (Rs.) deducted from a savings account: zero unless the case is
`compulsorilyLiable` (full-year *sahib-e-nisab*, not statutorily exempt, no valid `s. 1(3)`
declaration), zero if the balance does not exceed the notified amount, otherwise 2.5% of the
balance rounded per Note 2. Because `roundZakat` does not clamp against First Schedule Note 1,
the result can exceed 2.5% of the balance (Rs. 2 on Rs. 60); see `roundZakat`. -/
def savingsAccountZakat (notified : Nat) (c : ZakatAccountCase) (balance : Nat) : Nat :=
  if c.compulsorilyLiable = true then
    if balance ≤ notified then 0 else roundZakat (zakatMilliRupees balance)
  else 0

private theorem savingsAccountZakat_of_liable {c : ZakatAccountCase}
    (hc : c.compulsorilyLiable = true) (notified balance : Nat) :
    savingsAccountZakat notified c balance =
      if balance ≤ notified then 0 else roundZakat (zakatMilliRupees balance) := by
  dsimp only [savingsAccountZakat]; rw [if_pos hc]

private theorem savingsAccountZakat_of_not_liable {c : ZakatAccountCase}
    (hc : c.compulsorilyLiable = false) (notified balance : Nat) :
    savingsAccountZakat notified c balance = 0 := by
  dsimp only [savingsAccountZakat]
  rw [if_neg (fun h => Bool.false_ne_true (hc.symm.trans h))]

/-- `s. 1(3)` proviso (a): a valid *fiqh* declaration exempts every balance. -/
theorem fiqh_declaration_exempts (notified balance : Nat) (s e : Bool) :
    savingsAccountZakat notified ⟨s, e, true⟩ balance = 0 :=
  savingsAccountZakat_of_not_liable (by cases s <;> cases e <;> rfl) notified balance

/-- `s. 3(1)`: no compulsory Zakat unless *sahib-e-nisab* on the Valuation Date and for the
whole preceding Zakat year. -/
theorem not_full_year_sahibENisab_exempt (notified balance : Nat) (e d : Bool) :
    savingsAccountZakat notified ⟨false, e, d⟩ balance = 0 :=
  savingsAccountZakat_of_not_liable rfl notified balance

/-- `ss. 2(xxiii), 3(1)` provisos: deceased holder, foreign-currency asset, excluded entity or
notified exempt class — no compulsory Zakat. -/
theorem statutorily_exempt_asset_exempt (notified balance : Nat) (s d : Bool) :
    savingsAccountZakat notified ⟨s, true, d⟩ balance = 0 :=
  savingsAccountZakat_of_not_liable (by cases s <;> cases d <;> rfl) notified balance

/-- First Schedule S. No. 1: balances not exceeding the notified amount bear no deduction. -/
theorem zakat_below_threshold_exempt (c : ZakatAccountCase) {notified balance : Nat}
    (h : balance ≤ notified) : savingsAccountZakat notified c balance = 0 := by
  cases hc : c.compulsorilyLiable with
  | false => exact savingsAccountZakat_of_not_liable hc notified balance
  | true => rw [savingsAccountZakat_of_liable hc, if_pos h]

private theorem roundZakat_pos {milli : Nat} (h : 1000 ≤ milli) : 1 ≤ roundZakat milli := by
  dsimp only [roundZakat]
  rw [if_neg (not_lt_of_le' h)]
  have hd : 1000 / 1000 ≤ (milli + 500) / 1000 :=
    z_div_le_div_right 1000 (Nat.le_trans h (Nat.le_add_right milli 500))
  exact Nat.le_trans (by decide) hd

/-- **Notified-threshold cliff:** for every compulsorily liable account and every notified
amount of at least Rs. 40, a balance equal to the threshold pays nothing, while one rupee more
triggers a deduction of at least Rs. 1. -/
theorem zakat_threshold_cliff {c : ZakatAccountCase} (hc : c.compulsorilyLiable = true)
    (notified : Nat) (h40 : 40 ≤ notified) :
    savingsAccountZakat notified c notified = 0 ∧
    1 ≤ savingsAccountZakat notified c (notified + 1) := by
  refine ⟨zakat_below_threshold_exempt c (Nat.le_refl _), ?_⟩
  rw [savingsAccountZakat_of_liable hc, if_neg (Nat.not_succ_le_self notified)]
  apply roundZakat_pos
  dsimp only [zakatMilliRupees, zakatRatePerMille]
  exact Nat.le_trans (by decide : 1000 ≤ 41 * 25)
    (Nat.mul_le_mul_right 25 (Nat.succ_le_succ h40))

theorem roundZakat_mono {x y : Nat} (h : x ≤ y) : roundZakat x ≤ roundZakat y := by
  dsimp only [roundZakat]
  by_cases hx : x < 1000
  · rw [if_pos hx]; exact Nat.zero_le _
  · have hy : ¬ y < 1000 := fun hy => hx (Nat.lt_of_le_of_lt h hy)
    rw [if_neg hx, if_neg hy]
    exact z_div_le_div_right 1000 (Nat.add_le_add_right h 500)

/-- The deducted Zakat never decreases as the balance grows (for every account case). -/
theorem savingsAccountZakat_mono (notified : Nat) (c : ZakatAccountCase) {b1 b2 : Nat}
    (h : b1 ≤ b2) : savingsAccountZakat notified c b1 ≤ savingsAccountZakat notified c b2 := by
  cases hc : c.compulsorilyLiable with
  | false =>
    rw [savingsAccountZakat_of_not_liable hc]; exact Nat.zero_le _
  | true =>
    by_cases h1 : b1 ≤ notified
    · rw [zakat_below_threshold_exempt c h1]; exact Nat.zero_le _
    · have h2 : ¬ b2 ≤ notified := fun h2 => h1 (Nat.le_trans h h2)
      rw [savingsAccountZakat_of_liable hc, savingsAccountZakat_of_liable hc, if_neg h1, if_neg h2]
      exact roundZakat_mono (Nat.mul_le_mul_right zakatRatePerMille h)

/-- Note 2 rounding, worked: Rs. 39 → 97.5 paisa (not charged); Rs. 59 → Rs. 1.475 → Rs. 1;
Rs. 60 → Rs. 1.50 → Rs. 2; Rs. 1,000,000 → exactly Rs. 25,000. -/
theorem zakat_rounding_examples :
    roundZakat (zakatMilliRupees 39) = 0 ∧
    roundZakat (zakatMilliRupees 40) = 1 ∧
    roundZakat (zakatMilliRupees 59) = 1 ∧
    roundZakat (zakatMilliRupees 60) = 2 ∧
    roundZakat (zakatMilliRupees 1000000) = 25000 := by
  decide +kernel

/-- 2.5% is exactly one-fortieth: Rs. `40 b` attracts exactly Rs. `b` before rounding. -/
theorem zakat_is_one_fortieth (b : Nat) : zakatMilliRupees (40 * b) = b * 1000 := by
  dsimp only [zakatMilliRupees, zakatRatePerMille]
  rw [Nat.mul_comm 40 b, z_mul_assoc]

/-- **Net-balance cliff:** for an ordinary liable account with a notified threshold of
Rs. 100,000, holding Rs. 100,001 leaves the account holder Rs. 2,499 *poorer* than holding
Rs. 100,000. -/
theorem zakat_net_balance_cliff :
    100000 - savingsAccountZakat 100000 .liable 100000 = 100000 ∧
    100001 - savingsAccountZakat 100000 .liable 100001 = 97501 := by
  decide +kernel

/-! ## 3. Ushr — `s. 5` (5% compulsory, 948 kg exemption) & Second Schedule item 9 -/

def ushrChargeText : StatutoryText :=
  { act := "Zakat and Ushr Ordinance, 1980 (XVIII of 1980)"
    citation := "Section 5(1)-(2)"
    pdfFile := zakatPdf
    pdfPage := 11
    verbatim := "Ushr at the rate of five per cent of his share of the produce, as on the Valuation Date : | (2) An individual land-owner, grantee, allotee, lessee, lease-holder or landholder shall be exempt from the compulsory levy of Ushr if— (a) he is eligible under Shariah to receive Zakat ; or (b) the produce from his land is less than five wasqs (— 948 kilograms) of wheat, or its equivalent in value in the case of other crops liable to Ushr." }

def ushrProvisoAndCashText : StatutoryText :=
  { act := "Zakat and Ushr Ordinance, 1980 (XVIII of 1980)"
    citation := "Section 5(1), proviso; Section 5(5)"
    pdfFile := zakatPdf
    pdfPage := 11
    verbatim := "Provided that if any plot of land is used principally for growing one crop and a small portion thereof, not exceeding one-fourth of an acre, is used for growing another crop, Ushr shall not be charged in respect of the produce of such small portion. | (5) Ushr shall be collected in cash :" }

def ushrInKindAndLeaseText : StatutoryText :=
  { act := "Zakat and Ushr Ordinance, 1980 (XVIII of 1980)"
    citation := "Section 5(5), proviso; Section 6(2)"
    pdfFile := zakatPdf
    pdfPage := 12
    verbatim := "Provided that, where the produce consists of wheat or paddy, Ushr, at the option of the Provincial Council may be collected in kind. | (2) In the case of lease in force immediately before the commencement of this Ordinance, or, after the commencement of the Finance Act, 1990, the liability of the lessor and lessee to pay Ushr shall be equitably apportioned between them by the Tehsildar or, as the case may be, Mukhtiarkar." }

/-- 5% expressed per mille. -/
def ushrCompulsoryRatePerMille : Nat := 50

/-- Five *wasqs* = 948 kilograms of wheat (`s. 5(2)(b)`). -/
def fiveWasqsKg : Nat := 948

/-- Compulsory Ushr under `s. 5`, in hundredths of a kilogram of wheat-equivalent (10-gram
units), for an individual land-owner / grantee / allottee / lessee / lease-holder / land-holder
(persons excluded from *sahib-e-nisab* by `s. 2(xxiii)` are outside `s. 5(1)` altogether).

Two **different** quantities enter, both in kilograms of wheat or its value-equivalent:
* `totalLandProduceKg` — "the produce from his land", tested against the `s. 5(2)(b)` five-*wasq*
  (948 kg) exemption;
* `assesseesShareKg` — "his share of the produce", the base of the `s. 5(1)` 5% rate.

`exemptQuarterAcreSecondaryCrop = true` means the produce being assessed comes from a small
portion (≤ ¼ acre) of a plot used principally for another crop, which the `s. 5(1)` proviso
excludes from charge.

The result is a **value measure**: `s. 5(5)` requires Ushr to be collected in cash, with
collection in kind only for wheat or paddy at the Provincial Council's option; kilograms here
stand for the wheat-equivalent value of the levy. -/
def compulsoryUshrX100 (eligibleToReceiveZakat exemptQuarterAcreSecondaryCrop : Bool)
    (totalLandProduceKg assesseesShareKg : Nat) : Nat :=
  if eligibleToReceiveZakat then 0
  else if exemptQuarterAcreSecondaryCrop then 0
  else if totalLandProduceKg < fiveWasqsKg then 0
  else assesseesShareKg * (ushrCompulsoryRatePerMille / 10)

/-- The compulsory Ushr rate (5%) is exactly twice the Zakat rate (2.5%). -/
theorem ushr_rate_twice_zakat_rate : ushrCompulsoryRatePerMille = 2 * zakatRatePerMille := by
  decide +kernel

/-- `s. 5(2)(a)`: a person eligible to receive Zakat pays no compulsory Ushr. -/
theorem ushr_zakat_recipient_exempt (q : Bool) (total share : Nat) :
    compulsoryUshrX100 true q total share = 0 := rfl

/-- `s. 5(1)` proviso: produce of a ≤ ¼-acre secondary-crop portion is not charged. -/
theorem ushr_quarter_acre_secondary_crop_exempt (e : Bool) (total share : Nat) :
    compulsoryUshrX100 e true total share = 0 := by
  cases e <;> rfl

/-- `s. 5(2)(b)`: if the land's produce is below five *wasqs* there is no compulsory Ushr,
whatever the assessee's share. -/
theorem ushr_below_five_wasqs {total : Nat} (h : total < 948) (share : Nat) :
    compulsoryUshrX100 false false total share = 0 := by
  dsimp only [compulsoryUshrX100, fiveWasqsKg]
  rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, if_pos h]

/-- From five *wasqs* of land produce upward the levy is exactly 5% of the assessee's share. -/
theorem ushr_at_or_above_five_wasqs {total : Nat} (h : 948 ≤ total) (share : Nat) :
    compulsoryUshrX100 false false total share = share * 5 := by
  dsimp only [compulsoryUshrX100, fiveWasqsKg]
  rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, if_neg (not_lt_of_le' h)]
  rfl

/-- **Exemption test vs rate base:** land yielding 2,000 kg is not exempt, so a land-owner whose
own share is only 500 kg pays 25 kg (5% of 500 kg) even though his share is below 948 kg;
land yielding 900 kg is exempt even for an owner-cultivator taking all of it. -/
theorem ushr_exemption_on_land_produce_rate_on_share :
    compulsoryUshrX100 false false 2000 500 = 2500 ∧
    compulsoryUshrX100 false false 900 900 = 0 := by
  decide +kernel

/-- **Five-*wasq* cliff** (owner-cultivator, share = whole produce): 947 kg → no Ushr;
948 kg → 47.40 kg-equivalent of Ushr; so the producer of 948 kg is left with 900.60 kg, *less*
than the 947 kg left to the smaller producer. Because `s. 5(5)` ordinarily collects Ushr in
cash, the kilogram remainders are a value-equivalent demonstration of the cliff. -/
theorem ushr_five_wasq_cliff :
    compulsoryUshrX100 false false 947 947 = 0 ∧
    compulsoryUshrX100 false false 948 948 = 4740 ∧
    948 * 100 - compulsoryUshrX100 false false 948 948 <
      947 * 100 - compulsoryUshrX100 false false 947 947 := by
  decide +kernel

/-- Compulsory Ushr is monotone in both the land's produce and the assessee's share. -/
theorem compulsoryUshr_mono (e q : Bool) {t1 t2 k1 k2 : Nat} (ht : t1 ≤ t2) (hk : k1 ≤ k2) :
    compulsoryUshrX100 e q t1 k1 ≤ compulsoryUshrX100 e q t2 k2 := by
  cases e with
  | true => exact Nat.le_refl 0
  | false =>
    cases q with
    | true => exact Nat.le_refl 0
    | false =>
      by_cases h1 : t1 < 948
      · rw [ushr_below_five_wasqs h1]; exact Nat.zero_le _
      · have h1' : 948 ≤ t1 := Nat.le_of_not_lt h1
        rw [ushr_at_or_above_five_wasqs h1', ushr_at_or_above_five_wasqs (Nat.le_trans h1' ht)]
        exact Nat.mul_le_mul_right 5 hk

def ushrSecondScheduleText : StatutoryText :=
  { act := "Zakat and Ushr Ordinance, 1980 (XVIII of 1980)"
    citation := "Second Schedule, item 9 (Agricultural produce)"
    pdfFile := zakatPdf
    pdfPage := 38
    verbatim := "9. Agricultural (including horticultural and forest) produce : | (a) (i) 10% of the produce, as on the Valuation Date, in the barani area; and (ii) 5% of the produce, as on the Valuation Date, in the non-barani area. | (b) (i) 5% over and above the compulsory 5%, in the barani area, as on the Valuation Date ; | (ii) One-fourth of the value of produce allowed as an allowance for expenses on production." }

/-- *Barani* = rain-fed (non-irrigated) land; non-*barani* = irrigated land. -/
inductive AreaType where
  | barani
  | nonBarani
  deriving DecidableEq, Repr

/-- Second Schedule item 9: (a) the tenant's share, (b) other than the tenant's share.

`.tenant` models the share of a **non-lessee crop-sharing tenant** (whose share is listed in
item 9(a) and who is not among the `s. 5(1)` compulsory payers). Leases are different: under
`s. 6(2)` the liability of a lessor and lessee is *equitably apportioned* between them by the
Tehsildar / Mukhtiarkar — an apportionment that is not modelled here. -/
inductive ProduceShare where
  | tenant
  | other
  deriving DecidableEq, Repr

/-- Compulsory Ushr rate (per cent) under `s. 5(1)`: the Second Schedule treats the tenant's
share entirely as self-assessment, and the land-holder's share bears "the compulsory 5%". -/
def compulsoryUshrRate : ProduceShare → Nat
  | .tenant => 0
  | .other  => 5

/-- Self-assessed Ushr rate (per cent) payable under Second Schedule item 9(a)(i)–(ii), (b)(i). -/
def selfAssessedUshrRate : ProduceShare → AreaType → Nat
  | .tenant, .barani    => 10
  | .tenant, .nonBarani => 5
  | .other,  .barani    => 5
  | .other,  .nonBarani => 0

/-- Total **nominal** Ushr due under Shariah (per cent) = compulsory + self-assessed, comparing
the Second Schedule item 9 rates as printed. Item 9(b)(ii) additionally allows one-fourth of the
value of the non-tenant share as an allowance for expenses on production; that allowance is not
folded into these nominal rates, so effective burdens on gross produce may differ. -/
def totalUshrRate (sh : ProduceShare) (a : AreaType) : Nat :=
  compulsoryUshrRate sh + selfAssessedUshrRate sh a

/-- **Barani doubling:** for every share, rain-fed produce bears exactly twice the nominal Ushr
rate of irrigated produce (10% vs 5%). -/
theorem ushr_barani_double (sh : ProduceShare) :
    totalUshrRate sh .barani = 2 * totalUshrRate sh .nonBarani := by
  cases sh <;> decide +kernel

/-- The tenant and the land-holder end up with the same total *nominal* rate on every kind of
land (before the item 9(b)(ii) production-expense allowance on the non-tenant share). -/
theorem ushr_tenant_owner_parity (a : AreaType) :
    totalUshrRate .tenant a = totalUshrRate .other a := by
  cases a <;> decide +kernel

theorem ushr_total_rates :
    totalUshrRate .other .barani = 10 ∧ totalUshrRate .other .nonBarani = 5 ∧
    compulsoryUshrRate .other * 10 = ushrCompulsoryRatePerMille := by
  decide +kernel

/-! ## 4. EOBI Act, 1976 — contributions (`s. 9`, `s. 9B`) -/

def eobiContributionText : StatutoryText :=
  { act := "Employees' Old-Age Benefits Act, 1976 (XIV of 1976)"
    citation := "Section 9(1) and proviso; Section 9B"
    pdfFile := eobiPdf
    pdfPage := 9
    verbatim := "9. Rates and assessment. — (1) On and from the first day of July, 1976, contributions shall be payable every month by the employer to the Institution in respect of every person in his insurable employment, at the rate of five percent of his wages in the prescribed manner | that no contribution shall be payable in respect of an insured person who is in receipt of old-age pension under this Act or has attained the age of sixty years, or fifty-five years in the case of a woman | 9B. Contribution by insured person. — On and from the 1st day of July, 2001 the contribution shall be payable every month by an insured person at the rate of one per cent of the wages in the prescribed manner." }

inductive Sex where
  | male
  | female
  deriving DecidableEq, Repr

/-- Normal pension age: sixty years, or fifty-five years in the case of a woman. -/
def normalPensionAge : Sex → Nat
  | .male   => 60
  | .female => 55

def employerContributionPercent : Nat := 5
def insuredContributionPercent : Nat := 1

/-- `s. 9(1)`: employer's monthly contribution in paisa on monthly wages in rupees
(5% of wages), suppressed by the proviso for pensioners and persons past pension age. -/
def employerContributionX100 (sex : Sex) (receivingPension : Bool) (ageYears wages : Nat) : Nat :=
  if receivingPension then 0
  else if normalPensionAge sex ≤ ageYears then 0
  else wages * employerContributionPercent

/-- `s. 9B`: insured person's monthly contribution in paisa (1% of wages). -/
def insuredContributionX100 (wages : Nat) : Nat := wages * insuredContributionPercent

/-- Below pension age the employer pays exactly five times the insured person's share. -/
theorem employer_pays_five_times_insured (sex : Sex) {age : Nat} (wages : Nat)
    (h : age < normalPensionAge sex) :
    employerContributionX100 sex false age wages = 5 * insuredContributionX100 wages := by
  dsimp only [employerContributionX100, insuredContributionX100,
    employerContributionPercent, insuredContributionPercent]
  rw [if_neg Bool.false_ne_true, if_neg (not_le_of_lt' h), Nat.mul_one, Nat.mul_comm]

/-- Combined contribution is 6% of wages below pension age. -/
theorem eobi_total_contribution_six_percent (sex : Sex) {age : Nat} (wages : Nat)
    (h : age < normalPensionAge sex) :
    employerContributionX100 sex false age wages + insuredContributionX100 wages = wages * 6 := by
  rw [employer_pays_five_times_insured sex wages h]
  dsimp only [insuredContributionX100, insuredContributionPercent]
  rw [Nat.mul_one, ← Nat.succ_mul, Nat.mul_comm]

/-- **Contribution gender asymmetry:** at age 55 the employer contribution stops for a woman
but continues for a man. -/
theorem employer_contribution_gender_asymmetry (wages : Nat) :
    employerContributionX100 .female false 55 wages = 0 ∧
    employerContributionX100 .male false 55 wages = wages * 5 := by
  refine ⟨?_, ?_⟩
  · dsimp only [employerContributionX100, normalPensionAge]
    rw [if_neg Bool.false_ne_true, if_pos (Nat.le_refl 55)]
  · dsimp only [employerContributionX100, normalPensionAge, employerContributionPercent]
    rw [if_neg Bool.false_ne_true, if_neg (by decide)]

/-- A pensioner's employer owes nothing regardless of age or wages. -/
theorem employer_contribution_pensioner_exempt (sex : Sex) (age wages : Nat) :
    employerContributionX100 sex true age wages = 0 := rfl

/-! ## 5. EOBI Act, 1976 — old-age pension eligibility (`s. 22`) -/

def eobiPensionAgeText : StatutoryText :=
  { act := "Employees' Old-Age Benefits Act, 1976 (XIV of 1976)"
    citation := "Section 22(1), clause (a)"
    pdfFile := eobiPdf
    pdfPage := 12
    verbatim := "(1)An insured person shall be entitled to a monthly old-age pension at the rate specified in the Schedule: Provided that— (a) he is over sixty years of age, or fifty-five years in the case of a women;" }

def eobiVestingText : StatutoryText :=
  { act := "Employees' Old-Age Benefits Act, 1976 (XIV of 1976)"
    citation := "Section 22(1)(b), mining proviso, and Section 22(2)"
    pdfFile := eobiPdf
    pdfPage := 13
    verbatim := "(b) contribution in respect of him were paid for not less than fifteen years | Provided further that the age specified in clause (a) will be reduced by five years in the case of an insured person employed in the occupation of mining for at least ten years immediately preceding retirement | (2) If an insured person was on the first day of July, 1976 or is on any day thereafter on which this Act becomes applicable to an industry or establishment,— | (i) over forty years of age, or thirty-five years in the case of a woman, clause (b) of sub-section (1) shall have effect as if for the word “fifteen” therein the word “seven” were substituted; or (ii) over forty-five years of age, or forty years in the case of a woman, clause (b)of sub-section (1) shall have effect as if for the word “fifteen” therein the word “five” were substituted | Provided that nothing in this section shall apply to an employee insured under this Act on or after 1st day of July, 2008." }

def eobiContributionProtectionText : StatutoryText :=
  { act := "Employees' Old-Age Benefits Act, 1976 (XIV of 1976)"
    citation := "Section 22(1), third and fourth provisos"
    pdfFile := eobiPdf
    pdfPage := 13
    verbatim := "Provided also that where the employee was insured under the provisions of this Act on or before 30th June 2002, and contributions payable under the Act by the employer prior to 30th June, 2002, in respect of said insured person had not been paid, the insured person shall enjoy the rights under this Act as if for the word “payable” the word “paid” were not substituted: | Provided further that where the contribution under section 9B is paid regularly by the insured person himself in accordance with prescribed procedure, his entitlement, to the benefit shall not be affected by default in payment of employer’s share of contribution under section 9." }

def eobiInsurableYearText : StatutoryText :=
  { act := "Employees' Old-Age Benefits Act, 1976 (XIV of 1976)"
    citation := "Section 2(q)"
    pdfFile := eobiPdf
    pdfPage := 7
    verbatim := "(q) “year”, with respect to insurable employment, means a total of three hundred and sixty-five days for which contribution are payable, or, in the case of insured persons who are not paid for weekly holidays, a minimum of three hundred and twelve days." }

/-- Pension age after the mining proviso (five years lower for ≥ 10 years of mining
immediately preceding retirement). -/
def pensionAge (sex : Sex) (miner : Bool) : Nat :=
  normalPensionAge sex - (if miner then 5 else 0)

/-- `s. 22(2)(i)` threshold age ("over forty" / "thirty-five" for a woman). -/
def legacySevenYearAge : Sex → Nat
  | .male   => 40
  | .female => 35

/-- `s. 22(2)(ii)` threshold age ("over forty-five" / "forty" for a woman). -/
def legacyFiveYearAge : Sex → Nat
  | .male   => 45
  | .female => 40

/-- Minimum years of paid contributions: 15, reduced to 7 or 5 under `s. 22(2)` — but only for
a person insured before 1 July 2008 (proviso).

The 2008 proviso literally says "nothing in this section shall apply" to a person insured on or
after 1 July 2008, which read in isolation would switch off all of `s. 22`, including the
`s. 22(1)` pension itself. The model reads it narrowly, as withdrawing only `s. 22(2)`'s 7-year
and 5-year concessions, so that such a person still qualifies under `s. 22(1)` with 15 years.
This is a contextual reading, based on where the proviso is placed (after `s. 22(2)`) and on
the Act's continued provision of pensions to post-2008 insured persons.

`ageAtActApplicability` is the insured person's age (completed years) **on 1 July 1976, or on
the later day on which the Act became applicable to the industry or establishment** (`s. 22(2)`
chapeau). It is *not* the date on which the individual's own coverage began: a person who
joins an already-covered establishment at 50 gets no `s. 22(2)` concession on that account. -/
def requiredContributionYears (sex : Sex) (insuredBeforeJuly2008 : Bool)
    (ageAtActApplicability : Nat) : Nat :=
  if insuredBeforeJuly2008 then
    if legacyFiveYearAge sex ≤ ageAtActApplicability then 5
    else if legacySevenYearAge sex ≤ ageAtActApplicability then 7
    else 15
  else 15

/-- Facts relevant to `s. 22(1)` old-age pension entitlement.

**Resolved inputs.** `contribution` is the period for which contributions were *paid*
(`s. 22(1)(b)`), counted in insurable **years** within the meaning of `s. 2(q)` (365 days for
which contributions are payable, or a minimum of 312 days for persons not paid for weekly
holidays), with the statutory "payable"-for-"paid" protections already applied: the third
proviso to `s. 22(1)` (employer arrears before 30 June 2002 for persons insured on or before that
date) and the fourth proviso (a regular `s. 9B` self-payer is not prejudiced by the employer's
default under `s. 9`); the corresponding provisos to `s. 22A` are likewise resolved. -/
structure PensionClaimant where
  sex                   : Sex
  /-- Employed in mining for at least ten years immediately preceding retirement
  (`s. 22(1)`, second proviso). -/
  miner                 : Bool
  /-- Age in completed years (for `s. 22A`: age at retirement from insurable employment). -/
  ageYears              : Nat
  /-- Period for which contributions were paid (see the structure docstring). -/
  contribution          : Service
  insuredBeforeJuly2008 : Bool
  /-- Age on 1 July 1976 or when the Act became applicable to the industry / establishment
  (`s. 22(2)`); see `requiredContributionYears`. -/
  ageAtActApplicability : Nat
  deriving DecidableEq, Repr

/-- `s. 22(1)`: entitlement to a monthly old-age pension. -/
def OldAgePensionEligible (c : PensionClaimant) : Prop :=
  pensionAge c.sex c.miner ≤ c.ageYears ∧
  requiredContributionYears c.sex c.insuredBeforeJuly2008 c.ageAtActApplicability ≤
    c.contribution.years

instance (c : PensionClaimant) : Decidable (OldAgePensionEligible c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **Retirement-age gender asymmetry:** with or without the mining proviso, a man's pension
age is exactly five years above a woman's. -/
theorem pensionAge_gender_gap (miner : Bool) :
    pensionAge .male miner = pensionAge .female miner + 5 := by
  cases miner <;> decide +kernel

theorem pensionAge_values :
    pensionAge .male false = 60 ∧ pensionAge .female false = 55 ∧
    pensionAge .male true = 55 ∧ pensionAge .female true = 50 := by
  decide +kernel

/-- **15-year vesting cliff** (post-2008 insured persons): at or above pension age,
14 years 11 months of contributions give no pension; 15 years do. -/
theorem eobi_fifteen_year_vesting_cliff (sex : Sex) (miner : Bool) {age : Nat}
    (ageAtActApplicability : Nat) (h : pensionAge sex miner ≤ age) :
    ¬ OldAgePensionEligible ⟨sex, miner, age, svc 14 11, false, ageAtActApplicability⟩ ∧
    OldAgePensionEligible ⟨sex, miner, age, svc 15 0, false, ageAtActApplicability⟩ := by
  exact ⟨fun he => (by decide : ¬ (15 ≤ 14)) he.2, ⟨h, Nat.le_refl 15⟩⟩

/-- **Gender asymmetry of entitlement:** with ≥ 15 years of contributions, a 55-year-old woman
qualifies while a 55-year-old man (non-miner) does not. -/
theorem eobi_gender_asymmetry_at_55 (s : Service) (hs : 15 ≤ s.years)
    (ageAtActApplicability : Nat) :
    OldAgePensionEligible ⟨.female, false, 55, s, false, ageAtActApplicability⟩ ∧
    ¬ OldAgePensionEligible ⟨.male, false, 55, s, false, ageAtActApplicability⟩ :=
  ⟨⟨Nat.le_refl 55, hs⟩, fun he => (by decide : ¬ (60 ≤ 55)) he.1⟩

/-- Entitlement is monotone: more age and more contribution years never remove it. -/
theorem eobi_eligibility_mono {c : PensionClaimant} (h : OldAgePensionEligible c)
    {age' : Nat} {s' : Service} (ha : c.ageYears ≤ age') (hs : c.contribution.years ≤ s'.years) :
    OldAgePensionEligible { c with ageYears := age', contribution := s' } :=
  ⟨Nat.le_trans h.1 ha, Nat.le_trans h.2 hs⟩

/-- `s. 22(2)` and its 2008 proviso: a man aged 45 when the Act became applicable to his
establishment needs only 5 years if insured before 1 July 2008, but the full 15 if insured on or
after that date; a woman reaches the same 5-year concession at 40. -/
theorem eobi_legacy_vesting :
    requiredContributionYears .male true 45 = 5 ∧
    requiredContributionYears .male true 44 = 7 ∧
    requiredContributionYears .male true 39 = 15 ∧
    requiredContributionYears .male false 45 = 15 ∧
    requiredContributionYears .female true 40 = 5 ∧
    requiredContributionYears .female true 35 = 7 := by
  decide +kernel

/-! ## 6. EOBI Act, 1976 — early retirement (`s. 22(2C)–(2D)`) and old-age grant (`s. 22A`) -/

def eobiEarlyRetirementText : StatutoryText :=
  { act := "Employees' Old-Age Benefits Act, 1976 (XIV of 1976)"
    citation := "Section 22(2C) and 22(2D)"
    pdfFile := eobiPdf
    pdfPage := 14
    verbatim := "(2C) An insured person who retires from insurable employment before attaining the age of sixty years (fifty-five years in the case of a woman) but after attaining the age of fifty-five years (fifty years in the case of a woman) shall be entitled to a reduced old-age pension on fulfilling the following conditions, namely:— (a) the Institution is satisfied through documentary evidence that the employer has a definite established retirement age of less than sixty years (fifty-five years in the case of a woman); (b) the employer certifies that the insured person has been retired by him on attaining the age of superannuation; and (c) the contributions in respect of him were paid for the period required under the provisions of this Act. | (2D) The old age pension shall be reduced by one-half per cent of the old-age pension specified in the Schedule for each completed month by which the age falls short of sixty years (fifty-five years in the case of a woman) and the minimum old age pension shall also be reduced in the aforesaid manner in the case of retirement from insurable employment before attaining the age of sixty years (fifty-five years in the case of a woman)." }

/-- A claim to a reduced old-age pension under `s. 22(2C)–(2D)`. -/
structure EarlyRetirementCase where
  /-- `s. 22(2C)(a)`: the Institution is satisfied *through documentary evidence* that the
  employer has a definite established retirement age below 60 (55 for a woman). -/
  retirementAgeDocumented : Bool
  /-- `s. 22(2C)(b)`: the employer certifies retirement on attaining the age of superannuation. -/
  superannuationCertified : Bool
  /-- `s. 22(2C)(c)`: contributions were paid for the period required by the Act. -/
  contributionsPaidForRequiredPeriod : Bool
  /-- `s. 22(2D)`: the number of **completed** months by which the age at retirement falls short
  of 60 (55 for a woman), supplied directly. A shortfall of less than a whole month (e.g.
  retiring on 15 March before a 1 April sixtieth birthday) is `0` completed months, so no
  reduction is charged for it. -/
  completedMonthsShort : Nat
  /-- `s. 22(2C)` window: retirement after attaining 55 (50 for a woman), so the shortfall is at
  most five years = 60 completed months. -/
  short_le : completedMonthsShort ≤ 60 := by decide
  deriving DecidableEq, Repr

/-- All three `s. 22(2C)` conditions are fulfilled. -/
def EarlyRetirementCase.conditionsMet (c : EarlyRetirementCase) : Bool :=
  c.retirementAgeDocumented && c.superannuationCertified && c.contributionsPaidForRequiredPeriod

/-- `s. 22(2D)`: pension × 200, reduced by one-half per cent per completed month short. -/
def reducedPensionX200 (pension short : Nat) : Nat := pension * (200 - short)

/-- `s. 22(2C)–(2D)` reduced pension × 200: zero unless every `s. 22(2C)` condition holds.
`schedulePensionAmount` is the Schedule pension *including* any Rs. 2,000 minimum — `s. 22(2D)`
reduces "the minimum old age pension" in the same manner. -/
def earlyRetirementPensionX200 (c : EarlyRetirementCase) (schedulePensionAmount : Nat) : Nat :=
  if c.conditionsMet = true then reducedPensionX200 schedulePensionAmount c.completedMonthsShort
  else 0

theorem reducedPension_le_full (pension short : Nat) :
    reducedPensionX200 pension short ≤ pension * 200 :=
  Nat.mul_le_mul_left pension (Nat.sub_le 200 short)

/-- **30% reduction cap:** when the `s. 22(2C)` conditions hold, the reduced pension is never
below 70% of the Schedule pension (at most 60 completed months × 0.5%). -/
theorem reducedPension_at_least_70_percent (c : EarlyRetirementCase)
    (hc : c.conditionsMet = true) (pension : Nat) :
    pension * 140 ≤ earlyRetirementPensionX200 c pension := by
  dsimp only [earlyRetirementPensionX200]
  rw [if_pos hc]
  exact Nat.mul_le_mul_left pension (z_sub_le_sub_left 200 c.short_le)

/-- `s. 22(2C)`: without documentary evidence, the superannuation certificate, or the required
paid contributions, there is no reduced early pension. -/
theorem early_retirement_requires_conditions (c : EarlyRetirementCase)
    (hc : c.conditionsMet = false) (pension : Nat) : earlyRetirementPensionX200 c pension = 0 := by
  dsimp only [earlyRetirementPensionX200]
  rw [if_neg (fun h => Bool.false_ne_true (hc.symm.trans h))]

/-- A man retiring at exactly 55 (60 completed months short) loses 30%; one completed month
short loses 0.5%; a shortfall of under a month (0 completed months) loses nothing. -/
theorem early_retirement_examples :
    earlyRetirementPensionX200 ⟨true, true, true, 60, by decide⟩ 10000 = 7000 * 200 ∧
    earlyRetirementPensionX200 ⟨true, true, true, 1, by decide⟩ 10000 = 9950 * 200 ∧
    earlyRetirementPensionX200 ⟨true, true, true, 0, by decide⟩ 10000 = 10000 * 200 ∧
    earlyRetirementPensionX200 ⟨false, true, true, 0, by decide⟩ 10000 = 0 := by
  decide +kernel

def eobiOldAgeGrantText : StatutoryText :=
  { act := "Employees' Old-Age Benefits Act, 1976 (XIV of 1976)"
    citation := "Section 22A"
    pdfFile := eobiPdf
    pdfPage := 14
    verbatim := "22A. Old-age grant. If an insured person, not otherwise entitled to old-age pension, retires from insurable employment after attaining the age of sixty years, or fifty-five years in the case of a woman and a mine workers, and contributions in respect of him were paid for less than fifteen years, but not less than two years, he shall be entitled to an old-age grant paid in a lump sum equal to his one month’s average monthly wages for every completed year of insurable employment or part thereof in excess of six months" }

/-- `s. 22A` age: sixty, or fifty-five "in the case of a woman and a mine worker". Unlike the
`s. 22(1)` mining proviso, `s. 22A` imposes **no** ten-years-of-mining qualifier. -/
def grantAge (sex : Sex) (isMineWorker : Bool) : Nat :=
  match sex, isMineWorker with
  | .male, false => 60
  | _, _         => 55

/-- A claim to the `s. 22A` old-age grant. -/
structure GrantClaimant where
  /-- Pension-side facts: `sex`, age at retirement (`ageYears`), the paid-contribution period
  (`contribution`, which must be ≥ 2 and < 15 years) and the inputs for the "not otherwise
  entitled to old-age pension" test. -/
  claimant                       : PensionClaimant
  /-- `s. 22A`: the person has *retired from insurable employment* (`false` → no grant). -/
  retiredFromInsurableEmployment : Bool
  /-- `s. 22A`: "a mine worker" (no ten-year mining qualifier). -/
  isMineWorker                   : Bool
  /-- The grant's multiplier base: completed years of **insurable employment** (which under
  `s. 22(4)` commences when the first contribution becomes payable) — not the paid-contribution
  period used for the 2–15-year band. -/
  insurableEmployment            : Service
  /-- Residual days beyond `insurableEmployment`'s whole months (see
  `yearsInExcessOfSixMonths`). -/
  insurableExtraDays             : Bool
  deriving DecidableEq, Repr

/-- Eligibility for the `s. 22A` lump-sum old-age grant. -/
def OldAgeGrantEligible (g : GrantClaimant) : Prop :=
  ¬ OldAgePensionEligible g.claimant ∧ g.retiredFromInsurableEmployment = true ∧
  grantAge g.claimant.sex g.isMineWorker ≤ g.claimant.ageYears ∧
  2 ≤ g.claimant.contribution.years ∧ g.claimant.contribution.years < 15

instance (g : GrantClaimant) : Decidable (OldAgeGrantEligible g) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `s. 22A` lump sum: one month's average wages for every completed year of insurable
employment or part thereof in excess of six months. -/
def oldAgeGrant (g : GrantClaimant) (avgMonthlyWages : Nat) : Nat :=
  if OldAgeGrantEligible g then
    avgMonthlyWages * yearsInExcessOfSixMonths g.insurableEmployment g.insurableExtraDays
  else 0

/-- A 60-year-old male non-miner, insured after 2008, with paid contributions `paid`,
insurable employment `ins` (+ residual days `d`), retired from insurable employment. -/
def grantCaseMale60 (paid ins : Service) (d : Bool) : GrantClaimant :=
  ⟨⟨.male, false, 60, paid, false, 30⟩, true, false, ins, d⟩

/-- **Grant six-month cliff:** with 14 years 6 months of insurable employment a 60-year-old man
receives 14 months' wages; with 14 years 7 months — or 14 years 6 months and a day — he receives
15 months' wages; and he still has no pension. -/
theorem oldAgeGrant_six_month_cliff (w : Nat) :
    oldAgeGrant (grantCaseMale60 (svc 14 6) (svc 14 6) false) w = w * 14 ∧
    oldAgeGrant (grantCaseMale60 (svc 14 7) (svc 14 7) false) w = w * 15 ∧
    oldAgeGrant (grantCaseMale60 (svc 14 6) (svc 14 6) true) w = w * 15 ∧
    ¬ OldAgePensionEligible ⟨.male, false, 60, svc 14 7, false, 30⟩ := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · dsimp only [oldAgeGrant]; rw [if_pos (by decide)]; rfl
  · dsimp only [oldAgeGrant]; rw [if_pos (by decide)]; rfl
  · dsimp only [oldAgeGrant]; rw [if_pos (by decide)]; rfl

/-- The grant multiplies by years of **insurable employment**, not by paid-contribution years:
10 paid years within 12 years 7 months of insurable employment yield 13 months' wages. -/
theorem oldAgeGrant_uses_insurable_employment (w : Nat) :
    oldAgeGrant (grantCaseMale60 (svc 10 0) (svc 12 7) false) w = w * 13 := by
  dsimp only [oldAgeGrant]; rw [if_pos (by decide)]; rfl

/-- Less than two years of contributions yields neither pension nor grant, however close. -/
theorem oldAgeGrant_two_year_floor (w : Nat) :
    oldAgeGrant (grantCaseMale60 (svc 1 11) (svc 1 11) false) w = 0 := by
  dsimp only [oldAgeGrant]; rw [if_neg (by decide)]

/-- `s. 22A`: no grant unless the person has retired from insurable employment. -/
theorem oldAgeGrant_requires_retirement (g : GrantClaimant)
    (h : g.retiredFromInsurableEmployment = false) (w : Nat) : oldAgeGrant g w = 0 := by
  dsimp only [oldAgeGrant]
  rw [if_neg (fun he => Bool.false_ne_true (h.symm.trans he.2.1))]

/-- **Mine worker at 55:** a 55-year-old male mine worker with 10 paid years qualifies for the
grant even without ten years of mining immediately preceding retirement (`miner = false`), while
an otherwise identical non-mine-worker does not. -/
theorem oldAgeGrant_mine_worker_at_55 (w : Nat) :
    oldAgeGrant ⟨⟨.male, false, 55, svc 10 0, false, 30⟩, true, true, svc 10 0, false⟩ w =
      w * 10 ∧
    oldAgeGrant ⟨⟨.male, false, 55, svc 10 0, false, 30⟩, true, false, svc 10 0, false⟩ w = 0 := by
  refine ⟨?_, ?_⟩
  · dsimp only [oldAgeGrant]; rw [if_pos (by decide)]; rfl
  · dsimp only [oldAgeGrant]; rw [if_neg (by decide)]

/-! ## 7. EOBI Schedule — pension formula, six-month rounding, Rs. 2,000 floor -/

def eobiScheduleText : StatutoryText :=
  { act := "Employees' Old-Age Benefits Act, 1976 (XIV of 1976)"
    citation := "Schedule, paragraphs (1), (2) and (3)"
    pdfFile := eobiPdf
    pdfPage := 24
    verbatim := "shall be calculated in accordance with the following formula, namely:— | * monthly wages x Number of years of insurable employment. A period of six months or more of insurable employment shall be treated as one full year. No account shall be taken of any period of insurable employment completed by the insured person after becoming entitled to old-age pension. | (2) The monthly wages of an insured person, referred to in paragraph (1), shall be calculated on the basis of wages on which contributions were paid in respect of the twelve calendar months immediately preceding the date on which the insured person fulfils the conditions for entitlement to any benefits under this Act: | Provided that the old-age pension or invalidity pension payable to an insured person and survivor’s pension payable to the survivors of the deceased insured person shall not be less than two thousands rupees per month for pension commencing on or after 1st day of July, 2008. | (3) The monthly rate of old-age pension, invalidity pension and survivors pension being paid on or before first day of July, 2008, under paragraph (1) shall be increased by fifteen per cent." }

/-- Schedule para (1): "six months or more ... shall be treated as one full year". Whole
completed months are exact here: a residual `5m + days` is still less than six months.

**Resolved input.** `s` is the period of insurable employment *up to the date of entitlement*:
para (1) excludes "any period of insurable employment completed by the insured person after
becoming entitled to old-age pension", and years are `s. 2(q)` insurable years. -/
def scheduleYears (s : Service) : Nat := roundedYears 5 s

/-- The printed formula core: monthly wages × number of (rounded) years. Under Schedule para (2)
`monthlyWages` is computed from the wages on which contributions were paid in the **twelve
calendar months immediately preceding** the date on which the conditions for entitlement are
fulfilled; that averaging is a resolved input. -/
def scheduleWageYears (monthlyWages : Nat) (s : Service) : Nat :=
  monthlyWages * scheduleYears s

/-- The multiplier omitted from the printed Schedule (marked `*` in the official text);
left as a parameter `num / den` because the primary source does not print it. The denominator
is positive by construction (`denPos`), so a degenerate coefficient such as `⟨1, 0⟩` cannot be
formed. -/
structure OmittedCoefficient where
  num    : Nat
  den    : Nat
  denPos : 0 < den
  deriving DecidableEq, Repr

/-- Monthly old-age pension (Rs.) under the Schedule, with the Rs. 2,000 minimum for pensions
commencing on or after 1 July 2008. Schedule para (3) — a separate one-off 15% increase of
pensions already being paid on or before 1 July 2008 — is not part of this formula. -/
def schedulePension (k : OmittedCoefficient) (commencedOnOrAfterJuly2008 : Bool)
    (monthlyWages : Nat) (s : Service) : Nat :=
  if commencedOnOrAfterJuly2008 then max 2000 (k.num * scheduleWageYears monthlyWages s / k.den)
  else k.num * scheduleWageYears monthlyWages s / k.den

/-- **Schedule six-month rule:** 5 residual months are ignored; 6 count as a full year. -/
theorem scheduleYears_six_month_rule (y : Nat) :
    scheduleYears (svc y 5) = y ∧ scheduleYears (svc y 6) = y + 1 := ⟨rfl, rfl⟩

/-- **Rs. 2,000 floor:** for every coefficient, wage and service length. -/
theorem schedulePension_floor (k : OmittedCoefficient) (w : Nat) (s : Service) :
    2000 ≤ schedulePension k true w s :=
  z_le_max_left 2000 _

/-- The Schedule pension is monotone in wages and in service, for every coefficient. -/
theorem schedulePension_mono (k : OmittedCoefficient) (b : Bool) {w1 w2 : Nat} {s1 s2 : Service}
    (hw : w1 ≤ w2) (hs : s1.totalMonths ≤ s2.totalMonths) :
    schedulePension k b w1 s1 ≤ schedulePension k b w2 s2 := by
  have hcore : k.num * scheduleWageYears w1 s1 / k.den ≤ k.num * scheduleWageYears w2 s2 / k.den :=
    z_div_le_div_right k.den
      (Nat.mul_le_mul_left k.num (Nat.mul_le_mul hw (roundedYears_mono 5 hs)))
  cases b with
  | true => exact max_mono_right 2000 hcore
  | false => exact hcore

/-! ## 8. Standing Order 12(6) — statutory gratuity -/

def so1CoverageText : StatutoryText :=
  { act := "Industrial and Commercial Employment (Standing Orders) Ordinance, 1968 (W.P. Ordinance VI of 1968)"
    citation := "Section 1(4)(a)"
    pdfFile := standingOrdersPdf
    pdfPage := 3
    verbatim := "(a) every industrial establishment or commercial establishment wherein twenty or more workmen are employed, directly or through any other person whether on behalf of himself or any other person, or where so employed on any day during the preceding twelve months;" }

def so12SmallEstablishmentText : StatutoryText :=
  { act := "Industrial and Commercial Employment (Standing Orders) Ordinance, 1968 (W.P. Ordinance VI of 1968)"
    citation := "Section 1(4), second proviso"
    pdfFile := standingOrdersPdf
    pdfPage := 4
    verbatim := "Provided further that the provisions of Standing Orders 10B and 11, clauses (6) and (8) of Standing Order 12 and Standing Order 15 shall not apply, in the first instance, to any industrial establishment wherein not more than forty-nine persons were employed on any day during the preceding twelve months but Government may, by notification in the official Gazette, extend all or any of the said provisions to any such industrial establishment or any class of such establishment" }

def so12GratuityText : StatutoryText :=
  { act := "Industrial and Commercial Employment (Standing Orders) Ordinance, 1968 (W.P. Ordinance VI of 1968)"
    citation := "Schedule, Standing Order 12(6)"
    pdfFile := standingOrdersPdf
    pdfPage := 14
    verbatim := "(6) Where a workman resigns from service or his services are terminated by the employer, for any reason other than misconduct, he shall, in addition to any other benefit to which he may be entitled under this Ordinance or in accordance with the terms of his employment or any custom, usage or any settlement or an award of a Labour Court under the Industrial Relations Ordinance, 1969 (XXIII of 1969), be paid gratuity equivalent to thirty days, wages, calculated on the basis of the wages admissible to him in the last month of service if he is a fixed-rated workman or the highest pay drawn by him during the last twelve months if he is a piece-rated workman , for every completed year of service or any part thereof in excess of six months: | (g) Where workman dies while in service of the employer, his dependant shall be paid gratuity in accordance with the provisions of clause (6):" }

inductive Separation where
  | resignation
  | terminationOtherThanMisconduct
  | dismissalForMisconduct
  | deathInService
  deriving DecidableEq, Repr

/-- Gratuity years: completed years, plus one for a residual part "in excess of six months".
`extraDays` (default `false`, i.e. whole completed months) flags residual days beyond the whole
months of `s`, so `5y 6m 0d` ↦ 5 but `5y 6m 1d` ↦ 6 (see `yearsInExcessOfSixMonths`). -/
def gratuityYears (s : Service) (extraDays : Bool := false) : Nat :=
  yearsInExcessOfSixMonths s extraDays

/-- Gratuity in days' wages. `s` is the gratuity-bearing service, i.e. excluding any period
covered by a qualifying Provident Fund or Approved Pension Fund under the provisos.

**Coverage assumption.** The establishment is one to which Standing Order 12(6) applies under
`s. 1(4)`: an industrial or commercial establishment with twenty or more workmen (cl. (a)) or a
notified class (cl. (c)); not a Government establishment with statutory service rules (first
proviso); and — for an **industrial** establishment — not one that employed not more than
forty-nine persons during the preceding twelve months, unless Government has extended clause (6)
to it by notification (second proviso). -/
def gratuityDays (sep : Separation) (s : Service) (extraDays : Bool := false) : Nat :=
  match sep with
  | .dismissalForMisconduct => 0
  | _ => 30 * gratuityYears s extraDays

/-- Gratuity in rupees at a daily wage of `dailyWage` (coverage assumed as in `gratuityDays`). -/
def gratuity (sep : Separation) (dailyWage : Nat) (s : Service) (extraDays : Bool := false) :
    Nat :=
  dailyWage * gratuityDays sep s extraDays

/-- **Six-month rounding cliff:** for every separation other than misconduct and every number
of completed years, 6 residual months add nothing while 7 add a full 30 days' wages. -/
theorem so12_six_month_cliff (sep : Separation) (hsep : sep ≠ .dismissalForMisconduct) (y : Nat) :
    gratuityDays sep (svc y 6) = 30 * y ∧ gratuityDays sep (svc y 7) = 30 * y + 30 := by
  cases sep with
  | dismissalForMisconduct => exact absurd rfl hsep
  | resignation => exact ⟨rfl, rfl⟩
  | terminationOtherThanMisconduct => exact ⟨rfl, rfl⟩
  | deathInService => exact ⟨rfl, rfl⟩

/-- In money: the seventh residual month is worth exactly 30 days' wages. -/
theorem so12_seventh_month_worth_thirty_days (w y : Nat) :
    gratuity .resignation w (svc y 7) = gratuity .resignation w (svc y 6) + 30 * w := by
  show w * (30 * y + 30) = w * (30 * y) + 30 * w
  rw [Nat.mul_add, Nat.mul_comm w 30]

/-- Every residual whole-month count `≤ 6` rounds down; every count `≥ 7` rounds up. -/
theorem gratuityYears_rounding (y m : Nat) (hm : m < 12) :
    (m ≤ 6 → gratuityYears ⟨y, m, hm⟩ = y) ∧ (7 ≤ m → gratuityYears ⟨y, m, hm⟩ = y + 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · dsimp only [gratuityYears]; rw [yearsInExcessOfSixMonths_whole_months]
    show y + (if 6 < m then 1 else 0) = y
    rw [if_neg (not_lt_of_le' h)]; exact Nat.add_zero y
  · dsimp only [gratuityYears]; rw [yearsInExcessOfSixMonths_whole_months]
    show y + (if 6 < m then 1 else 0) = y + 1
    have h' : 6 < m := h
    rw [if_pos h']

/-- **Day-exact six-month boundary:** 5 years 6 months exactly earns 150 days' wages, but
5 years 6 months and one day (a part "in excess of six months") earns 180. -/
theorem so12_extra_day_past_six_months :
    gratuityDays .resignation (svc 5 6) false = 150 ∧
    gratuityDays .resignation (svc 5 6) true = 180 := by
  decide +kernel

/-- Misconduct dismissal forfeits Standing Order 12(6) gratuity entirely. -/
theorem so12_misconduct_no_gratuity (w : Nat) (s : Service) :
    gratuity .dismissalForMisconduct w s = 0 := Nat.mul_zero w

/-- Clause (8) [printed "(g)"]: a deceased workman's dependant receives the clause (6) amount. -/
theorem so12_death_equals_resignation (w : Nat) (s : Service) :
    gratuity .deathInService w s = gratuity .resignation w s := rfl

theorem so12_gratuity_mono (sep : Separation) {w1 w2 : Nat} {s1 s2 : Service}
    (hw : w1 ≤ w2) (hs : s1.totalMonths ≤ s2.totalMonths) :
    gratuity sep w1 s1 ≤ gratuity sep w2 s2 := by
  have hy : 30 * gratuityYears s1 ≤ 30 * gratuityYears s2 := by
    dsimp only [gratuityYears]
    rw [yearsInExcessOfSixMonths_whole_months, yearsInExcessOfSixMonths_whole_months]
    exact Nat.mul_le_mul_left 30 (roundedYears_mono 6 hs)
  cases sep with
  | dismissalForMisconduct => exact Nat.le_refl _
  | resignation => exact Nat.mul_le_mul hw hy
  | terminationOtherThanMisconduct => exact Nat.mul_le_mul hw hy
  | deathInService => exact Nat.mul_le_mul hw hy

/-! ## 9. Cross-statute contrast: "six months or more" vs "in excess of six months" -/

/-- At exactly six residual months, the EOBI Schedule counts a full extra pension year, but
neither Standing Order 12(6) gratuity nor the EOBI `s. 22A` grant does; at seven all agree. -/
theorem six_months_or_more_vs_in_excess (y : Nat) :
    scheduleYears (svc y 6) = gratuityYears (svc y 6) + 1 ∧
    scheduleYears (svc y 7) = gratuityYears (svc y 7) := ⟨rfl, rfl⟩

/-- The two rounding conventions differ on exactly one residual-month value: six. -/
theorem rounding_conventions_differ_only_at_six :
    ∀ m, (hm : m < 12) → (scheduleYears ⟨0, m, hm⟩ ≠ gratuityYears ⟨0, m, hm⟩ ↔ m = 6) := by
  decide +kernel

end Statutes.LabourAndZakat
