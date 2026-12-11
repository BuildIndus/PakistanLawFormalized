import Statutes.Source

/-! # Special Property and Commerce Statutes — Thresholds, Caps, Notice Periods & Procedural Clocks

Formalization of exact statutory thresholds, notice periods, rent/interest/deposit/escrow caps,
guardian property limits, institutional composition/quorum rules, and procedural clocks across
six federal property and commerce statutes, each read directly from its official primary-source
PDF in `src-data/pdfs/`:

1. **Transfer of Property Act, 1882 (Act No. IV of 1882)** — s. 17(1) 18-year / transferor-life
   accumulation cap, disapplied for s. 17(2) exempt purposes and s. 18 public-benefit transfers;
   TPA formality gates (subject to the s. 1 Registration-Act exclusion): s. 54 Rs. 100
   registration threshold for sales of tangible immoveable property by property value (and
   mandatory registration for reversions/intangibles); s. 59 Rs. 100 mortgage registration
   threshold by principal secured, with ≥ 2 attesting witnesses on the instrument route,
   title-deed deposit carve-out (s. 58(f)), and the simple-mortgage exception; s. 65A(2)
   mortgagor's lease conditions (best rent, 6-month commencement, 3-year building ceiling with
   rent covenant and re-entry condition); s. 69(2) power-of-sale triggers (3 months' principal
   default after written notice / Rs. 500 interest unpaid 3 months); s. 69A(6) 5% receiver
   appointment-rate cap; s. 72 9% default interest (absent contrary contract) and two-thirds
   fire-insurance ceiling; s. 106 6-month / 15-day written notice to terminate leases; s. 107
   mandatory registration (> 1 year, year-to-year, or yearly rent) executed by both parties;
   s. 114 15-day security for relief against forfeiture; s. 117 agricultural-lease exclusion
   and 6-month notification delay; s. 123 registration + ≥ 2 witnesses for immoveable gifts
   regardless of value (s. 122 acceptance; s. 129 Muslim-law saving).
2. **Sale of Goods Act, 1930 (Act No. III of 1930)** — s. 37 short/excess/mixed delivery rules
   (including Pakistan's Act XVIII of 1994 amendment to s. 37(2) restricting whole-rejection of
   excess deliveries to cases where separation is difficult or time-consuming; s. 37(4) usage,
   special agreement or course of dealing); ss. 47 & 49 unpaid seller's lien conditions and
   termination (preserved notwithstanding a decree for price); s. 54(1)–(3) resale
   preconditions, price-differential/profit allocation and good title after lien or stoppage;
   s. 64 auction sale completion, bid retraction, reserved and notified seller bidding, and
   pretended bidding (voidable at buyer's option); s. 64A eligibility and exact contract-price
   adjustment for post-contract customs/excise duty or sales tax changes.
3. **Cantonments Rent Restriction Act, 1963 (Act No. XI of 1963)** — s. 7(4)–(6) 25% fair-rent
   increase cap and s. 7(5) 3-year timing gate (as substituted by Ordinance IX of 1985); s. 8(2)
   proviso 7.5% improvement-cost cap and additional-tax cap; s. 9 proviso 3-month advance-rent
   cap; s. 11 4-month excess-payment recovery window; s. 15 proviso 3-month-rent repair cost cap;
   s. 16(2) 3-month local-authority repair account; s. 17(2)(i) 15-day (agreed) / 60-day (no
   agreement) unpaid-rent thresholds, s. 17(2)(v) 4-month non-occupation, s. 17(2)/(5) 3-month
   aggregate vacate extension, s. 17(6) 1-month self-occupation, s. 17(7) 4-month demolition /
   reconstruction within 2 years after that period (28 months from possession) / 6-month
   imprisonment, s. 17(8)–(9) deposit before the 5th day of each month, s. 17(10) Rs. 100
   frivolous-application compensation; s. 17A 2-month notice, 6-month filing windows, 1-year
   anti-reletting bar after s. 17A(6) ejectment with Rs. 5,000 / annual-rent fine; s. 24 30-day
   High Court appeal on non-interim orders with statutory stay bar on s. 17A(6) orders;
   ss. 28–29 Rs. 500 general fine and Controller's written complaint within 3 months.
4. **Guardians and Wards Act, 1890 (Act No. VIII of 1890)** — s. 10(3) ≥ 2 witnesses on guardian
   willingness declaration; ss. 28–30 Court-appointed guardian lease limits (≤ 5 years AND
   ≤ 1 year past ward's majority without Court permission; s. 28/s. 29 contraventions voidable);
   s. 34(b) 6-month property inventory statement when required by the Court; s. 44
   removal-from-jurisdiction alternative penalty (≤ Rs. 1,000 fine OR ≤ 6 months civil jail);
   s. 45(1) contumacy fine schedule (≤ Rs. 100 initial + ≤ Rs. 10/day after day 1, read as capped
   at Rs. 500 in the aggregate — reaching the cap on day 41).
5. **Establishment of Special Court (Overseas Pakistanis Property) Act, 2024 (Act No. XXVIII of
   2024)** — s. 2(b) strictly > 182 days abroad in a tax year; s. 3(2)/(5) ≥ 10 years High Court
   advocacy, ≤ 65 years age cap, 3-year tenure; s. 6(1)/(3)/(5) 10-day initial notice, 7-day
   second notice, 10-day ex-parte set-aside window; s. 7(4)/(8)/(9) ≤ 2 witness affidavits,
   15-day decision on leave to defend, ≥ 10% market-value security floor; s. 8(3) ≤ 2 evidence
   opportunities; s. 9(1)/(4) 90-day disposal from grant of leave to defend and 7-day adjournment
   cap; s. 10(1)/(3)/(5)/(6) 15-day appeal to High Court (no interlocutory/leave appeal), 90-day
   High Court disposal, 2-month automatic lapse of stay; s. 11(1) automatic conversion into
   execution on issuance of the decree, with the execution hearing after 15 days.
6. **Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)** —
   s. 2(1)(d) ≥ 33-year leasehold allottee definition; s. 3 prior registration with NO area or
   unit-count minimum threshold (only pre-commencement completion-certificate exemption; 3-month
   application window for ongoing projects; Authority-ordered registration beyond the planning
   area); s. 4(2)(m)(iv) 70% scheduled-bank escrow and 6-month annual audit;
   ss. 5–7 & 9 30-day registration decision, 7-day deemed-registration credential clock, 1-year
   aggregate extension cap, 30-day revocation notice, 7-working-day freeze hearing, 2-year agent
   registration; ss. 13–15, 17, 19 10% pre-agreement advance cap, two-thirds allottee consent for
   plan changes and project transfer, 5-year defect liability with 30-day rectification, 3-month
   conveyance / 30-day handover / 2-month allottee possession; ss. 21–25, 30, 42 6-member Authority
   with 4-member quorum, < 65 age cap, ≤ 5-year non-renewable term, 3-month resignation notice,
   60-day disposal, 2-year rectification; ss. 51–53, 59–61, 73 3-member Appellate Tribunal bench,
   60–65 age band, ≥ 30% developer appeal pre-deposit, 60-day appeal/disposal clocks; ss. 43–49 &
   69–72 exact percentage/imprisonment/rupee penalty ceilings.

## Key primary-source findings verified directly in the official PDFs
* **Cantonments Rent Restriction Act, 1963:** the `25%` rent-increase ceiling and `3-year` freeze
  stand in **s. 7(4)–(5)** (substituted by Ordinance IX of 1985), whereas **s. 8(2) proviso**
  caps increases for additions/improvements/alterations at **7.5%** (`seven and a half per
  centum`) of improvement cost (or actual additional tax). **s. 17(7)** runs the 2-year
  reconstruction period from the expiry of the 4-month post-possession demolition period
  (28 months from possession), not from the date of actual demolition.
* **Sale of Goods Act, 1930:** Pakistan's **Act XVIII of 1994** inserted into **s. 37(2)** the
  condition that on excess delivery the buyer may reject the whole *only if* separating the
  contracted quantity is difficult or time-consuming (unlike **s. 37(3)** mixed goods).
* **Overseas Pakistanis Property Act, 2024:** **s. 10(1)** fixes the appeal clock at **15 days**
  (not 30), **s. 9(1)** starts the **90-day** disposal clock from the **grant of leave to defend**,
  and **s. 7** prescribes a **15-day** decision clock on leave to defend (s. 7(8)) rather than a
  separate numeric filing clock (appearance is fixed within 10 / 7 days under s. 6(1)/(3), and
  ex-parte set-aside + leave within 10 days of knowledge under s. 6(5)).
* **Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021):** **s. 3**
  contains **no** sq. yards or unit-count minimum exemption threshold — the only statutory
  exemption in s. 3(2) is a completion certificate issued prior to commencement of the Act.
  Note also two drafting features verified verbatim in the PDF: s. 21(7) requires member vacancies
  to be filled within **30 days** whereas s. 25(2) specifies **3 months**; and s. 70 carries the
  marginal heading "Appellate Tribunal" while its operative body penalizes noncompliance with
  orders of the **Authority** (5% cap), followed by s. 71 for the **Appellate Tribunal** (10% cap).

Every formalized rule sits immediately beneath its verbatim `StatutoryText`. Every public
theorem is kernel-checked with **zero axioms**. -/

namespace Statutes.SpecialPropertyAndCommerce

private def tpaPdf : String :=
  "pdfs/administrator77923ce792b475e339e1f46ba0442da3-dea8c283836b.pdf"

private def sogaPdf : String :=
  "pdfs/administrator03eadfb5474bfa7c9e45ab4558d5a926-e3c459df14be.pdf"

private def crraPdf : String :=
  "pdfs/administratorc20d57623842627ed28e8f56d29e58e1-72577d6d1e96.pdf"

private def gwaPdf : String :=
  "pdfs/administratord265c726d2d564a9377ed7a8e04708ae-7f2fc7ace9c7.pdf"

private def oppaPdf : String :=
  "pdfs/administrator40e0cce20a81c2bf99dee2d468e3b256-fdd355b9dbfd.pdf"

private def ireraPdf : String :=
  "pdfs/administrator4e05bc32edb6557a94128c1d277d073a-4e882f499ea4.pdf"

/-! ### Constructive zero-axiom arithmetic and boolean helpers -/

private theorem z_bool_absurd {b : Bool} (ht : b = true) (hf : b = false) : False := by
  cases ht
  cases hf

private theorem z_mul_le_mul_right {a b : Nat} (k : Nat) (h : a ≤ b) : a * k ≤ b * k := by
  induction k with
  | zero =>
    rw [Nat.mul_zero, Nat.mul_zero]
    exact Nat.le_refl 0
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact Nat.add_le_add ih h

private theorem z_mul_le_mul_left (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  rw [Nat.mul_comm k a, Nat.mul_comm k b]
  exact z_mul_le_mul_right k h

private theorem z_le_of_mul_le_mul_left {k a b : Nat} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le b
  | succ a ih =>
    cases b with
    | zero =>
      rw [Nat.mul_zero, Nat.mul_succ] at h
      have hpos : 0 < k * a + k := Nat.lt_of_lt_of_le hk (Nat.le_add_left k (k * a))
      exact absurd h (Nat.not_le_of_gt hpos)
    | succ b =>
      rw [Nat.mul_succ, Nat.mul_succ] at h
      exact Nat.succ_le_succ (ih (Statutes.z_le_of_add_le_add_right h))

private theorem z_mul_lt_mul_right {a b k : Nat} (hab : a < b) (hk : 0 < k) : a * k < b * k := by
  have h1 : a + 1 ≤ b := hab
  have h2 : (a + 1) * k ≤ b * k := z_mul_le_mul_right k h1
  rw [Statutes.z_add_mul, Nat.one_mul] at h2
  have h3 : a * k < a * k + k := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (a * k)) (Nat.le_refl _)
  exact Nat.lt_of_lt_of_le h3 h2

private theorem z_add_sub_cancel (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rw [Nat.add_zero, Nat.sub_zero]
  | succ b ih =>
    rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub]
    exact ih

private theorem z_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub b
  | succ a ih =>
    cases b with
    | zero => exact absurd h (Nat.not_succ_le_zero a)
    | succ b =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (Nat.le_of_succ_le_succ h)

private theorem z_sub_pos_of_lt {a b : Nat} (h : a < b) : 0 < b - a := by
  induction a generalizing b with
  | zero =>
    rw [Nat.sub_zero]
    exact h
  | succ a ih =>
    cases b with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ b =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (Nat.lt_of_succ_lt_succ h)

private theorem z_le_min {c a b : Nat} (ha : c ≤ a) (hb : c ≤ b) : c ≤ min a b := by
  rw [Nat.min_def]
  by_cases h : a ≤ b
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

private theorem z_min_eq_left {a b : Nat} (h : a ≤ b) : min a b = a := by
  rw [Nat.min_def, if_pos h]

private theorem z_min_eq_right {a b : Nat} (h : b ≤ a) : min a b = b := by
  rw [Nat.min_def]
  by_cases hab : a ≤ b
  · rw [if_pos hab]; exact Nat.le_antisymm hab h
  · rw [if_neg hab]

private theorem z_min_mono {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    min a1 b1 ≤ min a2 b2 :=
  z_le_min (Nat.le_trans (Statutes.z_min_le_left a1 b1) ha)
           (Nat.le_trans (Statutes.z_min_le_right a1 b1) hb)

private theorem z_not_le_of_lt {a b : Nat} (h : a < b) : ¬ b ≤ a :=
  Nat.not_le_of_gt h

/-! ## Part 1 — Transfer of Property Act, 1882 (Act No. IV of 1882) -/

def tpaS17Text : StatutoryText :=
  { act := "Transfer of Property Act, 1882 (IV of 1882)"
    citation := "Section 17(1)"
    pdfFile := tpaPdf
    pdfPage := 13
    verbatim := "17. Direction for accumulation.- (1) Where the terms of a transfer of property direct that the income arising from the property shall be accumulated either wholly or in part during a period longer than__ (a) the life of the transferor, or (b) a period of eighteen years from the date of the transfer, such direction shall, save as hereinafter provided, be void to the extent to which the period during which the accumulation is directed exceeds the longer of the aforesaid periods, and at the end of such last-mentioned period the property and the income thereof shall be disposed of as if the period during which the accumulation has been directed to be made had elapsed." }

def tpaS17p14Text : StatutoryText :=
  { act := "Transfer of Property Act, 1882 (IV of 1882)"
    citation := "Section 17(2) and Section 18"
    pdfFile := tpaPdf
    pdfPage := 14
    verbatim := "(2) This section shall not affect any direction for accumulation for the purpose of__ (i) the payment of the debts of the transferor or any other person taking any interest under the transfer, or (ii) the provision of portions for children or remoter issue of the transferor or of any other person taking any interest under the transfer, or (iii) the preservation or maintenance of the property transferred; and such direction may be made accordingly. 18. Transfer in perpetuity for benefit of public.— The restrictions in sections 14, 16 and 17 shall not apply in the case of a transfer of property for the benefit of the public in the advancement of religion, knowledge, commerce, health, safety, or any other object beneficial to mankind." }

/-- s. 17(1)(b): statutory accumulation period ceiling of 18 years from date of transfer. -/
def tpa17StatutoryAccumulationYears : Nat := 18

/-- s. 17(1): maximum lawful accumulation period — the longer of the transferor's life
(`transferorLifeYears`) and 18 years. -/
def tpa17MaxAccumulationYears (transferorLifeYears : Nat) : Nat :=
  max transferorLifeYears tpa17StatutoryAccumulationYears

/-- s. 17(1)–(2) & s. 18: excess years for which the direction for accumulation is void.

`exemptPurpose = true` records that the direction is for a purpose that s. 17 "shall not
affect" — s. 17(2)(i) payment of debts of the transferor or of any other person taking an
interest under the transfer, s. 17(2)(ii) portions for children or remoter issue, s. 17(2)(iii)
preservation or maintenance of the property — or that the transfer is one for the benefit of
the public under s. 18 (to which the s. 17 restriction does not apply). In every such case no
part of the direction is void, so the excess is `0`. (s. 17 sits in Chapter II, whose operation
on rules of Muslim law is saved by s. 2; that saving is not modelled here.) -/
def tpa17VoidExcessYears (directedYears transferorLifeYears : Nat) (exemptPurpose : Bool) : Nat :=
  match exemptPurpose with
  | true => 0
  | false => directedYears - tpa17MaxAccumulationYears transferorLifeYears

/-- **TPA s. 17(1):** any direction for accumulation of up to 18 years has zero void excess,
even if the transferor lives fewer than 18 years after the transfer (whether or not the
direction is for an s. 17(2) / s. 18 exempt purpose). -/
theorem tpa17_valid_up_to_18_years (directedYears transferorLifeYears : Nat)
    (exemptPurpose : Bool) (h : directedYears ≤ 18) :
    tpa17VoidExcessYears directedYears transferorLifeYears exemptPurpose = 0 := by
  cases exemptPurpose with
  | true => rfl
  | false =>
    exact z_sub_eq_zero_of_le (Nat.le_trans h (Statutes.z_le_max_right transferorLifeYears 18))

/-- **TPA s. 17(1):** any direction bounded by the transferor's lifetime has zero void excess,
even when the transferor lives beyond 18 years. -/
theorem tpa17_valid_during_transferor_life (directedYears transferorLifeYears : Nat)
    (exemptPurpose : Bool) (h : directedYears ≤ transferorLifeYears) :
    tpa17VoidExcessYears directedYears transferorLifeYears exemptPurpose = 0 := by
  cases exemptPurpose with
  | true => rfl
  | false =>
    exact z_sub_eq_zero_of_le (Nat.le_trans h (Statutes.z_le_max_left transferorLifeYears 18))

/-- **TPA s. 17(2) & s. 18:** a direction for accumulation for an exempt purpose (debts,
portions for children or remoter issue, preservation/maintenance of the property, or a transfer
for the benefit of the public) is never void, however long the accumulation period. -/
theorem tpa17_2_18_exempt_purpose_never_void (directedYears transferorLifeYears : Nat) :
    tpa17VoidExcessYears directedYears transferorLifeYears true = 0 :=
  rfl

/-- **TPA s. 17(1):** a non-exempt direction (outside s. 17(2) and s. 18) exceeding both the
transferor's life and 18 years is void to the exact positive excess beyond
`max transferorLifeYears 18`. -/
theorem tpa17_void_excess_positive (directedYears transferorLifeYears : Nat)
    (hLife : transferorLifeYears < directedYears) (h18 : 18 < directedYears) :
    0 < tpa17VoidExcessYears directedYears transferorLifeYears false ∧
    tpa17MaxAccumulationYears transferorLifeYears +
      tpa17VoidExcessYears directedYears transferorLifeYears false = directedYears := by
  have hlt : tpa17MaxAccumulationYears transferorLifeYears < directedYears := by
    dsimp only [tpa17MaxAccumulationYears, tpa17StatutoryAccumulationYears]
    rw [Nat.max_def]
    by_cases h : transferorLifeYears ≤ 18
    · rw [if_pos h]; exact h18
    · rw [if_neg h]; exact hLife
  have hle : tpa17MaxAccumulationYears transferorLifeYears ≤ directedYears := Nat.le_of_lt hlt
  refine ⟨z_sub_pos_of_lt hlt, ?_⟩
  dsimp only [tpa17VoidExcessYears]
  rw [Nat.add_comm]
  exact Statutes.z_sub_add_cancel hle

def tpaS54Text : StatutoryText :=
  { act := "Transfer of Property Act, 1882 (IV of 1882)"
    citation := "Section 54 (Sale how made)"
    pdfFile := tpaPdf
    pdfPage := 25
    verbatim := "Such transfer, in the case of tangible immoveable property of the value of one hundred rupees and upwards, or in the case of a reversion or other intangible thing, can be made only by a registered instrument. | In the case of tangible immoveable property, of a value less than one hundred rupees, such transfer may be made either by a registered instrument or by delivery of the property." }

def tpaS1Text : StatutoryText :=
  { act := "Transfer of Property Act, 1882 (IV of 1882)"
    citation := "Section 1 (last paragraph)"
    pdfFile := tpaPdf
    pdfPage := 9
    verbatim := "Notwithstanding anything in the foregoing part of this section, sections 54, paragraphs 2 and 3, 59, 107 and 123 shall not extend or be extended to any district or tract of country for the time being excluded from the operation of the Registration Act," }

/-- s. 54: Rs. 100 mandatory registration threshold for sale of tangible immoveable property.
The threshold is measured by the **value of the property sold** (contrast s. 59, which is
measured by the **principal money secured**). -/
def tpa54SaleRegThresholdRupees : Nat := 100

/-- Subject-matter classification under TPA s. 54. -/
inductive ImmoveableSaleSubject where
  | tangible (valueRupees : Nat)
  | reversionOrIntangible
  deriving DecidableEq, Repr

/-- Mode of effecting a sale under TPA s. 54. -/
inductive SaleMode where
  | registeredInstrument
  | deliveryOfProperty
  deriving DecidableEq, Repr

/-- s. 54 (paras 2–3): whether `mode` satisfies the **TPA Chapter III formality gate** for a
sale of `subj`. Scope: this is only the s. 54 mode-of-transfer requirement. Under the last
paragraph of s. 1, ss. 54 (paras 2 and 3), 59, 107 and 123 do not extend to any district or tract
excluded from the operation of the Registration Act; such areas are outside this predicate. -/
def tpa54ValidSaleMode (subj : ImmoveableSaleSubject) (mode : SaleMode) : Prop :=
  match subj, mode with
  | _, .registeredInstrument => True
  | .tangible v, .deliveryOfProperty => v < tpa54SaleRegThresholdRupees
  | .reversionOrIntangible, .deliveryOfProperty => False

/-- **TPA s. 54:** tangible immoveable property valued at Rs. 100 or upwards can be sold only
by a registered instrument; delivery alone is invalid. -/
theorem tpa54_tangible_100_or_upwards_requires_registration (v : Nat) (hv : 100 ≤ v) :
    tpa54ValidSaleMode (.tangible v) .registeredInstrument ∧
    ¬ tpa54ValidSaleMode (.tangible v) .deliveryOfProperty :=
  ⟨trivial, fun hlt => z_not_le_of_lt hlt hv⟩

/-- **TPA s. 54:** a reversion or other intangible thing can be sold only by a registered
instrument, never by delivery. -/
theorem tpa54_reversion_or_intangible_requires_registration :
    tpa54ValidSaleMode .reversionOrIntangible .registeredInstrument ∧
    ¬ tpa54ValidSaleMode .reversionOrIntangible .deliveryOfProperty :=
  ⟨trivial, fun h => h⟩

/-- **TPA s. 54:** tangible immoveable property valued below Rs. 100 may be sold either by a
registered instrument or by delivery of the property. -/
theorem tpa54_tangible_below_100_permits_delivery (v : Nat) (hv : v < 100) :
    tpa54ValidSaleMode (.tangible v) .registeredInstrument ∧
    tpa54ValidSaleMode (.tangible v) .deliveryOfProperty :=
  ⟨trivial, hv⟩

/-- **TPA s. 54 exact boundary:** Rs. 99 admits delivery; Rs. 100 requires registration. -/
theorem tpa54_exact_boundary_99_vs_100 :
    tpa54ValidSaleMode (.tangible 99) .deliveryOfProperty ∧
    ¬ tpa54ValidSaleMode (.tangible 100) .deliveryOfProperty :=
  ⟨by show 99 < 100; decide +kernel, fun h => z_not_le_of_lt h (Nat.le_refl 100)⟩

def tpaS59Text : StatutoryText :=
  { act := "Transfer of Property Act, 1882 (IV of 1882)"
    citation := "Section 59"
    pdfFile := tpaPdf
    pdfPage := 30
    verbatim := "Mortgage when to be by assurance.-Where the principal money secured is one hundred rupees or upwards, a mortgage other than a mortgage by deposit of title-deeds can be effected only by a registered instrument signed by the mortgagor and attested by at least two witnesses. Where the principal money secured is less than one hundred rupees, a mortgage may be effected either by a registered instrument signed and attested as aforesaid, or (except in the case of a simple mortgage) by delivery of the property." }

def tpaS58fText : StatutoryText :=
  { act := "Transfer of Property Act, 1882 (IV of 1882)"
    citation := "Section 58(f), proviso (added by Finance Act, 1986)"
    pdfFile := tpaPdf
    pdfPage := 29
    verbatim := "Provided that, where a mortgage by deposit of title deeds is to be created in favour of a banking company as defined in the Banking Tribunals Ordinance, 1984 (LVIII of 1984), the same may also be created by an entry in the record of rights against the entry relating to such immovable property." }

/-- s. 59: Rs. 100 mortgage registration threshold, measured by the **principal money secured**
(not the value of the mortgaged property, contrast s. 54), and the minimum of 2 attesting
witnesses. The 2-witness floor attaches to the **registered-instrument route** only; the
delivery route (below Rs. 100, non-simple mortgages) and a mortgage by deposit of title-deeds
carry no attestation requirement under s. 59. -/
def tpa59MortgageRegThresholdRupees : Nat := 100
def tpa59MinAttestingWitnesses : Nat := 2

/-- Mortgage categories distinguished by TPA s. 59. A mortgage by deposit of title-deeds is
defined in s. 58(f); its proviso also allows such a mortgage in favour of a banking company to be
created by an entry in the record of rights (`tpaS58fText`). -/
inductive MortgageKind where
  | depositOfTitleDeeds
  | simpleMortgage
  | otherMortgage
  deriving DecidableEq, Repr

/-- Mode of effecting a mortgage under TPA s. 59. -/
inductive MortgageMode where
  | registeredSignedAttested (attestingWitnesses : Nat)
  | deliveryOfProperty
  | depositOfTitleDeedsMode
  deriving DecidableEq, Repr

/-- s. 59: whether effecting a mortgage of `kind` securing `principalRupees` by `mode` satisfies
the **TPA Chapter IV formality gate**. Scope: only the s. 59 mode/attestation requirement (which,
by the last paragraph of s. 1, does not extend to districts or tracts excluded from the
Registration Act). `depositOfTitleDeedsMode` stands for the s. 58(f) route, including the
banking-company record-of-rights entry under the s. 58(f) proviso. -/
def tpa59ValidMortgage (kind : MortgageKind) (principalRupees : Nat) (mode : MortgageMode) : Prop :=
  match kind, mode with
  | .depositOfTitleDeeds, .depositOfTitleDeedsMode => True
  | .depositOfTitleDeeds, .registeredSignedAttested w => tpa59MinAttestingWitnesses ≤ w
  | .depositOfTitleDeeds, .deliveryOfProperty => False
  | .simpleMortgage, .registeredSignedAttested w => tpa59MinAttestingWitnesses ≤ w
  | .simpleMortgage, _ => False
  | .otherMortgage, .registeredSignedAttested w => tpa59MinAttestingWitnesses ≤ w
  | .otherMortgage, .deliveryOfProperty => principalRupees < tpa59MortgageRegThresholdRupees
  | .otherMortgage, .depositOfTitleDeedsMode => False

/-- **TPA s. 59:** where principal money secured is Rs. 100 or upwards, any mortgage other than
a mortgage by deposit of title-deeds requires a registered instrument attested by ≥ 2 witnesses. -/
theorem tpa59_100_or_upwards_requires_registered_two_witnesses (principal w : Nat)
    (hp : 100 ≤ principal) (hw : 2 ≤ w) :
    tpa59ValidMortgage .otherMortgage principal (.registeredSignedAttested w) ∧
    ¬ tpa59ValidMortgage .otherMortgage principal .deliveryOfProperty :=
  ⟨hw, fun hlt => z_not_le_of_lt hlt hp⟩

/-- **TPA s. 59:** a registered mortgage instrument attested by fewer than 2 witnesses is invalid
regardless of mortgage kind or principal amount. -/
theorem tpa59_fewer_than_two_witnesses_invalid (kind : MortgageKind) (principal w : Nat)
    (hw : w < 2) :
    ¬ tpa59ValidMortgage kind principal (.registeredSignedAttested w) := by
  cases kind with
  | depositOfTitleDeeds => exact z_not_le_of_lt hw
  | simpleMortgage => exact z_not_le_of_lt hw
  | otherMortgage => exact z_not_le_of_lt hw

/-- **TPA s. 59 simple-mortgage carve-out:** even when principal money secured is below Rs. 100,
a simple mortgage CANNOT be effected by delivery of the property; it still requires a registered
instrument attested by at least 2 witnesses. -/
theorem tpa59_simple_mortgage_below_100_bars_delivery (principal : Nat) :
    ¬ tpa59ValidMortgage .simpleMortgage principal .deliveryOfProperty ∧
    tpa59ValidMortgage .simpleMortgage principal (.registeredSignedAttested 2) :=
  ⟨fun h => h, Nat.le_refl 2⟩

/-- **TPA s. 59:** a non-simple mortgage securing less than Rs. 100 may be effected by delivery,
and a mortgage by deposit of title-deeds is exempt from the Rs. 100 registration requirement. -/
theorem tpa59_delivery_below_100_and_title_deed_exemption (small big : Nat) (hsmall : small < 100) :
    tpa59ValidMortgage .otherMortgage small .deliveryOfProperty ∧
    tpa59ValidMortgage .depositOfTitleDeeds big .depositOfTitleDeedsMode :=
  ⟨hsmall, trivial⟩

def tpaS65AText : StatutoryText :=
  { act := "Transfer of Property Act, 1882 (IV of 1882)"
    citation := "Section 65A(2)(a)–(e)"
    pdfFile := tpaPdf
    pdfPage := 33
    verbatim := "(2)(a) Every such lease shall be such as would be made in the ordinary course of management of the property concerned, and in accordance with any local law, custom or usage. (b) Every such lease shall reserve the best rent that can reasonably be obtained, and no premium shall be paid or promised and no rent shall be payable in advance. (c) No such lease shall contain a covenant for renewal. (d) Every such lease shall take effect from a date not later than six months from the date on which it is made. (e) In the case of a lease of buildings, whether leased with or without the land on which they stand, the duration of the lease shall in no case exceed three years, and the lease shall contain a covenant for payment of the rent and a condition of re-entry on the rent not being paid within a time therein specified." }

/-- s. 65A(2)(d)–(e): 6-month commencement ceiling and 3-year duration ceiling for building leases. -/
def tpa65AMaxCommencementMonths : Nat := 6
def tpa65AMaxBuildingLeaseYears : Nat := 3

/-- Statutory compliance of a mortgagor-in-possession lease under TPA s. 65A(2)(b)–(e)
(assuming no contrary variation in the mortgage-deed under s. 65A(3)):
* (b) the lease reserves the best rent that can reasonably be obtained
  (`bestReasonablyObtainableRent`), with no premium and no rent payable in advance;
* (c) no covenant for renewal;
* (d) takes effect within 6 months of being made;
* (e) for a lease of buildings: duration ≤ 3 years, AND a covenant for payment of the rent
  (`hasRentPaymentCovenant`) AND a condition of re-entry on the rent not being paid within a
  specified time (`hasReEntryCondition`).

Not modelled (treated as preconditions): s. 65A(1) (mortgagor lawfully in possession) and
s. 65A(2)(a) (lease such as would be made in the ordinary course of management of the property,
and in accordance with any local law, custom or usage). -/
def tpa65ACompliantLease (isBuildingLease : Bool) (commencementDelayMonths durationYears : Nat)
    (hasPremium hasAdvanceRent hasRenewalCovenant : Bool)
    (bestReasonablyObtainableRent hasRentPaymentCovenant hasReEntryCondition : Bool) : Prop :=
  bestReasonablyObtainableRent = true ∧
  hasPremium = false ∧ hasAdvanceRent = false ∧ hasRenewalCovenant = false ∧
  commencementDelayMonths ≤ tpa65AMaxCommencementMonths ∧
  (isBuildingLease = true →
    durationYears ≤ tpa65AMaxBuildingLeaseYears ∧
    hasRentPaymentCovenant = true ∧ hasReEntryCondition = true)

/-- **TPA s. 65A(2)(b), (d)–(e):** a lease taking effect after more than 6 months, a building
lease exceeding 3 years, a building lease lacking the rent-payment covenant or the re-entry
condition, or a lease not reserving the best reasonably obtainable rent, fails the mortgagor's
statutory leasing power. -/
theorem tpa65A_delay_or_building_duration_bars_lease (delay dur : Nat)
    (prem adv ren best cov reentry : Bool) :
    (6 < delay → ¬ tpa65ACompliantLease true delay dur prem adv ren best cov reentry) ∧
    (3 < dur → ¬ tpa65ACompliantLease true delay dur prem adv ren best cov reentry) ∧
    (cov = false → ¬ tpa65ACompliantLease true delay dur prem adv ren best cov reentry) ∧
    (reentry = false → ¬ tpa65ACompliantLease true delay dur prem adv ren best cov reentry) ∧
    (best = false → ¬ tpa65ACompliantLease true delay dur prem adv ren best cov reentry) :=
  ⟨fun hd hc => z_not_le_of_lt hd hc.2.2.2.2.1,
   fun hdur hc => z_not_le_of_lt hdur (hc.2.2.2.2.2 rfl).1,
   fun hcov hc => z_bool_absurd (hc.2.2.2.2.2 rfl).2.1 hcov,
   fun hre hc => z_bool_absurd (hc.2.2.2.2.2 rfl).2.2 hre,
   fun hb hc => z_bool_absurd hc.1 hb⟩

/-- **TPA s. 65A(2):** a building lease of ≤ 3 years commencing within 6 months, reserving the
best reasonably obtainable rent, with no premium, advance rent, or renewal covenant, and
containing the rent-payment covenant and re-entry condition, complies with s. 65A(2)(b)–(e). -/
theorem tpa65A_valid_building_lease (delay dur : Nat) (hd : delay ≤ 6) (hdur : dur ≤ 3) :
    tpa65ACompliantLease true delay dur false false false true true true :=
  ⟨rfl, rfl, rfl, rfl, hd, fun _ => ⟨hdur, rfl, rfl⟩⟩

def tpaS69Text : StatutoryText :=
  { act := "Transfer of Property Act, 1882 (IV of 1882)"
    citation := "Section 69(2)(a)–(b)"
    pdfFile := tpaPdf
    pdfPage := 36
    verbatim := "(2) A power under sub-section (1) shall not be exercised unless and until__ (a) notice in writing requiring payment of the principal money has been served on the mortgagor, or on one of several mortgagors, and default has been made in payment of the principal money, or of part thereof, for three months after such service; or (b) some interest under the mortgage amounting at least to five hundred rupees is in arrear and unpaid for three months after becoming due:" }

/-- s. 69(2): 3-month principal default after notice, or ≥ Rs. 500 interest unpaid for 3 months. -/
def tpa69PrincipalDefaultMonths : Nat := 3
def tpa69InterestArrearMinRupees : Nat := 500
def tpa69InterestDefaultMonths : Nat := 3

/-- s. 69(2): statutory precondition for exercising a valid power of sale without Court
intervention under s. 69(1).
* Limb (a): `writtenNoticeServed` = notice in writing requiring payment of the principal money
  has been served on the mortgagor (or one of several mortgagors), and `principalDefaultMonths`
  counts the months of default in payment of the principal (or part of it) **after such
  service** — months of default before a valid written demand was served do not count.
* Limb (b): `interestArrearRupees` of interest under the mortgage in arrear and unpaid for
  `interestDefaultMonths` months **after becoming due**.
(The s. 69(2) proviso subjecting a scheduled bank's power to Gazette-notified conditions is not
modelled.) -/
def tpa69PowerOfSalePrecondition (writtenNoticeServed : Bool) (principalDefaultMonths : Nat)
    (interestArrearRupees interestDefaultMonths : Nat) : Prop :=
  (writtenNoticeServed = true ∧ tpa69PrincipalDefaultMonths ≤ principalDefaultMonths) ∨
  (tpa69InterestArrearMinRupees ≤ interestArrearRupees ∧
   tpa69InterestDefaultMonths ≤ interestDefaultMonths)

/-- **TPA s. 69(2)(a):** notice served with ≥ 3 months' principal default unlocks the power of
sale even when no interest is in arrear. -/
theorem tpa69_principal_limb_unlocks_sale (m : Nat) (hm : 3 ≤ m) :
    tpa69PowerOfSalePrecondition true m 0 0 :=
  Or.inl ⟨rfl, hm⟩

/-- **TPA s. 69(2)(b):** interest arrear of at least Rs. 500 unpaid for ≥ 3 months unlocks the
power of sale even without a principal-payment notice. -/
theorem tpa69_interest_limb_unlocks_sale (arrear m : Nat) (ha : 500 ≤ arrear) (hm : 3 ≤ m) :
    tpa69PowerOfSalePrecondition false 0 arrear m :=
  Or.inr ⟨ha, hm⟩

/-- **TPA s. 69(2) boundary:**
1. Without written notice of principal, interest arrear below Rs. 500 (e.g. Rs. 499) never
   satisfies s. 69(2), however many months it stays unpaid.
2. With notice served, fewer than 3 months' post-service principal default is premature when the
   interest arrear is below Rs. 500 (limb (b) unavailable whatever its duration).
3. With notice served, fewer than 3 months' post-service principal default is also premature when
   the interest has been unpaid for fewer than 3 months after becoming due. -/
theorem tpa69_preconditions_strict (pm arrear im : Nat) :
    (arrear < 500 → ¬ tpa69PowerOfSalePrecondition false pm arrear im) ∧
    (pm < 3 → arrear < 500 → ¬ tpa69PowerOfSalePrecondition true pm arrear im) ∧
    (pm < 3 → im < 3 → ¬ tpa69PowerOfSalePrecondition true pm arrear im) := by
  refine ⟨fun ha h => ?_, fun hpm ha h => ?_, fun hpm him h => ?_⟩
  · cases h with
    | inl h1 => exact z_bool_absurd h1.1 rfl
    | inr h2 => exact z_not_le_of_lt ha h2.1
  · cases h with
    | inl h1 => exact z_not_le_of_lt hpm h1.2
    | inr h2 => exact z_not_le_of_lt ha h2.1
  · cases h with
    | inl h1 => exact z_not_le_of_lt hpm h1.2
    | inr h2 => exact z_not_le_of_lt him h2.2

def tpaS69AText : StatutoryText :=
  { act := "Transfer of Property Act, 1882 (IV of 1882)"
    citation := "Section 69A(6)"
    pdfFile := tpaPdf
    pdfPage := 37
    verbatim := "(6) The receiver shall be entitled to retain out of any money received by him, for his remuneration, and in satisfaction of all costs, charges and expenses incurred by him as receiver, a commission at such rate not exceeding five per cent. on the gross amount of all money received as is specified in his appointment, and, if no rate is so specified, then at the rate of five per cent. on that gross amount, or at such other rate as the Court thinks fit to allow, on application made by him for that purpose." }

/-- s. 69A(6): 5% is (i) the ceiling on the commission rate that may be **specified in the
receiver's appointment**, and (ii) the **default** rate where no rate is specified — in either
case subject to "such other rate as the Court thinks fit to allow, on application made by him
for that purpose". -/
def tpa69AMaxCommissionPct : Nat := 5

/-- s. 69A(6): exact cross-multiplied 5% appointment-rate cap
(`100 * commission ≤ 5 * grossReceipts`). Scope: models only the appointment-rate / default-rate
limb; a different rate allowed by the Court on the receiver's application is outside this
predicate. -/
def tpa69ACommissionWithinCap (commission grossReceipts : Nat) : Prop :=
  100 * commission ≤ tpa69AMaxCommissionPct * grossReceipts

/-- **TPA s. 69A(6):** the 5% appointment-rate cap is algebraically identical to
`20 * commission ≤ grossReceipts` (one-twentieth of gross money received), absent a different
Court-allowed rate. -/
theorem tpa69A_commission_cap_iff_twentieth (commission grossReceipts : Nat) :
    tpa69ACommissionWithinCap commission grossReceipts ↔ 20 * commission ≤ grossReceipts := by
  dsimp only [tpa69ACommissionWithinCap, tpa69AMaxCommissionPct]
  constructor
  · intro h
    have h1 : 5 * (20 * commission) ≤ 5 * grossReceipts := by
      rw [← Statutes.z_mul_assoc]
      exact h
    exact z_le_of_mul_le_mul_left (by decide +kernel) h1
  · intro h
    have h1 : 5 * (20 * commission) ≤ 5 * grossReceipts := z_mul_le_mul_left 5 h
    rw [← Statutes.z_mul_assoc] at h1
    exact h1

def tpaS72Text : StatutoryText :=
  { act := "Transfer of Property Act, 1882 (IV of 1882)"
    citation := "Section 72 (default interest & fire insurance ceiling)"
    pdfFile := tpaPdf
    pdfPage := 39
    verbatim := "and may, in the absence of a contract to the contrary, add such money to the principal money, at the rate of interest payable on the principal, and where no such rate is fixed, at the rate of nine per cent. per annum: | But the amount of such insurance shall not exceed the amount specified in this behalf in the mortgage-deed or (if no such amount is therein specified) two-thirds of the amount that would be required in case of total destruction to reinstate the property insured." }

/-- s. 72 (matching ss. 63 & 63A(2)): 9% per annum default interest rate when no rate is fixed;
the whole addition-to-principal rule applies only "in the absence of a contract to the
contrary". -/
def tpa72DefaultInterestPct : Nat := 9

/-- s. 72: effective interest rate on mortgagee's preservation/insurance expenditure added to the
principal, **absent a contract to the contrary** (a contrary contract displaces this rule). -/
def tpa72EffectiveInterestPct (principalRatePct : Option Nat) : Nat :=
  match principalRatePct with
  | some r => r
  | none => tpa72DefaultInterestPct

/-- s. 72: when the mortgage-deed specifies no insurance sum, insurance may not exceed
two-thirds of the total-destruction reinstatement cost (`3 * insured ≤ 2 * reinstatement`). -/
def tpa72InsuranceWithinDefaultCap (insuredAmount reinstatementCost : Nat) : Prop :=
  3 * insuredAmount ≤ 2 * reinstatementCost

/-- **TPA s. 72:** absent a contract to the contrary, an unfixed rate defaults to 9% per annum,
a fixed rate prevails, and any insurance sum above two-thirds of reinstatement cost breaches the
default cap. -/
theorem tpa72_interest_and_insurance_cap (r insured reinstatement : Nat) :
    tpa72EffectiveInterestPct none = 9 ∧
    tpa72EffectiveInterestPct (some r) = r ∧
    (2 * reinstatement < 3 * insured → ¬ tpa72InsuranceWithinDefaultCap insured reinstatement) :=
  ⟨rfl, rfl, fun hlt hle => z_not_le_of_lt hlt hle⟩

def tpaS106Text : StatutoryText :=
  { act := "Transfer of Property Act, 1882 (IV of 1882)"
    citation := "Section 106"
    pdfFile := tpaPdf
    pdfPage := 46
    verbatim := "106. Duration of certain leases in absence of written contract or local usage.- In the absence of a contract or local law or usage to the contrary, a lease of immoveable property for agricultural or manufacturing purposes shall be deemed to be a lease from year to year, terminable, on the part of either lessor or lessee, by six months' notice expiring with the end of a year of the tenancy; and a lease of immoveable property for any other purpose shall be deemed to be a lease from month to month, terminable, on the part of either lessor or lessee, by fifteen days’ notice expiring with the end of a month of the tenancy. Every notice under this section must be in writing signed by or on behalf of the person giving it, | either be sent by post to the party who is intended to be bound by it or be tendered or delivered personally to such party, or to one of his family or servants at his residence, or (if such tender or delivery is not practicable) affixed to a conspicuous part of the property." }

/-- Purpose of a lease under TPA s. 106. -/
inductive LeasePurpose where
  | agricultural
  | manufacturing
  | other
  deriving DecidableEq, Repr

/-- Implied tenancy period under TPA s. 106. -/
inductive ImpliedTenancy where
  | yearToYear
  | monthToMonth
  deriving DecidableEq, Repr

/-- Notice period required by TPA s. 106. -/
inductive LeaseNoticePeriod where
  | months (n : Nat)
  | days (n : Nat)
  deriving DecidableEq, Repr

/-- s. 106: implied tenancy duration absent contract, local law, or usage to the contrary.
For `.agricultural` leases this is subject to the s. 117 exclusion: Chapter V (including s. 106)
applies to agricultural leases only if, and to the extent that, a Provincial Government
notification so declares, and only once 6 months have expired after its publication (see
`tpa117ChapterVApplies` / `tpa106GuardedNoticePeriod`). -/
def tpa106ImpliedTenancy (p : LeasePurpose) : ImpliedTenancy :=
  match p with
  | .agricultural => .yearToYear
  | .manufacturing => .yearToYear
  | .other => .monthToMonth

/-- s. 106: statutory termination notice period (6 months for agricultural/manufacturing;
15 days for any other purpose). The notice must also (not modelled here) **expire with the end of
a year of the tenancy** (6-month notice) or **with the end of a month of the tenancy** (15-day
notice), be **in writing signed by or on behalf of** the person giving it, and be **served** by
post, by tender or personal delivery to the party (or a family member or servant at his
residence), or, if that is impracticable, by affixing it to a conspicuous part of the property.
The agricultural branch is subject to the s. 117 exclusion (`tpa106GuardedNoticePeriod`). -/
def tpa106NoticePeriod (p : LeasePurpose) : LeaseNoticePeriod :=
  match p with
  | .agricultural => .months 6
  | .manufacturing => .months 6
  | .other => .days 15

/-- **TPA s. 106:** agricultural and manufacturing leases are deemed year-to-year with 6 months'
notice; all other leases are deemed month-to-month with 15 days' notice (for agricultural leases,
only where s. 117 has made Chapter V applicable — see `tpa117_agricultural_lease_guard`). -/
theorem tpa106_purpose_classification :
    tpa106ImpliedTenancy .agricultural = .yearToYear ∧
    tpa106NoticePeriod .agricultural = .months 6 ∧
    tpa106ImpliedTenancy .manufacturing = .yearToYear ∧
    tpa106NoticePeriod .manufacturing = .months 6 ∧
    tpa106ImpliedTenancy .other = .monthToMonth ∧
    tpa106NoticePeriod .other = .days 15 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **TPA s. 106 (notice periods only):** agricultural and manufacturing purposes carry the same
statutory notice period (6 months), which differs from the notice period for any other purpose
(15 days). This theorem says nothing about the implied tenancy term (see
`tpa106_purpose_classification`). -/
theorem tpa106_agri_mfg_agree_and_differ_from_other :
    tpa106NoticePeriod .agricultural = tpa106NoticePeriod .manufacturing ∧
    tpa106NoticePeriod .agricultural ≠ tpa106NoticePeriod .other :=
  ⟨rfl, by decide +kernel⟩

def tpaS107Text : StatutoryText :=
  { act := "Transfer of Property Act, 1882 (IV of 1882)"
    citation := "Section 107"
    pdfFile := tpaPdf
    pdfPage := 46
    verbatim := "107. Leases how made.-A lease of immoveable property from year to year, or for any term exceeding one year, or reserving a yearly rent, can be made only by a registered instrument. All other leases of immoveable property may be made either by a registered instrument or by oral agreement accompanied by delivery of possession. Where a lease of immoveable property is made by a registered instrument, such instrument or, where there are more instruments than one, each such instrument shall be executed by both the lessor and the lessee:" }

/-- Lease term specification for TPA s. 107. -/
inductive LeaseTermSpec where
  | yearToYear
  | fixedYears (years : Nat)
  | fixedMonths (months : Nat)
  | monthToMonth
  deriving DecidableEq, Repr

/-- s. 107: whether a lease MUST be made by a registered instrument (executed by both lessor
and lessee). A fixed term of exactly 1 year (or 12 months) without a yearly rent reservation
does NOT exceed one year. Scope: s. 107 is in Chapter V, so it does not govern agricultural
leases except as notified under s. 117, and (by the last paragraph of s. 1) does not extend to
districts or tracts excluded from the Registration Act. -/
def tpa107RequiresRegistration (term : LeaseTermSpec) (reservesYearlyRent : Bool) : Bool :=
  reservesYearlyRent ||
  match term with
  | .yearToYear => true
  | .fixedYears y => decide (1 < y)
  | .fixedMonths m => decide (12 < m)
  | .monthToMonth => false

/-- **TPA s. 107:** any year-to-year lease, any lease for a term exceeding 1 year (> 1 year or
> 12 months), or any lease reserving a yearly rent requires a registered instrument. -/
theorem tpa107_mandatory_registration_cases (y m : Nat) (yr : Bool) (term : LeaseTermSpec) :
    tpa107RequiresRegistration .yearToYear yr = true ∧
    tpa107RequiresRegistration term true = true ∧
    (1 < y → tpa107RequiresRegistration (.fixedYears y) yr = true) ∧
    (12 < m → tpa107RequiresRegistration (.fixedMonths m) yr = true) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · cases yr <;> rfl
  · intro hy
    dsimp only [tpa107RequiresRegistration]
    rw [decide_eq_true hy]
    cases yr <;> rfl
  · intro hm
    dsimp only [tpa107RequiresRegistration]
    rw [decide_eq_true hm]
    cases yr <;> rfl

/-- **TPA s. 107 exact boundary:** a lease for exactly 1 year (or 12 months) or month-to-month,
not reserving a yearly rent, does NOT require registration and may be made orally with delivery
of possession. -/
theorem tpa107_one_year_or_less_no_yearly_rent_exempt :
    tpa107RequiresRegistration (.fixedYears 1) false = false ∧
    tpa107RequiresRegistration (.fixedMonths 12) false = false ∧
    tpa107RequiresRegistration .monthToMonth false = false ∧
    tpa107RequiresRegistration (.fixedYears 2) false = true ∧
    tpa107RequiresRegistration (.fixedMonths 13) false = true := by
  decide +kernel

def tpaS114Text : StatutoryText :=
  { act := "Transfer of Property Act, 1882 (IV of 1882)"
    citation := "Section 114"
    pdfFile := tpaPdf
    pdfPage := 50
    verbatim := "114. Relief against forfeiture for non-payment of rent.-Where a lease of immoveable property has determined by forfeiture for non-payment of rent, and the lessor sues to eject the lessee, if, at the hearing of the suit, the lessee pays or tenders to the lessor the rent in arrear, together with interest thereon and his full costs of the suit, or gives such security as the Court thinks sufficient for making such payment within fifteen days, the Court may, in lieu of making a decree for ejectment pass an order relieving the lessee against the forfeiture; and thereupon the lessee shall hold the property leased as if the forfeiture had not occurred." }

def tpaS117Text : StatutoryText :=
  { act := "Transfer of Property Act, 1882 (IV of 1882)"
    citation := "Section 117"
    pdfFile := tpaPdf
    pdfPage := 51
    verbatim := "117. Exemption of leases for agricultural purposes.— None of the provisions of this Chapter apply to leases for agricultural purposes, except in so far as the | may, by notification published in the | declare all or any of such provisions to be so applicable | together with, or subject to, those of the local law, if any, for the time being in force. Such notification shall not take effect until the expiry of six months from the date of its publication." }

def tpaS122Text : StatutoryText :=
  { act := "Transfer of Property Act, 1882 (IV of 1882)"
    citation := "Section 122"
    pdfFile := tpaPdf
    pdfPage := 52
    verbatim := "Such acceptance must be made during the lifetime of the donor and while he is still capable of giving. If the donee dies before acceptance, the gift is void." }

def tpaS123Text : StatutoryText :=
  { act := "Transfer of Property Act, 1882 (IV of 1882)"
    citation := "Section 123 (first paragraph)"
    pdfFile := tpaPdf
    pdfPage := 52
    verbatim := "123. Transfer how effected.- For the purpose of making a gift of immoveable property, the transfer must be effected by a registered instrument signed by or on behalf of the donor, and attested by at least two witnesses." }

def tpaS129Text : StatutoryText :=
  { act := "Transfer of Property Act, 1882 (IV of 1882)"
    citation := "Section 129"
    pdfFile := tpaPdf
    pdfPage := 54
    verbatim := "129. Saving of donations mortis casua and Muslim law.—Nothing in this Chapter relates to gifts of moveable property made in contemplation of death, or shall be deemed to affect any rule of | law" }

/-- s. 114: 15-day security payment window; s. 117: 6-month notification waiting period;
s. 123: minimum 2 witnesses on a registered instrument of gift of immoveable property. -/
def tpa114ReliefSecurityDays : Nat := 15
def tpa117AgriNotificationDelayMonths : Nat := 6
def tpa123GiftMinWitnesses : Nat := 2

/-- s. 117 guard: whether Chapter V (ss. 105–117, including ss. 106 and 107) governs a lease of
purpose `p`. Non-agricultural leases: always. Agricultural leases: only if a Provincial
Government notification has declared the relevant provision applicable
(`notifiedApplicable`) AND the notification has taken effect, i.e. the 6 months from its
publication have expired (`monthsSincePublication ≥ 6`). -/
def tpa117ChapterVApplies (p : LeasePurpose) (notifiedApplicable : Bool)
    (monthsSincePublication : Nat) : Bool :=
  match p with
  | .agricultural =>
      notifiedApplicable && decide (tpa117AgriNotificationDelayMonths ≤ monthsSincePublication)
  | .manufacturing => true
  | .other => true

/-- s. 106 notice period guarded by the s. 117 agricultural exclusion: `none` when Chapter V does
not apply to the lease. -/
def tpa106GuardedNoticePeriod (p : LeasePurpose) (notifiedApplicable : Bool)
    (monthsSincePublication : Nat) : Option LeaseNoticePeriod :=
  match tpa117ChapterVApplies p notifiedApplicable monthsSincePublication with
  | true => some (tpa106NoticePeriod p)
  | false => none

/-- **TPA ss. 106 & 117:** absent a notification, s. 106 gives an agricultural lease no statutory
notice period at all; a notification has no effect at month 5 and takes effect once 6 months
have expired; manufacturing and other leases are unaffected by s. 117. -/
theorem tpa117_agricultural_lease_guard (n : Bool) (m : Nat) :
    tpa106GuardedNoticePeriod .agricultural false m = none ∧
    tpa106GuardedNoticePeriod .agricultural true 5 = none ∧
    tpa106GuardedNoticePeriod .agricultural true 6 = some (.months 6) ∧
    tpa106GuardedNoticePeriod .manufacturing n m = some (.months 6) ∧
    tpa106GuardedNoticePeriod .other n m = some (.days 15) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- s. 123: whether a gift of immoveable property of ANY value (no Rs. 100 exemption!) satisfies
the **TPA Chapter VII formality gate** (registered instrument, signed by or for the donor,
attested by at least 2 witnesses). Scope — this is only the transfer-formality requirement:
* s. 122 separately requires acceptance by or on behalf of the donee during the donor's
  lifetime and while he is still capable of giving (the gift is void if the donee dies first);
* s. 129 saves rules of Muslim law, so a Muslim-law gift (hiba) is not subject to this
  Chapter VII formality gate;
* by the last paragraph of s. 1, s. 123 does not extend to districts or tracts excluded from the
  Registration Act. -/
def tpa123ValidImmoveableGift (registered signedByOrForDonor : Bool) (witnesses : Nat) : Prop :=
  registered = true ∧ signedByOrForDonor = true ∧ tpa123GiftMinWitnesses ≤ witnesses

/-- **TPA cross-section contrast (ss. 54, 59, 123 — TPA formality gates only):** for immoveable
property valued at Rs. 50 (below Rs. 100) — for s. 59, principal money secured of Rs. 50 — a sale
or non-simple mortgage may be effected by delivery without registration, whereas a simple
mortgage (s. 59) and a gift of immoveable property (s. 123) STILL require a registered instrument
attested by at least 2 witnesses (subject to the s. 129 Muslim-law saving and the s. 1
Registration-Act exclusion). -/
theorem tpa_immoveable_formalities_below_100_contrast :
    tpa54ValidSaleMode (.tangible 50) .deliveryOfProperty ∧
    tpa59ValidMortgage .otherMortgage 50 .deliveryOfProperty ∧
    ¬ tpa59ValidMortgage .simpleMortgage 50 .deliveryOfProperty ∧
    ¬ tpa123ValidImmoveableGift false true 2 ∧
    tpa123ValidImmoveableGift true true 2 ∧
    tpa114ReliefSecurityDays = 15 ∧
    tpa117AgriNotificationDelayMonths = 6 := by
  refine ⟨by show 50 < 100; decide +kernel, by show 50 < 100; decide +kernel, fun h => h,
          fun h => z_bool_absurd h.1 rfl, ⟨rfl, rfl, Nat.le_refl 2⟩, rfl, rfl⟩

/-! ## Part 2 — Sale of Goods Act, 1930 (Act No. III of 1930) -/

def sogaS37Text : StatutoryText :=
  { act := "Sale of Goods Act, 1930 (III of 1930)"
    citation := "Section 37(1)–(4) (as amended by Act No. XVIII of 1994, s. 3)"
    pdfFile := sogaPdf
    pdfPage := 13
    verbatim := "37. Delivery of wrong quantity.___ (1) Where the seller delivers to the buyer a quantity of goods less than he contracted to sell, the buyer may reject them, but if the buyer accepts the goods so delivered he shall pay for them at the contract rate. (2) Where the seller delivers to the buyer a quantity of goods larger than he contracted to sell, the buyer may accept the goods included in the contract and reject the rest, or, if the goods delivered are such that it is difficult or time consuming to separate the quantity contracted for, he may reject the whole. If the buyer accepts the whole of the goods so delivered, he shall pay for them at the contract rate. (3) Where the seller delivers to the buyer the goods he contracted to sell mixed with goods of a different description not included in the contract, the buyer may accept the goods which are in accordance with the contract and reject the rest, or may reject the whole. (4) The provisions of this section are subject to any usage of trade, special agreement or course of dealing between the parties." }

/-- Delivery facts governed by Sale of Goods Act s. 37, absent any contrary usage of trade,
special agreement or **course of dealing** between the parties (s. 37(4)). -/
structure SogaDelivery where
  contractQty : Nat
  deliveredQty : Nat
  mixedWithDifferentDescription : Bool
  hardOrTimeConsumingToSeparate : Bool
  deriving DecidableEq, Repr

/-- Buyer's statutory response options under s. 37(1)–(3). -/
inductive Soga37Option where
  | rejectWhole
  | acceptDeliveredAtContractRate
  | acceptContractQtyRejectExcess
  | acceptConformingRejectForeign
  deriving DecidableEq, Repr

/-- s. 37(1)–(3): whether `opt` is statutorily available to the buyer on delivery `d`.
Reflects Pakistan's Act XVIII of 1994 amendment to s. 37(2): on excess delivery without mixed
foreign goods, `rejectWhole` is available ONLY if separating the contracted quantity is
difficult or time-consuming. -/
def soga37OptionPermitted (d : SogaDelivery) (opt : Soga37Option) : Prop :=
  if d.mixedWithDifferentDescription = true then
    opt = .acceptConformingRejectForeign ∨ opt = .rejectWhole
  else if d.deliveredQty < d.contractQty then
    opt = .rejectWhole ∨ opt = .acceptDeliveredAtContractRate
  else if d.contractQty < d.deliveredQty then
    opt = .acceptContractQtyRejectExcess ∨
    opt = .acceptDeliveredAtContractRate ∨
    (opt = .rejectWhole ∧ d.hardOrTimeConsumingToSeparate = true)
  else
    opt = .acceptDeliveredAtContractRate

/-- Price payable at the contract unit rate `unitPrice` under buyer's chosen option `opt`.
`conformingQty` is the quantity of goods "in accordance with the contract" within a s. 37(3)
mixed delivery: when the buyer accepts the conforming goods and rejects the rest, only
`conformingQty * unitPrice` is payable (NOT `contractQty * unitPrice`, since the conforming goods
actually delivered may be fewer than the contract quantity). s. 37(3) does not itself state the
rate; pricing the accepted conforming goods at the contract rate is a modelling choice paralleling
s. 37(1)–(2). -/
def soga37PayablePrice (contractQty deliveredQty conformingQty unitPrice : Nat)
    (opt : Soga37Option) : Nat :=
  match opt with
  | .rejectWhole => 0
  | .acceptDeliveredAtContractRate => deliveredQty * unitPrice
  | .acceptContractQtyRejectExcess => contractQty * unitPrice
  | .acceptConformingRejectForeign => conformingQty * unitPrice

/-- **SOGA s. 37(1) (short delivery):** when delivered quantity is strictly less than contracted
(and not mixed with foreign goods), the buyer may reject the whole (paying 0) or accept the
short delivery at the contract rate (strictly less than the full contract price when
`0 < unitPrice`). -/
theorem soga37_short_delivery_options_and_price (d : SogaDelivery) (conformingQty unitPrice : Nat)
    (hmix : d.mixedWithDifferentDescription = false)
    (hshort : d.deliveredQty < d.contractQty) (hp : 0 < unitPrice) :
    soga37OptionPermitted d .rejectWhole ∧
    soga37OptionPermitted d .acceptDeliveredAtContractRate ∧
    soga37PayablePrice d.contractQty d.deliveredQty conformingQty unitPrice .rejectWhole = 0 ∧
    soga37PayablePrice d.contractQty d.deliveredQty conformingQty unitPrice
      .acceptDeliveredAtContractRate < d.contractQty * unitPrice := by
  have hnotmix : ¬ d.mixedWithDifferentDescription = true := fun h => z_bool_absurd h hmix
  refine ⟨?_, ?_, rfl, z_mul_lt_mul_right hshort hp⟩
  · dsimp only [soga37OptionPermitted]
    rw [if_neg hnotmix, if_pos hshort]
    exact Or.inl rfl
  · dsimp only [soga37OptionPermitted]
    rw [if_neg hnotmix, if_pos hshort]
    exact Or.inr rfl

/-- **SOGA s. 37(2) (Pakistan 1994 amendment — easy separation):** on excess delivery where
separating the contracted quantity is NOT difficult or time-consuming, the buyer may accept
the contracted quantity and reject the excess (or accept the whole at contract rate), but
CANNOT reject the whole! -/
theorem soga37_excess_easy_separation_bars_whole_rejection (d : SogaDelivery)
    (hmix : d.mixedWithDifferentDescription = false)
    (hexcess : d.contractQty < d.deliveredQty)
    (heasy : d.hardOrTimeConsumingToSeparate = false) :
    ¬ soga37OptionPermitted d .rejectWhole ∧
    soga37OptionPermitted d .acceptContractQtyRejectExcess ∧
    soga37OptionPermitted d .acceptDeliveredAtContractRate := by
  have hnotmix : ¬ d.mixedWithDifferentDescription = true := fun h => z_bool_absurd h hmix
  have hnotshort : ¬ d.deliveredQty < d.contractQty :=
    fun hs => z_not_le_of_lt (Nat.lt_trans hexcess hs) (Nat.le_refl d.contractQty)
  refine ⟨?_, ?_, ?_⟩
  · intro hperm
    dsimp only [soga37OptionPermitted] at hperm
    rw [if_neg hnotmix, if_neg hnotshort, if_pos hexcess] at hperm
    cases hperm with
    | inl h1 => cases h1
    | inr h2 =>
      cases h2 with
      | inl h3 => cases h3
      | inr h4 => exact z_bool_absurd h4.2 heasy
  · dsimp only [soga37OptionPermitted]
    rw [if_neg hnotmix, if_neg hnotshort, if_pos hexcess]
    exact Or.inl rfl
  · dsimp only [soga37OptionPermitted]
    rw [if_neg hnotmix, if_neg hnotshort, if_pos hexcess]
    exact Or.inr (Or.inl rfl)

/-- **SOGA s. 37(2) (Pakistan 1994 amendment — hard separation):** when separation IS difficult
or time-consuming, whole rejection is restored for excess delivery; and accepting the whole
excess costs strictly more than the contract total when `0 < unitPrice`. -/
theorem soga37_excess_hard_separation_allows_whole_rejection (d : SogaDelivery)
    (conformingQty unitPrice : Nat)
    (hmix : d.mixedWithDifferentDescription = false)
    (hexcess : d.contractQty < d.deliveredQty)
    (hhard : d.hardOrTimeConsumingToSeparate = true) (hp : 0 < unitPrice) :
    soga37OptionPermitted d .rejectWhole ∧
    d.contractQty * unitPrice <
      soga37PayablePrice d.contractQty d.deliveredQty conformingQty unitPrice
        .acceptDeliveredAtContractRate := by
  have hnotmix : ¬ d.mixedWithDifferentDescription = true := fun h => z_bool_absurd h hmix
  have hnotshort : ¬ d.deliveredQty < d.contractQty :=
    fun hs => z_not_le_of_lt (Nat.lt_trans hexcess hs) (Nat.le_refl d.contractQty)
  refine ⟨?_, z_mul_lt_mul_right hexcess hp⟩
  dsimp only [soga37OptionPermitted]
  rw [if_neg hnotmix, if_neg hnotshort, if_pos hexcess]
  exact Or.inr (Or.inr ⟨rfl, hhard⟩)

/-- **SOGA s. 37(3) (mixed different description):** unlike s. 37(2) excess delivery, when
contract goods are mixed with goods of a different description the buyer may unconditionally
reject the whole regardless of how easy separation is; if he instead accepts the conforming goods
and rejects the rest, he pays only for the conforming quantity, which never exceeds the contract
price when no more than the contract quantity conforms. -/
theorem soga37_mixed_goods_unconditional_whole_rejection (d : SogaDelivery)
    (conformingQty unitPrice : Nat)
    (hmix : d.mixedWithDifferentDescription = true) :
    soga37OptionPermitted d .rejectWhole ∧
    soga37OptionPermitted d .acceptConformingRejectForeign ∧
    soga37PayablePrice d.contractQty d.deliveredQty conformingQty unitPrice
      .acceptConformingRejectForeign = conformingQty * unitPrice ∧
    (conformingQty ≤ d.contractQty →
      soga37PayablePrice d.contractQty d.deliveredQty conformingQty unitPrice
        .acceptConformingRejectForeign ≤ d.contractQty * unitPrice) := by
  refine ⟨?_, ?_, rfl, fun hc => z_mul_le_mul_right unitPrice hc⟩
  · dsimp only [soga37OptionPermitted]
    rw [if_pos hmix]
    exact Or.inr rfl
  · dsimp only [soga37OptionPermitted]
    rw [if_pos hmix]
    exact Or.inl rfl

def sogaS47Text : StatutoryText :=
  { act := "Sale of Goods Act, 1930 (III of 1930)"
    citation := "Section 47(1)–(2)"
    pdfFile := sogaPdf
    pdfPage := 15
    verbatim := "47. Seller’s lien.___(1) Subject to the provisions of this Act, the unpaid seller of goods who is in possession of them is entitled to retain possession of them until payment or tender of the price in the following cases, namely :___ (a) where the goods have been sold without any stipulation as to credit ; (b) where the goods have been sold on credit, but the term of credit has expired ; (c) where the buyer becomes insolvent. (2) The seller may exercise his right of lien notwithstanding that he is in possession of the goods as agent or bailee for the buyer." }

def sogaS49Text : StatutoryText :=
  { act := "Sale of Goods Act, 1930 (III of 1930)"
    citation := "Section 49(1)–(2)"
    pdfFile := sogaPdf
    pdfPage := 15
    verbatim := "49. Termination of lien.___(1) The unpaid seller of goods loses his lien thereon- (a) when he delivers the goods to a carrier or other bailee for the purpose of transmission to the buyer without reserving the right of disposal of the goods ; (b) when the buyer or his agent lawfully obtains possession of the goods ; (c) by waiver thereof. (2) The unpaid seller of goods, having a lien thereon, does not lose his lien by reason only that he has obtained a decree for the price of the goods." }

/-- State relevant to unpaid seller's lien under SOGA ss. 47 and 49. -/
structure LienState where
  unpaid : Bool
  sellerInPossession : Bool
  inPossessionAsBuyerBailee : Bool
  soldOnCredit : Bool
  creditTermExpired : Bool
  buyerInsolvent : Bool
  deliveredToCarrierWithoutDisposalReservation : Bool
  buyerLawfullyObtainedPossession : Bool
  waived : Bool
  obtainedDecreeForPrice : Bool
  deriving DecidableEq, Repr

/-- ss. 47 & 49: unpaid seller holds an active statutory lien. Note that `inPossessionAsBuyerBailee`
(s. 47(2)) and `obtainedDecreeForPrice` (s. 49(2)) do NOT defeat the lien. -/
def sogaHasActiveLien (s : LienState) : Bool :=
  s.unpaid &&
  s.sellerInPossession &&
  (!s.soldOnCredit || s.creditTermExpired || s.buyerInsolvent) &&
  !s.deliveredToCarrierWithoutDisposalReservation &&
  !s.buyerLawfullyObtainedPossession &&
  !s.waived

/-- **SOGA s. 47(1):** on an unexpired credit sale to a solvent buyer, an unpaid seller has no
lien; buyer insolvency immediately activates the lien notwithstanding the unexpired credit. -/
theorem soga47_credit_and_insolvency_rules (bailee decree : Bool) :
    sogaHasActiveLien
      { unpaid := true, sellerInPossession := true, inPossessionAsBuyerBailee := bailee
        soldOnCredit := true, creditTermExpired := false, buyerInsolvent := false
        deliveredToCarrierWithoutDisposalReservation := false
        buyerLawfullyObtainedPossession := false, waived := false
        obtainedDecreeForPrice := decree } = false ∧
    sogaHasActiveLien
      { unpaid := true, sellerInPossession := true, inPossessionAsBuyerBailee := bailee
        soldOnCredit := true, creditTermExpired := false, buyerInsolvent := true
        deliveredToCarrierWithoutDisposalReservation := false
        buyerLawfullyObtainedPossession := false, waived := false
        obtainedDecreeForPrice := decree } = true := by
  cases bailee <;> cases decree <;> exact ⟨rfl, rfl⟩

/-- **SOGA ss. 47(2) & 49(2):** neither holding possession as agent/bailee for the buyer nor
obtaining a court decree for the price alters the existence of the unpaid seller's lien. -/
theorem soga47_49_bailee_and_decree_invariant (s : LienState) (b d : Bool) :
    sogaHasActiveLien { s with inPossessionAsBuyerBailee := b, obtainedDecreeForPrice := d } =
    sogaHasActiveLien s := rfl

/-- **SOGA s. 49(1)(a)–(c):** any one of the three statutory termination events extinguishes the
lien immediately. -/
theorem soga49_termination_grounds_extinguish_lien (s : LienState) :
    sogaHasActiveLien { s with deliveredToCarrierWithoutDisposalReservation := true } = false ∧
    sogaHasActiveLien { s with buyerLawfullyObtainedPossession := true } = false ∧
    sogaHasActiveLien { s with waived := true } = false := by
  dsimp only [sogaHasActiveLien]
  refine ⟨?_, ?_, ?_⟩
  · cases s.unpaid <;> cases s.sellerInPossession <;> cases s.soldOnCredit <;>
    cases s.creditTermExpired <;> cases s.buyerInsolvent <;>
    cases s.buyerLawfullyObtainedPossession <;> cases s.waived <;> rfl
  · cases s.unpaid <;> cases s.sellerInPossession <;> cases s.soldOnCredit <;>
    cases s.creditTermExpired <;> cases s.buyerInsolvent <;>
    cases s.deliveredToCarrierWithoutDisposalReservation <;> cases s.waived <;> rfl
  · cases s.unpaid <;> cases s.sellerInPossession <;> cases s.soldOnCredit <;>
    cases s.creditTermExpired <;> cases s.buyerInsolvent <;>
    cases s.deliveredToCarrierWithoutDisposalReservation <;>
    cases s.buyerLawfullyObtainedPossession <;> rfl

def sogaS54p16Text : StatutoryText :=
  { act := "Sale of Goods Act, 1930 (III of 1930)"
    citation := "Section 54(1)–(2) (first part)"
    pdfFile := sogaPdf
    pdfPage := 16
    verbatim := "54. Sale not generally rescinded by lien or stoppage in transit.___ (1) Subject to the provisions of this section, a contract of sale is not rescinded by the mere exercise by an unpaid seller of his right of lien or stoppage in transit. (2) Where the goods are of a perishable nature, or where the unpaid seller who has exercised his right of lien or stoppage in transit gives notice to the buyer of his intention to re-sell, the unpaid seller may, if the buyer does not within a reasonable time pay or tender the price, re-sell the goods" }

def sogaS54p17Text : StatutoryText :=
  { act := "Sale of Goods Act, 1930 (III of 1930)"
    citation := "Section 54(2)–(4) (continued)"
    pdfFile := sogaPdf
    pdfPage := 17
    verbatim := "within a reasonable time and recover from the original buyer damages for any loss occasioned by his breach of contract, but the buyer shall not be entitled to any profit which may occur on the re-sale. If such notice is not given, the unpaid seller shall not be entitled to recover such damages and the buyer shall be entitled to the profit, if any, on the re-sale. (3) Where an unpaid seller who has exercised his right of lien or stoppage in transit re-sells the goods, the buyer acquires a good title thereto as against the original buyer, notwithstanding that no notice of the re-sale has been given to the original buyer. (4) Where the seller expressly reserves a right of re-sale in case the buyer should make default, and, on the buyer making default, re-sells the goods, the original contract of sale is thereby rescinded, but without prejudice to any claim which the seller may have for damages." }

/-- Financial and title outcome of an unpaid seller's resale under SOGA s. 54(2)–(3). -/
structure ResaleOutcome where
  sellerRecoverableLoss : Nat
  buyerEntitledProfit : Nat
  secondBuyerGoodTitle : Bool
  deriving DecidableEq, Repr

/-- s. 54(2) gate: the statutory resale-with-damages limb is engaged only if
(a) the goods are perishable, OR the unpaid seller **has exercised his right of lien or stoppage
in transit** and gave notice of intention to re-sell; (b) the buyer did not pay or tender the price
within a reasonable time (`buyerDefaultedReasonableTime`); and (c) the re-sale was made within a
reasonable time (`resaleWithinReasonableTime`). -/
def soga54DamagesLimbEngaged
    (perishable noticeGiven exercisedLienOrStoppage buyerDefaultedReasonableTime
      resaleWithinReasonableTime : Bool) : Bool :=
  (perishable || (exercisedLienOrStoppage && noticeGiven)) &&
  buyerDefaultedReasonableTime && resaleWithinReasonableTime

/-- s. 54(2)–(3): profit/loss and title allocation on an unpaid seller's re-sale.
* `sellerRecoverableLoss` models only the **price-differential component** of the "damages for
  any loss occasioned by his breach of contract" (`contractPrice - resalePrice`); other heads of
  loss (e.g. resale expenses) are not modelled. It is recoverable only when the s. 54(2) limb is
  engaged (`soga54DamagesLimbEngaged`).
* `buyerEntitledProfit`: when the s. 54(2) limb is engaged the buyer gets no resale profit; when
  notice is not given the statute gives the buyer the profit, if any. Modelling choice: every other
  case in which the s. 54(2) limb is not engaged is treated the same way (no s. 54(2) damages,
  profit to the buyer).
* `secondBuyerGoodTitle` (s. 54(3)): the resale buyer takes good title as against the original
  buyer when the re-selling unpaid seller **had exercised his right of lien or stoppage in
  transit**, whether or not notice of the re-sale was given.
This does NOT model s. 54(4): an express reserved right of re-sale on default, whose exercise
rescinds the original contract without prejudice to the seller's claim for damages. -/
def soga54ResaleOutcome (contractPrice resalePrice : Nat)
    (perishable noticeGiven exercisedLienOrStoppage buyerDefaultedReasonableTime
      resaleWithinReasonableTime : Bool) : ResaleOutcome :=
  match soga54DamagesLimbEngaged perishable noticeGiven exercisedLienOrStoppage
      buyerDefaultedReasonableTime resaleWithinReasonableTime with
  | true =>
    { sellerRecoverableLoss := contractPrice - resalePrice
      buyerEntitledProfit := 0
      secondBuyerGoodTitle := exercisedLienOrStoppage }
  | false =>
    { sellerRecoverableLoss := 0
      buyerEntitledProfit := resalePrice - contractPrice
      secondBuyerGoodTitle := exercisedLienOrStoppage }

/-- **SOGA s. 54(2)–(3):**
1. The resale buyer's good title against the original buyer tracks exactly whether the unpaid
   seller had exercised his lien or stoppage in transit (s. 54(3)), notice or no notice.
2. After lien/stoppage, notice, buyer's default for a reasonable time and a timely resale, the
   seller recovers the price shortfall and the buyer gets no profit; the same holds for perishable
   goods without notice.
3. Without notice (non-perishable goods) the seller recovers nothing and the buyer takes any
   profit, though the resale buyer still gets good title after lien/stoppage.
4. Notice alone, without a prior exercise of lien or stoppage, engages neither s. 54(2) damages
   nor s. 54(3) title.
5. No s. 54(2) price-differential damages are recoverable unless the buyer defaulted for a
   reasonable time and the resale was itself made within a reasonable time. -/
theorem soga54_resale_allocation_and_good_title (contractPrice resalePrice : Nat)
    (perishable noticeGiven lien defaulted timely : Bool) :
    (soga54ResaleOutcome contractPrice resalePrice perishable noticeGiven lien defaulted
      timely).secondBuyerGoodTitle = lien ∧
    soga54ResaleOutcome contractPrice resalePrice false true true true true =
      ⟨contractPrice - resalePrice, 0, true⟩ ∧
    soga54ResaleOutcome contractPrice resalePrice true false lien true true =
      ⟨contractPrice - resalePrice, 0, lien⟩ ∧
    soga54ResaleOutcome contractPrice resalePrice false false true true true =
      ⟨0, resalePrice - contractPrice, true⟩ ∧
    soga54ResaleOutcome contractPrice resalePrice false true false true true =
      ⟨0, resalePrice - contractPrice, false⟩ ∧
    (soga54ResaleOutcome contractPrice resalePrice perishable noticeGiven lien false
      timely).sellerRecoverableLoss = 0 ∧
    (soga54ResaleOutcome contractPrice resalePrice perishable noticeGiven lien defaulted
      false).sellerRecoverableLoss = 0 := by
  refine ⟨?_, rfl, ?_, rfl, rfl, ?_, ?_⟩
  · cases perishable <;> cases noticeGiven <;> cases lien <;> cases defaulted <;>
      cases timely <;> rfl
  · cases lien <;> rfl
  · cases perishable <;> cases noticeGiven <;> cases lien <;> cases timely <;> rfl
  · cases perishable <;> cases noticeGiven <;> cases lien <;> cases defaulted <;> rfl

def sogaS64p18Text : StatutoryText :=
  { act := "Sale of Goods Act, 1930 (III of 1930)"
    citation := "Section 64(1)–(5)"
    pdfFile := sogaPdf
    pdfPage := 18
    verbatim := "64. Auction sale.___ In the case of a sale by auction.___ (1) where goods are put up for sale in lots, each lot is prima facie deemed to be the subject of a separate contract of sale ; (2) the sale is complete when the auctioneer announces its completion by the fall of the hammer or in other customary manner ; and, until such announcement is made, any bidder may retract his bid ; (3) a right to bid may be reserved expressly by or on behalf of the seller and, where such right is expressly so reserved, but not otherwise, the seller or any one person on his behalf may, subject to the provisions hereinafter contained, bid at the auction ; (4) where the sale is not notified to be subject to a right to bid on behalf of the seller, it shall not be lawful for the seller to bid himself or to employ and person to bid at such sale, or for the auctioneer knowingly to take any bid from the seller or any such person ; and any sale contravening this rule may be treated as fraudulent by the buyer ; (5) the sale may be notified to be subject to a reserved or upset price ;" }

def sogaS64p19Text : StatutoryText :=
  { act := "Sale of Goods Act, 1930 (III of 1930)"
    citation := "Section 64(6)"
    pdfFile := sogaPdf
    pdfPage := 19
    verbatim := "(6) if the seller makes use of pretended bidding to raise the price, the sale is voidable at the option of the buyer." }

/-- s. 64(2): a bidder may retract before the fall of the hammer / completion announcement. -/
def soga64CanRetractBid (completionAnnounced : Bool) : Bool := !completionAnnounced

/-- s. 64(3), (4), (6): seller-side bidding is lawful iff there is no pretended bidding and
either zero seller-side bidders bid, or a right to bid was **expressly reserved** (s. 64(3)) and
the sale was **notified to be subject to** that right (s. 64(4)), with at most 1 person bidding on
the seller's behalf. Consequences outside this predicate: a sale contravening s. 64(4) "may be
treated as fraudulent by the buyer"; and if the seller makes use of pretended bidding to raise the
price, the sale is **voidable at the option of the buyer** (s. 64(6)) — not void. -/
def soga64SellerBiddingLawful (rightToBidReserved saleNotifiedSubjectToRight : Bool)
    (sellerSideBidders : Nat) (pretendedBidding : Bool) : Prop :=
  pretendedBidding = false ∧
  (sellerSideBidders = 0 ∨
    (rightToBidReserved = true ∧ saleNotifiedSubjectToRight = true ∧ sellerSideBidders ≤ 1))

/-- **SOGA s. 64(2)–(4), (6):** bid retraction is closed once completion is announced; an
unreserved seller bid, a reserved right not notified as a condition of the sale, two simultaneous
bidders for the seller, or any pretended bidding (which makes the sale voidable at the buyer's
option) falls outside lawful s. 64 seller bidding. -/
theorem soga64_auction_rules (bidders : Nat) (notified : Bool) :
    soga64CanRetractBid false = true ∧
    soga64CanRetractBid true = false ∧
    ¬ soga64SellerBiddingLawful false notified 1 false ∧
    ¬ soga64SellerBiddingLawful true false 1 false ∧
    ¬ soga64SellerBiddingLawful true true 2 false ∧
    ¬ soga64SellerBiddingLawful true notified bidders true ∧
    soga64SellerBiddingLawful true true 1 false := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ⟨rfl, Or.inr ⟨rfl, rfl, Nat.le_refl 1⟩⟩⟩
  · intro h
    cases h.2 with
    | inl h0 => cases h0
    | inr hr => exact z_bool_absurd hr.1 rfl
  · intro h
    cases h.2 with
    | inl h0 => cases h0
    | inr hr => exact z_bool_absurd hr.2.1 rfl
  · intro h
    cases h.2 with
    | inl h0 => cases h0
    | inr hr => exact z_not_le_of_lt (by decide +kernel : 1 < 2) hr.2.2
  · intro h
    exact z_bool_absurd rfl h.1

def sogaS64AText : StatutoryText :=
  { act := "Sale of Goods Act, 1930 (III of 1930)"
    citation := "Section 64A"
    pdfFile := sogaPdf
    pdfPage := 19
    verbatim := "64A. In contracts of sale amount of increased or decreased duty or tax to be added or deducted.___ In the event of any duty of customs or excise or tax on any goods being imposed, increased, decreased or remitted after the making of any contract for the sale of such goods without stipulation as to the payment of duty or tax where the duty or tax was not chargeable at the time of the making of the contract, or for the sale of such goods duty-paid or tax-paid where duty or tax was chargeable at that time,___ (a) if such imposition or increase so takes effect that the duty or tax or increased duty or tax, as the case may be, or any part thereof, is paid, the seller may add so much to the contract price as will be equivalent to the amount paid in respect of such duty or tax or increase of duty or tax, and he shall be entitled to be paid and to sue for and recover such addition, and (b) if such decrease or remission so takes effect that the decreased duty or tax only or no duty or tax, as the case may be, is paid, the buyer may deduct so much from the contract price as will be equivalent to the decrease of duty or tax or remitted duty or tax, and he shall not be liable to pay, or be sued for or in respect of, such deduction." }

/-- s. 64A statutory eligibility: the section applies only to (i) a contract for the sale of
goods **without stipulation as to the payment of duty or tax** where the duty or tax was **not
chargeable** when the contract was made, or (ii) a contract for the sale of goods **duty-paid or
tax-paid** where the duty or tax **was chargeable** at that time. -/
def soga64AEligible (dutyChargeableAtContract contractSilentOnDuty contractDutyOrTaxPaid : Bool) :
    Bool :=
  (!dutyChargeableAtContract && contractSilentOnDuty) ||
  (dutyChargeableAtContract && contractDutyOrTaxPaid)

/-- Direction of post-contract duty/tax change under SOGA s. 64A. `deltaPaid` is the duty/tax (or
increase) **actually paid**; `deltaSaved` the decrease/remission that actually takes effect in
the amount paid. -/
inductive TaxChange where
  | imposedOrIncreased (deltaPaid : Nat)
  | decreasedOrRemitted (deltaSaved : Nat)
  deriving DecidableEq, Repr

/-- s. 64A: adjusted contract price after a post-contract customs/excise/sales-tax change, for an
eligible contract (`soga64AEligible`) and assuming the party entitled exercises the option:
clause (a) — the **seller may** add the amount actually paid; clause (b) — the **buyer may**
deduct the decrease or remission. -/
def soga64AAdjustedPrice (contractPrice : Nat) (chg : TaxChange) : Nat :=
  match chg with
  | .imposedOrIncreased d => contractPrice + d
  | .decreasedOrRemitted d => contractPrice - d

/-- **SOGA s. 64A eligibility:** a silent contract qualifies only if the duty/tax was not
chargeable at the contract date; a duty-paid/tax-paid contract qualifies only if it was
chargeable; a silent contract made when the duty was already chargeable does not qualify. -/
theorem soga64A_eligibility_classes (p : Bool) :
    soga64AEligible false true p = true ∧
    soga64AEligible true p true = true ∧
    soga64AEligible true true false = false ∧
    soga64AEligible false false p = false := by
  cases p <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **SOGA s. 64A (eligible contract, option exercised):** an imposition/increase adds the exact
amount paid, a decrease/remission deducts the exact amount reduced, and an equal subsequent
remission restores the original price. -/
theorem soga64A_exact_adjustment_and_roundtrip (price delta : Nat) :
    soga64AAdjustedPrice (soga64AAdjustedPrice price (.imposedOrIncreased delta))
      (.decreasedOrRemitted delta) = price ∧
    (delta ≤ price →
      soga64AAdjustedPrice (soga64AAdjustedPrice price (.decreasedOrRemitted delta))
        (.imposedOrIncreased delta) = price) :=
  ⟨z_add_sub_cancel price delta, fun hle => Statutes.z_sub_add_cancel hle⟩

/-! ## Part 3 — Cantonments Rent Restriction Act, 1963 (Act No. XI of 1963) -/

def crraS7Text : StatutoryText :=
  { act := "Cantonments Rent Restriction Act, 1963 (XI of 1963)"
    citation := "Section 7(4)–(6) (as substituted by Ordinance IX of 1985, s. 4)"
    pdfFile := crraPdf
    pdfPage := 6
    verbatim := "(4) If the fair rent fixed under sub-section (2) exceeds the rent being paid by the tenant on the date of the filing of the application under this section, the maximum increase of rent payable by the tenant shall not be more than twenty-five percent of the rent already being paid by him. (5) When the fair rent of a building has been fixed under this section, or where the rent of any building has been determined by an agreement between the landlord and the tenant, no further increase in such fair rent shall, during the continuance of tenancy be permissible within a period of three years from the date fixed by the Controller under sub-section (3) or from the date of the agreement, as the case may be, except in cases where some addition, improvement or alteration has been carried out at the landlord’s expense and at the request of the tenant. (6) The fair rent as increased on grounds of some addition, improvement or alteration made permissible under this section shall not exceed the fair rent payable under this Ordinance for a similar building in the same locality with such addition, improvement or alteration and it shall not be chargeable until such addition, improvement or alteration has been completed." }

/-- s. 7(4)–(5): 25% maximum fair-rent increase and 3-year freeze on further increases. -/
def crra7MaxFairRentIncreasePct : Nat := 25
def crra7FurtherIncreaseFreezeYears : Nat := 3

/-- s. 7(4): exact rational 25% cap on fair rent (`newRent ≤ 1.25 * existingRent`, i.e.,
`4 * newRent ≤ 5 * existingRent`). -/
def crra7WithinFairRentCap (existingRent newRent : Nat) : Prop :=
  4 * newRent ≤ 5 * existingRent

/-- s. 7(5) **timing-gate projection only**: whether the s. 7(5) three-year bar on a further
increase of fixed/agreed rent during the tenancy is lifted — either 3 years have run from the
date fixed under s. 7(3) or from the date of the agreement, or an addition, improvement or
alteration has been carried out at the landlord's expense and at the tenant's request.
Passing this gate does NOT by itself permit an increase:
* s. 8(1): once fixed under s. 7, fair rent may not be increased, with or without the tenant's
  consent, unless a landlord-funded addition/improvement/alteration (other than ordinary or usual
  repair, at the occupying tenant's written request) has been **made**, or a new tax has been
  imposed or an existing tax increased (and s. 8(2) proviso caps the increase);
* s. 7(6): rent increased on improvement grounds may not exceed the fair rent of a comparable
  similar building in the same locality with the same improvement, and is not chargeable until
  the improvement has been completed. -/
def crra7FurtherIncreasePermitted (yearsElapsed : Nat)
    (landlordFundedImprovementAtTenantRequest : Bool) : Prop :=
  crra7FurtherIncreaseFreezeYears ≤ yearsElapsed ∨ landlordFundedImprovementAtTenantRequest = true

/-- **CRRA s. 7(4):** the reduced-fraction cap `4 * newRent ≤ 5 * existingRent` is algebraically
equivalent to the printed percentage cap `100 * newRent ≤ 125 * existingRent`. -/
theorem crra7_25pct_cap_equiv (existingRent newRent : Nat) :
    crra7WithinFairRentCap existingRent newRent ↔ 100 * newRent ≤ 125 * existingRent := by
  dsimp only [crra7WithinFairRentCap]
  constructor
  · intro h
    have h1 : 25 * (4 * newRent) ≤ 25 * (5 * existingRent) := z_mul_le_mul_left 25 h
    rw [← Statutes.z_mul_assoc, ← Statutes.z_mul_assoc] at h1
    exact h1
  · intro h
    have h1 : 25 * (4 * newRent) ≤ 25 * (5 * existingRent) := by
      rw [← Statutes.z_mul_assoc, ← Statutes.z_mul_assoc]
      exact h
    exact z_le_of_mul_le_mul_left (by decide +kernel) h1

/-- **CRRA s. 7(5) (timing gate):** absent a landlord-funded addition/improvement/alteration at
the tenant's request, the s. 7(5) bar on further increase holds within 3 years
(`yearsElapsed < 3`); it lifts at 3 years or upon such an improvement (subject still to s. 8(1)
and s. 7(6)). -/
theorem crra7_three_year_freeze (yearsElapsed : Nat) :
    (yearsElapsed < 3 → ¬ crra7FurtherIncreasePermitted yearsElapsed false) ∧
    (3 ≤ yearsElapsed → crra7FurtherIncreasePermitted yearsElapsed false) ∧
    crra7FurtherIncreasePermitted yearsElapsed true := by
  refine ⟨fun hlt hp => ?_, fun hge => Or.inl hge, Or.inr rfl⟩
  cases hp with
  | inl h3 => exact z_not_le_of_lt hlt h3
  | inr hi => exact z_bool_absurd hi rfl

def crraS8p6Text : StatutoryText :=
  { act := "Cantonments Rent Restriction Act, 1963 (XI of 1963)"
    citation := "Section 8(1)–(2)"
    pdfFile := crraPdf
    pdfPage := 6
    verbatim := "8. Increase of fair rent in certain cases. __ (l) Where the fair rent of the building has once been fixed under section 7, it shall not be increased with or without the consent of the tenant unless some addition, improvement or alteration otherwise than by way of ordinary or usual repair has been made in the building at the landlord’s expense and, if the building be in the occupation of a tenant, at the tenant’s request in writing, or unless a new tax has been imposed or an existing tax has been increased. (2) Every dispute between a landlord and his tenant relating to the increase of rent under sub-section (1) shall be decided by the Controller:" }

def crraS8p7Text : StatutoryText :=
  { act := "Cantonments Rent Restriction Act, 1963 (XI of 1963)"
    citation := "Section 8(2), proviso"
    pdfFile := crraPdf
    pdfPage := 7
    verbatim := "Provided that the Controller shall in no case allow any increase beyond seven and a half per centum of the cost of the addition, improvement or alteration made in the building or, beyond the amount of the additional tax payable by the landlord, as the case may be." }

/-- s. 8(2) proviso: exact 7.5% (`75 / 1000 = 3 / 40`) cap on improvement-based rent increase. -/
def crra8ImprovementIncreaseWithinCap (increase improvementCost : Nat) : Prop :=
  40 * increase ≤ 3 * improvementCost

/-- s. 8(2) proviso: tax-based increase may not exceed the additional tax payable by the landlord. -/
def crra8TaxIncreaseWithinCap (increase additionalTax : Nat) : Prop :=
  increase ≤ additionalTax

/-- **CRRA s. 8(2) proviso:** `40 * increase ≤ 3 * cost` is algebraically equivalent to
`1000 * increase ≤ 75 * cost` ("seven and a half per centum of the cost of the addition,
improvement or alteration"). -/
theorem crra8_7_5_pct_cap_equiv (increase cost : Nat) :
    crra8ImprovementIncreaseWithinCap increase cost ↔ 1000 * increase ≤ 75 * cost := by
  dsimp only [crra8ImprovementIncreaseWithinCap]
  constructor
  · intro h
    have h1 : 25 * (40 * increase) ≤ 25 * (3 * cost) := z_mul_le_mul_left 25 h
    rw [← Statutes.z_mul_assoc, ← Statutes.z_mul_assoc] at h1
    exact h1
  · intro h
    have h1 : 25 * (40 * increase) ≤ 25 * (3 * cost) := by
      rw [← Statutes.z_mul_assoc, ← Statutes.z_mul_assoc]
      exact h
    exact z_le_of_mul_le_mul_left (by decide +kernel) h1

def crraS9Text : StatutoryText :=
  { act := "Cantonments Rent Restriction Act, 1963 (XI of 1963)"
    citation := "Section 9, proviso"
    pdfFile := crraPdf
    pdfPage := 7
    verbatim := "Provided that nothing in this section shall affect any stipulation for or payment of advance rent for not exceeding three months." }

def crraS11Text : StatutoryText :=
  { act := "Cantonments Rent Restriction Act, 1963 (XI of 1963)"
    citation := "Section 11"
    pdfFile := crraPdf
    pdfPage := 7
    verbatim := "11. Moneys which should not have been paid may be recovered.-Where, after the commencement of this Act, any sum not payable by a tenant under this Act has been paid by him, it may at any time within four months of the date of such payment be recovered by the tenant and may, without prejudice to any other mode of recovery be deducted by the tenant from the rent payable by him to the landlord." }

def crraS15p7Text : StatutoryText :=
  { act := "Cantonments Rent Restriction Act, 1963 (XI of 1963)"
    citation := "Section 15"
    pdfFile := crraPdf
    pdfPage := 7
    verbatim := "15. Failure by landlord to make necessary repairs.— If a landlord fails to keep a building in a state of reasonable repairs, or to make such repairs thereto, not being structural alterations, as may from time to time be necessary, it shall be competent for the Controller to direct, an application by the tenant, and after such inquiry as the Controller may think necessary that such repairs may be made by the tenant, and the cost thereof deducted from the rent payable by him:" }

def crraS15Text : StatutoryText :=
  { act := "Cantonments Rent Restriction Act, 1963 (XI of 1963)"
    citation := "Section 15, first and second provisos"
    pdfFile := crraPdf
    pdfPage := 8
    verbatim := "Provided that nothing in this section shall enable the tenant to spend on repairs any amount exceeding three month’s rent unless the Controller after making necessary inquiry is satisfied that such repairs are essential to render the building fit for occupation: Provided further that where under the terms of the agreement of tenancy, a tenant is authorised to make repairs at the expense of the landlord no application under this section shall be necessary." }

def crraS16Text : StatutoryText :=
  { act := "Cantonments Rent Restriction Act, 1963 (XI of 1963)"
    citation := "Section 16(2)"
    pdfFile := crraPdf
    pdfPage := 8
    verbatim := "(2) Where a tenant make any repairs in pursuance of a direction given under sub-section (1) he shall within three months of the completion of repairs submit to the local authority an account of the cost incurred by him, on such repairs and the local authority shall, after due verification, certify such costs, whereupon the tenant shall become entitled to deduct the amount of certified cost from the rent payable by him." }

/-- CRRA ss. 9, 11, 15, 16(2) exact month-based caps and clocks. -/
def crra9MaxAdvanceRentMonths : Nat := 3
def crra11ExcessRecoveryMonths : Nat := 4
def crra15StandardRepairCapMonthsRent : Nat := 3
def crra16LocalAuthRepairAccountMonths : Nat := 3

/-- s. 15 first proviso — **cost-cap check only**, given that the tenant's repairs are
statutorily authorised (by a Controller direction on the tenant's application under s. 15, or,
under the second proviso, by the terms of the tenancy agreement, in which case no application is
necessary): the tenant may not spend more than 3 months' rent on repairs unless the Controller,
after inquiry, is satisfied the repairs are essential to render the building fit for occupation.
Whether repairs are authorised at all (non-structural repairs the landlord failed to make) is not
modelled. -/
def crra15RepairSpendPermitted (spend monthlyRent : Nat) (controllerFindsEssentialForFitness : Bool) :
    Prop :=
  spend ≤ crra15StandardRepairCapMonthsRent * monthlyRent ∨
  controllerFindsEssentialForFitness = true

/-- **CRRA ss. 9, 11, 15, 16(2):** exact advance-rent cap (3 months), excess recovery clock
(4 months), repair-spend cost cap for authorised repairs (3 × monthly rent absent a
fitness-essential finding), and local-authority repair accounting window (3 months). -/
theorem crra_advance_recovery_and_repair_caps (spend monthlyRent : Nat) :
    crra9MaxAdvanceRentMonths = 3 ∧
    crra11ExcessRecoveryMonths = 4 ∧
    crra16LocalAuthRepairAccountMonths = 3 ∧
    (3 * monthlyRent < spend → ¬ crra15RepairSpendPermitted spend monthlyRent false) ∧
    crra15RepairSpendPermitted spend monthlyRent true := by
  refine ⟨rfl, rfl, rfl, fun hlt hp => ?_, Or.inr rfl⟩
  cases hp with
  | inl hle => exact z_not_le_of_lt hlt hle
  | inr hf => exact z_bool_absurd hf rfl

def crraS17DefaultText : StatutoryText :=
  { act := "Cantonments Rent Restriction Act, 1963 (XI of 1963)"
    citation := "Section 17(2)(i)"
    pdfFile := crraPdf
    pdfPage := 8
    verbatim := "(i) the tenant has not paid or tendered the rent to the landlord within fifteen days of the expiry of the time fixed in the agreement of tenancy for payment of rent, or in the absence of such agreement, within sixty days following the period for which the rent is due; or" }

def crraS17OccAndExtText : StatutoryText :=
  { act := "Cantonments Rent Restriction Act, 1963 (XI of 1963)"
    citation := "Section 17(2)(v), proviso and Explanation"
    pdfFile := crraPdf
    pdfPage := 9
    verbatim := "(v) where the building is situated in a place other than a hill station, the tenant has ceased to occupy the building for a continuous period of four months without reasonable cause; or | Provided that the Controller may give the tenant a reasonable time for putting the landlord in possession of the building and may extend such time so as not to exceed three months in the aggregate. | Explanation.__ For the purpose of clause (i) the rent remitted by money order to the landlord or in case the landlord refuses to accept the rent deposited in the office of the Controller having jurisdiction in the area where the building is situate, shall be deemed to have been duly tendered." }

def crraS17PostEvictText : StatutoryText :=
  { act := "Cantonments Rent Restriction Act, 1963 (XI of 1963)"
    citation := "Section 17(6)–(8)"
    pdfFile := crraPdf
    pdfPage := 10
    verbatim := "(6) Where the landlord who has obtained possession of a building in pursuance of an order made under sub-section (5) does not himself or where possession of the building has been obtained for any member of his family, such member does not occupy the building within one month of the date of obtaining its possession, the tenant who had been evicted may apply to the Controller for an order directing that the possession of such building be restored to him and the Controller may thereon make an order accordingly. | (7) Where a landlord has obtained possession of a building in pursuance of an order under clause (vi) of sub-section (2) and does not have the building demolished within four months of the date of taking its possession, or does not construct the new building within a period of two years following the expiry of the said period of four months, he shall, unless he satisfies the Controller that he was prevented from having the building demolished or constructing the building within the said time by reasons beyond his control, be punished with imprisonment for a term which may extend to six months or with fine or with both. | (8) On the first hearing of proceeding under this section or as soon thereafter as may be put before the issues are framed, the Controller shall direct the tenant to deposit in his office before a specified date all the rent due from him, and also to deposit regularly till the final decision of the case, before the 5th day of each month, the monthly rent which subsequently becomes due, and if there be any dispute as to the amount of rent due, the Controller shall determine such amount approximately." }

def crraS17DepositPenaltyText : StatutoryText :=
  { act := "Cantonments Rent Restriction Act, 1963 (XI of 1963)"
    citation := "Section 17(9)–(10)"
    pdfFile := crraPdf
    pdfPage := 11
    verbatim := "(9) If the tenant fails to deposit the amount of rent before the specified date or, as the case may be, before the 5th day of the month, his application, if he is a petitioner, shall be dismissed, or his defence, if he is a respondent, shall be struck off, and the landlord shall be put in possession of the building without any further proceedings. (10) Where the Controller is satisfied that any application made by a landlord for the eviction of a tenant is frivolous or vexatious, the Controller may direct that compensation not exceeding one hundred rupees be paid by such landlord to the tenant." }

/-- s. 17(2)(i): statutory rent-default grace period — 15 days where an agreement fixes the
payment date, or 60 days in the absence of such agreement. -/
def crra17DefaultGraceDays (hasAgreedPaymentDate : Bool) : Nat :=
  if hasAgreedPaymentDate then 15 else 60

/-- s. 17(2)(i) — **unpaid-time threshold only**: tenant is in statutory default if
`daysElapsedAfterDue` strictly exceeds the applicable grace period without payment or tender.
`daysElapsedAfterDue` counts, with an agreement, from the expiry of the time fixed in the tenancy
agreement for payment and, without one, from the end of the period for which the rent is due
("within sixty days following the period for which the rent is due"). The predicate assumes
the rent has been neither paid nor tendered: a timely payment or tender — including rent remitted
by money order, or, where the landlord refuses it, deposited with the Controller (Explanation to
s. 17(2)) — defeats the default. -/
def crra17InRentDefault (hasAgreedPaymentDate : Bool) (daysElapsedAfterDue : Nat) : Bool :=
  decide (crra17DefaultGraceDays hasAgreedPaymentDate < daysElapsedAfterDue)

/-- s. 17(8)–(9): pending-proceedings monthly rent deposit is timely iff made strictly before
the 5th day of the month (`1 ≤ dayOfMonth ∧ dayOfMonth < 5`). -/
def crra17MonthlyDepositTimely (dayOfMonth : Nat) : Bool :=
  decide (1 ≤ dayOfMonth) && decide (dayOfMonth < 5)

/-- Additional s. 17 statutory clocks and ceilings. s. 17(7): the landlord who obtained
possession under s. 17(2)(vi) must have the building demolished within **4 months of taking
possession**, and construct the new building within **2 years following the expiry of that
4-month period** — so the reconstruction deadline runs from possession (`4 + 24 = 28` months),
NOT from the date of actual demolition. -/
def crra17NonOccupationMonths : Nat := 4
def crra17MaxVacateExtensionMonths : Nat := 3
def crra17LandlordSelfOccupyMonths : Nat := 1
def crra17DemolitionMonths : Nat := 4
def crra17ReconstructionYearsAfterDemolitionPeriod : Nat := 2
def crra17ReconstructionDeadlineMonthsFromPossession : Nat :=
  crra17DemolitionMonths + 12 * crra17ReconstructionYearsAfterDemolitionPeriod
def crra17DemolitionBreachMaxJailMonths : Nat := 6
def crra17FrivolousAppMaxCompRupees : Nat := 100

/-- s. 17(7): whether a landlord who took possession for demolition and reconstruction is in
punishable breach `monthsSincePossession` months after taking possession. `demolished` /
`newBuildingConstructed` record whether demolition / construction has happened by then.
Breach: not demolished after month 4, or new building not constructed after month 28 (the 2 years
run from the expiry of the 4-month period, however early the demolition actually took place).
Proviso: no breach if the landlord satisfies the Controller that he was prevented by reasons beyond
his control (`preventedByReasonsBeyondControl`). Penalty: imprisonment up to 6 months, or fine, or
both. -/
def crra17DemolitionReconstructionBreach (monthsSincePossession : Nat)
    (demolished newBuildingConstructed preventedByReasonsBeyondControl : Bool) : Bool :=
  !preventedByReasonsBeyondControl &&
  ((!demolished && decide (crra17DemolitionMonths < monthsSincePossession)) ||
   (!newBuildingConstructed &&
    decide (crra17ReconstructionDeadlineMonthsFromPossession < monthsSincePossession)))

/-- **CRRA s. 17(7) clock:** the reconstruction deadline is 28 months from taking possession
(4-month demolition period + 2 years following its expiry). A landlord who demolished (even
early) but has not rebuilt is not in breach at month 28 and is in breach at month 29; a landlord
who has not demolished is in breach from month 5; and the proviso for reasons beyond the
landlord's control excuses every breach. -/
theorem crra17_7_reconstruction_clock_runs_from_possession (dem con : Bool) :
    crra17ReconstructionDeadlineMonthsFromPossession = 28 ∧
    crra17DemolitionReconstructionBreach 28 true false false = false ∧
    crra17DemolitionReconstructionBreach 29 true false false = true ∧
    crra17DemolitionReconstructionBreach 4 false false false = false ∧
    crra17DemolitionReconstructionBreach 5 false false false = true ∧
    crra17DemolitionReconstructionBreach 29 true true false = false ∧
    (∀ m, crra17DemolitionReconstructionBreach m dem con true = false) ∧
    crra17DemolitionBreachMaxJailMonths = 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩

/-- **CRRA s. 17(2)(i) exact default boundaries (unpaid-time threshold):** with an agreed date,
day 15 is still within grace and day 16 is default; without an agreement, day 60 is within grace
and day 61 is default; the no-agreement grace period is exactly 4× the agreed grace period
(`60 = 4 * 15`). -/
theorem crra17_default_grace_boundaries :
    crra17DefaultGraceDays true = 15 ∧
    crra17DefaultGraceDays false = 60 ∧
    crra17DefaultGraceDays false = 4 * crra17DefaultGraceDays true ∧
    crra17InRentDefault true 15 = false ∧
    crra17InRentDefault true 16 = true ∧
    crra17InRentDefault false 60 = false ∧
    crra17InRentDefault false 61 = true := by
  decide +kernel

/-- **CRRA s. 17(8)–(9) ("before the 5th day of each month"):** day 4 is timely; day 5 triggers
mandatory dismissal of the tenant's application or striking off of the tenant's defence. -/
theorem crra17_monthly_deposit_before_5th :
    crra17MonthlyDepositTimely 4 = true ∧
    crra17MonthlyDepositTimely 5 = false ∧
    (∀ d, 5 ≤ d → crra17MonthlyDepositTimely d = false) := by
  refine ⟨rfl, rfl, fun d hd => ?_⟩
  dsimp only [crra17MonthlyDepositTimely]
  have hnotlt : ¬ d < 5 := Nat.not_lt_of_ge hd
  rw [decide_eq_false hnotlt]
  cases decide (1 ≤ d) <;> rfl

def crraS17AText : StatutoryText :=
  { act := "Cantonments Rent Restriction Act, 1963 (XI of 1963)"
    citation := "Section 17A(1) and first proviso (inserted by Ordinance IX of 1985, s. 5)"
    pdfFile := crraPdf
    pdfPage := 11
    verbatim := "17A. Eviction of tenants where the landlord is a salaried employee, widow or minor orphan.__ (l) Notwithstanding anything contained in this Act or any other law for time being in force,- (a) in a case where the landlord has died; or (b) in a case where the landlord is a salaried employee and has retired or is due to retire within a period of six months, a notice in writing may be given by such landlord or the widow or minor child of the deceased landlord, as the case may be, to the tenant of a residential building informing him that he or she needs the building for personal use and requiring him to deliver vacant possession of the building within a period of two months from the date of receipt of the notice: Provided that no application under this section shall be maintainable if it is made after six months from the date of the death of the landlord or, in the case of the retirement of a salaried person, before six months from, or after six months of, the date of his retirement:" }

def crraS17AReletText : StatutoryText :=
  { act := "Cantonments Rent Restriction Act, 1963 (XI of 1963)"
    citation := "Section 17A(6)–(7) and proviso"
    pdfFile := crraPdf
    pdfPage := 12
    verbatim := "(6) On an application made to him under sub-section (5), the Controller shall issue a notice to the tenant and, on being satisfied with the bona fides of the request of the landlord or the widow or minor child of the deceased landlord, shall order the summary ejectment of the tenant. (7) A landlord or a widow or child of a deceased landlord referred to in sub-section (1) or sub-section (2) who, within one year of his or her having obtained possession of a building as provided for in sub-section (6), relets the building to any person other than the previous tenant shall be punishable with fine which may extend to five thousand rupees: Provided that, if the amount of the annual rent for which the building is so relet exceeds five thousand rupees, the amount of fine shall be equal to the amount of annual rent." }

/-- s. 17A clocks and anti-reletting penalty parameters. -/
def crra17AVacateNoticeMonths : Nat := 2
def crra17AFilingWindowMonths : Nat := 6
def crra17AReletBanYears : Nat := 1
def crra17AReletBaseFineCapRupees : Nat := 5000

/-- s. 17A(7) & proviso: lawful fine predicate when a landlord (or the widow or child of a
deceased landlord) who obtained possession **as provided for in s. 17A(6)** — i.e. by the
Controller's summary-ejectment order — relets the building within 1 year of obtaining possession
to a person other than the previous tenant, at `annualRent`. Possession obtained by any other
route is outside s. 17A(7). If `annualRent ≤ 5000`, fine may extend up to Rs. 5,000; if
`5000 < annualRent`, the fine MUST equal `annualRent`. -/
def crra17AValidReletFine (annualRent fine : Nat) : Prop :=
  if crra17AReletBaseFineCapRupees < annualRent then
    fine = annualRent
  else
    fine ≤ crra17AReletBaseFineCapRupees

/-- Maximum permissible fine under s. 17A(7) & proviso equals `max 5000 annualRent`. -/
def crra17AMaxReletFine (annualRent : Nat) : Nat :=
  max crra17AReletBaseFineCapRupees annualRent

/-- **CRRA s. 17A(7) & proviso (possession under s. 17A(6) only):** every valid fine is bounded
by `max 5000 annualRent`, and whenever `annualRent > 5000` the fine is pinned strictly to
`annualRent` (neither less nor more). -/
theorem crra17A_relet_fine_structure (annualRent fine : Nat) :
    (crra17AValidReletFine annualRent fine → fine ≤ crra17AMaxReletFine annualRent) ∧
    (5000 < annualRent → (crra17AValidReletFine annualRent fine ↔ fine = annualRent)) := by
  refine ⟨fun hv => ?_, fun hgt => ?_⟩
  · dsimp only [crra17AValidReletFine, crra17AMaxReletFine, crra17AReletBaseFineCapRupees] at *
    by_cases h : 5000 < annualRent
    · rw [if_pos h] at hv
      rw [hv]
      exact Statutes.z_le_max_right 5000 annualRent
    · rw [if_neg h] at hv
      exact Nat.le_trans hv (Statutes.z_le_max_left 5000 annualRent)
  · dsimp only [crra17AValidReletFine, crra17AReletBaseFineCapRupees]
    rw [if_pos hgt]

def crraS24p13Text : StatutoryText :=
  { act := "Cantonments Rent Restriction Act, 1963 (XI of 1963)"
    citation := "Section 24(1) (as substituted by Ordinance IX of 1985, s. 8)"
    pdfFile := crraPdf
    pdfPage := 13
    verbatim := "24. Appeal.__ (1) Any party aggrieved by an order, not being an interim order, made by the Controller may, within thirty days of such order, prefer an appeal to the High Court." }

def crraS24p14Text : StatutoryText :=
  { act := "Cantonments Rent Restriction Act, 1963 (XI of 1963)"
    citation := "Section 24(2) and proviso"
    pdfFile := crraPdf
    pdfPage := 14
    verbatim := "(2) The High Court may, pending the final disposal of the appeal, make an order staying further proceedings or action on the order of the Controller: Provided that no such order shall be made if the appeal has been preferred from an order made under sub-section (6) of Section 17-A." }

def crraS28Text : StatutoryText :=
  { act := "Cantonments Rent Restriction Act, 1963 (XI of 1963)"
    citation := "Section 28"
    pdfFile := crraPdf
    pdfPage := 14
    verbatim := "28. Penalties.- Whoever contravenes or fails to comply with any provisions of this Act or the rules made there under shall be punishable with fine which may extend to five hundred rupees." }

def crraS29Text : StatutoryText :=
  { act := "Cantonments Rent Restriction Act, 1963 (XI of 1963)"
    citation := "Section 29"
    pdfFile := crraPdf
    pdfPage := 15
    verbatim := "29. Cognizance of offence.-No Court shall take cognizance of offence under this Act except on a complaint made by the Controller in writing within three months of the date of the commission of the offence." }

/-- s. 24(1) appeal clock (30 days), s. 28 general fine cap (Rs. 500), s. 29 complaint window:
no Court may take cognizance of an offence under the Act except on a complaint **made by the
Controller in writing within 3 months** of the date of commission of the offence. -/
def crra24AppealDays : Nat := 30
def crra28GeneralMaxFineRupees : Nat := 500
def crra29ControllerComplaintMonths : Nat := 3

/-- s. 24(1): appeal to the High Court lies only from a non-interim Controller order within
30 days. -/
def crra24AppealMaintainable (isInterimOrder : Bool) (daysElapsed : Nat) : Bool :=
  !isInterimOrder && decide (daysElapsed ≤ crra24AppealDays)

/-- s. 24(2) & proviso: High Court may stay proceedings EXCEPT on an appeal from an order under
s. 17A(6). -/
def crra24StayPermitted (isUnderSection17A6 : Bool) : Bool := !isUnderSection17A6

/-- **CRRA s. 24, s. 28, s. 29:** non-interim orders are appealable through day 30 and barred on
day 31; interim orders are never appealable; stays are barred for s. 17A(6) summary ejectment
orders; general fine ceiling is Rs. 500; and the Controller's written complaint must be made
within 3 months of the commission of the offence. -/
theorem crra24_28_29_appeal_stay_and_penalties (d : Nat) :
    crra24AppealMaintainable false 30 = true ∧
    crra24AppealMaintainable false 31 = false ∧
    crra24AppealMaintainable true d = false ∧
    crra24StayPermitted true = false ∧
    crra24StayPermitted false = true ∧
    crra28GeneralMaxFineRupees = 500 ∧
    crra29ControllerComplaintMonths = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Part 4 — Guardians and Wards Act, 1890 (Act No. VIII of 1890) -/

def gwaS10Text : StatutoryText :=
  { act := "Guardians and Wards Act, 1890 (VIII of 1890)"
    citation := "Section 10(3)"
    pdfFile := gwaPdf
    pdfPage := 8
    verbatim := "(3) The application must be accompanied by a declaration of the willingness of the proposed guardian to act and the declaration must be signed by him and attested by at least two witnesses." }

def gwaS26S28Text : StatutoryText :=
  { act := "Guardians and Wards Act, 1890 (VIII of 1890)"
    citation := "Section 26(1) and Section 28"
    pdfFile := gwaPdf
    pdfPage := 12
    verbatim := "(1) A guardian of the person appointed or declared by the Court, unless he is the Collector or is a guardian appointed by will or other instrument, shall not, without the leave of the Court by which he was appointed or declared, remove the ward from the limits of its jurisdiction except for such purposes as may be prescribed. | 28. Powers of testamentary guardian. Where a guardian has been appointed by will or other instrument, his power to mortgage or charge, or transfer by sale, gift, exchange or otherwise, immoveable property belonging to his ward is subject to any restriction which may be imposed by the instrument, unless he has under this Act been declared guardian and the Court which made the declaration permits him by an order in writing, notwithstanding the restriction, to dispose of any immoveable property specified in the order in a manner permitted by the order." }

def gwaS29S30Text : StatutoryText :=
  { act := "Guardians and Wards Act, 1890 (VIII of 1890)"
    citation := "Sections 29 and 30"
    pdfFile := gwaPdf
    pdfPage := 13
    verbatim := "29. Limitation of powers of guardian of property appointed or declared by the Court. Where a person other than a Collector, or than a guardian appointed by will or other instrument, has been appointed or declared by the Court to be guardian of the property of a ward, he shall not, without the previous permission of the Court,- (a) mortgage or charge, or transfer by sale, gift, exchange or otherwise, any part of the immoveable property of his ward, or (b) lease any part of that property for a term exceeding five years or for any term extending more than one year beyond the date on which the ward will cease to be a minor. 30. Voidability of transfers made in contravention of section 28 or section 29. A disposal of immoveable property by a guardian in contravention of either of the two last foregoing sections is voidable at the instance of any other person affected thereby." }

/-- s. 10(3) witness floor and s. 29(b) dual lease ceilings. -/
def gwa10DeclarationMinWitnesses : Nat := 2
def gwa29MaxLeaseYearsWithoutPerm : Nat := 5
def gwa29MaxPostMajorityYearsWithoutPerm : Nat := 1

/-- Categories of property guardian under GWA ss. 28–29. -/
inductive GuardianKind where
  | courtAppointedOrDeclared
  | collector
  | testamentaryOrByInstrument
  deriving DecidableEq, Repr

/-- Legal effect of a disposal under GWA ss. 29–30. -/
inductive DisposalStatus where
  | valid
  | voidableAtAffectedPersonInstance
  deriving DecidableEq, Repr

/-- s. 29(b) scope: whether a lease of `leaseYears` years, made when the ward has
`yearsUntilMajority` years remaining until attaining majority, falls **outside the s. 29
previous-permission requirement**.
* `.collector` and `.testamentaryOrByInstrument` are **exempt from s. 29** (`True`) — this does
  NOT mean the lease is unrestricted: a guardian appointed by will or other instrument remains
  subject under s. 28 to any restriction imposed by the instrument (absent a written Court order
  under s. 28), and a Collector is subject to Government control under s. 23.
* `.courtAppointedOrDeclared`: no permission is needed only if the term is ≤ 5 years AND extends
  ≤ 1 year beyond the ward's majority. -/
def gwa29LeaseOutsideS29PermissionBar (kind : GuardianKind)
    (leaseYears yearsUntilMajority : Nat) : Prop :=
  match kind with
  | .collector => True
  | .testamentaryOrByInstrument => True
  | .courtAppointedOrDeclared =>
      leaseYears ≤ gwa29MaxLeaseYearsWithoutPerm ∧
      leaseYears ≤ yearsUntilMajority + gwa29MaxPostMajorityYearsWithoutPerm

/-- Exact closed-form maximum lease term (in years) a Court-appointed guardian may grant
without previous Court permission: `min 5 (yearsUntilMajority + 1)`. -/
def gwa29MaxUnpermittedLeaseYears (yearsUntilMajority : Nat) : Nat :=
  min gwa29MaxLeaseYearsWithoutPerm (yearsUntilMajority + gwa29MaxPostMajorityYearsWithoutPerm)

/-- s. 30 (s. 29(b) lease limb only): status of a lease granted by a Court-appointed guardian with
or without Court permission. -/
def gwa30LeaseStatus (hasCourtPermission : Bool) (leaseYears yearsUntilMajority : Nat) :
    DisposalStatus :=
  if hasCourtPermission || decide (leaseYears ≤ gwa29MaxUnpermittedLeaseYears yearsUntilMajority) then
    .valid
  else
    .voidableAtAffectedPersonInstance

/-- s. 30 (general): a disposal of immoveable property by a guardian in contravention of
**either** s. 28 (testamentary guardian acting against an instrument restriction) **or** s. 29
(Court-appointed guardian acting without previous permission) is voidable at the instance of any
other person affected thereby. -/
def gwa30DisposalStatus (contravenesS28 contravenesS29 : Bool) : DisposalStatus :=
  match contravenesS28 || contravenesS29 with
  | true => .voidableAtAffectedPersonInstance
  | false => .valid

/-- **GWA s. 29(b) dual-ceiling theorem:** a Court-appointed guardian's lease needs no Court
permission if and only if its term does not exceed `min 5 (yearsUntilMajority + 1)` years. -/
theorem gwa29_lease_permitted_iff_le_min (leaseYears yearsUntilMajority : Nat) :
    gwa29LeaseOutsideS29PermissionBar .courtAppointedOrDeclared leaseYears yearsUntilMajority ↔
    leaseYears ≤ gwa29MaxUnpermittedLeaseYears yearsUntilMajority := by
  dsimp only [gwa29LeaseOutsideS29PermissionBar, gwa29MaxUnpermittedLeaseYears,
              gwa29MaxLeaseYearsWithoutPerm, gwa29MaxPostMajorityYearsWithoutPerm]
  constructor
  · intro ⟨h5, hm⟩
    exact z_le_min h5 hm
  · intro hmin
    exact ⟨Nat.le_trans hmin (Statutes.z_min_le_left 5 (yearsUntilMajority + 1)),
           Nat.le_trans hmin (Statutes.z_min_le_right 5 (yearsUntilMajority + 1))⟩

/-- **GWA s. 29(b) boundary cases:**
1. A lease exceeding 5 years ALWAYS requires Court permission (even for a very young ward).
2. Even a 4-year lease (≤ 5) requires Court permission if the ward is 2 years from majority
   (`yearsUntilMajority + 1 = 3 < 4`).
3. Without permission, such a contravening lease is *voidable* under s. 30 — as is any disposal
   contravening s. 28 or s. 29. -/
theorem gwa29_30_lease_boundaries (leaseYears yearsUntilMajority : Nat) :
    (5 < leaseYears →
      ¬ gwa29LeaseOutsideS29PermissionBar .courtAppointedOrDeclared leaseYears yearsUntilMajority) ∧
    (yearsUntilMajority + 1 < leaseYears →
      ¬ gwa29LeaseOutsideS29PermissionBar .courtAppointedOrDeclared leaseYears yearsUntilMajority) ∧
    gwa30LeaseStatus false 4 2 = .voidableAtAffectedPersonInstance ∧
    gwa30LeaseStatus false 3 2 = .valid ∧
    gwa30LeaseStatus false 5 10 = .valid ∧
    gwa30LeaseStatus false 6 10 = .voidableAtAffectedPersonInstance ∧
    gwa30DisposalStatus true false = .voidableAtAffectedPersonInstance ∧
    gwa30DisposalStatus false true = .voidableAtAffectedPersonInstance ∧
    gwa30DisposalStatus false false = .valid := by
  refine ⟨fun h5 hp => z_not_le_of_lt h5 hp.1,
          fun hm hp => z_not_le_of_lt hm hp.2,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def gwaS34Text : StatutoryText :=
  { act := "Guardians and Wards Act, 1890 (VIII of 1890)"
    citation := "Section 34 (opening words) and 34(b)"
    pdfFile := gwaPdf
    pdfPage := 14
    verbatim := "34. Obligations on guardian of property appointed or declared by the Court. Where a guardian of the property of a ward has been appointed or declared by the Court and such guardian is not the Collector, he shall,— | (b) if so required by the Court, deliver to the Court, within six months from the date of his appointment or declaration by the Court or within such other time as the Court directs, a statement of the immovable property belonging to the ward, of the money and other moveable property which he has received on behalf of the ward up to the date of delivering the statement, and of the debts due on that date to or from the ward;" }

/-- s. 34(b): default 6-month deadline for delivering the ward's property inventory statement. -/
def gwa34DefaultInventoryMonths : Nat := 6

/-- s. 34(b): inventory deadline for a Court-appointed/declared (non-Collector) guardian of
property. The obligation exists ONLY "if so required by the Court" (`courtRequiredInventory`);
without such a requirement there is no deadline (`none`). If required, the deadline is the
Court-directed time (if any), else 6 months from appointment or declaration. -/
def gwa34InventoryDeadlineMonths (courtRequiredInventory : Bool) (courtOverride : Option Nat) :
    Option Nat :=
  match courtRequiredInventory with
  | false => none
  | true =>
    match courtOverride with
    | some m => some m
    | none => some gwa34DefaultInventoryMonths

/-- **GWA s. 34(b):** no inventory obligation arises unless the Court requires it; once
required, and absent a specific Court direction, the deadline is 6 months. -/
theorem gwa34_inventory_deadline (m : Nat) (o : Option Nat) :
    gwa34InventoryDeadlineMonths true none = some 6 ∧
    gwa34InventoryDeadlineMonths true (some m) = some m ∧
    gwa34InventoryDeadlineMonths false o = none ∧
    gwa10DeclarationMinWitnesses = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

def gwaS44Text : StatutoryText :=
  { act := "Guardians and Wards Act, 1890 (VIII of 1890)"
    citation := "Section 44"
    pdfFile := gwaPdf
    pdfPage := 18
    verbatim := "44. Penalty for removal of ward from jurisdiction.- If, for the purpose or with the effect of preventing the Court from exercising its authority with respect to award, a guardian appointed or declared by the Court removes the ward from the limits of the jurisdiction of the Court in contravention of the provisions of section 26, he shall be liable, by order of the Court, to fine not exceeding one thousand rupees, or to imprisonment in the civil jail for a term which may extend to six months." }

/-- s. 44 ceilings: fine ≤ Rs. 1,000 OR civil-jail imprisonment ≤ 6 months (alternative, not both). -/
def gwa44MaxFineRupees : Nat := 1000
def gwa44MaxCivilJailMonths : Nat := 6

/-- s. 44: lawful penalty imposed for removing a ward from jurisdiction in contravention of
s. 26. Scope: the predicate assumes the s. 44 trigger is met — a guardian appointed or declared by
the Court removed the ward from the Court's jurisdiction in contravention of s. 26 (without leave,
not for a prescribed purpose) **for the purpose or with the effect of preventing the Court from
exercising its authority** with respect to the ward. -/
def gwa44LawfulPenalty (fineRupees jailMonths : Nat) : Prop :=
  (fineRupees ≤ gwa44MaxFineRupees ∧ jailMonths = 0) ∨
  (fineRupees = 0 ∧ jailMonths ≤ gwa44MaxCivilJailMonths)

/-- **GWA s. 44:** the statutory penalty is strictly alternative ("fine ... or imprisonment"):
imposing both a positive fine and positive civil-jail detention simultaneously exceeds s. 44,
as does any fine > Rs. 1,000 or detention > 6 months. -/
theorem gwa44_alternative_and_ceilings (fine jail : Nat) :
    (0 < fine → 0 < jail → ¬ gwa44LawfulPenalty fine jail) ∧
    (1000 < fine → ¬ gwa44LawfulPenalty fine jail) ∧
    (6 < jail → ¬ gwa44LawfulPenalty fine jail) := by
  refine ⟨fun hf hj hp => ?_, fun hf hp => ?_, fun hj hp => ?_⟩
  · cases hp with
    | inl h1 => rw [h1.2] at hj; exact Nat.not_lt_zero 0 hj
    | inr h2 => rw [h2.1] at hf; exact Nat.not_lt_zero 0 hf
  · cases hp with
    | inl h1 => exact z_not_le_of_lt hf h1.1
    | inr h2 => rw [h2.1] at hf; exact Nat.not_lt_zero 1000 hf
  · cases hp with
    | inl h1 => rw [h1.2] at hj; exact Nat.not_lt_zero 6 hj
    | inr h2 => exact z_not_le_of_lt hj h2.2

def gwaS45Text : StatutoryText :=
  { act := "Guardians and Wards Act, 1890 (VIII of 1890)"
    citation := "Section 45(1)"
    pdfFile := gwaPdf
    pdfPage := 18
    verbatim := "45. Penalty for contumacy.-(1) In the following cases, namely:- | the person, guardian or representative, as the case may be, shall be liable, by order of the Court, to fine not exceeding one hundred rupees, and in case of recusancy to further fine not exceeding ten rupees for each day after the first during which the default continues, and not exceeding five hundred rupees in the aggregate, and to detention in the civil jail until he undertakes to produce the minor or cause him to be produced, or to compel his return, or to deliver the statement or to exhibit the accounts, or to pay the balance, or to deliver the property or accounts, as the case may be." }

/-- s. 45(1) contumacy fine schedule parameters. -/
def gwa45InitialMaxFineRupees : Nat := 100
def gwa45DailyRecusancyMaxRupees : Nat := 10
def gwa45AggregateMaxFineRupees : Nat := 500

/-- s. 45(1): maximum aggregate fine (in rupees) for `defaultDays` days of contumacious default
(`0` for 0 days; on day 1 at most Rs. 100; thereafter +Rs. 10 for each day after the first,
capped at Rs. 500 in the aggregate).

**Explicit modelling choice (aggregate-total reading).** The text reads "fine not exceeding one
hundred rupees, and in case of recusancy to further fine not exceeding ten rupees for each day
after the first during which the default continues, and not exceeding five hundred rupees in the
aggregate". This file reads the Rs. 500 aggregate cap as limiting the **total** (initial fine +
further daily fines), saturating on day 41 (`100 + 10 * 40 = 500`). The alternative
**further-fine-only** reading — Rs. 500 caps only the further daily fines, so the total may reach
Rs. 600, saturating on day 51 (`10 * 50 = 500`) — is NOT adopted; the theorems below hold only
under the aggregate-total reading. -/
def gwa45MaxAggregateFine (defaultDays : Nat) : Nat :=
  match defaultDays with
  | 0 => 0
  | d + 1 => min gwa45AggregateMaxFineRupees (gwa45InitialMaxFineRupees + gwa45DailyRecusancyMaxRupees * d)

/-- **GWA s. 45(1) universal ceiling (aggregate-total reading):** regardless of how many days
default continues, the maximum aggregate fine never exceeds Rs. 500. -/
theorem gwa45_never_exceeds_500 (defaultDays : Nat) :
    gwa45MaxAggregateFine defaultDays ≤ 500 := by
  cases defaultDays with
  | zero => exact Nat.zero_le 500
  | succ d => exact Statutes.z_min_le_left 500 (100 + 10 * d)

/-- **GWA s. 45(1) exact saturation point (day 41, aggregate-total reading):**
- Day 1 ceiling is Rs. 100 (no daily recusancy fine on the first day);
- Day 40 ceiling is Rs. 490 (strictly below the aggregate cap);
- Day 41 and every subsequent day (`41 ≤ d`) saturates at exactly Rs. 500 (`100 + 10 * 40 = 500`). -/
theorem gwa45_saturation_at_day_41 :
    gwa45MaxAggregateFine 1 = 100 ∧
    gwa45MaxAggregateFine 40 = 490 ∧
    gwa45MaxAggregateFine 41 = 500 ∧
    (∀ d, 41 ≤ d → gwa45MaxAggregateFine d = 500) := by
  refine ⟨rfl, rfl, rfl, fun d hd => ?_⟩
  cases d with
  | zero => exact absurd hd (by decide +kernel)
  | succ k =>
    have hk : 40 ≤ k := Nat.le_of_succ_le_succ hd
    have hmul : 400 ≤ 10 * k := z_mul_le_mul_left 10 hk
    have hadd : 500 ≤ 100 + 10 * k := Nat.add_le_add_left hmul 100
    exact z_min_eq_left hadd

/-- **GWA s. 45(1) monotonicity:** longer contumacious default never decreases the fine cap. -/
theorem gwa45_monotone {d1 d2 : Nat} (h : d1 ≤ d2) :
    gwa45MaxAggregateFine d1 ≤ gwa45MaxAggregateFine d2 := by
  cases d1 with
  | zero => exact Nat.zero_le _
  | succ k1 =>
    cases d2 with
    | zero => exact absurd h (Nat.not_succ_le_zero k1)
    | succ k2 =>
      have hk : k1 ≤ k2 := Nat.le_of_succ_le_succ h
      exact z_min_mono (Nat.le_refl 500) (Nat.add_le_add_left (z_mul_le_mul_left 10 hk) 100)

/-! ## Part 5 — Establishment of Special Court (Overseas Pakistanis Property) Act, 2024
    (Act No. XXVIII of 2024) -/

def oppaS2bText : StatutoryText :=
  { act := "Establishment of Special Court (Overseas Pakistanis Property) Act, 2024 (XXVIII of 2024)"
    citation := "Section 2(b)"
    pdfFile := oppaPdf
    pdfPage := 3
    verbatim := "(b) Overseas Pakistani means any person holding a Pakistani passport, computerized national identity card (CNIC), national identity card for overseas Pakistanis (NICOP), Pakistan origin card (POC) or Overseas Pakistanis Foundation (OPF) membership card proving his nationality and is living, working or studying abroad permanently or temporarily for more than one hundred and eighty two (182) days in a tax year;" }

/-- s. 2(b): strict threshold of MORE than 182 days abroad in a tax year. -/
def oppa2bOverseasDaysThreshold : Nat := 182

/-- s. 2(b): `holdsQualifyingId` = holds a Pakistani passport, CNIC, NICOP, POC or OPF membership
card **proving his nationality**; `daysAbroadInTaxYear` = days in the tax year on which the person
is **living, working or studying abroad**, permanently or temporarily (days abroad for any other
reason are not to be counted). -/
def oppa2bQualifiesAsOverseasPakistani (holdsQualifyingId : Bool) (daysAbroadInTaxYear : Nat) :
    Bool :=
  holdsQualifyingId && decide (oppa2bOverseasDaysThreshold < daysAbroadInTaxYear)

/-- **OPPA s. 2(b):** 182 days abroad does NOT qualify ("more than 182 days"); 183 days is the
exact minimum qualifying count. -/
theorem oppa2b_strict_182_day_threshold (d : Nat) :
    oppa2bQualifiesAsOverseasPakistani true 182 = false ∧
    oppa2bQualifiesAsOverseasPakistani true 183 = true ∧
    (oppa2bQualifiesAsOverseasPakistani true d = true ↔ 183 ≤ d) := by
  refine ⟨rfl, rfl, ?_⟩
  dsimp only [oppa2bQualifiesAsOverseasPakistani, oppa2bOverseasDaysThreshold]
  constructor
  · intro h
    cases Nat.lt_or_ge 182 d with
    | inl hlt => exact hlt
    | inr hge =>
      have hf : decide (182 < d) = false := decide_eq_false (z_not_le_of_lt (Nat.lt_succ_of_le hge))
      rw [Bool.true_and, hf] at h
      exact absurd h (by decide +kernel)
  · intro h183
    have hlt : 182 < d := h183
    rw [Bool.true_and, decide_eq_true hlt]

def oppaS3Text : StatutoryText :=
  { act := "Establishment of Special Court (Overseas Pakistanis Property) Act, 2024 (XXVIII of 2024)"
    citation := "Section 3(2) and (5)"
    pdfFile := oppaPdf
    pdfPage := 4
    verbatim := "(2) The Federal Government may, in consultation with the Chief Justice of the Islamabad High Court, appoint any person as a judge of the special court who is or has been a district judge or an additional district judge or who is or has been an advocate of the High Court for a period of not less than ten years and is not more than sixty-five years of age at the time of appointment as such judge. | (5) A judge of the special court shall be appointed for a period of three years on such terms and conditions as may be determined by the Chief Justice of the Islamabad High Court." }

/-- s. 3(2) & (5): judge qualification thresholds and 3-year tenure. -/
def oppa3AdvocateMinPracticeYears : Nat := 10
def oppa3JudgeMaxAgeAtAppointment : Nat := 65
def oppa3JudgeTenureYears : Nat := 3

/-- s. 3(2): eligibility of a High Court advocate candidate for appointment as Special Court judge. -/
def oppa3AdvocateEligible (hcPracticeYears ageAtAppointment : Nat) : Bool :=
  decide (oppa3AdvocateMinPracticeYears ≤ hcPracticeYears) &&
  decide (ageAtAppointment ≤ oppa3JudgeMaxAgeAtAppointment)

/-- **OPPA s. 3(2) & (5):** advocate eligibility requires ≥ 10 years' High Court practice AND
age ≤ 65 at appointment; tenure is 3 years. -/
theorem oppa3_judge_eligibility_and_tenure :
    oppa3AdvocateEligible 10 65 = true ∧
    oppa3AdvocateEligible 9 65 = false ∧
    oppa3AdvocateEligible 10 66 = false ∧
    oppa3JudgeTenureYears = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

def oppaS6Text : StatutoryText :=
  { act := "Establishment of Special Court (Overseas Pakistanis Property) Act, 2024 (XXVIII of 2024)"
    citation := "Section 6(1), (3)–(5)"
    pdfFile := oppaPdf
    pdfPage := 5
    verbatim := "6. Notice to appear and consequences of non-appearance.-(1) The special court shall issue notice to the respondents in the form as given in the schedule to this Act for appearance on a date fixed not later than ten days | (3) If the respondent fails to appear, the special court may direct service again by any of the modes mentioned in sub-section (2) to appear on a date not later than seven days. (4) If the respondent fails to appear again, the special court may proceed ex-parte against the respondent and may pass any order under the law applicable thereto. (5) If an ex-parte order is passed against a respondent, the respondent may, within ten days from the date of knowledge thereof, apply to the special court for setting aside the ex-parte order along-with an application for leave to appear and defend." }

/-- s. 6 procedural notice clocks (in days). -/
def oppa6FirstNoticeMaxDays : Nat := 10
def oppa6SecondNoticeMaxDays : Nat := 7
def oppa6SetAsideExParteDays : Nat := 10

def oppaS7S8Text : StatutoryText :=
  { act := "Establishment of Special Court (Overseas Pakistanis Property) Act, 2024 (XXVIII of 2024)"
    citation := "Section 7(4)–(5), (8)–(9) and Section 8(3)"
    pdfFile := oppaPdf
    pdfPage := 6
    verbatim := "(4) The application for leave to defend shall be accompanied by an affidavit of the respondent, copy of all relevant documents in possession or power and affidavits of not more than two witnesses which, in the opinion of the respondent, support the question of law and facts raised by him. | (5) An application for leave to defend which does not comply with the requirements of sub-section (4) shall be rejected, unless the respondent discloses sufficient cause for his inability to-comply with any such requirement. | (8) The special court shall decide the application for leave to defend within a period of fifteen days form the date of its filing. (9) In granting leave under sub-section (7), the special court may impose such conditions as it may deem appropriate in circumstances of the case, including furnishing of security which Shall not be less than ten percent of estimated market value of property of overseas Pakistani prevailing at that time. | (3) The special court shall not grant more than two opportunities to a party for production of the evidence." }

/-- s. 7(4), (8), (9) and s. 8(3) exact limits. The s. 7(4) requirements (including the
≤ 2 witness affidavits) are enforced by s. 7(5): a non-complying leave application is rejected
unless the respondent discloses sufficient cause for his inability to comply. -/
def oppa7MaxWitnessAffidavits : Nat := 2
def oppa7LeaveDecisionMaxDays : Nat := 15
def oppa7MinSecurityPct : Nat := 10
def oppa8MaxEvidenceOpportunities : Nat := 2

/-- s. 7(9): security condition imposed on granting leave to defend must be at least 10% of the
prevailing estimated market value (`100 * security ≥ 10 * marketValue`). -/
def oppa7SecurityMeetsFloor (security estimatedMarketValue : Nat) : Prop :=
  oppa7MinSecurityPct * estimatedMarketValue ≤ 100 * security

/-- **OPPA s. 7(9):** the 10% security floor is algebraically equivalent to
`estimatedMarketValue ≤ 10 * security` (at least one-tenth of market value). -/
theorem oppa7_security_floor_iff_tenth (security marketValue : Nat) :
    oppa7SecurityMeetsFloor security marketValue ↔ marketValue ≤ 10 * security := by
  dsimp only [oppa7SecurityMeetsFloor, oppa7MinSecurityPct]
  constructor
  · intro h
    have h1 : 10 * marketValue ≤ 10 * (10 * security) := by
      rw [← Statutes.z_mul_assoc]
      exact h
    exact z_le_of_mul_le_mul_left (by decide +kernel) h1
  · intro h
    have h1 : 10 * marketValue ≤ 10 * (10 * security) := z_mul_le_mul_left 10 h
    rw [← Statutes.z_mul_assoc] at h1
    exact h1

def oppaS9Text : StatutoryText :=
  { act := "Establishment of Special Court (Overseas Pakistanis Property) Act, 2024 (XXVIII of 2024)"
    citation := "Section 9(1)–(4)"
    pdfFile := oppaPdf
    pdfPage := 7
    verbatim := "9. Period for disposal of petition.-(1)The special court shall pass a judgment as expeditiously as possible but not later than ninety days from the date of grant of application for leave to defend. (2) In case the proceedings are not completed within ninety days, the respondent may be required to furnish security in such amount as the special court deems fit, and on failure of the respondent to furnish security the special court shall pass judgment. (3) The requirement of furnishing security under sub-section (2) shall be dispensed with, if in opinion of the special court on appreciation of material available on record, the delay is not attributable to conduct of the respondent. (4) At any time during the course of proceedings, the special court shall not allow adjournment for more than seven days." }

/-- s. 9 clocks: 90-day disposal from grant of leave to defend; 7-day adjournment ceiling. -/
def oppa9DisposalMaxDaysFromLeaveGrant : Nat := 90
def oppa9MaxAdjournmentDays : Nat := 7

/-- s. 9(2)–(3): whether the Special Court may require security from the respondent. The power
arises ONLY if the proceedings are **not completed** within 90 days of the grant of leave to
defend (`proceedingCompleted = false` and more than 90 days elapsed), and the requirement is
dispensed with if, in the Court's opinion, the delay is not attributable to the respondent's
conduct. -/
def oppa9MayRequireDelaySecurity (daysSinceLeaveGrant : Nat)
    (proceedingCompleted delayAttributableToRespondent : Bool) : Bool :=
  !proceedingCompleted &&
  decide (oppa9DisposalMaxDaysFromLeaveGrant < daysSinceLeaveGrant) &&
  delayAttributableToRespondent

/-- **OPPA s. 9:** disposal is timely through day 90 from grant of leave to defend; security can
be required only for uncompleted proceedings past day 90, never once proceedings are completed,
and never if delay is not attributable to the respondent; no single adjournment may exceed
7 days. -/
theorem oppa9_disposal_security_and_adjournment (days : Nat) (completed attributable : Bool) :
    oppa9MayRequireDelaySecurity 90 false true = false ∧
    oppa9MayRequireDelaySecurity 91 false true = true ∧
    oppa9MayRequireDelaySecurity days true attributable = false ∧
    oppa9MayRequireDelaySecurity days completed false = false ∧
    oppa9MaxAdjournmentDays = 7 := by
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  dsimp only [oppa9MayRequireDelaySecurity]
  cases completed <;> cases decide (oppa9DisposalMaxDaysFromLeaveGrant < days) <;> rfl

def oppaS10S11Text : StatutoryText :=
  { act := "Establishment of Special Court (Overseas Pakistanis Property) Act, 2024 (XXVIII of 2024)"
    citation := "Section 10(1), (3), (5)–(6) and Section 11(1)"
    pdfFile := oppaPdf
    pdfPage := 7
    verbatim := "10. Appeal.-(1) Any person aggrieved by a judgment, decree or final order of the special court may, within fifteen days, prefer an appeal to the High Court. | (3) The High Court shall decide an appeal within a period of ninety days from the date of its filing. | (5) No appeal, review or revision shall lie against an order accepting or rejecting an application for leave to defend or any interlocutory order of the special court which does not dispose of the entire proceedings before the special court. (6) Any order for stay of execution of decree in appeal shall automatically lapse on expiry of two months from date of such order. | 11. Execution of decree.-(1) Notwithstanding anything contained in any other law for the time being in force, upon issuance of decree by a special court, the suit shall automatically stand converted into execution proceedings without the need to file separate application and the case shall be heard by the special court for execution of its decree on the expiry of fifteen days from the date of issuance of decree or order" }

/-- ss. 10–11 clocks: 15-day appeal, 90-day HC disposal, 2-month stay lapse. s. 11(1): upon
issuance of the decree the suit **immediately and automatically** stands converted into execution
proceedings (no separate application); the Special Court then **hears the execution** on the
expiry of 15 days from the date of issuance of the decree or order. -/
def oppa10AppealMaxDays : Nat := 15
def oppa10HighCourtDisposalDays : Nat := 90
def oppa10StayAutoLapseMonths : Nat := 2
def oppa11ExecutionHearingAfterDays : Nat := 15

/-- Kinds of Special Court order for OPPA s. 10(1) and (5). -/
inductive SpecialCourtOrderKind where
  | finalJudgmentDecreeOrOrder
  | exParteDecree
  | leaveToDefendOrder
  | interlocutoryNonDispositive
  deriving DecidableEq, Repr

/-- s. 10(1), (4), (5): whether an appeal to the High Court is maintainable within `daysElapsed`. -/
def oppa10AppealMaintainable (kind : SpecialCourtOrderKind) (daysElapsed : Nat) : Bool :=
  match kind with
  | .finalJudgmentDecreeOrOrder => decide (daysElapsed ≤ oppa10AppealMaxDays)
  | .exParteDecree => decide (daysElapsed ≤ oppa10AppealMaxDays)
  | .leaveToDefendOrder => false
  | .interlocutoryNonDispositive => false

/-- **OPPA ss. 10–11:** appeal lies within 15 days (NOT 30) from final orders and ex-parte
decrees; leave-to-defend and non-dispositive interlocutory orders are never appealable; High
Court decides within 90 days; stay lapses automatically after 2 months; and the execution hearing
(the suit having already converted into execution proceedings on issuance of the decree) falls on
the expiry of 15 days, aligning with the 15-day appeal window
(`oppa11ExecutionHearingAfterDays = oppa10AppealMaxDays`). -/
theorem oppa10_11_appeal_and_execution_clocks (d : Nat) :
    oppa10AppealMaintainable .finalJudgmentDecreeOrOrder 15 = true ∧
    oppa10AppealMaintainable .finalJudgmentDecreeOrOrder 16 = false ∧
    oppa10AppealMaintainable .exParteDecree 15 = true ∧
    oppa10AppealMaintainable .leaveToDefendOrder d = false ∧
    oppa10AppealMaintainable .interlocutoryNonDispositive d = false ∧
    oppa10HighCourtDisposalDays = 90 ∧
    oppa10StayAutoLapseMonths = 2 ∧
    oppa11ExecutionHearingAfterDays = oppa10AppealMaxDays :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **OPPA summary of all procedural clocks:** verifies every verified day/month/year constant
across ss. 6–11. -/
theorem oppa_procedural_clock_profile :
    oppa6FirstNoticeMaxDays = 10 ∧
    oppa6SecondNoticeMaxDays = 7 ∧
    oppa6SetAsideExParteDays = 10 ∧
    oppa7MaxWitnessAffidavits = 2 ∧
    oppa7LeaveDecisionMaxDays = 15 ∧
    oppa8MaxEvidenceOpportunities = 2 ∧
    oppa9DisposalMaxDaysFromLeaveGrant = 90 ∧
    oppa9MaxAdjournmentDays = 7 ∧
    oppa10AppealMaxDays = 15 ∧
    oppa10HighCourtDisposalDays = 90 ∧
    oppa10StayAutoLapseMonths = 2 ∧
    oppa11ExecutionHearingAfterDays = 15 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Part 6 — Islamabad Real Estate (Regulation and Development) Act, 2020
    (Act No. I of 2021) -/

def ireraS2dText : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 2(1)(d)"
    pdfFile := ireraPdf
    pdfPage := 7
    verbatim := "(d) “allottee” in relation to a real estate project or a real estate holding, means the person to whom a plot, apartment or building, as the case may be, has been sold (whether as freehold or leasehold which is not less than thirty three years) by way of a sale, transfer or otherwise or transferred by the developer having sale of real estate rights given to him by the owner of the real estate, and includes the person who subsequently acquires the said allotment but does not include a person to whom such plot, apartment or building, as the case may be, is given on rent;" }

def ireraS3Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 3(1)–(2)"
    pdfFile := ireraPdf
    pdfPage := 13
    verbatim := "3. Prior Registration of real estate project with Real Estate Regulatory Authority.__ (1) No developer shall advertise, market, book, sell or offer for sale, or invite persons to purchase in any manner any plot, apartment or building, as the case may be, in any real estate project or part of it, in any planning area, without registering the real estate project with the Real Estate Regulatory Authority established under this Act: Provided that projects that are ongoing on the date of commencement of this Act and for which the completion certificate has not been issued, the developer shall make an application with the documents required to the Authority for registration of the said project within a period of three months from the date of commencement of this Act: Provided further that if the Authority thinks necessary, in the interest of allottees, for projects which are developed beyond the planning area but carry a permission of the local authority, it may, by order, direct the developer of such project to register with the Authority so that the provisions of this Act or the rules and regulations made thereunder become applicable to such projects. | (2) Notwithstanding anything contained in sub-section (1), no registration of the real estate project shall be required with the Authority where the developer has received completion certificate for a real estate project prior to commencement of this Act." }

/-- s. 2(1)(d): leasehold minimum of 33 years to qualify as an "allottee";
s. 3(1) first proviso: for projects ongoing at commencement without a completion certificate, the
developer must **make an application** for registration within 3 months of commencement (the
clock governs the application, not the grant of registration). -/
def irera2dLeaseholdMinYears : Nat := 33
def irera3OngoingProjectRegMonths : Nat := 3

/-- Tenure form for IRERA s. 2(1)(d). -/
inductive HoldingTenure where
  | freehold
  | leasehold (years : Nat)
  | rental
  deriving DecidableEq, Repr

/-- s. 2(1)(d): whether the acquirer qualifies as an "allottee" under IRERA. -/
def irera2dIsAllottee (t : HoldingTenure) : Bool :=
  match t with
  | .freehold => true
  | .leasehold y => decide (irera2dLeaseholdMinYears ≤ y)
  | .rental => false

/-- s. 3(1)–(2): whether a real estate project must be registered with the Authority before the
developer may advertise, market, book, sell or offer for sale, or invite persons to purchase, any
plot, apartment or building in it (the s. 3(1) prohibition is on these marketing/selling acts
without registration). Required for every project in a planning area, and for a project developed
beyond the planning area (with local-authority permission) that the Authority has, by order under
the s. 3(1) second proviso, directed to register (`authorityOrderedOutsidePlanning`).
Crucially, unlike foreign RERA statutes, Pakistan's IRERA 2020 imposes NO sq. yard or unit-count
minimum exemption: `areaSqYards` and `unitCount` do NOT exempt a project. The ONLY exemption in
s. 3(2) is a completion certificate received prior to commencement. -/
def irera3RequiresRegistration (_areaSqYards _unitCount : Nat)
    (inPlanningArea completionCertPriorToCommencement authorityOrderedOutsidePlanning : Bool) :
    Bool :=
  (inPlanningArea || authorityOrderedOutsidePlanning) && !completionCertPriorToCommencement

/-- **IRERA s. 2(1)(d) & s. 3:**
1. Leaseholds of ≥ 33 years qualify as allottees; 32-year leaseholds and rentals do not.
2. In a planning area without a pre-commencement completion certificate, registration is
   mandatory for EVERY project regardless of area (`areaSqYards`) or unit count (`unitCount`).
3. A pre-commencement completion certificate completely exempts the project.
4. A project outside the planning area needs registration only if the Authority has so ordered
   under the s. 3(1) second proviso. -/
theorem irera2d_3_allottee_and_no_size_exemption (sqYards units : Nat) :
    irera2dIsAllottee .freehold = true ∧
    irera2dIsAllottee (.leasehold 33) = true ∧
    irera2dIsAllottee (.leasehold 32) = false ∧
    irera2dIsAllottee .rental = false ∧
    irera3RequiresRegistration sqYards units true false false = true ∧
    irera3RequiresRegistration sqYards units true true false = false ∧
    irera3RequiresRegistration sqYards units false false true = true ∧
    irera3RequiresRegistration sqYards units false false false = false ∧
    irera3OngoingProjectRegMonths = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def ireraS4EscrowText : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 4(2)(m)(iv) and provisos"
    pdfFile := ireraPdf
    pdfPage := 15
    verbatim := "(iv) that seventy per cent of the amounts realized for the real estate project from the allottees from time to time and this shall be deposited in a separate account to be maintained in a scheduled bank to cover the cost of construction and the land cost and shall be used only for that purpose: Provided that the developer shall withdraw the amounts from the separate account, to cover the cost of the project, in proportion to the percentage of completion of the project: Provided further that the amounts from the separate account shall be withdrawn by the developer after it is certified by an engineer, an architect and a chartered accountant in practice that the withdrawal is in proportion to the percentage of completion of the project: Provided also that the developer shall get his accounts audited within six months after the end of every financial year by a chartered accountant in practice," }

/-- s. 4(2)(m)(iv): 70% escrow deposit floor and 6-month annual audit deadline. -/
def irera4EscrowMinPct : Nat := 70
def irera4AnnualAuditMonths : Nat := 6

/-- s. 4(2)(m)(iv) — **numeric amount check only**: the 70% escrow requirement
(`70 * realizedFromAllottees ≤ 100 * depositedInSeparateAccount`). Not modelled: that the separate
account must be maintained in a **scheduled bank**, and that the amounts are to cover the cost of
construction and the land cost and "shall be used only for that purpose". -/
def irera4EscrowCompliant (deposited realized : Nat) : Prop :=
  irera4EscrowMinPct * realized ≤ 100 * deposited

/-- s. 4(2)(m)(iv) first & second provisos — **cumulative-proportion check**: cumulative
withdrawals from the separate account may not exceed the proportion of project completion
(`completionPct / 100`) of `projectCost`, and require certification by an engineer, an architect
AND a chartered accountant in practice that the withdrawal is in proportion to completion.
Modelling choice: "in proportion to the percentage of completion of the project" is rendered as
`100 * withdrawn ≤ completionPct * projectCost`, with `projectCost` the cost the account is meant
to cover; the Act does not itself fix this formula. -/
def irera4WithdrawalPermitted (withdrawn projectCost completionPct : Nat)
    (engineerCert architectCert caCert : Bool) : Prop :=
  engineerCert = true ∧ architectCert = true ∧ caCert = true ∧
  100 * withdrawn ≤ completionPct * projectCost

/-- **IRERA s. 4(2)(m)(iv) (numeric checks):** the 70% escrow floor is algebraically equivalent
to `7 * realized ≤ 10 * deposited`; and missing ANY ONE of the three professional certificates
(engineer, architect, or chartered accountant) bars withdrawal. -/
theorem irera4_escrow_70pct_and_triple_cert (deposited realized withdrawn cost pct : Nat)
    (e a c : Bool) :
    (irera4EscrowCompliant deposited realized ↔ 7 * realized ≤ 10 * deposited) ∧
    (e = false → ¬ irera4WithdrawalPermitted withdrawn cost pct e a c) ∧
    (a = false → ¬ irera4WithdrawalPermitted withdrawn cost pct e a c) ∧
    (c = false → ¬ irera4WithdrawalPermitted withdrawn cost pct e a c) := by
  refine ⟨?_, fun he hw => z_bool_absurd hw.1 he,
              fun ha hw => z_bool_absurd hw.2.1 ha,
              fun hc hw => z_bool_absurd hw.2.2.1 hc⟩
  dsimp only [irera4EscrowCompliant, irera4EscrowMinPct]
  constructor
  · intro h
    have h1 : 10 * (7 * realized) ≤ 10 * (10 * deposited) := by
      rw [← Statutes.z_mul_assoc, ← Statutes.z_mul_assoc]
      exact h
    exact z_le_of_mul_le_mul_left (by decide +kernel) h1
  · intro h
    have h1 : 10 * (7 * realized) ≤ 10 * (10 * deposited) := z_mul_le_mul_left 10 h
    rw [← Statutes.z_mul_assoc, ← Statutes.z_mul_assoc] at h1
    exact h1

def ireraS5p15Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 5(1)"
    pdfFile := ireraPdf
    pdfPage := 15
    verbatim := "5. Registration of the Developer with the Authority.__ (1) On receipt of the application from the developer for grant of registration to it, the Authority shall, within a period of thirty days,__" }

def ireraS5S6p16Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 5(2) and Section 6, first proviso"
    pdfFile := ireraPdf
    pdfPage := 16
    verbatim := "(2) If the Authority fails to grant the registration or reject the application, as the case may be, as provided under sub-section (1), the project shall be deemed to have been registered, and the Authority shall within a period of seven days of the expiry of the said period of thirty days specified under sub-section (1), provide a registration number and a Login Id and password to the developer | Provided that the Authority may in reasonable circumstances, without default on the part of the developer, based on the facts of each case, and for reasons to be recorded in writing, extend the registration granted to a project for such time as it considers necessary, which shall, in aggregate, not exceed a period of one year:" }

def ireraS7Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 7(2) and Section 7(4)(c)"
    pdfFile := ireraPdf
    pdfPage := 17
    verbatim := "(2) The registration granted to the developer under section 5 shall not be revoked unless the Authority has given to the developer not less than thirty days notice, in writing, stating the grounds on which it is proposed to revoke the registration, and has considered any cause shown by the developer within the period of that notice against the proposed revocation. | (c) shall direct all the banks holding the project bank account of the Developer, to immediately freeze the account, and thereafter provide an opportunity of hearing within seven working days and take such further necessary actions, including consequent de-freezing of the said account, towards facilitating the remaining development works;" }

def ireraS9p18Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 9(3)(a)–(b)"
    pdfFile := ireraPdf
    pdfPage := 18
    verbatim := "(a) grant a single general registration to the real estate agent for two years’ which can be renewed after every two years; | (b) grant a single registration to the real estate agent for a particular project;" }

/-- ss. 5, 6, 7, 9 registration, extension, revocation, and agent renewal clocks.
`irera9AgentGeneralRegYears` is the term of a **general** agent registration under s. 9(3)(a);
s. 9(3)(b) alternatively allows a single **project-specific** registration, for which no term in
years is stated there. -/
def irera5DecisionDays : Nat := 30
def irera5DeemedCredentialDaysAfter30 : Nat := 7
def irera6MaxAggregateExtensionYears : Nat := 1
def irera7RevocationMinNoticeDays : Nat := 30
def irera7FreezeHearingWorkingDays : Nat := 7
def irera9AgentGeneralRegYears : Nat := 2

/-- **IRERA ss. 5–7 & 9:** deemed registration occurs after 30 days with 7 additional days
(37 total) to supply credentials; extension aggregate cap is 1 year; revocation requires
≥ 30 days' notice; post-freeze hearing is within 7 working days; a general agent registration
(s. 9(3)(a)) lasts 2 years. -/
theorem irera5_to_9_registration_clocks :
    irera5DecisionDays = 30 ∧
    irera5DecisionDays + irera5DeemedCredentialDaysAfter30 = 37 ∧
    irera6MaxAggregateExtensionYears = 1 ∧
    irera7RevocationMinNoticeDays = 30 ∧
    irera7FreezeHearingWorkingDays = 7 ∧
    irera9AgentGeneralRegYears = 2 ∧
    irera4AnnualAuditMonths = 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def ireraS13Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 13(1)"
    pdfFile := ireraPdf
    pdfPage := 22
    verbatim := "13. No deposit or advance to be taken by developer without first entering into agreement for sale.__ (1) A developer shall not accept a sum more than ten per cent of the cost of the apartment, plot, or building as the case may be, as an advance payment or an application fee, from a person without first entering into a written agreement for sale with such person and register the said agreement for sale, under any law for the time being in force." }

def ireraS14S15Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 14(2)(ii) and Explanation, 14(3), and Section 15(1)"
    pdfFile := ireraPdf
    pdfPage := 23
    verbatim := "(ii) any other alterations or additions in the sanctioned plans, layout plans and specifications of the buildings or the common areas within the project without the previous written consent of at least two-thirds of the allottees, other than the developer, who have agreed to take apartments in such building. | Explanation.__ For the purpose of this clause, the allottees, irrespective of the number of apartments or plots, as the case may be, booked by him or booked in the name of his family, or in the case of other persons such as companies or firms or any association of individuals, etc., by whatever name called, booked in its name or booked in the name of its associated entities or related enterprises, shall be considered as one allottee only. | (3) In case any structural defect or any other defect in workmanship, quality or provision of services or any other obligations of the developer as per the agreement for sale relating to such development is brought to the notice of the developer within a period of five years by the allottee from the date of handing over possession, it shall be the duty of the developer to rectify such defects without further charge, within thirty days, | 15. Obligation of developer in case of transfer of a real estate project to a third party.__ (1) The developer shall not transfer or assign his majority rights and liabilities in respect of a real estate project to a third party without obtaining prior written consent from two-third allottees, except the developer, and without the prior written approval of the Authority:" }

def ireraS17Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 17(1) proviso and Section 17(2) proviso"
    pdfFile := ireraPdf
    pdfPage := 24
    verbatim := "Provided that, in the absence of any local law, conveyance deed in favour of the allottee or the association of the allottees or the an authority empowered by law, as the case may be, under this section shall be carried out by the developer within three months from date of issue of occupancy certificate. | Provided that, in the absence of any local law, the developer shall handover the necessary documents and plans, including common areas, to the association of the allottees or the competent authority, as the case may be, within thirty days after obtaining the occupancy certificate." }

def ireraS19Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 19(10)"
    pdfFile := ireraPdf
    pdfPage := 26
    verbatim := "(10) Every allottee shall take physical possession of the apartment, plot or building as the case may be, within a period of two months of the occupancy certificate issued for the said apartment, plot or building, as the case may be." }

/-- s. 13(1): 10% pre-agreement advance cap; ss. 14–15: 2/3 allottee consent, 5-year defect
liability, 30-day rectification; ss. 17 & 19(10): 3-month conveyance, 30-day plan handover,
2-month allottee possession. -/
def irera13MaxPreAgreementAdvancePct : Nat := 10
def irera14DefectLiabilityYears : Nat := 5
def irera14DefectRectificationDays : Nat := 30
def irera17ConveyanceDefaultMonths : Nat := 3
def irera17PlanHandoverDefaultDays : Nat := 30
def irera19AllotteePossessionMonths : Nat := 2

/-- s. 13(1): without a registered written agreement for sale, advance/application fee may not
exceed 10% of property cost (`100 * advance ≤ 10 * cost`). -/
def irera13PreAgreementAdvancePermitted (advance propertyCost : Nat)
    (hasRegisteredWrittenAgreement : Bool) : Prop :=
  hasRegisteredWrittenAgreement = true ∨
  100 * advance ≤ irera13MaxPreAgreementAdvancePct * propertyCost

/-- ss. 14(2)(ii) & 15(1): at least two-thirds of non-developer allottees give prior written
consent (`2 * totalNonDevAllottees ≤ 3 * consentingAllottees`). Counting rule (Explanations to
ss. 14(2)(ii) and 15(1)): an allottee is counted **once** irrespective of the number of units
booked by him or in the name of his family (or, for companies/firms/associations, in the name of
associated entities or related enterprises). Scope: under s. 14(2)(ii) the relevant body is the
allottees "who have agreed to take apartments in such building" (the building whose plans are
altered), not all allottees in the project. -/
def ireraTwoThirdsAllotteeConsent (consenting totalNonDevAllottees : Nat) : Prop :=
  2 * totalNonDevAllottees ≤ 3 * consenting

/-- s. 15(1): transfer or assignment of the developer's majority rights and liabilities in a
project to a third party requires BOTH prior written consent of two-thirds of the allottees
(other than the developer) AND the **prior written approval of the Authority**. -/
def irera15TransferPermitted (consenting totalNonDevAllottees : Nat)
    (authorityPriorWrittenApproval : Bool) : Prop :=
  ireraTwoThirdsAllotteeConsent consenting totalNonDevAllottees ∧
  authorityPriorWrittenApproval = true

/-- **IRERA s. 13(1) & ss. 14–15, 17, 19:**
1. Absent a registered written agreement, the 10% advance cap is equivalent to
   `10 * advance ≤ propertyCost`.
2. For 9 non-developer allottees (each counted once), 5 consents fail the two-thirds requirement
   while 6 satisfy it; under s. 15(1) even unanimous allottee consent does not permit a project
   transfer without the Authority's prior written approval.
3. All defect-liability and occupancy-certificate clocks match the statutory text. -/
theorem irera13_to_19_caps_and_supermajority (advance cost : Nat) :
    (irera13PreAgreementAdvancePermitted advance cost false ↔ 10 * advance ≤ cost) ∧
    ¬ ireraTwoThirdsAllotteeConsent 5 9 ∧
    ireraTwoThirdsAllotteeConsent 6 9 ∧
    ¬ irera15TransferPermitted 9 9 false ∧
    irera15TransferPermitted 6 9 true ∧
    irera14DefectLiabilityYears = 5 ∧
    irera14DefectRectificationDays = 30 ∧
    irera17ConveyanceDefaultMonths = 3 ∧
    irera17PlanHandoverDefaultDays = 30 ∧
    irera19AllotteePossessionMonths = 2 := by
  refine ⟨?_, by show ¬ (2 * 9 ≤ 3 * 5); decide +kernel,
          by show 2 * 9 ≤ 3 * 6; decide +kernel,
          fun h => z_bool_absurd h.2 rfl,
          ⟨by show 2 * 9 ≤ 3 * 6; decide +kernel, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [irera13PreAgreementAdvancePermitted, irera13MaxPreAgreementAdvancePct]
  constructor
  · intro h
    cases h with
    | inl hreg => exact absurd hreg (by decide +kernel)
    | inr hcap =>
      have h1 : 10 * (10 * advance) ≤ 10 * cost := by
        rw [← Statutes.z_mul_assoc]
        exact hcap
      exact z_le_of_mul_le_mul_left (by decide +kernel) h1
  · intro h
    refine Or.inr ?_
    have h1 : 10 * (10 * advance) ≤ 10 * cost := z_mul_le_mul_left 10 h
    rw [← Statutes.z_mul_assoc] at h1
    exact h1

def ireraS21Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 21(1)–(2), (4), (7)"
    pdfFile := ireraPdf
    pdfPage := 27
    verbatim := "21. Composition of the Authority.__ (1) The Authority shall consist of following six Members which shall be notified by the Ministry in the official Gazette, namely:__ (a) one member to be nominated by the Chairperson of the Pakistan Engineering Council from amongst the members of the Pakistan Engineering Council; (b) one member to be nominated by the Chairperson of the Pakistan Council of Architects and Town Planners from amongst the members of the Pakistan Council of Architects and Town Planners; (c) one member to be nominated by the Speaker of the National Assembly from amongst the members of the National Assembly; (d) one member to be nominated by the Chairman Senate from amongst the members of the Senate; (e) two members to be selected by a Selection Committee consisting of the Mayor of Islamabad and Chairman, CDA and Joint Secretary Administration of Ministry of Interior. The selection of members of the Authority shall be made from amongst the applicants having post graduate qualification in any field and who are residents of Islamabad for at least forty years and have at least twenty-five years’ experience of Government service. (2) All the persons shall be nominated and selected as members of the Authority by the concerned and shall be notified by the Ministry within sixty days of coming into force of this Act without fail. | (4) The Quorum of the First meeting and subsequent meetings shall be four members of the Authority present and voting. | (7) If there falls a vacancy of a member, such vacancy shall be filled by the relevant Authorities within thirty days without fail." }

def ireraS22S23S25Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Sections 22, 23(1), and 25(1)(a), (2)"
    pdfFile := ireraPdf
    pdfPage := 28
    verbatim := "22. Age limit of the Chairperson and Members of the Authority on appointment and age of superannuation.__ The Chairperson and other Members of the Authority shall be below the age of sixty five years on the date of appointment and shall cease to be The Chairperson and other Members of the Authority upon attaining the age of sixty five years. 23. Terms of office of Chairperson and Members of the Authority.__ (1) The Chairperson and Members shall hold office for a term not exceeding five years from the date on which they enter upon their office, or until they attain the age of sixty five years, whichever is earlier and shall not be eligible for re-appointment. | 25. Resignation and removal of the Chairperson and Members of Authority.__ (1) Notwithstanding anything contained in sub-sections (1) of section 23, the Chairperson or a Member, as the case may be, may,__ (a) relinquish his office by giving in writing, to the Federal Government, notice of not less than three months; or (b) be removed from his office in accordance with the provisions of section 27 of this Act. (2) Any vacancy caused to the office of the Chairperson or any other Member shall be filled-up within a period of three months from the date on which such vacancy occurs." }

def ireraS30Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 30(3)–(4)"
    pdfFile := ireraPdf
    pdfPage := 30
    verbatim := "(3) All questions which come up before any meeting of the Authority shall be decided by a majority of votes by the Members present and voting, and in the event of an equality of votes, the Chairperson or in his absence, the person presiding shall have a second or casting vote. (4) The questions which come up before the Authority shall be dealt with as expeditiously as possible and the Authority shall dispose of the same within a period of sixty days from the date of receipt of the application: Provided that where any such application could not be disposed of within the said period of sixty days, the Authority shall record its reasons in writing for not disposing of the application within that period." }

def ireraS42Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 42"
    pdfFile := ireraPdf
    pdfPage := 34
    verbatim := "42. Rectification and review of orders.__ The Authority may, at any time within a period of two years from the date of the order made under this Act, with a view to rectifying any mistake apparent from the record, amend any order passed by it, and shall make such amendment, if the mistake is brought to its notice by the parties:" }

/-- Authority composition, quorum, qualifications, age, term, and clocks (ss. 21–25, 30, 42). -/
def irera21PecMembers : Nat := 1
def irera21PcatpMembers : Nat := 1
def irera21NaMembers : Nat := 1
def irera21SenateMembers : Nat := 1
def irera21SelectedMembers : Nat := 2
def irera21TotalMembers : Nat := 6
def irera21Quorum : Nat := 4
def irera21SelectedMinIslamabadResidencyYears : Nat := 40
def irera21SelectedMinGovtServiceYears : Nat := 25
def irera21NotificationDays : Nat := 60
def irera21VacancyFillDays : Nat := 30
def irera22SuperannuationAge : Nat := 65
def irera23MaxTermYears : Nat := 5
def irera25ResignationMinNoticeMonths : Nat := 3
def irera25VacancyFillMonths : Nat := 3
def irera30DisposalDays : Nat := 60
def irera42RectificationYears : Nat := 2

/-- ss. 22 & 23(1): maximum remaining tenure (in whole years) for an Authority member appointed
at `ageAtAppointment` — strictly below 65 on appointment, ceasing at 65 or after 5 years,
whichever is earlier. -/
def irera23RemainingAuthorityTenureYears (ageAtAppointment : Nat) : Nat :=
  min irera23MaxTermYears (irera22SuperannuationAge - ageAtAppointment)

/-- **IRERA ss. 21–23, 25, 30, 42:**
1. The five constituent member quotas sum to exactly 6 (`1 + 1 + 1 + 1 + 2 = 6`).
2. Quorum (4 of 6) is strictly more than half (`2 * 4 > 6`) and equals exactly two-thirds
   (`3 * 4 = 2 * 6`).
3. Remaining tenure is always ≤ 5 years, equals 0 at age ≥ 65, and equals 5 for age ≤ 60. -/
theorem irera21_to_42_authority_governance (age : Nat) :
    irera21PecMembers + irera21PcatpMembers + irera21NaMembers + irera21SenateMembers +
      irera21SelectedMembers = irera21TotalMembers ∧
    irera21TotalMembers < 2 * irera21Quorum ∧
    3 * irera21Quorum = 2 * irera21TotalMembers ∧
    irera23RemainingAuthorityTenureYears age ≤ 5 ∧
    (65 ≤ age → irera23RemainingAuthorityTenureYears age = 0) ∧
    (age ≤ 60 → irera23RemainingAuthorityTenureYears age = 5) ∧
    irera30DisposalDays = 60 ∧
    irera42RectificationYears = 2 := by
  refine ⟨rfl, by decide +kernel, rfl, Statutes.z_min_le_left 5 (65 - age), ?_, ?_, rfl, rfl⟩
  · intro h65
    dsimp only [irera23RemainingAuthorityTenureYears, irera23MaxTermYears, irera22SuperannuationAge]
    rw [z_sub_eq_zero_of_le h65]
    exact z_min_eq_right (Nat.zero_le 5)
  · intro h60
    dsimp only [irera23RemainingAuthorityTenureYears, irera23MaxTermYears, irera22SuperannuationAge]
    have h5 : 5 ≤ 65 - age := by
      have hsum : age + 5 ≤ 65 := Nat.add_le_add_right h60 5
      have hsub : age + 5 - age ≤ 65 - age := Nat.sub_le_sub_right hsum age
      rw [Nat.add_comm age 5, z_add_sub_cancel] at hsub
      exact hsub
    exact z_min_eq_left h5

def ireraS51to53Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Sections 51, 52(3), and 53(1)"
    pdfFile := ireraPdf
    pdfPage := 37
    verbatim := "51. Composition of Appellate Tribunal.__ The each bench of the Appellate Tribunal shall consist of three Members. | (3) The Chairperson or a Member of the Tribunal, as the case may be, shall not be below the age of sixty years. | 53. Term of Office of Chairperson and Members.__ (1) The Chairperson of the Appellate Tribunal or a Member of the Appellate Tribunal shall hold office, as such for a term not exceeding five years from the date on which he enters upon his office, but shall not be eligible for re-appointment: Provided that the Chairperson or member of the Tribunal, he shall not hold office after he has attained the age of sixty-five years." }

def ireraS59S60p39Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 59(3) and Section 60(2)"
    pdfFile := ireraPdf
    pdfPage := 39
    verbatim := "(3) Where a developer files an appeal with the Appellate Tribunal against a case which had been decided in favour of an allottee by any forum or the Authority, it shall not be entertained, without the developer first having deposited with the Appellate Tribunal at least thirty per cent of the penalty, or such higher percentage as may be determined by the Appellate Tribunal, or the total amount to be paid to the allottee including interest and compensation imposed on him, if any, or with both, as the case may be, before the said appeal is heard. | (2) Every appeal made under sub-section (1) shall be preferred within a period of sixty days from the date on which a copy of the direction or order or decision made by the Authority or the inquiry officer is received by the Federal Government or the an authority empowered by law or the aggrieved person and it shall be in such form and accompanied by such fee, as may be prescribed: Provided that the Appellate Tribunal may entertain any appeal after the expiry of sixty days if it is satisfied that there was sufficient cause for not filling it within that period." }

def ireraS60p40Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 60(5)"
    pdfFile := ireraPdf
    pdfPage := 40
    verbatim := "(5) The appeal preferred under sub-section (1), shall be dealt with by it as expeditiously as possible and endeavor shall be made by it to dispose of the appeal within a period of sixty days from the date of receipt of appeal: Provided that where any such appeal could not be disposed of within the said period of sixty days, the Appellate Tribunal shall record its reasons in writing for not disposing of the appeal within that period." }

def ireraS61p41Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 61(5)"
    pdfFile := ireraPdf
    pdfPage := 41
    verbatim := "(5) The application for adjudging compensation under sub-section (1), shall be dealt with by the inquiry officer as expeditiously as possible and dispose of the same within a period of sixty days from the date of receipt of the application: Provided that where any such application could not be disposed of within the said period of sixty days, the inquiry officer shall record his reasons in writing for not disposing of the application within that period." }

def ireraS73p43Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 73(1)"
    pdfFile := ireraPdf
    pdfPage := 43
    verbatim := "73. Appeal to High Court.__ (1) Any person aggrieved by any decision or order of the Appellate Tribunal, may, file an appeal to the Islamabad High Court, within a period of sixty days from the date of communication of the decision or order of the Appellate Tribunal, to him, on any one or more of the grounds specified in section 100 of the Code of Civil Procedure, 1908" }

def ireraS73p44Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 73(1), proviso"
    pdfFile := ireraPdf
    pdfPage := 44
    verbatim := "Provided that the Islamabad High Court may entertain the appeal after the expiry of the said period of sixty days, if it is satisfied that the appellant was prevented by sufficient cause from preferring the appeal in time." }

/-- Appellate Tribunal composition, age band, pre-deposit floor, and uniform 60-day clocks. -/
def irera51BenchMembers : Nat := 3
def irera52TribunalMinAge : Nat := 60
def irera53TribunalMaxAge : Nat := 65
def irera53TribunalMaxTermYears : Nat := 5
def irera59DeveloperAppealMinDepositPct : Nat := 30
def irera60TribunalAppealDays : Nat := 60
def irera60TribunalDisposalDays : Nat := 60
def irera61InquiryOfficerDisposalDays : Nat := 60
def irera73HighCourtAppealDays : Nat := 60

/-- ss. 52(3) & 53(1): eligible age window for Appellate Tribunal Chairperson/Members (`60 ≤ age < 65`
for active tenure before attaining 65). -/
def irera52TribunalAgeEligible (age : Nat) : Bool :=
  decide (irera52TribunalMinAge ≤ age) && decide (age < irera53TribunalMaxAge)

/-- s. 59(3) — **minimum 30% penalty pre-deposit floor only**: a developer's appeal against a
decision in favour of an allottee is not entertained unless the developer first deposits at least
30% of the penalty (`30 * penalty ≤ 100 * deposit`). Not modelled: the Tribunal may fix a
**higher percentage**, and the deposit may instead (or also) have to cover the **total amount to
be paid to the allottee**, including interest and compensation; satisfying this floor is
therefore necessary but not always sufficient. -/
def irera59PenaltyPreDepositMeetsFloor (deposit penalty : Nat) : Prop :=
  irera59DeveloperAppealMinDepositPct * penalty ≤ 100 * deposit

/-- **IRERA ss. 51–53, 59–61, 73:**
1. The Appellate Tribunal's statutory age band `[60, 65)` spans exactly `65 - 60 = 5` years,
   matching the 5-year non-renewable maximum term; age 59 and age 65 are excluded.
2. The 30% developer appeal pre-deposit floor (a minimum; the Tribunal may require more) is
   equivalent to `3 * penalty ≤ 10 * deposit`.
3. Every adjudication and appeal clock in IRERA (Authority s. 30(4), Tribunal appeal s. 60(2),
   Tribunal disposal s. 60(5), Inquiry Officer s. 61(5), High Court appeal s. 73(1)) is
   uniformly 60 days. These are **ordinary periods, not absolute bars**: the Tribunal (s. 60(2)
   proviso) and the High Court (s. 73(1) proviso) may entertain a late appeal on sufficient cause,
   and under ss. 30(4), 60(5) and 61(5) a disposal beyond 60 days only requires the forum to
   record its reasons in writing. -/
theorem irera51_to_73_tribunal_predeposit_and_60_day_clocks (deposit penalty : Nat) :
    irera51BenchMembers = 3 ∧
    irera53TribunalMaxAge - irera52TribunalMinAge = irera53TribunalMaxTermYears ∧
    irera52TribunalAgeEligible 59 = false ∧
    irera52TribunalAgeEligible 60 = true ∧
    irera52TribunalAgeEligible 65 = false ∧
    (irera59PenaltyPreDepositMeetsFloor deposit penalty ↔ 3 * penalty ≤ 10 * deposit) ∧
    irera30DisposalDays = 60 ∧
    irera60TribunalAppealDays = 60 ∧
    irera60TribunalDisposalDays = 60 ∧
    irera61InquiryOfficerDisposalDays = 60 ∧
    irera73HighCourtAppealDays = 60 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [irera59PenaltyPreDepositMeetsFloor, irera59DeveloperAppealMinDepositPct]
  constructor
  · intro h
    have h1 : 10 * (3 * penalty) ≤ 10 * (10 * deposit) := by
      rw [← Statutes.z_mul_assoc, ← Statutes.z_mul_assoc]
      exact h
    exact z_le_of_mul_le_mul_left (by decide +kernel) h1
  · intro h
    have h1 : 10 * (3 * penalty) ≤ 10 * (10 * deposit) := z_mul_le_mul_left 10 h
    rw [← Statutes.z_mul_assoc, ← Statutes.z_mul_assoc] at h1
    exact h1

def ireraS43p34Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 43(1)"
    pdfFile := ireraPdf
    pdfPage := 34
    verbatim := "43. Punishment for non-registration by a Developer.__ (1) If any developer is working without having valid registration with the Authority or when his registration has been revoked by the Authority, his such working shall be considered an offence punishable with a penalty which may extend up to ten per cent of the estimated cost of the real estate project as determined by the Authority and the Authority may sentence such developer to six months imprisonment." }

def ireraS43to47p35Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Sections 43(2), 44, 46, and 47"
    pdfFile := ireraPdf
    pdfPage := 35
    verbatim := "(2) If any developer does not comply with his duties and undertakings to the allottee and the authority and does not comply with the orders, decisions or directions issued by the Authority, he shall be punishable with imprisonment for a term which may extend up to three years or with fine which may extend up to a further ten percent of the estimated cost of the real estate project, or with both | 44. Penalty for providing false information.__ If any developer provides false information or contravenes the provisions of section 4, he shall be liable to a penalty which may extend up to five percent of the estimated cost of the real estate project, as determined by the Authority. | 46. Penalty for failure to comply with orders of Authority by Developer.__ If any developer, who fails to comply with, or contravenes any of the orders or directions of the Authority, he shall be liable to a penalty for every day during which such default continues, which may cumulatively extend up to five per cent, of the estimated cost of the real estate project as determined by the Authority. | 47. Penalty for failure to comply with orders of Authority by allottee.__ If any allottee, who fails to comply with, or contravenes any of the orders, decisions or directions of the Authority he shall be liable to a penalty for the period during which such default continues, which may cumulatively extend up to five percent of the plot, apartment or building cost, as the case may be, as determined by the Authority." }

def ireraS48S49p36Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Section 48(3) and proviso, and Section 49 and proviso"
    pdfFile := ireraPdf
    pdfPage := 36
    verbatim := "(3) Where any contravention of this Act has been committed by a Developer, a local authority, a local Government or a body corporate or institution and it appears from the relevant documents that such offence has been committed with the consent or connivance of or is attributed to any negligence on the part of any director, partner, manager, secretary or other officer of the body corporate or institution such director, partner, manager, secretary or other officer of the body corporate or institution, shall be deemed guilty of such contravention along with the body corporate or institution and shall be an offence punishable by the Authority by a sentence of imprisonment for a term which may extend to one year but shall not be less than six months, or with fine which may extend to Five Hundred Thousand Rupees: | Provided that in the case of a company as defined under the Companies Act, 2017 (XIX of 2017), only its Chief Executive shall be liable under this section. | 49. Compounding of Offences.__ Notwithstanding anything contained in the Code of Criminal Procedure, if any person is punished with imprisonment under this Act, the punishment may, either before or after the institution of the prosecution, be compounded by the court on such terms and conditions and on payment of such sums as may be prescribed: Provided that the sum prescribed shall not, in any case, exceed the maximum amount of the fine which may be imposed for the offence so compounded." }

def ireraS69to72p43Text : StatutoryText :=
  { act := "Islamabad Real Estate (Regulation and Development) Act, 2020 (Act No. I of 2021)"
    citation := "Sections 69, 70, 71, and 72"
    pdfFile := ireraPdf
    pdfPage := 43
    verbatim := "69. Penalty for failure to comply with orders of Appellate Tribunal by Developer.__ If any developer, who fails to comply with, or contravenes any of the orders, decisions or directions of the Appellate Tribunal, he shall be punishable with imprisonment for a term which may extend up to three years or with fine for every day during which such default continues, which may cumulatively extend up to ten percent of the estimated cost of the real estate project, or with both. 70. Penalty for failure to comply with orders of Appellate Tribunal by Real Estate Agent.__ If any real estate agent, who fails to comply with, or contravenes any of the orders or directions of the Authority, he shall be liable to a penalty for every day during which such default continues, which may cumulatively extend up to five per cent of the estimated cost of plot, apartment or building, as the case may be, of the real estate project, for which the sale or purchase has been facilitated and as determined by the Authority. 71. Penalty for failure to comply with orders of Appellate Tribunal by Real Estate Agent.__ If any real estate agent, who fails to comply with, or contravenes any of the orders, decisions or directions of the Appellate Tribunal, he shall be punishable with imprisonment for a term which may extend up to one year or with fine for every day during which such default continues, which may cumulatively extend up to ten percent of the estimated cost of plot, apartment or building, as the case may be, of the real estate project, for which the sale or purchase has been facilitated, or with both. 72. Penalty for failure to comply with orders of Appellate Tribunal by allottee.__ If any allottee, who fails to comply with, or contravenes any of the orders or directions of the Appellate Tribunal, as the case may be, he shall be punishable with imprisonment for a term which may extend up to one year or with fine for every day during which such default continues, which may cumulatively extend up to ten percent of the plot, apartment or building cost, as the case may be, or with both." }

/-- Regulated actors and issuing forums for IRERA continuing-default penalties. -/
inductive IreraActor where
  | developer
  | realEstateAgent
  | allottee
  deriving DecidableEq, Repr

inductive IreraOrderForum where
  | authority
  | appellateTribunal
  deriving DecidableEq, Repr

/-- Exact continuing-default cumulative percentage ceiling under IRERA ss. 46, 47, 69, 70, 71, 72.
Note: s. 70's operative text penalizes non-compliance with orders of the *Authority* (5% cap),
while s. 71 penalizes non-compliance with orders of the *Appellate Tribunal* (10% cap). -/
def ireraContinuingDefaultCapPct (actor : IreraActor) (forum : IreraOrderForum) : Nat :=
  match actor, forum with
  | .developer, .authority => 5
  | .realEstateAgent, .authority => 5
  | .allottee, .authority => 5
  | .developer, .appellateTribunal => 10
  | .realEstateAgent, .appellateTribunal => 10
  | .allottee, .appellateTribunal => 10

/-- Maximum imprisonment (in months) for continuing non-compliance under ss. 46, 47, 69–72 ONLY.
Under ss. 69, 71 and 72 the Court may impose imprisonment OR fine OR both (not a mandatory
cumulation). The `0` for Authority orders reflects only ss. 46–47: s. 43(2) is a separate trigger
under which a developer who fails to comply with his duties and undertakings and with the
Authority's orders is punishable with imprisonment up to 3 years, or a further 10% fine, or
both. -/
def ireraContinuingDefaultMaxJailMonths (actor : IreraActor) (forum : IreraOrderForum) : Nat :=
  match actor, forum with
  | _, .authority => 0
  | .developer, .appellateTribunal => 36
  | .realEstateAgent, .appellateTribunal => 12
  | .allottee, .appellateTribunal => 12

/-- Additional IRERA penalty ceilings (ss. 43, 44, 48(3)–(4), 49).
* s. 43(1): penalty up to 10% of estimated project cost, and "the Authority may sentence such
  developer to six months imprisonment" (the text says "to six months", not "up to");
* s. 43(2): separate failure-of-duties/non-compliance trigger — imprisonment up to 3 years, or a
  further fine up to 10%, or both;
* s. 48(3)–(4): officers — imprisonment of 6 months to 1 year, or fine up to Rs. 500,000; by the
  s. 48(3) proviso, for a company as defined in the Companies Act, 2017 only its Chief Executive
  is liable. -/
def irera43NonRegMaxPct : Nat := 10
def irera43NonRegMaxJailMonths : Nat := 6
def irera43NonComplianceFurtherMaxPct : Nat := 10
def irera43NonComplianceMaxJailMonths : Nat := 36
def irera44FalseInfoMaxPct : Nat := 5
def irera48OfficerMinJailMonths : Nat := 6
def irera48OfficerMaxJailMonths : Nat := 12
def irera48OfficerMaxFineRupees : Nat := 500000

/-- s. 49: where a person is punished with **imprisonment** under the Act, the punishment may be
compounded **by the court**, before or after institution of the prosecution, on prescribed terms
and conditions and on payment of prescribed sums; by the proviso, a compounding sum is lawful only
if it does not exceed the statutory maximum fine for the compounded offence. -/
def irera49CompoundingSumLawful (compoundingSum maxOffenceFine : Nat) : Prop :=
  compoundingSum ≤ maxOffenceFine

/-- **IRERA penalty hierarchy (ss. 43, 44, 46–49, 69–72):**
1. For EVERY actor (developer, real estate agent, allottee), non-compliance with an Appellate
   Tribunal order carries exactly DOUBLE the percentage penalty cap of non-compliance with an
   Authority order (`10% = 2 * 5%`), and exposes the actor to fine and/or imprisonment (ss. 69,
   71, 72: imprisonment OR fine OR both; up to `36` months for developers, `12` months for agents
   and allottees), whereas ss. 46–47 provide a percentage penalty only.
2. Combined non-registration (s. 43(1)) and the separate s. 43(2) failure-of-duties/non-compliance
   trigger exposes a developer to up to `20%` of estimated project cost (`10% + a further 10%`).
3. Officer liability under s. 48(3)–(4) carries imprisonment of at least 6 and at most 12 months,
   or a fine up to Rs. 500,000; and a sum for compounding imprisonment by the court under s. 49 can
   never exceed the offence's fine cap. -/
theorem irera_penalty_hierarchy (actor : IreraActor) (compSum maxFine : Nat) :
    ireraContinuingDefaultCapPct actor .appellateTribunal =
      2 * ireraContinuingDefaultCapPct actor .authority ∧
    ireraContinuingDefaultMaxJailMonths actor .authority = 0 ∧
    0 < ireraContinuingDefaultMaxJailMonths actor .appellateTribunal ∧
    irera43NonRegMaxPct + irera43NonComplianceFurtherMaxPct = 20 ∧
    irera44FalseInfoMaxPct = 5 ∧
    irera48OfficerMinJailMonths ≤ irera48OfficerMaxJailMonths ∧
    irera48OfficerMaxFineRupees = 500000 ∧
    (maxFine < compSum → ¬ irera49CompoundingSumLawful compSum maxFine) := by
  cases actor <;>
  exact ⟨rfl, rfl, by decide +kernel, rfl, rfl, by decide +kernel, rfl,
         fun hlt hle => z_not_le_of_lt hlt hle⟩

/-! ## Part 7 — Cross-Statute Comparative Invariants -/

/-- **Cross-statute appeal-clock ordering across federal property & commerce tribunals:**
Overseas Pakistanis Property Special Court (15 days, OPPA s. 10(1)) <
Cantonments Rent Controller (30 days, CRRA s. 24(1)) <
Islamabad Real Estate Appellate Tribunal & High Court (60 days, IRERA ss. 60(2), 73(1)),
forming an exact geometric doubling sequence (`15, 30, 60`). -/
theorem cross_statute_appeal_clock_doubling :
    oppa10AppealMaxDays = 15 ∧
    crra24AppealDays = 2 * oppa10AppealMaxDays ∧
    irera60TribunalAppealDays = 2 * crra24AppealDays ∧
    irera73HighCourtAppealDays = irera60TribunalAppealDays :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Cross-statute attestation floor:** TPA mortgages effected by the registered-instrument route
(s. 59 — the floor does not apply to the delivery or title-deed routes), TPA immoveable gifts under
the Chapter VII formality gate (s. 123, subject to the s. 129 Muslim-law saving), and Guardians and
Wards Act willingness declarations (s. 10(3)) all require at least 2 attesting witnesses. -/
theorem cross_statute_two_witness_floor :
    tpa59MinAttestingWitnesses = 2 ∧
    tpa123GiftMinWitnesses = 2 ∧
    gwa10DeclarationMinWitnesses = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- **Cross-statute pre-agreement / security / pre-deposit / escrow percentage ladder:**
TPA receiver's appointment-rate commission cap (`5%`, s. 69A(6)) < TPA default interest absent a
contrary contract (`9%`, s. 72) <
OPPA leave security floor (`10%`, s. 7(9)) = IRERA pre-agreement advance cap (`10%`, s. 13(1)) <
CRRA fair-rent increase cap (`25%`, s. 7(4)) <
IRERA developer appeal pre-deposit minimum floor (`30%`, s. 59(3)) <
IRERA scheduled-bank escrow floor (`70%`, s. 4(2)(m)(iv)). -/
theorem cross_statute_percentage_ladder :
    tpa69AMaxCommissionPct < tpa72DefaultInterestPct ∧
    tpa72DefaultInterestPct < oppa7MinSecurityPct ∧
    oppa7MinSecurityPct = irera13MaxPreAgreementAdvancePct ∧
    irera13MaxPreAgreementAdvancePct < crra7MaxFairRentIncreasePct ∧
    crra7MaxFairRentIncreasePct < irera59DeveloperAppealMinDepositPct ∧
    irera59DeveloperAppealMinDepositPct < irera4EscrowMinPct := by
  decide +kernel

end Statutes.SpecialPropertyAndCommerce
