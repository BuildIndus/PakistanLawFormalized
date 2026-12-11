import Statutes.Source

/-! # Utilities, Engineering, Maritime & Technical-Standards Statutes
Formalization of exact licensing / registration / inspection clocks, governance compositions,
quorums and terms, notice periods and penalty ceilings, read directly from the official
primary-source PDFs of six federal statutes:
1. Electricity Act, 1910 (IX of 1910) — purchase-option periods (s. 7), street-work notice clocks
   (ss. 13–17), seven *clear* days' disconnection notice (s. 24), 90-day meter-dispute decision
   (s. 26(6)), 250-watt / 100-person notice rule (s. 30), Federal Electricity Board (s. 36A),
   penalty ceilings (ss. 37, 39–47)
2. Agricultural Pesticides Ordinance, 1971 (II of 1971) — registration effective to 30 June of the
   third following year (s. 6), three-year renewal (s. 8), three-portion sampling and the 30-day
   window to controvert the analyst (ss. 17–18), first / subsequent offence bands (s. 21)
3. Boilers and Pressure Vessels Ordinance, 2002 (CXXI of 2002) — 15-day examination, 30-day
   registration and 12-month certificate clocks (ss. 7–8), appeal clocks (ss. 8(7), 11, 17),
   13-member Board with a quorum of seven (ss. 25, 28), penalty ceilings (ss. 19–23)
4. Weights and Measures (International System) Act, 1967 (V of 1967) — units fixed by ss. 2–5, the
   power-of-ten rule for secondary units (s. 7), five-year verification (s. 11), First Schedule
   conversion rates, penalty ceilings (ss. 22, 24, 41)
5. Pakistan Merchant Shipping Ordinance, 2001 (LII of 2001) — sixty-four shares (s. 17), registry
   exemptions (s. 15), minimum ages (ss. 2(60), 110–112), wages and allotment (ss. 154, 168),
   collision apportionment (s. 419), tonnage limitation of liability in units of account
   (ss. 541–543)
6. Pakistan Engineering Council Act, 1975 (V of 1976) — sixty-six-member Governing Body and its
   thirty-per-cent quorum (s. 9), three-year terms capped at two consecutive terms (ss. 4, 9),
   registration, appeal and inquiry clocks (ss. 16–22), penalty ceilings (s. 27)

What the PDFs do NOT contain is recorded rather than invented:
* Electricity Act: s. 26(6) fixes a *ninety-day* decision period for the Electric Inspector (not a
  six-month limit), and s. 36(3) gives an appeal from an Electric Inspector without fixing any
  period for it. Section 39(1) is printed "three ears" (sic); s. 39A reads "three years".
* Pesticides Ordinance: the only reporting clock is the thirty days of s. 18(3) — there is no
  sixty-day clock; s. 10(2) is printed "convicted of not less than offences" with the number of
  convictions missing; the sub-standard "subsequent offence" fine in s. 21(2)(b) has no rupee
  ceiling.
* Weights and Measures Act: s. 35 ("Appeal") and the penalty sections 20, 21, 29 and 30 were
  omitted by Ordinance XVI of 1978, so the Act as printed has no appeal clock; the First Schedule
  prints "1 inch = 0.0255 metre (exact)", which disagrees with its own foot, yard and mile rows.
* Merchant Shipping Ordinance: the PDF contains no two-year limitation period for collision or
  salvage claims; salvage disputes are allocated by amount only (s. 526(5)).
* Boilers Ordinance: s. 28 requires manufacturers to be represented in the Board's quorum, yet
  s. 25 as printed gives both clause (e) and clause (f) to "users" and names no manufacturers' seat.

All theorems are kernel-checked with zero axioms. -/

namespace Statutes.UtilitiesAndResources

private def electricityPdf : String :=
  "pdfs/administratorb4d981a750b5ae6c46c9351d22217c0e-1ec477d1267e.pdf"

private def pesticidesPdf : String :=
  "pdfs/administrator4885b870ed8d993fd7c01e46294a9251-0afc9772a539.pdf"

private def boilersPdf : String :=
  "pdfs/administrator759e85ec2083ce64bf6ee8e30f6d4519-8b3680049456.pdf"

private def weightsPdf : String :=
  "pdfs/administrator73bab03e326bc445d88192ab8cbc16e7-79aa40e7c9bb.pdf"

private def shippingPdf : String :=
  "pdfs/administrator0506da23281ece11e55cd37fe1f0c072-5b315b2f7ae7.pdf"

private def pecPdf : String :=
  "pdfs/administratord516d60c34ec57d45ade11224bd15922-13710f21718b.pdf"

/-! ## 0. Shared constructive helpers (zero-axiom) -/

private theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact h
  · rfl

private theorem band_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

private theorem mul_right_cancel' {a b c : Nat} (hc : 0 < c) (h : a * c = b * c) : a = b :=
  Nat.le_antisymm (Nat.le_of_mul_le_mul_right (Nat.le_of_eq h) hc)
    (Nat.le_of_mul_le_mul_right (Nat.le_of_eq h.symm) hc)

private theorem min_le_min_right' {a b : Nat} (c : Nat) (h : a ≤ b) : min a c ≤ min b c := by
  rw [Nat.min_def, Nat.min_def]
  by_cases h1 : a ≤ c
  · by_cases h2 : b ≤ c
    · rw [if_pos h1, if_pos h2]; exact h
    · rw [if_pos h1, if_neg h2]; exact h1
  · have h2 : ¬ b ≤ c := fun hb => h1 (Nat.le_trans h hb)
    rw [if_neg h1, if_neg h2]; exact Nat.le_refl c

/-- "Not less than `n` days' notice": the act may be done on day `servedOn + n` or later. -/
def noticeGiven (n servedOn actOn : Nat) : Bool := decide (servedOn + n ≤ actOn)

/-- "Not less than `n` *clear* days' notice": `n` whole days must lie strictly between the day of
service and the day of the act, both of which are excluded. -/
def clearNoticeGiven (n servedOn actOn : Nat) : Bool := decide (servedOn + n < actOn)

theorem notice_on_nth_day (n s : Nat) : noticeGiven n s (s + n) = true :=
  decide_eq_true (Nat.le_refl (s + n))

/-- Under a clear-days notice the `n`-th day after service is still too early. -/
theorem clear_notice_not_on_nth_day (n s : Nat) : clearNoticeGiven n s (s + n) = false :=
  decide_eq_false (Nat.lt_irrefl (s + n))

/-- The earliest lawful day under a clear-days notice is day `n + 1` after service. -/
theorem clear_notice_earliest_day (n s : Nat) : clearNoticeGiven n s (s + n + 1) = true :=
  decide_eq_true (Nat.lt_succ_self (s + n))

theorem clear_notice_too_early {n s a : Nat} (h : a ≤ s + n) : clearNoticeGiven n s a = false :=
  decide_eq_false (Nat.not_lt_of_ge h)

/-- A clear-days notice is always at least as long as an ordinary notice of the same number. -/
theorem clear_notice_implies_notice {n s a : Nat} (h : clearNoticeGiven n s a = true) :
    noticeGiven n s a = true :=
  decide_eq_true (Nat.le_of_lt (of_decide_eq_true h))

/-- Ceiling of a base fine plus a per-day fine over `days` days of continuing contravention. -/
def continuingCap (base perDay days : Nat) : Nat := base + perDay * days

theorem continuingCap_zero (base perDay : Nat) : continuingCap base perDay 0 = base := rfl

theorem continuingCap_mono (base perDay : Nat) {d e : Nat} (h : d ≤ e) :
    continuingCap base perDay d ≤ continuingCap base perDay e :=
  Nat.add_le_add_left (Nat.mul_le_mul_left perDay h) base

/-- Each further day of continuing contravention raises the ceiling by exactly the daily rate. -/
theorem continuingCap_succ (base perDay d : Nat) :
    continuingCap base perDay (d + 1) = continuingCap base perDay d + perDay := by
  unfold continuingCap
  rw [Nat.mul_succ, Nat.add_assoc]

/-- A statutory period expressed in the unit the statute itself uses. -/
inductive Period
  | hours (n : Nat)
  | days (n : Nat)
  | weeks (n : Nat)
  | months (n : Nat)
  | years (n : Nat)
  deriving Repr, DecidableEq

/-- Calendar months. -/
inductive Month
  | january | february | march | april | may | june
  | july | august | september | october | november | december
  deriving Repr, DecidableEq

/-- The month's number in the calendar year (January = 1 … December = 12). -/
def Month.number : Month → Nat
  | .january => 1 | .february => 2 | .march => 3 | .april => 4 | .may => 5 | .june => 6
  | .july => 7 | .august => 8 | .september => 9 | .october => 10 | .november => 11 | .december => 12

theorem month_number_range (m : Month) : 1 ≤ m.number ∧ m.number ≤ 12 := by
  cases m <;> exact ⟨by decide, by decide⟩


/-! ## 1. Electricity Act, 1910 (IX of 1910) -/

/-! ### 1.1 Licences: objections, revocation and compulsory purchase (ss. 3–11) -/

def elec3ObjectionsText : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 3(2)(a)(i), proviso"
    pdfFile := electricityPdf
    pdfPage := 7
    verbatim := "Provided that no objection shall be so considered unless it is received before the expiration of three months from the date of the first publication of such notice as aforesaid" }

/-- Objections to a licence application are considered only if received within three months of the
first publication of the notice (s. 3(2)(a)(i), proviso). -/
def elecLicenceObjectionMonths : Nat := 3

theorem elec_s3_objection_window : elecLicenceObjectionMonths = 3 := rfl

def elec4Sub2Text : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 4(2)"
    pdfFile := electricityPdf
    pdfPage := 9
    verbatim := "impose on the licensee a penalty, not exceeding ten thousand rupees, and permit the license to remain in force" }

/-- Ceiling of the penalty the Provincial Government may impose instead of revoking (s. 4(2)). -/
def elecPenaltyInLieuOfRevocationCap : Nat := 10000

def elecPenaltyInLieuLawful (rupees : Nat) : Bool := decide (rupees ≤ elecPenaltyInLieuOfRevocationCap)

theorem elec_s4_2_penalty_cap :
    elecPenaltyInLieuLawful 10000 = true ∧ elecPenaltyInLieuLawful 10001 = false := by
  decide

def elec5bText : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 5(b)"
    pdfFile := electricityPdf
    pdfPage := 9
    verbatim := "the local authority may, within three months after the service of the notice" }

def elec5fText : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 5(f), proviso"
    pdfFile := electricityPdf
    pdfPage := 10
    verbatim := "Provided that, if the licensee does not exercise such option within a period of six months from the date on which the same became exercisable" }

/-- After revocation the local authority has three months from service of the notice to require a
sale (s. 5(b)); a licensee left with the undertaking has six months to dispose of it before the
works may be removed from the streets (s. 5(f), proviso). -/
def elecLocalAuthorityElectionMonths : Nat := 3

def elecDisposalOptionMonths : Nat := 6

theorem elec_s5_clocks : elecLocalAuthorityElectionMonths = 3 ∧ elecDisposalOptionMonths = 6 :=
  ⟨rfl, rfl⟩

def elec7Sub1Text : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 7(1)"
    pdfFile := electricityPdf
    pdfPage := 11
    verbatim := "the local authority shall, on the expiration of such period, not exceeding fifty years, and of every such subsequent period, not exceeding twenty years, as shall be specified in this behalf in the license, have the option of purchasing the undertaking | Provided also that there shall be added to such value as aforesaid such percentage, if any, not exceeding twenty per centum on that value as may be specified in the license, on account of compulsory purchase." }

/-- Longest first purchase-option period a licence may specify (s. 7(1)). -/
def elecFirstOptionMaxYears : Nat := 50

/-- Longest subsequent purchase-option period a licence may specify (s. 7(1)). -/
def elecSubsequentOptionMaxYears : Nat := 20

def elecOptionPeriodsLawful (first subsequent : Nat) : Bool :=
  decide (first ≤ elecFirstOptionMaxYears) && decide (subsequent ≤ elecSubsequentOptionMaxYears)

/-- Years from commencement of the licence at which the `k`-th purchase option arises (`k = 0` is
the first option). -/
def elecOptionYear (first subsequent k : Nat) : Nat := first + subsequent * k

/-- Under lawful periods the `k`-th option arises no later than year `50 + 20k`. -/
theorem elec_s7_option_year_bound {first subsequent : Nat}
    (h : elecOptionPeriodsLawful first subsequent = true) (k : Nat) :
    elecOptionYear first subsequent k ≤ 50 + 20 * k :=
  Nat.add_le_add (of_decide_eq_true (band_left h))
    (Nat.mul_le_mul_right k (of_decide_eq_true (band_right h)))

/-- With the statutory maxima the options fall at years 50, 70, 90, … -/
theorem elec_s7_option_years_at_maxima :
    elecOptionYear 50 20 0 = 50 ∧ elecOptionYear 50 20 1 = 70 ∧ elecOptionYear 50 20 2 = 90 :=
  ⟨rfl, rfl, rfl⟩

/-- The addition on account of compulsory purchase may not exceed twenty per centum of the value
(s. 7(1), second proviso). -/
def elecCompulsoryPurchaseMaxPercent : Nat := 20

def elecPremiumLawful (value premium : Nat) : Bool :=
  decide (premium * 100 ≤ value * elecCompulsoryPurchaseMaxPercent)

/-- A lawful premium is at most one fifth of the value. -/
theorem elec_s7_premium_at_most_one_fifth {value premium : Nat}
    (h : elecPremiumLawful value premium = true) : premium * 5 ≤ value := by
  have h1 : premium * 100 ≤ value * 20 := of_decide_eq_true h
  have h2 : premium * 5 * 20 ≤ value * 20 := by
    rw [z_mul_assoc]
    exact h1
  exact Nat.le_of_mul_le_mul_right h2 (by decide)

/-- Hence the price on a compulsory purchase never exceeds six fifths of the value. -/
theorem elec_s7_price_at_most_six_fifths {value premium : Nat}
    (h : elecPremiumLawful value premium = true) : (value + premium) * 5 ≤ value * 5 + value := by
  rw [z_add_mul]
  exact Nat.add_le_add_left (elec_s7_premium_at_most_one_fifth h) (value * 5)

theorem elec_s7_premium_examples :
    elecPremiumLawful 1000000 200000 = true ∧ elecPremiumLawful 1000000 200001 = false := by
  decide

def elec7Sub4Text : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 7(4)"
    pdfFile := electricityPdf
    pdfPage := 12
    verbatim := "(4) Not less than two years’ notice in writing of any election to purchase under this section shall be served upon the licensee by the local authority" }

/-- Notice of an election to purchase must be served not less than two years ahead (s. 7(4)). -/
def elecPurchaseNoticeYears : Nat := 2

def elecPurchaseNoticeTimely (noticeYear optionYear : Nat) : Bool :=
  decide (noticeYear + elecPurchaseNoticeYears ≤ optionYear)

/-- For the first option the notice must therefore be served by year 48 at the latest. -/
theorem elec_s7_4_first_option_notice_by_year_48 {first subsequent noticeYear : Nat}
    (hp : elecOptionPeriodsLawful first subsequent = true)
    (hn : elecPurchaseNoticeTimely noticeYear (elecOptionYear first subsequent 0) = true) :
    noticeYear ≤ 48 := by
  have h1 : noticeYear + 2 ≤ first + subsequent * 0 := of_decide_eq_true hn
  have h2 : first ≤ 50 := of_decide_eq_true (band_left hp)
  have h3 : noticeYear + 2 ≤ 48 + 2 := Nat.le_trans h1 h2
  exact z_le_of_add_le_add_right h3

def elec11Sub2Text : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 11(2)"
    pdfFile := electricityPdf
    pdfPage := 13
    verbatim := "(2) The licensee shall keep copies of such annual statement at his office, and sell the same to any applicant at a price not exceeding five rupees per copy." }

/-- Maximum price per copy of the licensee's annual statement of accounts (s. 11(2)). -/
def elecAccountsCopyMaxRupees : Nat := 5

theorem elec_s11_2_copy_price : elecAccountsCopyMaxRupees = 5 := rfl

/-! ### 1.2 Works in streets: notice and response clocks (ss. 13–17) -/

def elec13aText : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 13(1)(a)"
    pdfFile := electricityPdf
    pdfPage := 14
    verbatim := "(a) not less than one month before commencing the execution of the works" }

def elec13bToFText : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 13(1)(b)-(f)"
    pdfFile := electricityPdf
    pdfPage := 15
    verbatim := "the licensee may, within one week of receiving such intimation, appeal to the | (c) if the repairing authority fails to give notice in writing of its approval or disapproval to the license within one month, it shall be deemed to have approved of the works, section and plan, and the licensee, after giving not less than forty-eight hours’ notice in writing to the repairing authority, may proceed to carry out the works | he may, within three weeks after the service of the notice under clause (a), serve a requisition upon the licensee | (f) where the works to be executed consist of the laying of any underground service line immediately attached, or intended to be immediately attached, to a distributing main, the licensee shall give to the repairing authority or the owner, as the case may be, not less than forty-eight hours’ notice in writing of his intention to execute such works" }

def elec13gSub3Text : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 13(1)(g), (3)"
    pdfFile := electricityPdf
    pdfPage := 16
    verbatim := "(g) where the works to be executed consist of the repair, renewal or amendment of existing works of which the character or position is not to be altered, the licensee shall, except in cases of emergency, give to the repairing authority, or to the owner, as the case may be, not less than forty-eight hours’ notice in writing of his intention to execute such works | Provided that such aerial line shall be used only until the defect in the underground electric supply-line can be made good, and in no case (unless with the written consent of the | for a period exceeding six weeks, and shall be removed as soon as may be after such defect is removed." }

def elec14aText : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 14(2)(a)"
    pdfFile := electricityPdf
    pdfPage := 16
    verbatim := "(a) not less than one month before commencing any alteration" }

def elec14bfText : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 14(2)(b), (f)"
    pdfFile := electricityPdf
    pdfPage := 17
    verbatim := "(b) within fourteen days after the service of the notice, section and plan upon the owner, the owner may serve upon the operator a requisition | (f) where a statement is served upon the operator under clause (e), he shall, not less than forty-eight hours before the execution of the alteration is required to be commenced, furnish such security" }

def elec15Text : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 15(1)"
    pdfFile := electricityPdf
    pdfPage := 18
    verbatim := "not less than forty-eight hours’ notice in writing before commencing to dig or sink the trench" }

def elec17Text : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 17(1)-(2)"
    pdfFile := electricityPdf
    pdfPage := 19
    verbatim := "A licensee shall, before laying down or placing, within ten yards of any part of any telegraph-line, any electric supply-line or other works | not being either service lines or electric supply-lines for the repair, renewal or amendment of existing works of which the character or position is not to be altered), give not less than ten days notice in writing to the telegraph-authority | Provided that, in case of emergency (which shall be stated by the licensee in writing to the telegraph-authority) arising from defects in any of the electric supply-lines or other works of the licensee, the licensee shall be required to give only such notice as may be possible after the necessity for the proposed new works or alterations has arisen. | the licensee shall, not less than forty-eight hours before commencing the work, serve upon the telegraph-authority a notice in writing of his intention to execute such works." }

/-- The procedural steps of ss. 13–17 that carry a fixed period. -/
inductive WorksStep
  | newWorksNotice             -- s. 13(1)(a): notice before commencing new works
  | appealAgainstDisapproval   -- s. 13(1)(b): licensee's appeal to the Provincial Government
  | deemedApproval             -- s. 13(1)(c): silence of the repairing authority
  | noticeAfterDeemedApproval  -- s. 13(1)(c): notice before proceeding on a deemed approval
  | ownerRequisition           -- s. 13(1)(d): owner's requisition for arbitration
  | serviceLineNotice          -- s. 13(1)(f): underground service line
  | repairNotice               -- s. 13(1)(g): repair, renewal or amendment of existing works
  | alterationNotice           -- s. 14(2)(a): alteration of pipes or wires
  | alterationRequisition      -- s. 14(2)(b): owner's requisition for arbitration
  | alterationSecurity         -- s. 14(2)(f): security and notice where the owner does the work
  | trenchNotice               -- s. 15(1): trench near sewers, pipes or other lines
  | telegraphNotice            -- s. 17(1): works within ten yards of a telegraph-line
  | telegraphServiceLineNotice -- s. 17(2): service line near a telegraph-line
  deriving Repr, DecidableEq

/-- The period the Act attaches to each step. -/
def worksPeriod : WorksStep → Period
  | .newWorksNotice => .months 1
  | .appealAgainstDisapproval => .weeks 1
  | .deemedApproval => .months 1
  | .noticeAfterDeemedApproval => .hours 48
  | .ownerRequisition => .weeks 3
  | .serviceLineNotice => .hours 48
  | .repairNotice => .hours 48
  | .alterationNotice => .months 1
  | .alterationRequisition => .days 14
  | .alterationSecurity => .hours 48
  | .trenchNotice => .hours 48
  | .telegraphNotice => .days 10
  | .telegraphServiceLineNotice => .hours 48

/-- The three one-month clocks of ss. 13–14. -/
theorem elec_ss13_14_one_month_steps :
    worksPeriod .newWorksNotice = .months 1 ∧ worksPeriod .deemedApproval = .months 1 ∧
    worksPeriod .alterationNotice = .months 1 :=
  ⟨rfl, rfl, rfl⟩

/-- Every short-form notice in ss. 13–17 is forty-eight hours. -/
theorem elec_ss13_17_forty_eight_hour_steps :
    worksPeriod .noticeAfterDeemedApproval = .hours 48 ∧ worksPeriod .serviceLineNotice = .hours 48 ∧
    worksPeriod .repairNotice = .hours 48 ∧ worksPeriod .alterationSecurity = .hours 48 ∧
    worksPeriod .trenchNotice = .hours 48 ∧ worksPeriod .telegraphServiceLineNotice = .hours 48 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem elec_ss13_17_response_windows :
    worksPeriod .appealAgainstDisapproval = .weeks 1 ∧ worksPeriod .ownerRequisition = .weeks 3 ∧
    worksPeriod .alterationRequisition = .days 14 ∧ worksPeriod .telegraphNotice = .days 10 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- No other step of ss. 13–17 is a forty-eight-hour step. -/
theorem elec_ss13_17_forty_eight_hour_steps_exhaustive (s : WorksStep) (h : worksPeriod s = .hours 48) :
    s = .noticeAfterDeemedApproval ∨ s = .serviceLineNotice ∨ s = .repairNotice ∨
    s = .alterationSecurity ∨ s = .trenchNotice ∨ s = .telegraphServiceLineNotice := by
  cases s
  case noticeAfterDeemedApproval => exact Or.inl rfl
  case serviceLineNotice => exact Or.inr (Or.inl rfl)
  case repairNotice => exact Or.inr (Or.inr (Or.inl rfl))
  case alterationSecurity => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  case trenchNotice => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  case telegraphServiceLineNotice => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  all_goals exact Period.noConfusion h

/-- The owner's three-week requisition window (s. 13(1)(d)) closes before the licensee's
one-month notice (s. 13(1)(a)) can expire, whatever the length of the calendar month. -/
theorem elec_s13_requisition_window_inside_notice (monthDays : Nat) (h : 28 ≤ monthDays) :
    3 * 7 < monthDays :=
  Nat.lt_of_lt_of_le (by decide) h

/-- Likewise the fourteen-day requisition window of s. 14(2)(b) lies inside the one-month notice. -/
theorem elec_s14_requisition_window_inside_notice (monthDays : Nat) (h : 28 ≤ monthDays) :
    14 < monthDays :=
  Nat.lt_of_lt_of_le (by decide) h

/-- An emergency aerial line may not be used for more than six weeks without the Provincial
Government's written consent (s. 13(3), proviso). -/
def elecEmergencyAerialLineMaxWeeks : Nat := 6

def elecEmergencyAerialLineLawful (daysInUse : Nat) (writtenConsent : Bool) : Bool :=
  writtenConsent || decide (daysInUse ≤ elecEmergencyAerialLineMaxWeeks * 7)

theorem elec_s13_3_six_weeks :
    elecEmergencyAerialLineLawful 42 false = true ∧ elecEmergencyAerialLineLawful 43 false = false ∧
    elecEmergencyAerialLineLawful 43 true = true := by
  decide

/-- Proximity threshold (in yards) for the ten-day telegraph-authority notice under s. 17(1). -/
def elecTelegraphProximityYards : Nat := 10

/-- Whether s. 17(1)'s ten-day advance written notice to the telegraph-authority is required.
It applies only to non-excluded works within ten yards of a telegraph-line; excluded are:
* service lines (governed instead by s. 17(2)'s 48-hour written notice),
* electric supply-lines for the repair, renewal or amendment of existing works of which the
  character or position is not to be altered, and
* emergencies arising from defects in the licensee's electric supply-lines or other works
  (s. 17(1), proviso, requiring only such notice as may be possible after the necessity has arisen). -/
def elecTelegraphNoticeRequired (distanceYards : Nat)
    (serviceLine unalteredRepairOrRenewal emergency : Bool) : Bool :=
  !serviceLine && !unalteredRepairOrRenewal && !emergency &&
    decide (distanceYards ≤ elecTelegraphProximityYards)

theorem elec_s17_ten_yards :
    elecTelegraphNoticeRequired 10 false false false = true ∧
    elecTelegraphNoticeRequired 11 false false false = false := by
  decide

/-- Service lines, unaltered repair/renewal works, and defect emergencies are all excluded from the
s. 17(1) ten-day advance notice (service lines instead take the 48-hour notice of s. 17(2)). -/
theorem elec_s17_exclusions (d : Nat) (a b : Bool) :
    elecTelegraphNoticeRequired d true a b = false ∧
    elecTelegraphNoticeRequired d a true b = false ∧
    elecTelegraphNoticeRequired d a b true = false := by
  refine ⟨rfl, ?_, ?_⟩
  · cases a <;> rfl
  · cases a <;> cases b <;> rfl

def elec16Text : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 16(1)(d)"
    pdfFile := electricityPdf
    pdfPage := 19
    verbatim := "(d) after reinstating and making good the soil or pavement, or the sewer, drain or tunnel broken or opened up, keep the same in good repair for three months and for any further period, not exceeding nine months, during which subsidence continues." }

/-- Months for which a reinstated street must be kept in good repair (s. 16(1)(d)): three months,
plus any further period of continuing subsidence not exceeding nine months. -/
def elecReinstatementRepairMonths (subsidenceMonths : Nat) : Nat := 3 + min subsidenceMonths 9

theorem elec_s16_repair_at_least_three_months (s : Nat) : 3 ≤ elecReinstatementRepairMonths s :=
  Nat.le_add_right 3 (min s 9)

/-- The repair obligation never runs beyond twelve months in all. -/
theorem elec_s16_repair_at_most_twelve_months (s : Nat) : elecReinstatementRepairMonths s ≤ 12 :=
  Nat.add_le_add_left (z_min_le_right s 9) 3

theorem elec_s16_repair_examples :
    elecReinstatementRepairMonths 0 = 3 ∧ elecReinstatementRepairMonths 4 = 7 ∧
    elecReinstatementRepairMonths 9 = 12 ∧ elecReinstatementRepairMonths 30 = 12 := by
  decide

/-! ### 1.3 Supply: entry, disconnection and meters (ss. 20–26, 54C) -/

def elec20Sub2Text : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 20(2)"
    pdfFile := electricityPdf
    pdfPage := 21
    verbatim := "the licensee may, after the expiry of twenty-four hours from the service of a notice in writing on the consumer, cut off the supply to the consumer for so long as such refusal or failure-continues, but for no longer." }

/-- Hours after service of a written notice before supply may be cut off for refusing entry
(s. 20(2)). -/
def elecEntryRefusalCutOffHours : Nat := 24

theorem elec_s20_2_twenty_four_hours : elecEntryRefusalCutOffHours = 24 := rfl

def elec24Text : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 24(1)-(2)"
    pdfFile := electricityPdf
    pdfPage := 23
    verbatim := "the licensee may after giving not less than seven clear days’ notice in writing to such consumer and without prejudice to his right to recover such charge or other sum by suit or otherwise, cut off the supply | the licensee shall not exercise the powers conferred by sub-section (1) until the Inspector has given his decision: | Provided that the prohibition contained in this sub-section shall not apply in any case in which the licensee has made a request in writing to the consumer for a deposit with the licensee of the undisputed charges and other sums and with the Electric Inspector of fifty per cent of the disputed charges and other sums and for the deposit with the licensee of further charges for supply of energy, as they accrue, and the consumer has failed to comply with such request with in a period of fifteen days from the date of such request or, as the case may be, from the date of receipt of bills in respect of further charges for supply of energy." }

/-- Clear days of written notice before disconnection for non-payment (s. 24(1)). -/
def elecDisconnectionClearDays : Nat := 7

/-- Disconnection for non-payment on day `cutOn` after a notice served on day `servedOn`. -/
def elecDisconnectionLawful (servedOn cutOn : Nat) : Bool :=
  clearNoticeGiven elecDisconnectionClearDays servedOn cutOn

/-- Seven clear days: the supply cannot be cut on the seventh day after service … -/
theorem elec_s24_not_on_seventh_day (s : Nat) : elecDisconnectionLawful s (s + 7) = false :=
  clear_notice_not_on_nth_day 7 s

/-- … and the eighth day after service is the earliest lawful day. -/
theorem elec_s24_earliest_on_eighth_day (s : Nat) : elecDisconnectionLawful s (s + 8) = true :=
  clear_notice_earliest_day 7 s

theorem elec_s24_too_early {s cutOn : Nat} (h : cutOn ≤ s + 7) :
    elecDisconnectionLawful s cutOn = false :=
  clear_notice_too_early h

/-- Share of the disputed charges to be deposited with the Electric Inspector (s. 24(2), proviso). -/
def elecDisputedDepositPercent : Nat := 50

/-- Days the consumer has to comply with the licensee's request for deposits (s. 24(2), proviso). -/
def elecDepositComplianceDays : Nat := 15

def elecDisputedDepositSufficient (disputed deposited : Nat) : Bool :=
  decide (disputed * elecDisputedDepositPercent ≤ deposited * 100)

theorem elec_s24_2_half_of_disputed_charges :
    elecDisputedDepositSufficient 1000 500 = true ∧ elecDisputedDepositSufficient 1000 499 = false := by
  decide

/-- Depositing the whole disputed sum always satisfies the fifty-per-cent requirement. -/
theorem elec_s24_2_full_deposit_suffices (disputed : Nat) :
    elecDisputedDepositSufficient disputed disputed = true :=
  decide_eq_true (Nat.mul_le_mul_left disputed (by decide))

/-- Whether s. 24(2) bars disconnection: the dispute must have been referred to the Electric
Inspector before the s. 24(1) notice, the Inspector must not yet have given his decision ("until
the Inspector has given his decision"), and under the proviso the bar does not apply if the
licensee has made a written request for the required deposits and the consumer has failed to comply
within fifteen days. -/
def elecDisconnectionBarred
    (referredBeforeNotice inspectorDecided depositRequested compliedWithinFifteenDays : Bool) :
    Bool :=
  referredBeforeNotice && !inspectorDecided && (!depositRequested || compliedWithinFifteenDays)

theorem elec_s24_2_no_bar_without_prior_reference (d r c : Bool) :
    elecDisconnectionBarred false d r c = false := rfl

/-- Once the Electric Inspector has given his decision, the s. 24(2) bar ends. -/
theorem elec_s24_2_bar_ends_on_inspector_decision (p r c : Bool) :
    elecDisconnectionBarred p true r c = false := by
  cases p <;> rfl

theorem elec_s24_2_bar_while_no_deposit_requested (c : Bool) :
    elecDisconnectionBarred true false false c = true := rfl

theorem elec_s24_2_bar_lifts_on_default :
    elecDisconnectionBarred true false true false = false := rfl

theorem elec_s24_2_bar_holds_on_compliance :
    elecDisconnectionBarred true false true true = true := rfl

def elec26Sub3Text : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 26(3)"
    pdfFile := electricityPdf
    pdfPage := 24
    verbatim := "the licensee may, after giving him seven days’ notice, for so long as the default continues, cease to supply energy through the meter" }

/-- Days of notice before supply through a consumer's own incorrect meter may cease (s. 26(3)). The
subsection says "seven days'", not "seven clear days'". -/
def elecOwnMeterNoticeDays : Nat := 7

/-- The s. 26(3) notice is satisfied one day earlier than the s. 24(1) clear-days notice. -/
theorem elec_s26_3_vs_s24_1 (s : Nat) :
    noticeGiven elecOwnMeterNoticeDays s (s + 7) = true ∧ elecDisconnectionLawful s (s + 7) = false :=
  ⟨notice_on_nth_day 7 s, clear_notice_not_on_nth_day 7 s⟩

def elec26Sub6Text : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 26(6)"
    pdfFile := electricityPdf
    pdfPage := 25
    verbatim := "the matter shall be decided, upon the application of either party, by an Electric Inspector, within a period of ninety days from the date of receipt of such application | where the Electric Inspector, fails to decide the matter of difference or dispute within the said period or where either the licensee or the consumer decline to accept the decision of the Electric Inspector, the matter shall be referred to the Provincial Government whose decision shall be final | he shall give to the other party not less than seven days’ notice of his intention so to do." }

/-- Days within which the Electric Inspector must decide a meter dispute (s. 26(6)). -/
def elecMeterDisputeDecisionDays : Nat := 90

/-- Days of notice a party must give the other before applying to the Inspector (s. 26(6),
proviso). -/
def elecMeterDisputeNoticeDays : Nat := 7

inductive MeterDisputeResult
  | inspectorDecisionStands
  | referredToProvincialGovernment
  deriving Repr, DecidableEq

/-- Outcome of a meter dispute: `none` means the Inspector has not decided; the Boolean records
whether licensee and consumer both accept the decision. -/
def elecMeterDisputeResult : Option Nat → Bool → MeterDisputeResult
  | none, _ => .referredToProvincialGovernment
  | some d, bothAccept =>
      cond (decide (d ≤ elecMeterDisputeDecisionDays) && bothAccept)
        .inspectorDecisionStands .referredToProvincialGovernment

theorem elec_s26_6_no_decision_goes_to_government (b : Bool) :
    elecMeterDisputeResult none b = .referredToProvincialGovernment := rfl

theorem elec_s26_6_late_decision_goes_to_government {d : Nat} (b : Bool) (h : 90 < d) :
    elecMeterDisputeResult (some d) b = .referredToProvincialGovernment := by
  show cond (decide (d ≤ 90) && b) MeterDisputeResult.inspectorDecisionStands
    MeterDisputeResult.referredToProvincialGovernment = _
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  rfl

theorem elec_s26_6_rejected_decision_goes_to_government (d : Nat) :
    elecMeterDisputeResult (some d) false = .referredToProvincialGovernment := by
  show cond (decide (d ≤ 90) && false) MeterDisputeResult.inspectorDecisionStands
    MeterDisputeResult.referredToProvincialGovernment = _
  by_cases h : d ≤ 90
  · rw [decide_eq_true h]; rfl
  · rw [decide_eq_false h]; rfl

theorem elec_s26_6_timely_accepted_decision_stands {d : Nat} (h : d ≤ 90) :
    elecMeterDisputeResult (some d) true = .inspectorDecisionStands := by
  show cond (decide (d ≤ 90) && true) MeterDisputeResult.inspectorDecisionStands
    MeterDisputeResult.referredToProvincialGovernment = _
  rw [decide_eq_true h]
  rfl

/-- Latest day for the Inspector's decision, counted from the notice of intention, when the
application is made on the first day the proviso allows. -/
def elecMeterDisputeLatestDecisionDay (noticeDay : Nat) : Nat :=
  noticeDay + elecMeterDisputeNoticeDays + elecMeterDisputeDecisionDays

theorem elec_s26_6_ninety_seven_days (n : Nat) : elecMeterDisputeLatestDecisionDay n = n + 97 :=
  Nat.add_assoc n 7 90

def elec54CText : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 54C(1) and proviso"
    pdfFile := electricityPdf
    pdfPage := 39
    verbatim := "any such order made before the commencement of the Electricity (Amendment) Ordinance, 1979, shall cease to have effect: | Provided that nothing contained herein shall apply to a case in which the plaintiff, applicant or appellant, within a period of thirty days of the aforesaid date or at the time of filing the suit, application or appeal, as the case may be, deposits with the court the amount assessed against him by the licensee" }

/-- Transitional 30-day court-deposit window under s. 54C(1), proviso: for a pre-existing stay
order made before the commencement of the Electricity (Amendment) Ordinance, 1979, the plaintiff,
applicant or appellant had thirty days from that commencement ("the aforesaid date") to deposit
the assessed amount with the court for the order to survive; in a new suit, application or appeal,
the deposit is instead due **at the time of filing** (together with further charges as and when
they become due). -/
def elecCourtDepositDays : Nat := 30

theorem elec_s54C_thirty_days : elecCourtDepositDays = 30 := rfl

/-! ### 1.4 Non-licensees (ss. 29–30) -/

def elec29Sub4Text : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 29(4)"
    pdfFile := electricityPdf
    pdfPage := 27
    verbatim := "(4) If no order is made within fourteen days after the receipt of an application for the same under sub-section (1) or sub-section (3), the order so applied for shall be deemed to have been refused" }

/-- An application under s. 29 on which no order is made within fourteen days is deemed refused
(s. 29(4)). -/
def elecSection29DeemedRefusalDays : Nat := 14

def elecSection29DeemedRefused (daysSinceReceipt : Nat) (orderMade : Bool) : Bool :=
  !orderMade && decide (elecSection29DeemedRefusalDays < daysSinceReceipt)

theorem elec_s29_4_deemed_refusal :
    elecSection29DeemedRefused 14 false = false ∧ elecSection29DeemedRefused 15 false = true ∧
    elecSection29DeemedRefused 15 true = false := by
  decide

def elec30RateText : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 30(1)"
    pdfFile := electricityPdf
    pdfPage := 27
    verbatim := "No person, other than a licensee duly authorized under the terms of his license, shall transmit or use energy at a rate exceeding two hundred and fifty watts," }

def elec30PlaceText : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 30(1)(b), closing words and provisos"
    pdfFile := electricityPdf
    pdfPage := 28
    verbatim := "(i) in which one hundred or more persons are likely ordinarily to be assembled | without giving not less than seven clear days’ notice in writing of his intention to the District Magistrate | Provided that nothing in this section shall apply to energy used for the public carriage of passengers, animals or goods on, or for the lighting or ventilation of the rolling-stock of, any railway or tramway subject to the provisions of the Railways Act, 1890 (IX of 1890): | Provided, also that the Provincial Government may, by general or special order and subject to such conditions and restrictions as may be specified therein, exempt from the application of this section" }

/-- Rate (in watts) above which s. 30(1) applies. -/
def elecSection30Watts : Nat := 250

/-- Number of persons likely ordinarily to be assembled that makes a place a s. 30(1)(b)(i) place. -/
def elecSection30Persons : Nat := 100

/-- The places listed in s. 30(1). -/
inductive ElecPlace
  | street
  | assembly (personsLikelyAssembled : Nat)
  | factory
  | mine
  | declaredByGovernment
  | other
  deriving Repr, DecidableEq

def elecSection30Place : ElecPlace → Bool
  | .street => true
  | .assembly n => decide (elecSection30Persons ≤ n)
  | .factory => true
  | .mine => true
  | .declaredByGovernment => true
  | .other => false

/-- Whether seven clear days' notice to the District Magistrate is required under the main rule of
s. 30(1), for non-exempt uses. Subject to the two provisos to s. 30(1):
1. **Railway/tramway exclusion:** s. 30 does not apply to energy used for the public carriage of
   passengers, animals or goods on, or for the lighting or ventilation of the rolling-stock of, any
   railway or tramway subject to the Railways Act, 1890 (IX of 1890).
2. **Provincial Government exemption:** the Provincial Government may, by general or special order
   and subject to specified conditions and restrictions, exempt any person or class of persons using
   energy on premises upon or in connection with which it is generated, or using energy supplied
   under Part II in any place specified in s. 30(1)(b). -/
def elecUseNoticeRequired (authorizedLicensee : Bool) (watts : Nat) (p : ElecPlace) : Bool :=
  !authorizedLicensee && (decide (elecSection30Watts < watts) && elecSection30Place p)

theorem elec_s30_licensee_exempt (w : Nat) (p : ElecPlace) : elecUseNoticeRequired true w p = false :=
  rfl

/-- "Exceeding" 250 watts: at exactly 250 watts no notice is required anywhere. -/
theorem elec_s30_exactly_250_watts_no_notice (l : Bool) (p : ElecPlace) :
    elecUseNoticeRequired l 250 p = false := by
  cases l <;> rfl

theorem elec_s30_251_watts_in_street : elecUseNoticeRequired false 251 .street = true := by decide

/-- A place where fewer than one hundred persons ordinarily assemble is outside s. 30(1)(b)(i). -/
theorem elec_s30_small_assembly_outside {n : Nat} (h : n < 100) :
    elecSection30Place (.assembly n) = false :=
  decide_eq_false (Nat.not_le_of_gt h)

theorem elec_s30_hundred_persons_inside {n : Nat} (h : 100 ≤ n) :
    elecSection30Place (.assembly n) = true :=
  decide_eq_true h

/-- The notice is "seven clear days'": use may begin on the eighth day after service at the
earliest. -/
theorem elec_s30_notice_clear_days (s : Nat) :
    clearNoticeGiven 7 s (s + 7) = false ∧ clearNoticeGiven 7 s (s + 8) = true :=
  ⟨clear_notice_not_on_nth_day 7 s, clear_notice_earliest_day 7 s⟩

/-! ### 1.5 Advisory Boards, Electric Inspectors and the Federal Electricity Board (ss. 35–38) -/

def elec35Text : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 35(2)"
    pdfFile := electricityPdf
    pdfPage := 30
    verbatim := "shall consist of a chairman and not less than two other members." }

/-- Smallest Advisory Board: a chairman and not less than two other members (s. 35(2)). -/
def elecAdvisoryBoardMinSize : Nat := 1 + 2

theorem elec_s35_2_min_size : elecAdvisoryBoardMinSize = 3 := rfl

def elec36Sub3Text : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 36(3)"
    pdfFile := electricityPdf
    pdfPage := 31
    verbatim := "(3) In the absence of express provision to the contrary in this Act, or any rule thereunder, an appeal shall lie from the decision of an Electric Inspector to the" }

/-- Section 36(3) gives an appeal from an Electric Inspector but fixes no period for it. -/
def elecInspectorAppealPeriod : Option Period := none

theorem elec_s36_3_no_statutory_appeal_period : elecInspectorAppealPeriod = none := rfl

def elec36AText : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 36A(2)"
    pdfFile := electricityPdf
    pdfPage := 31
    verbatim := "(2) The Federal Electricity Board shall consist of the following members, namely:___ (a) a Chairman to be nominated by the Federal Government; (b) one member each to be nominated by the Provincial Governments of the Punjab, North-West Frontier Province, Sind and Baluchistan; (c) one member to be nominated by the Federal Government for Islamabad Capital Territory; and (d) one member to be nominated by the Chairman of the Railway Board: Provided that if at any time it seems fit to do so the Federal Government may appoint not more than two additional members." }

/-- The standing seats of the Federal Electricity Board (s. 36A(2)). -/
inductive FebSeat
  | chairman
  | punjab
  | northWestFrontierProvince
  | sind
  | baluchistan
  | islamabadCapitalTerritory
  | railwayBoard
  deriving Repr, DecidableEq

def febProvincialSeats : List FebSeat := [.punjab, .northWestFrontierProvince, .sind, .baluchistan]

def febStandingSeats : List FebSeat :=
  .chairman :: (febProvincialSeats ++ [.islamabadCapitalTerritory, .railwayBoard])

/-- Additional members the Federal Government may appoint (s. 36A(2), proviso). -/
def febMaxAdditionalMembers : Nat := 2

def febSizeLawful (members : Nat) : Bool :=
  decide (febStandingSeats.length ≤ members) &&
    decide (members ≤ febStandingSeats.length + febMaxAdditionalMembers)

theorem elec_s36A_four_provincial_members : febProvincialSeats.length = 4 := rfl

theorem elec_s36A_seven_standing_members : febStandingSeats.length = 7 := rfl

/-- The Board therefore has between seven and nine members. -/
theorem elec_s36A_size_between_seven_and_nine :
    febSizeLawful 6 = false ∧ febSizeLawful 7 = true ∧ febSizeLawful 9 = true ∧
    febSizeLawful 10 = false := by
  decide

/-- On the seven-member standing Board the four provincial nominees hold a strict majority (`4 > 3`). -/
theorem elec_s36A_provinces_majority_of_standing_board :
    febStandingSeats.length < febProvincialSeats.length * 2 := by
  decide

/-- Appointing additional members under the s. 36A(2) proviso removes the provincial nominees'
majority: one additional member produces a 4–4 tie on an eight-member Board, and both additional
members reduce them to a strict minority (`4 < 5`) on the nine-member full Board. -/
theorem elec_s36A_provinces_not_a_majority_of_full_board :
    febProvincialSeats.length * 2 = febStandingSeats.length + 1 ∧
    febProvincialSeats.length * 2 < febStandingSeats.length + febMaxAdditionalMembers := by
  decide

def elec38Sub2Text : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 38(2)"
    pdfFile := electricityPdf
    pdfPage := 33
    verbatim := "shall not be less than three months from the date on which the draft of the proposed rules was published for general information." }

/-- Minimum interval between publication of draft rules and their consideration (s. 38(2)). -/
def elecDraftRulesMinMonths : Nat := 3

theorem elec_s38_2_three_months : elecDraftRulesMinMonths = 3 := rfl

/-! ### 1.6 Penalty ceilings (ss. 2(d), 37(4), 39–47) -/

def elec2DailyFineText : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 2(d)"
    pdfFile := electricityPdf
    pdfPage := 6
    verbatim := "“daily fine” means a fine for each day on which an offence is continued after conviction therefor" }

def elec37Sub4Text : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 37(4)"
    pdfFile := electricityPdf
    pdfPage := 33
    verbatim := "may direct that every breach thereof shall be punishable with fine which may extend to three hundred rupees, and, in the case of a continuing breach with a further daily fine which may extend to fifty rupees." }

def elec39Text : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 39(1)"
    pdfFile := electricityPdf
    pdfPage := 34
    verbatim := "Whoever dishonestly abstracts, consumes or uses energy shall be punished with imprisonment of either description for a term which may extend to three ears or with fine which may extend to five million rupees, or with both" }

def elec39AText : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Section 39A(1)"
    pdfFile := electricityPdf
    pdfPage := 34
    verbatim := "Whoever installs or uses any device, contrivance or artificial means for dishonest abstraction, consumption or use of energy of a licensee, whether he derives any benefit therefrom or not, shall be punished with imprisonment of either description for a term which may extend to three years, or with fine which may extend to five million rupees, or with both" }

def elec40To43Text : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Sections 40-43"
    pdfFile := electricityPdf
    pdfPage := 35
    verbatim := "Whoever maliciously causes energy to be wasted or diverted or, with intent to cut off the supply of energy, cuts or injures, or attempts to cut or injure, any electric supply-line or works, shall be punishable with imprisonment for a term which may extend to two years, or with fine which may extend to one thousand rupees, or with both. | Whoever, in contravention of the provisions of section 28, engages in the business of supplying energy shall be punishable with fine which may extend to three thousand rupees, and, in the case of a continuing contravention, with a daily fine which may by extend to three hundred rupees. | shall be punishable with fine which may extend to one thousand rupees, and, in the case of a continuing offence or default, with a daily fine which may extend to one hundred rupees. | Whoever, in contravention of the provisions of section 30, transmits or uses energy without giving the notice required thereby, shall be punishable with fine which may extend to five hundred rupees, and, in the case of a continuing offence, with a daily fine which may extend to fifty rupees." }

def elec44To47Text : StatutoryText :=
  { act := "Electricity Act, 1910"
    citation := "Sections 44-47"
    pdfFile := electricityPdf
    pdfPage := 36
    verbatim := "shall be punishable with fine which may extend to five million rupees, and, in the case of a continuing offence, with a daily fine which may extend to five thousand rupees | Whoever maliciously extinguishes any public lamp shall be punishable with imprisonment for a term which may extend to six months, or with fine which may extend to three hundred rupees, or with both. | Whoever negligently causes energy to be wasted or diverted, or negligently breaks, throws down or damages any electric supply-line, post, pole or lamp or other apparatus connected with the supply of energy, shall be punishable with fine which may extend to two hundred rupees. | Whoever, in any case not already provided for by sections 39 to 46 (both inclusive), makes default in complying with any of the provisions of this Act, or with any order issued under it, or, in the case of a licensee, with any of the conditions of his license, shall be punishable with fine which may extend to one hundred rupees, and, in the case of a continuing default, with a daily fine which may extend to twenty rupees" }

/-- The offences of ss. 39–47 and the rule-breach penalty of s. 37(4). -/
inductive ElecOffence
  | theft               -- s. 39
  | artificialMeans     -- s. 39A
  | maliciousWaste      -- s. 40
  | unlicensedSupply    -- s. 41
  | illegalSupply       -- s. 42
  | illegalUse          -- s. 43
  | meterInterference   -- s. 44
  | publicLamp          -- s. 45
  | negligentWaste      -- s. 46
  | residual            -- s. 47
  | ruleBreach          -- s. 37(4)
  deriving Repr, DecidableEq

/-- A penalty ceiling: imprisonment in months (`0` = no imprisonment provided), fine in rupees, and
the "daily fine" (s. 2(d): for each day the offence is continued after conviction; `0` = none). -/
structure ElecPenalty where
  maxMonths : Nat
  maxFine : Nat
  dailyFine : Nat
  deriving Repr, DecidableEq

/-- Section 39(1) is printed "three ears" in the PDF; it is read as three years, the term s. 39A
gives in identical words. -/
def elecPenalty : ElecOffence → ElecPenalty
  | .theft => ⟨36, 5000000, 0⟩
  | .artificialMeans => ⟨36, 5000000, 0⟩
  | .maliciousWaste => ⟨24, 1000, 0⟩
  | .unlicensedSupply => ⟨0, 3000, 300⟩
  | .illegalSupply => ⟨0, 1000, 100⟩
  | .illegalUse => ⟨0, 500, 50⟩
  | .meterInterference => ⟨0, 5000000, 5000⟩
  | .publicLamp => ⟨6, 300, 0⟩
  | .negligentWaste => ⟨0, 200, 0⟩
  | .residual => ⟨0, 100, 20⟩
  | .ruleBreach => ⟨0, 300, 50⟩

/-- Theft of energy and installing artificial means carry the same ceiling: three years, or five
million rupees, or both. -/
theorem elec_s39_s39A_same_ceiling :
    elecPenalty .theft = elecPenalty .artificialMeans ∧ (elecPenalty .theft).maxMonths = 36 ∧
    (elecPenalty .theft).maxFine = 5000000 :=
  ⟨rfl, rfl, rfl⟩

/-- Only four offences carry imprisonment at all. -/
theorem elec_imprisonable_offences (o : ElecOffence) :
    (elecPenalty o).maxMonths = 0 ∨ o = .theft ∨ o = .artificialMeans ∨ o = .maliciousWaste ∨
    o = .publicLamp := by
  cases o
  case theft => exact Or.inr (Or.inl rfl)
  case artificialMeans => exact Or.inr (Or.inr (Or.inl rfl))
  case maliciousWaste => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  case publicLamp => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  all_goals exact Or.inl rfl

/-- No imprisonment under the Act exceeds three years. -/
theorem elec_max_imprisonment_three_years (o : ElecOffence) : (elecPenalty o).maxMonths ≤ 36 := by
  cases o <;> decide

/-- No fine ceiling under the Act exceeds five million rupees. -/
theorem elec_max_fine_five_million (o : ElecOffence) : (elecPenalty o).maxFine ≤ 5000000 := by
  cases o <;> decide

/-- The residual offence of s. 47 has the lowest fine ceiling of all. -/
theorem elec_s47_lowest_fine (o : ElecOffence) :
    (elecPenalty .residual).maxFine ≤ (elecPenalty o).maxFine := by
  cases o <;> decide

/-- In ss. 41, 42 and 43 the daily fine is exactly one tenth of the fine. -/
theorem elec_ss41_43_daily_fine_one_tenth :
    (elecPenalty .unlicensedSupply).maxFine = 10 * (elecPenalty .unlicensedSupply).dailyFine ∧
    (elecPenalty .illegalSupply).maxFine = 10 * (elecPenalty .illegalSupply).dailyFine ∧
    (elecPenalty .illegalUse).maxFine = 10 * (elecPenalty .illegalUse).dailyFine :=
  ⟨rfl, rfl, rfl⟩

/-- In s. 44 the daily fine is one thousandth of the five-million-rupee fine. -/
theorem elec_s44_daily_fine_one_thousandth :
    (elecPenalty .meterInterference).maxFine = 1000 * (elecPenalty .meterInterference).dailyFine :=
  rfl

/-- Aggregate fine ceiling where the offence is continued for `days` days after conviction. -/
def elecFineCeiling (o : ElecOffence) (days : Nat) : Nat :=
  continuingCap (elecPenalty o).maxFine (elecPenalty o).dailyFine days

/-- Where no daily fine is provided, continuation does not raise the ceiling. -/
theorem elec_no_daily_fine_flat_ceiling (o : ElecOffence) (days : Nat)
    (h : (elecPenalty o).dailyFine = 0) : elecFineCeiling o days = (elecPenalty o).maxFine := by
  unfold elecFineCeiling continuingCap
  rw [h, Nat.zero_mul]
  rfl

/-- Ten days of continued unlicensed supply double the s. 41 ceiling. -/
theorem elec_s41_ten_days_double : elecFineCeiling .unlicensedSupply 10 = 2 * 3000 := rfl

theorem elec_fine_ceiling_mono (o : ElecOffence) {d e : Nat} (h : d ≤ e) :
    elecFineCeiling o d ≤ elecFineCeiling o e :=
  continuingCap_mono _ _ h


/-! ## 2. Agricultural Pesticides Ordinance, 1971 (II of 1971) -/

/-! ### 2.1 Period of registration and renewal (ss. 6, 8) -/

def pest6Text : StatutoryText :=
  { act := "Agricultural Pesticides Ordinance, 1971"
    citation := "Section 6"
    pdfFile := pesticidesPdf
    pdfPage := 7
    verbatim := "pesticide shall be effective from the date of its registration until the thirtieth day of June of the third year following the year of registration." }

/-- A registration expires with the thirtieth day of June of the third year following the year of
registration (s. 6) — the day and month of registration within that year are irrelevant. -/
def pesticideExpiryYear (registrationYear : Nat) : Nat := registrationYear + 3

def pesticideExpiryMonth : Month := .june

/-- Whether a registration made in `registrationYear` has not yet expired in month `m` of `year`
(for dates on or after registration). -/
def pesticideRegistrationUnexpired (registrationYear year : Nat) (m : Month) : Bool :=
  decide (year < pesticideExpiryYear registrationYear) ||
    (decide (year = pesticideExpiryYear registrationYear) &&
      decide (m.number ≤ pesticideExpiryMonth.number))

/-- June of the third following year is the last effective month … -/
theorem pest_s6_effective_through_june (r : Nat) :
    pesticideRegistrationUnexpired r (r + 3) .june = true := by
  unfold pesticideRegistrationUnexpired pesticideExpiryYear
  rw [decide_eq_false (Nat.lt_irrefl (r + 3)), decide_eq_true (rfl : r + 3 = r + 3)]
  rfl

/-- … and from July of that year the registration is spent. -/
theorem pest_s6_expired_from_july (r : Nat) :
    pesticideRegistrationUnexpired r (r + 3) .july = false := by
  unfold pesticideRegistrationUnexpired pesticideExpiryYear
  rw [decide_eq_false (Nat.lt_irrefl (r + 3)), decide_eq_true (rfl : r + 3 = r + 3)]
  rfl

theorem pest_s6_effective_in_earlier_years {r year : Nat} (m : Month) (h : year < r + 3) :
    pesticideRegistrationUnexpired r year m = true := by
  unfold pesticideRegistrationUnexpired pesticideExpiryYear
  rw [decide_eq_true h]
  rfl

theorem pest_s6_expired_in_later_years {r year : Nat} (m : Month) (h : r + 3 < year) :
    pesticideRegistrationUnexpired r year m = false := by
  unfold pesticideRegistrationUnexpired pesticideExpiryYear
  rw [decide_eq_false (Nat.lt_asymm h), decide_eq_false (Nat.ne_of_gt h)]
  rfl

/-- Complete calendar months of effect **strictly after** the month of registration (excluding the
registration month itself): the remaining months of the registration year, two full intervening
years, and January–June of the third following year.

Because the registration month itself is excluded, actual calendar duration from registration to
30 June of year `Y + 3` equals `pesticideMonthsAfterRegistration m` plus the remaining portion of
month `m`: for example, registration on 1 January `Y` lasts **42 complete calendar months** (41
subsequent months plus January), 1 June `Y` lasts **37 complete calendar months** (36 subsequent
months plus June), 1 July `Y` lasts **exactly 36 complete calendar months** (equal to one
three-year renewal period under s. 8(1), with 35 subsequent months plus July), and 31 December `Y`
lasts just over 30 months (30 subsequent months plus one day). -/
def pesticideMonthsAfterRegistration (m : Month) : Nat := (12 - m.number) + 2 * 12 + 6

/-- Section 6 never yields a fixed "three years": the count of complete calendar months strictly
*after* the month of registration runs from 30 (registration in December; actual calendar duration
30+ to 31 months) to 41 (registration in January; actual calendar duration 41+ to 42 months). -/
theorem pest_s6_period_between_30_and_41_months (m : Month) :
    30 ≤ pesticideMonthsAfterRegistration m ∧ pesticideMonthsAfterRegistration m ≤ 41 := by
  cases m <;> exact ⟨by decide, by decide⟩

theorem pest_s6_period_extremes :
    pesticideMonthsAfterRegistration .january = 41 ∧ pesticideMonthsAfterRegistration .june = 36 ∧
    pesticideMonthsAfterRegistration .december = 30 :=
  ⟨rfl, rfl, rfl⟩

def pest8Text : StatutoryText :=
  { act := "Agricultural Pesticides Ordinance, 1971"
    citation := "Section 8"
    pdfFile := pesticidesPdf
    pdfPage := 7
    verbatim := "guarantee or ingredients of which no change has taken place since the date of its registration, renew the registration of the pesticide for a further period of three years. | shall be made before the expiration of the period for which the registration of pesticide is effective." }

/-- A renewal is for a further period of three years (s. 8(1)). -/
def pesticideRenewalYears : Nat := 3

/-- The renewal application must be made before the registration expires (s. 8(2)). -/
def pesticideRenewalApplicationTimely (registrationYear year : Nat) (m : Month) : Bool :=
  pesticideRegistrationUnexpired registrationYear year m

theorem pest_s8_2_application_in_june_in_time (r : Nat) :
    pesticideRenewalApplicationTimely r (r + 3) .june = true :=
  pest_s6_effective_through_june r

theorem pest_s8_2_application_in_july_out_of_time (r : Nat) :
    pesticideRenewalApplicationTimely r (r + 3) .july = false :=
  pest_s6_expired_from_july r

/-- Comparing subsequent complete calendar months against one three-year renewal period (36 months,
s. 8(1)): registrations in July–December have strictly fewer than 36 complete calendar months
strictly *after* the registration month (35 for July down to 30 for December), whereas June has
exactly 36 subsequent complete months. In actual calendar duration (including the registration
month), a 1 July registration lasts **exactly** 36 calendar months (1 July `Y` to 30 June `Y + 3`,
equal to one renewal period), registrations after 1 July last strictly less than 36 calendar
months, and a 1 June registration lasts 37 calendar months. -/
theorem pest_s6_s8_subsequent_months_vs_renewal :
    (∀ m : Month, 7 ≤ m.number → pesticideMonthsAfterRegistration m < pesticideRenewalYears * 12) ∧
    pesticideMonthsAfterRegistration .july + 1 = pesticideRenewalYears * 12 ∧
    pesticideMonthsAfterRegistration .june = pesticideRenewalYears * 12 := by
  refine ⟨fun m h => ?_, rfl, rfl⟩
  cases m <;> first | exact False.elim ((by decide : ¬ 7 ≤ _) h) | decide

/-! ### 2.2 Black-listing of dealers (s. 10(2)) -/

def pest10Sub2Text : StatutoryText :=
  { act := "Agricultural Pesticides Ordinance, 1971"
    citation := "Section 10(2)"
    pdfFile := pesticidesPdf
    pdfPage := 8
    verbatim := "who has been convicted of not less than offences under this Ordinance shall be black listed" }

/-- Number of convictions that triggers black-listing. The PDF prints "convicted of not less than
offences" with the number missing, so none is recorded. -/
def pesticideBlacklistConvictionThreshold : Option Nat := none

theorem pest_s10_2_threshold_not_printed : pesticideBlacklistConvictionThreshold = none := rfl

/-! ### 2.3 Technical Advisory Committee (s. 12) -/

def pest12Sub5Text : StatutoryText :=
  { act := "Agricultural Pesticides Ordinance, 1971"
    citation := "Section 12(5)"
    pdfFile := pesticidesPdf
    pdfPage := 8
    verbatim := "(5) The non-official members of the Committee shall hold office for a term of three years and shall be eligible for re-appointment" }

def pest12Sub10Text : StatutoryText :=
  { act := "Agricultural Pesticides Ordinance, 1971"
    citation := "Section 12(10)"
    pdfFile := pesticidesPdf
    pdfPage := 9
    verbatim := "(10) The Committee may appoint sub-committees consisting of specialists for the consideration of particular matters for such periods, not exceeding three years, as it may consider necessary." }

/-- Term of the non-official members, who are eligible for re-appointment (s. 12(5)). -/
def pesticideCommitteeTermYears : Nat := 3

/-- Longest period for which a sub-committee of specialists may be appointed (s. 12(10)). -/
def pesticideSubCommitteeMaxYears : Nat := 3

def pesticideSubCommitteePeriodLawful (years : Nat) : Bool :=
  decide (years ≤ pesticideSubCommitteeMaxYears)

theorem pest_s12_10_sub_committee_period :
    pesticideSubCommitteePeriodLawful 3 = true ∧ pesticideSubCommitteePeriodLawful 4 = false := by
  decide

/-- A sub-committee cannot outlast one full term of the non-official members. -/
theorem pest_s12_sub_committee_within_one_term :
    pesticideSubCommitteeMaxYears ≤ pesticideCommitteeTermYears := by
  decide

/-! ### 2.4 Samples and analysis (ss. 17–18) -/

def pest17Text : StatutoryText :=
  { act := "Agricultural Pesticides Ordinance, 1971"
    citation := "Section 17(1)-(2)"
    pdfFile := pesticidesPdf
    pdfPage := 10
    verbatim := "shall divide the sample into three portions and effectively seal and suitably mark the same | (2) The Inspector shall restore one portion of a sample so divided or one container, as the case may be, to the person from Whom he takes it, and shall retain the remainder and dispose of the same as follows:- (i) he shall forthwith send one portion or container to the Government Analyst for test or analysis; and (ii) he shall send the second portion or container to the" }

/-- Where the three portions of a sample go (s. 17). -/
inductive SamplePortion
  | restoredToPersonSampled
  | sentToGovernmentAnalyst
  | sentToFederalGovernment
  deriving Repr, DecidableEq

def pesticideSamplePortions : List SamplePortion :=
  [.restoredToPersonSampled, .sentToGovernmentAnalyst, .sentToFederalGovernment]

theorem pest_s17_three_portions : pesticideSamplePortions.length = 3 := rfl

/-- The Inspector's "remainder" after restoring one portion is two portions, and both are sent on:
the Inspector keeps none. -/
theorem pest_s17_inspector_keeps_no_portion :
    pesticideSamplePortions.length - 1 = 2 ∧
    pesticideSamplePortions.tail = [.sentToGovernmentAnalyst, .sentToFederalGovernment] :=
  ⟨rfl, rfl⟩

def pest18Text : StatutoryText :=
  { act := "Agricultural Pesticides Ordinance, 1971"
    citation := "Section 18(1)-(3)"
    pdfFile := pesticidesPdf
    pdfPage := 10
    verbatim := "deliver to the Inspector, in triplicate in the prescribed form | (2) The Inspector shall deliver one copy of the report received by him to the person from whose possession the sample was taken and shall send one copy to the | (3) Any document purporting to be a report signed by the Government Analyst of an analysis conducted by him under this Chapter shall be conclusive evidence of the particulars stated therein unless the person to whom the report has been delivered under sub-section (2) disputes the correctness of the analysis conducted by the Government Analyst and, within thirty days of the delivery of the report to him, places before the" }

def pest18Sub6Text : StatutoryText :=
  { act := "Agricultural Pesticides Ordinance, 1971"
    citation := "Section 18(6)"
    pdfFile := pesticidesPdf
    pdfPage := 12
    verbatim := "(6) A certificate of analysis prepared by the Pesticide Laboratory shall be conclusive evidence of the facts stated therein." }

/-- The Government Analyst reports in triplicate (s. 18(1)); the Inspector passes on two copies
(s. 18(2)). -/
def pesticideAnalystReportCopies : Nat := 3

def pesticideReportCopiesPassedOn : Nat := 1 + 1

theorem pest_s18_inspector_retains_one_copy :
    pesticideAnalystReportCopies - pesticideReportCopiesPassedOn = 1 := rfl

/-- Days from delivery of the report within which controverting evidence may be placed before the
Federal Government (s. 18(3)). This is the Ordinance's only analysis clock. -/
def pesticideControvertDays : Nat := 30

/-- The two kinds of analytical evidence. -/
inductive PesticideAnalysis
  | analystReport (evidencePlacedOnDay : Option Nat)
  | laboratoryCertificate
  deriving Repr, DecidableEq

/-- Conclusiveness (s. 18(3), (6)): the analyst's report is conclusive unless controverting
evidence is placed within thirty days; the Pesticide Laboratory's certificate always is. -/
def pesticideAnalysisConclusive : PesticideAnalysis → Bool
  | .analystReport none => true
  | .analystReport (some d) => decide (pesticideControvertDays < d)
  | .laboratoryCertificate => true

theorem pest_s18_3_undisputed_report_conclusive :
    pesticideAnalysisConclusive (.analystReport none) = true := rfl

theorem pest_s18_3_timely_evidence_displaces_report {d : Nat} (h : d ≤ 30) :
    pesticideAnalysisConclusive (.analystReport (some d)) = false :=
  decide_eq_false (Nat.not_lt_of_ge h)

theorem pest_s18_3_late_evidence_ineffective {d : Nat} (h : 30 < d) :
    pesticideAnalysisConclusive (.analystReport (some d)) = true :=
  decide_eq_true h

theorem pest_s18_6_laboratory_certificate_conclusive :
    pesticideAnalysisConclusive .laboratoryCertificate = true := rfl

/-! ### 2.5 Offences and penalties (ss. 21, 21A, 23) -/

def pest21aText : StatutoryText :=
  { act := "Agricultural Pesticides Ordinance, 1971"
    citation := "Section 21(2)(a)"
    pdfFile := pesticidesPdf
    pdfPage := 12
    verbatim := "(a) in the case of an adulterated pesticide, in relation to a first offence with imprisonment for a term which shall not be less than one year or more than three years and with fine amounting to five hundred thousand rupees and for every subsequent offence with imprisonment for a term which shall not be less than two years or more than three years and with fine which shall not be less than five hundred thousand rupees or more than one million rupees; and" }

def pest21bText : StatutoryText :=
  { act := "Agricultural Pesticides Ordinance, 1971"
    citation := "Section 21(2)(b)"
    pdfFile := pesticidesPdf
    pdfPage := 13
    verbatim := "(b) in the case of a sub-standard pesticide, in relation to a first offence with imprisonment for a term which shall not be less than six months or more than two years and with fine which may extend to five hundred thousand rupees and for every subsequent offence with imprisonment which may extend to three years and with fine but shall not be less than the punishment given for the first offence." }

/-- A sentencing band: imprisonment in months between a floor and a ceiling, **and** a fine between
a floor and a ceiling (`maxFine = none` records that the Ordinance states no rupee ceiling). -/
structure PesticideBand where
  minMonths : Nat
  maxMonths : Nat
  minFine : Nat
  maxFine : Option Nat
  deriving Repr, DecidableEq

def PesticideBand.admits (b : PesticideBand) (months fine : Nat) : Bool :=
  decide (b.minMonths ≤ months) && decide (months ≤ b.maxMonths) && decide (b.minFine ≤ fine) &&
    (match b.maxFine with
     | none => true
     | some c => decide (fine ≤ c))

/-- Adulterated pesticide, first offence: one to three years and a fine "amounting to" Rs 500,000. -/
def pesticideAdulteratedFirst : PesticideBand := ⟨12, 36, 500000, some 500000⟩

/-- Adulterated pesticide, every subsequent offence: two to three years and Rs 500,000–1,000,000. -/
def pesticideAdulteratedSubsequent : PesticideBand := ⟨24, 36, 500000, some 1000000⟩

/-- Sub-standard pesticide, first offence: six months to two years and a fine up to Rs 500,000. -/
def pesticideSubStandardFirst : PesticideBand := ⟨6, 24, 0, some 500000⟩

/-- Sub-standard pesticide, every subsequent offence: up to three years and a fine, "but shall not
be less than the punishment given for the first offence" (no rupee ceiling is stated).
**Interpretive note:** We read "the punishment given for the first offence" as the actual sentence
(`firstMonths`, `firstFine`) imposed on the offender's prior first-offence conviction rather than
the statutory minimum of six months prescribed for a first offence; under either reading a lawful
subsequent term is at least six months (see `pest_s21_substandard_subsequent_at_least_six_months`). -/
def pesticideSubStandardSubsequent (firstMonths firstFine : Nat) : PesticideBand :=
  ⟨firstMonths, 36, firstFine, none⟩

/-- The first-offence fine for adulteration is a fixed sum, not a range. -/
theorem pest_s21_adulterated_first_fine_fixed {months fine : Nat}
    (h : pesticideAdulteratedFirst.admits months fine = true) : fine = 500000 := by
  have h' : (decide (12 ≤ months) && decide (months ≤ 36) && decide (500000 ≤ fine) &&
      decide (fine ≤ 500000)) = true := h
  exact Nat.le_antisymm (of_decide_eq_true (band_right h'))
    (of_decide_eq_true (band_right (band_left h')))

theorem pest_s21_adulterated_first_examples :
    pesticideAdulteratedFirst.admits 12 500000 = true ∧
    pesticideAdulteratedFirst.admits 11 500000 = false ∧
    pesticideAdulteratedFirst.admits 36 500000 = true ∧
    pesticideAdulteratedFirst.admits 37 500000 = false := by
  decide

/-- A subsequent adulteration offence doubles the minimum term and the maximum fine, leaving the
three-year ceiling and the Rs 500,000 fine floor unchanged. -/
theorem pest_s21_adulterated_subsequent_vs_first :
    pesticideAdulteratedSubsequent.minMonths = 2 * pesticideAdulteratedFirst.minMonths ∧
    pesticideAdulteratedSubsequent.maxMonths = pesticideAdulteratedFirst.maxMonths ∧
    pesticideAdulteratedSubsequent.minFine = pesticideAdulteratedFirst.minFine ∧
    pesticideAdulteratedSubsequent.maxFine = some (2 * 500000) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Every sentence lawful for a first adulteration offence at two years or more is also lawful for
a subsequent one. -/
theorem pest_s21_adulterated_bands_overlap {months fine : Nat}
    (h : pesticideAdulteratedFirst.admits months fine = true) (h24 : 24 ≤ months) :
    pesticideAdulteratedSubsequent.admits months fine = true := by
  have h' : (decide (12 ≤ months) && decide (months ≤ 36) && decide (500000 ≤ fine) &&
      decide (fine ≤ 500000)) = true := h
  have h36 : months ≤ 36 := of_decide_eq_true (band_right (band_left (band_left h')))
  have hlo : 500000 ≤ fine := of_decide_eq_true (band_right (band_left h'))
  have hhi : fine ≤ 1000000 :=
    Nat.le_trans (of_decide_eq_true (band_right h')) (by decide)
  show (decide (24 ≤ months) && decide (months ≤ 36) && decide (500000 ≤ fine) &&
      decide (fine ≤ 1000000)) = true
  rw [decide_eq_true h24, decide_eq_true h36, decide_eq_true hlo, decide_eq_true hhi]
  rfl

/-- No term of imprisonment under s. 21 exceeds three years. -/
theorem pest_s21_no_term_above_three_years (firstMonths firstFine : Nat) :
    pesticideAdulteratedFirst.maxMonths ≤ 36 ∧ pesticideAdulteratedSubsequent.maxMonths ≤ 36 ∧
    pesticideSubStandardFirst.maxMonths ≤ 36 ∧
    (pesticideSubStandardSubsequent firstMonths firstFine).maxMonths ≤ 36 :=
  ⟨by decide, by decide, by decide, Nat.le_refl 36⟩

/-- A subsequent sub-standard sentence is bounded below by the first sentence and above by three
years. -/
theorem pest_s21_substandard_subsequent_bounds {firstMonths firstFine months fine : Nat}
    (h : (pesticideSubStandardSubsequent firstMonths firstFine).admits months fine = true) :
    firstMonths ≤ months ∧ months ≤ 36 ∧ firstFine ≤ fine := by
  have h' : (decide (firstMonths ≤ months) && decide (months ≤ 36) && decide (firstFine ≤ fine) &&
      true) = true := h
  exact ⟨of_decide_eq_true (band_left (band_left (band_left h'))),
    of_decide_eq_true (band_right (band_left (band_left h'))),
    of_decide_eq_true (band_right (band_left h'))⟩

/-- Because the first sentence was itself at least six months, so is every subsequent one. -/
theorem pest_s21_substandard_subsequent_at_least_six_months
    {firstMonths firstFine months fine : Nat}
    (hFirst : pesticideSubStandardFirst.admits firstMonths firstFine = true)
    (hNext : (pesticideSubStandardSubsequent firstMonths firstFine).admits months fine = true) :
    6 ≤ months := by
  have h' : (decide (6 ≤ firstMonths) && decide (firstMonths ≤ 24) && decide (0 ≤ firstFine) &&
      decide (firstFine ≤ 500000)) = true := hFirst
  exact Nat.le_trans (of_decide_eq_true (band_left (band_left (band_left h'))))
    (pest_s21_substandard_subsequent_bounds hNext).1

/-- The subsequent band is never empty: repeating the first sentence is always lawful, since a
first term cannot exceed two years. -/
theorem pest_s21_substandard_subsequent_band_nonempty {firstMonths firstFine : Nat}
    (hFirst : pesticideSubStandardFirst.admits firstMonths firstFine = true) :
    (pesticideSubStandardSubsequent firstMonths firstFine).admits firstMonths firstFine = true := by
  have h' : (decide (6 ≤ firstMonths) && decide (firstMonths ≤ 24) && decide (0 ≤ firstFine) &&
      decide (firstFine ≤ 500000)) = true := hFirst
  have h36 : firstMonths ≤ 36 :=
    Nat.le_trans (of_decide_eq_true (band_right (band_left (band_left h')))) (by decide)
  show (decide (firstMonths ≤ firstMonths) && decide (firstMonths ≤ 36) &&
      decide (firstFine ≤ firstFine) && true) = true
  rw [decide_eq_true (Nat.le_refl firstMonths), decide_eq_true h36,
    decide_eq_true (Nat.le_refl firstFine)]
  rfl

def pest21AText : StatutoryText :=
  { act := "Agricultural Pesticides Ordinance, 1971"
    citation := "Section 21A"
    pdfFile := pesticidesPdf
    pdfPage := 13
    verbatim := "shall be punishable with fine which may extend to one hundred thousand rupees" }

/-- Fine ceiling for contraventions not otherwise provided for (s. 21A). -/
def pesticideResidualFineCap : Nat := 100000

theorem pest_s21A_residual_fine : pesticideResidualFineCap = 100000 := rfl

def pest23Text : StatutoryText :=
  { act := "Agricultural Pesticides Ordinance, 1971"
    citation := "Section 23"
    pdfFile := pesticidesPdf
    pdfPage := 13
    verbatim := "(i) in the case of an offence under clause (a) or (b) with imprisonment for a term which shall not be less than two years or more than three years and with fine which may extend to one million rupees; and (ii) in the case of an offence under clause (c) with imprisonment for a term which may extend to six months and with fine which may extend to one hundred thousand rupees" }

/-- Unlawful use of a registration number or altering a pesticide (s. 23(a), (b)): two to three
years and a fine up to Rs 1,000,000. -/
def pesticideSection23ab : PesticideBand := ⟨24, 36, 0, some 1000000⟩

/-- Obstructing an Inspector (s. 23(c)): up to six months and a fine up to Rs 100,000. -/
def pesticideSection23c : PesticideBand := ⟨0, 6, 0, some 100000⟩

/-- Section 23(a)/(b) carries the same term and the same fine ceiling as a subsequent adulteration
offence; s. 23(c) shares its fine ceiling with the residual offence of s. 21A. -/
theorem pest_s23_bands_align :
    pesticideSection23ab.minMonths = pesticideAdulteratedSubsequent.minMonths ∧
    pesticideSection23ab.maxMonths = pesticideAdulteratedSubsequent.maxMonths ∧
    pesticideSection23ab.maxFine = pesticideAdulteratedSubsequent.maxFine ∧
    pesticideSection23c.maxFine = some pesticideResidualFineCap :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem pest_s23_examples :
    pesticideSection23ab.admits 24 1000000 = true ∧ pesticideSection23ab.admits 23 0 = false ∧
    pesticideSection23c.admits 6 100000 = true ∧ pesticideSection23c.admits 7 0 = false := by
  decide


/-! ## 3. Boilers and Pressure Vessels Ordinance, 2002 (CXXI of 2002) -/

/-! ### 3.1 Scope and persons in charge (ss. 2(1)(d), 3(1)(b), 6(e)) -/

def boiler2dText : StatutoryText :=
  { act := "Boilers and Pressure Vessels Ordinance, 2002"
    citation := "Section 2(1)(d)"
    pdfFile := boilersPdf
    pdfPage := 2
    verbatim := "“boiler” means a closed vessel exceeding twenty-five liters in capacity" }

def boiler3Text : StatutoryText :=
  { act := "Boilers and Pressure Vessels Ordinance, 2002"
    citation := "Section 3(1)(b)"
    pdfFile := boilersPdf
    pdfPage := 4
    verbatim := "(b) appertaining to a sterilizer or disinfector and the like used in hospitals, hotels, laboratories and other industries etc; if it does not exceed ninty-one litres in capacity." }

/-- A closed vessel is a "boiler" only if it *exceeds* twenty-five litres (s. 2(1)(d)). -/
def boilerCapacityThresholdLitres : Nat := 25

/-- Sterilizers, disinfectors and the like not exceeding ninety-one litres are outside the
Ordinance (s. 3(1)(b)). -/
def boilerSterilizerExemptLitres : Nat := 91

def isBoilerByCapacity (litres : Nat) : Bool := decide (boilerCapacityThresholdLitres < litres)

def sterilizerExempt (litres : Nat) : Bool := decide (litres ≤ boilerSterilizerExemptLitres)

theorem boiler_s2_exceeding_twenty_five_litres :
    isBoilerByCapacity 25 = false ∧ isBoilerByCapacity 26 = true := by
  decide

/-- From 26 to 91 litres a hospital sterilizer is a "boiler" by capacity yet exempt. -/
theorem boiler_s3_sterilizer_window {litres : Nat} (h1 : 25 < litres) (h2 : litres ≤ 91) :
    isBoilerByCapacity litres = true ∧ sterilizerExempt litres = true :=
  ⟨decide_eq_true h1, decide_eq_true h2⟩

/-- Above 91 litres the sterilizer exemption is gone and the vessel is a boiler. -/
theorem boiler_s3_large_sterilizer_regulated {litres : Nat} (h : 91 < litres) :
    sterilizerExempt litres = false ∧ isBoilerByCapacity litres = true :=
  ⟨decide_eq_false (Nat.not_le_of_gt h), decide_eq_true (Nat.lt_trans (by decide) h)⟩

def boiler6eText : StatutoryText :=
  { act := "Boilers and Pressure Vessels Ordinance, 2002"
    citation := "Section 6(e)"
    pdfFile := boilersPdf
    pdfPage := 5
    verbatim := "(e) unless the boiler is in the charge of a person holding the Boilers Engineers Competency Certificate required by such rules and not more than sixty years old or less than twenty-five years of age." }

def boilerEngineerMinAge : Nat := 25

def boilerEngineerMaxAge : Nat := 60

/-- Age window for the certified person in charge of a boiler (s. 6(e)). -/
def boilerEngineerAgeOk (age : Nat) : Bool :=
  decide (boilerEngineerMinAge ≤ age) && decide (age ≤ boilerEngineerMaxAge)

theorem boiler_s6e_age_window :
    boilerEngineerAgeOk 24 = false ∧ boilerEngineerAgeOk 25 = true ∧
    boilerEngineerAgeOk 60 = true ∧ boilerEngineerAgeOk 61 = false := by
  decide

theorem boiler_s6e_age_bounds {age : Nat} (h : boilerEngineerAgeOk age = true) :
    25 ≤ age ∧ age ≤ 60 :=
  ⟨of_decide_eq_true (band_left h), of_decide_eq_true (band_right h)⟩

/-! ### 3.2 Registration (s. 7) -/

def boiler7Text : StatutoryText :=
  { act := "Boilers and Pressure Vessels Ordinance, 2002"
    citation := "Section 7(2), (4), (6)-(8)"
    pdfFile := boilersPdf
    pdfPage := 5
    verbatim := "(2) On receipt of an application under sub-section (1), the insurance company shall fix a date, within fifteen days or such shorter period as may be prescribed from the date of the receipt, for the examination of the boiler | register the boiler and assign a registration number forthwith within three working days | (6) The Chief Inspector may randomly check or counter check the quality of inspection and the procedure of examination of the insurance company but not exceeding twenty-five percent of boilers offered for first registration. | (7) The Chief Inspector shall, on registering the boiler, order to issue a Registration Certificate to the owner in the prescribed form authorizing the use of the boiler for a period not exceeding twelve months | The owner shall within seven days of receipt of Registration Certificate cause the register number to be permanently marked thereon" }

def boiler7Sub9Text : StatutoryText :=
  { act := "Boilers and Pressure Vessels Ordinance, 2002"
    citation := "Section 7(9)"
    pdfFile := boilersPdf
    pdfPage := 6
    verbatim := "(9) The procedure for registration of a boiler shall be completed by all means within thirty days of submission of an application for registration of the boiler" }

/-- Days from receipt of the application within which the examination date must fall (s. 7(2)). -/
def boilerExaminationDateDays : Nat := 15

/-- Working days for the Chief Inspector to register after the approval certificate (s. 7(4)(i)). -/
def boilerRegistrationWorkingDays : Nat := 3

/-- Days for the owner to mark the register number after receiving the certificate (s. 7(8)). -/
def boilerMarkingDays : Nat := 7

/-- Days within which the whole registration procedure must be completed (s. 7(9)). -/
def boilerRegistrationOverallDays : Nat := 30

/-- Longest period a Registration Certificate may authorize use (ss. 7(7), 8(2), 8(4)). -/
def boilerCertificateMaxMonths : Nat := 12

def boilerCertificatePeriodLawful (months : Nat) : Bool := decide (months ≤ boilerCertificateMaxMonths)

theorem boiler_s7_7_twelve_month_certificate :
    boilerCertificatePeriodLawful 12 = true ∧ boilerCertificatePeriodLawful 13 = false := by
  decide

/-- An examination fixed on the last permitted day still leaves fifteen of the thirty days. -/
theorem boiler_s7_examination_leaves_fifteen_days :
    boilerExaminationDateDays + 15 = boilerRegistrationOverallDays := rfl

/-- The Chief Inspector's random counter-checks may not exceed twenty-five per cent of the boilers
offered for first registration (s. 7(6)). -/
def boilerRandomCheckMaxPercent : Nat := 25

def boilerRandomCheckLawful (checked offered : Nat) : Bool :=
  decide (checked * 100 ≤ offered * boilerRandomCheckMaxPercent)

/-- At most one boiler in four may be counter-checked. -/
theorem boiler_s7_6_at_most_one_in_four {checked offered : Nat}
    (h : boilerRandomCheckLawful checked offered = true) : checked * 4 ≤ offered := by
  have h1 : checked * 100 ≤ offered * 25 := of_decide_eq_true h
  have h2 : checked * 4 * 25 ≤ offered * 25 := by
    rw [z_mul_assoc]
    exact h1
  exact Nat.le_of_mul_le_mul_right h2 (by decide)

theorem boiler_s7_6_examples :
    boilerRandomCheckLawful 10 40 = true ∧ boilerRandomCheckLawful 11 40 = false := by
  decide

/-! ### 3.3 Renewal, provisional orders and interim use (ss. 8–10) -/

def boiler8Text : StatutoryText :=
  { act := "Boilers and Pressure Vessels Ordinance, 2002"
    citation := "Section 8(2)-(4)"
    pdfFile := boilersPdf
    pdfPage := 6
    verbatim := "for a renewal thereof under intimation to the Chief Inspector for such period not exceeding twelve months as he may specify in the application. | shall fix a date, within fifteen days or such shorter period as may be agreed with the owner from the date of the receipt, for the examination of the boiler and shall give the owner thereof not less than three days notice the date so fixed | for renewal of the Registration Certificate authorizing the use of the boiler for such period not exceeding twelve months" }

/-- Minimum notice to the owner of the renewal examination date (s. 8(3)). -/
def boilerRenewalNoticeDays : Nat := 3

/-- A renewal examination schedule: the date falls within fifteen days of receipt and the owner has
not less than three days' notice of it (s. 8(3)). -/
def boilerRenewalScheduleLawful (receiptDay noticeDay examDay : Nat) : Bool :=
  decide (examDay ≤ receiptDay + boilerExaminationDateDays) &&
    decide (noticeDay + boilerRenewalNoticeDays ≤ examDay)

/-- The notice must therefore issue within twelve days of receipt. -/
theorem boiler_s8_3_notice_within_twelve_days {receiptDay noticeDay examDay : Nat}
    (h : boilerRenewalScheduleLawful receiptDay noticeDay examDay = true) :
    noticeDay ≤ receiptDay + 12 := by
  have h1 : examDay ≤ receiptDay + 15 := of_decide_eq_true (band_left h)
  have h2 : noticeDay + 3 ≤ examDay := of_decide_eq_true (band_right h)
  have e : receiptDay + 12 + 3 = receiptDay + 15 := Nat.add_assoc receiptDay 12 3
  have h3 : noticeDay + 3 ≤ receiptDay + 12 + 3 :=
    Nat.le_trans (Nat.le_trans h2 h1) (Nat.le_of_eq e.symm)
  exact z_le_of_add_le_add_right h3

theorem boiler_s8_3_examples :
    boilerRenewalScheduleLawful 0 12 15 = true ∧ boilerRenewalScheduleLawful 0 13 15 = false ∧
    boilerRenewalScheduleLawful 0 10 16 = false := by
  decide

def boiler8Sub7Text : StatutoryText :=
  { act := "Boilers and Pressure Vessels Ordinance, 2002"
    citation := "Section 8(7)"
    pdfFile := boilersPdf
    pdfPage := 7
    verbatim := "(7) The aggrieved party may, within seven days of the order, apply to the Board regarding rejection of his request for the renewal of Registration Certificate and the Board shall issue appropriate orders either approving or disapproving the order of the Chief Inspector within thirty days of notice of order of the Chief Inspector." }

/-- Days to apply to the Board against a refusal to renew (s. 8(7)). -/
def boilerRenewalRefusalApplicationDays : Nat := 7

/-- Days for the Board's order under ss. 8(7) and 11(3), and its decision under s. 17(2). -/
def boilerBoardDecisionDays : Nat := 30

/-- Under s. 8(7) the Board's thirty days run from notice of the Chief Inspector's order, so even
an application on the last permitted day leaves the Board twenty-three days. -/
theorem boiler_s8_7_board_has_twenty_three_days {applicationDay : Nat}
    (h : applicationDay ≤ boilerRenewalRefusalApplicationDays) :
    applicationDay + 23 ≤ boilerBoardDecisionDays :=
  Nat.add_le_add_right h 23

def boiler9And10Text : StatutoryText :=
  { act := "Boilers and Pressure Vessels Ordinance, 2002"
    citation := "Sections 9(2)(a), 10(2)"
    pdfFile := boilersPdf
    pdfPage := 7
    verbatim := "(a) on the expiry of six months from the date on which it is granted | who may authorize the use of the boiler for a period not exceeding three months after the expiry of the Registration Certificate. | provisional certificate not exceeding three months" }

/-- A provisional order lapses six months after it is granted (s. 9(2)(a)). -/
def boilerProvisionalOrderMonths : Nat := 6

/-- Emergency use after expiry of the certificate, and a provisional certificate, are each capped
at three months (s. 10(2)). -/
def boilerEmergencyUseMaxMonths : Nat := 3

def boilerProvisionalCertificateMaxMonths : Nat := 3

/-- The interim instruments are exact fractions of the twelve-month certificate: a half and a
quarter. -/
theorem boiler_ss9_10_interim_periods :
    2 * boilerProvisionalOrderMonths = boilerCertificateMaxMonths ∧
    4 * boilerEmergencyUseMaxMonths = boilerCertificateMaxMonths ∧
    boilerProvisionalCertificateMaxMonths = boilerEmergencyUseMaxMonths :=
  ⟨rfl, rfl, rfl⟩

/-! ### 3.4 Revocation, accidents and appeals (ss. 11, 16, 17) -/

def boiler11Text : StatutoryText :=
  { act := "Boilers and Pressure Vessels Ordinance, 2002"
    citation := "Section 11(1) proviso, (3)"
    pdfFile := boilersPdf
    pdfPage := 8
    verbatim := "the order shall not take effect until the expiry of fifteen days from the receipt of such communication. | (3) The Board shall issue appropriate orders either approving or disapproving the order of the Chief Inspector within thirty days of notice of the order of the Chief Inspector." }

/-- The grounds of revocation in s. 11(1)(a)–(d). -/
inductive RevocationGround
  | fraudOrError          -- (a)
  | defect                -- (b)
  | noCertifiedPerson     -- (c)
  | notMaintained         -- (d)
  deriving Repr, DecidableEq

/-- Days after receipt of the written reasons before the revocation takes effect: fifteen on
ground (d), none on the others (s. 11(1), proviso). -/
def boilerRevocationDelayDays : RevocationGround → Nat
  | .notMaintained => 15
  | _ => 0

theorem boiler_s11_only_ground_d_is_delayed (g : RevocationGround) :
    boilerRevocationDelayDays g = 0 ∨ g = .notMaintained := by
  cases g
  case notMaintained => exact Or.inr rfl
  all_goals exact Or.inl rfl

/-- A ground-(d) revocation can take effect before the Board's thirty days have run. -/
theorem boiler_s11_revocation_may_bite_before_board_order :
    boilerRevocationDelayDays .notMaintained < boilerBoardDecisionDays := by
  decide

def boiler16Text : StatutoryText :=
  { act := "Boilers and Pressure Vessels Ordinance, 2002"
    citation := "Section 16(1)"
    pdfFile := boilersPdf
    pdfPage := 9
    verbatim := "shall, within twenty-four hours of the accident, report the same in writing to the Inspector" }

/-- An accident must be reported in writing within twenty-four hours (s. 16(1)). -/
def boilerAccidentReportHours : Nat := 24

def boilerAccidentReportTimely (hoursAfterAccident : Nat) : Bool :=
  decide (hoursAfterAccident ≤ boilerAccidentReportHours)

theorem boiler_s16_twenty_four_hours :
    boilerAccidentReportTimely 24 = true ∧ boilerAccidentReportTimely 25 = false := by
  decide

def boiler17Text : StatutoryText :=
  { act := "Boilers and Pressure Vessels Ordinance, 2002"
    citation := "Section 17(1)-(2)"
    pdfFile := boilersPdf
    pdfPage := 9
    verbatim := "may, within fifteen days of the communication to him of such order, refer appeal to the Board. | (2) The Board shall communicate the decision in thirty days of receipt of an appeal" }

/-- Days to refer an appeal to the Board from communication of the order (s. 17(1)). -/
def boilerAppealDays : Nat := 15

def boilerAppealTimely (dayReferred : Nat) : Bool := decide (dayReferred ≤ boilerAppealDays)

/-- Last day for the Board to communicate its decision on an appeal referred on `dayReferred`,
counted from communication of the order appealed against (s. 17(2)). -/
def boilerAppealDecisionDeadline (dayReferred : Nat) : Nat := dayReferred + boilerBoardDecisionDays

/-- A timely appeal is decided within forty-five days of the order being communicated. -/
theorem boiler_s17_decided_within_forty_five_days {dayReferred : Nat}
    (h : boilerAppealTimely dayReferred = true) : boilerAppealDecisionDeadline dayReferred ≤ 45 :=
  Nat.add_le_add_right (of_decide_eq_true h) 30

/-- A refusal to renew can be challenged under s. 8(7) (seven days) or s. 17(1)(a) (fifteen days):
the Ordinance gives two different windows for the same grievance. -/
theorem boiler_s8_7_vs_s17_windows_differ :
    boilerRenewalRefusalApplicationDays < boilerAppealDays := by
  decide

/-! ### 3.5 Penalties and limitation (ss. 19–23) -/

def boiler19To22Text : StatutoryText :=
  { act := "Boilers and Pressure Vessels Ordinance, 2002"
    citation := "Sections 19, 21, 22(1)"
    pdfFile := boilersPdf
    pdfPage := 10
    verbatim := "shall be punishable with fine which may extend to ten thousand rupees. | hall be punishable with fine which may extend to twenty-five thousands rupees. | shall be punishable with fine which may extend to twenty five thousands rupees." }

def boiler22Text : StatutoryText :=
  { act := "Boilers and Pressure Vessels Ordinance, 2002"
    citation := "Section 22(2)-(3)"
    pdfFile := boilersPdf
    pdfPage := 11
    verbatim := "(2) Whoever use the boiler without getting it registered under this Ordinance shall be punishable with a fine which may extend to fifty thousands rupees. | (3) whoever fraudulently marks upon a boiler a register number which has not been allotted to it under this Ordinance or any Act repealed hereby, shall be punishable with imprisonment which may extend to two years, or with a fine which may extend to fifty thousands rupees or with both." }

/-- The offences of ss. 19, 21 and 22 that carry a stated ceiling. -/
inductive BoilerOffence
  | minor                -- s. 19
  | other                -- s. 21
  | tamperingWithNumber  -- s. 22(1)
  | unregisteredUse      -- s. 22(2)
  | fraudulentMarking    -- s. 22(3)
  deriving Repr, DecidableEq

structure BoilerPenalty where
  maxMonths : Nat
  maxFine : Nat
  deriving Repr, DecidableEq

def boilerPenalty : BoilerOffence → BoilerPenalty
  | .minor => ⟨0, 10000⟩
  | .other => ⟨0, 25000⟩
  | .tamperingWithNumber => ⟨0, 25000⟩
  | .unregisteredUse => ⟨0, 50000⟩
  | .fraudulentMarking => ⟨24, 50000⟩

/-- Fraudulently marking a register number is the only offence carrying imprisonment. -/
theorem boiler_only_fraudulent_marking_imprisonable (o : BoilerOffence) :
    (boilerPenalty o).maxMonths = 0 ∨ o = .fraudulentMarking := by
  cases o
  case fraudulentMarking => exact Or.inr rfl
  all_goals exact Or.inl rfl

theorem boiler_max_fine_fifty_thousand (o : BoilerOffence) : (boilerPenalty o).maxFine ≤ 50000 := by
  cases o <;> decide

theorem boiler_fine_ladder :
    (boilerPenalty .minor).maxFine = 10000 ∧ (boilerPenalty .other).maxFine = 25000 ∧
    (boilerPenalty .tamperingWithNumber).maxFine = 25000 ∧
    (boilerPenalty .unregisteredUse).maxFine = 2 * (boilerPenalty .other).maxFine ∧
    (boilerPenalty .fraudulentMarking) = ⟨24, 50000⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def boiler23Text : StatutoryText :=
  { act := "Boilers and Pressure Vessels Ordinance, 2002"
    citation := "Section 23"
    pdfFile := boilersPdf
    pdfPage := 11
    verbatim := "No prosecution for an offence punishable by or under this Ordinance shall be instituted- (a) after six months of the commission of an offence; and (b) without the previous sanction of the Chief Inspector." }

/-- No prosecution after six months from the offence, nor without the Chief Inspector's previous
sanction (s. 23). -/
def boilerProsecutionLimitMonths : Nat := 6

def boilerProsecutionMayBeInstituted (monthsSinceOffence : Nat) (chiefInspectorSanction : Bool) :
    Bool :=
  chiefInspectorSanction && decide (monthsSinceOffence ≤ boilerProsecutionLimitMonths)

theorem boiler_s23_no_prosecution_without_sanction (m : Nat) :
    boilerProsecutionMayBeInstituted m false = false := rfl

theorem boiler_s23_no_prosecution_after_six_months {m : Nat} (s : Bool) (h : 6 < m) :
    boilerProsecutionMayBeInstituted m s = false := by
  show (s && decide (m ≤ 6)) = false
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  cases s <;> rfl

theorem boiler_s23_prosecution_in_time {m : Nat} (h : m ≤ 6) :
    boilerProsecutionMayBeInstituted m true = true :=
  decide_eq_true h

/-! ### 3.6 The Board and the Ad hoc Technical Committee (ss. 25, 26, 28) -/

def boiler25Text : StatutoryText :=
  { act := "Boilers and Pressure Vessels Ordinance, 2002"
    citation := "Section 25(1)"
    pdfFile := boilersPdf
    pdfPage := 11
    verbatim := "(a) The Chairman to be nominated by the Ministry of Industries and Production, Government of Pakistan; (b) one Deputy Secretary from the Ministry of industries and Production, to be nominated by Federal Government who shall act as Secretary of the Board; (c) Chief Inspectors of all the four Provinces and Chief Inspector of the Islamabad Capital Territory; (d) one member to be nominated by the Federal Chamber of Commerce and Industry of Pakistan; (e) two members from users of boilers and pressure vessels to be nominated by the Ministry of Industries and Production, Government of Pakistan; (f) two members form users of boilers and pressure vessels to be nominated by the Ministry of industries and Production; and (g) one member from the insurance companies to be nominated by the Federal Government." }

/-- The classes of member listed in s. 25(1)(a)–(g), as printed. Clauses (e) and (f) both read
"from users of boilers and pressure vessels". -/
inductive BoilerBoardClass
  | chairman            -- (a)
  | secretary           -- (b)
  | chiefInspectors     -- (c)
  | chamberOfCommerce   -- (d)
  | usersClauseE        -- (e)
  | usersClauseF        -- (f)
  | insurance           -- (g)
  deriving Repr, DecidableEq

/-- Seats per class: clause (c) is the Chief Inspectors of the four Provinces and of the Islamabad
Capital Territory. -/
def boilerBoardSeats : BoilerBoardClass → Nat
  | .chairman => 1
  | .secretary => 1
  | .chiefInspectors => 4 + 1
  | .chamberOfCommerce => 1
  | .usersClauseE => 2
  | .usersClauseF => 2
  | .insurance => 1

def boilerBoardClasses : List BoilerBoardClass :=
  [.chairman, .secretary, .chiefInspectors, .chamberOfCommerce, .usersClauseE, .usersClauseF,
    .insurance]

def boilerBoardSize : Nat := (boilerBoardClasses.map boilerBoardSeats).foldl (· + ·) 0

theorem boiler_s25_board_of_thirteen : boilerBoardSize = 13 := rfl

/-- As printed, four seats go to users and none is named for manufacturers. -/
theorem boiler_s25_four_user_seats :
    boilerBoardSeats .usersClauseE + boilerBoardSeats .usersClauseF = 4 := rfl

def boiler28Text : StatutoryText :=
  { act := "Boilers and Pressure Vessels Ordinance, 2002"
    citation := "Section 28"
    pdfFile := boilersPdf
    pdfPage := 12
    verbatim := "The powers of the Board shall be exercised with a quorum of at least seven members of the Board in which representation of the manufacturers and users shall be mandatory. | (2) The Board shall meet once every three months" }

/-- Quorum of the Board (s. 28(1)). -/
def boilerBoardQuorum : Nat := 7

/-- A meeting is quorate with at least seven members present, among them representatives of the
manufacturers and of the users (s. 28(1)). -/
def boilerBoardQuorate (present : Nat) (manufacturersRepresented usersRepresented : Bool) : Bool :=
  manufacturersRepresented && usersRepresented && decide (boilerBoardQuorum ≤ present)

/-- Seven is the smallest majority of the thirteen-member Board. -/
theorem boiler_s28_quorum_is_least_majority :
    boilerBoardSize < 2 * boilerBoardQuorum ∧ 2 * (boilerBoardQuorum - 1) ≤ boilerBoardSize := by
  decide

/-- Hence any two quorate meetings of the full Board share at least one member. -/
theorem boiler_s28_two_quorums_overlap {a b : Nat} (ha : boilerBoardQuorum ≤ a)
    (hb : boilerBoardQuorum ≤ b) : boilerBoardSize < a + b :=
  Nat.lt_of_lt_of_le (by decide) (Nat.add_le_add ha hb)

/-- The chairman, the secretary and the five Chief Inspectors number exactly seven, but without
manufacturers' and users' representatives they are not a quorum. -/
theorem boiler_s28_officials_alone_not_quorate :
    boilerBoardSeats .chairman + boilerBoardSeats .secretary + boilerBoardSeats .chiefInspectors
      = boilerBoardQuorum ∧
    boilerBoardQuorate 7 false false = false ∧ boilerBoardQuorate 7 true true = true ∧
    boilerBoardQuorate 6 true true = false := by
  decide

/-- The Board meets once every three months (s. 28(2)): four meetings a year. -/
def boilerBoardMeetingIntervalMonths : Nat := 3

theorem boiler_s28_2_four_meetings_a_year : 12 / boilerBoardMeetingIntervalMonths = 4 := by decide

def boiler26Text : StatutoryText :=
  { act := "Boilers and Pressure Vessels Ordinance, 2002"
    citation := "Section 26"
    pdfFile := boilersPdf
    pdfPage := 12
    verbatim := "(a) Chairman to be nominated by the Provincial Government with the advice of the Board; (b) one section Officer from the Department of Industries to be nominated by the Provincial Government who shall act as Secretary of the Committee; (c) one member to be nominated by the Provincial Chamber of Commerce and Industries; (d) one member from the manufacturers of boilers and pressure vessels to be nominated by the Provincial Government; (e) one member from insurance companies to be nominated by the Ministry of Commerce; (f) one member from users of boilers and pressure vessels to be nominated by the Provincial Government; and (g) respective Chief inspector." }

/-- The seats of the Ad hoc Technical Committee (s. 26(a)–(g)). -/
inductive AdHocCommitteeSeat
  | chairman
  | secretary
  | provincialChamber
  | manufacturers
  | insurance
  | users
  | chiefInspector
  deriving Repr, DecidableEq

def boilerAdHocCommittee : List AdHocCommitteeSeat :=
  [.chairman, .secretary, .provincialChamber, .manufacturers, .insurance, .users, .chiefInspector]

theorem boiler_s26_committee_of_seven : boilerAdHocCommittee.length = 7 := rfl

/-- The provincial Committee is as large as the Board's quorum. -/
theorem boiler_s26_committee_size_equals_board_quorum :
    boilerAdHocCommittee.length = boilerBoardQuorum := rfl


/-! ## 4. Weights and Measures (International System) Act, 1967 (V of 1967) -/

/-! ### 4.1 The units fixed by ss. 2–5 -/

def wm2CandelaText : StatutoryText :=
  { act := "Weights and Measures (International System) Act, 1967"
    citation := "Section 2(3)"
    pdfFile := weightsPdf
    pdfPage := 3
    verbatim := "“candela” means one-sixtieth part of luminous intensity" }

def wm2DefsText : StatutoryText :=
  { act := "Weights and Measures (International System) Act, 1967"
    citation := "Section 2(10), (13), (13a), (18)"
    pdfFile := weightsPdf
    pdfPage := 4
    verbatim := "means the mass of the Platinum-irridium cylinder deposited at the International Bureau of Weights and Measures | “metre” means the length equal to 1,650,763.73 wave-lengths, in vacuum | “mole” means the amount of substance of a system which contains as many elementary entities as there are atoms in 0.012 Kilograms of carbon 12 | “second” means the duration of 9,192, 631, 770 periods of the radiation" }

def wm3To5Text : StatutoryText :=
  { act := "Weights and Measures (International System) Act, 1967"
    citation := "Sections 3, 4, 5"
    pdfFile := weightsPdf
    pdfPage := 5
    verbatim := "(1) The unit of electric current shall be an ampere. (2) The unit of luminous intensity shall be a candela. | The kelvin, unit of thermodynamic temperature, is the fraction 1/273.16 of the thermodynamic temperature of the triple point of water. | (1) The primary unit of mass shall be a kilogram: Provided that in the case of pearls and precious stones the primary unit of mass shall be a carat which is equal to one five-thousandth of one kilogram. (2) The primary unit of length shall be a metre. (3) The primary unit of area shall be the square metre. (4) The primary unit of volume shall be the cubic metre. (5) The primary unit of capacity shall be a litre. (6) The primary unit of time shall be a second." }

/-- The physical quantities for which ss. 3–5 fix a unit. -/
inductive Quantity
  | electricCurrent
  | luminousIntensity
  | thermodynamicTemperature
  | mass
  | length
  | area
  | volume
  | capacity
  | time
  deriving Repr, DecidableEq

inductive UnitName
  | ampere
  | candela
  | kelvin
  | kilogram
  | metre
  | squareMetre
  | cubicMetre
  | litre
  | second
  deriving Repr, DecidableEq

/-- The unit of each quantity (ss. 3, 4, 5). -/
def wmUnit : Quantity → UnitName
  | .electricCurrent => .ampere
  | .luminousIntensity => .candela
  | .thermodynamicTemperature => .kelvin
  | .mass => .kilogram
  | .length => .metre
  | .area => .squareMetre
  | .volume => .cubicMetre
  | .capacity => .litre
  | .time => .second

/-- The section that fixes it. -/
def wmUnitSection : Quantity → Nat
  | .electricCurrent => 3
  | .luminousIntensity => 3
  | .thermodynamicTemperature => 4
  | .mass => 5
  | .length => 5
  | .area => 5
  | .volume => 5
  | .capacity => 5
  | .time => 5

/-- The six "primary units of measure" of s. 5. -/
def wmPrimaryQuantities : List Quantity := [.mass, .length, .area, .volume, .capacity, .time]

theorem wm_s5_six_primary_units : wmPrimaryQuantities.length = 6 := rfl

/-- Metre, kilogram, second, ampere, kelvin and candela are each fixed by ss. 3–5. -/
theorem wm_ss3_5_si_base_units :
    wmUnit .length = .metre ∧ wmUnit .mass = .kilogram ∧ wmUnit .time = .second ∧
    wmUnit .electricCurrent = .ampere ∧ wmUnit .thermodynamicTemperature = .kelvin ∧
    wmUnit .luminousIntensity = .candela :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Distinct quantities have distinct units. -/
theorem wm_unit_injective {q r : Quantity} (h : wmUnit q = wmUnit r) : q = r := by
  cases q <;> cases r <;> first | rfl | exact UnitName.noConfusion h

/-- Only the metre, kilogram, second and the three derived primary units come from s. 5; the
ampere and candela come from s. 3 and the kelvin from s. 4. -/
theorem wm_unit_sections (q : Quantity) :
    wmUnitSection q = 5 ∨ q = .electricCurrent ∨ q = .luminousIntensity ∨
    q = .thermodynamicTemperature := by
  cases q
  case electricCurrent => exact Or.inr (Or.inl rfl)
  case luminousIntensity => exact Or.inr (Or.inr (Or.inl rfl))
  case thermodynamicTemperature => exact Or.inr (Or.inr (Or.inr rfl))
  all_goals exact Or.inl rfl

/-- The candela is one-sixtieth of the reference radiator's intensity (s. 2(3)). -/
def wmCandelaDenominator : Nat := 60

/-- The metre is 1,650,763.73 krypton-86 wave-lengths (s. 2(13)), here in hundredths. -/
def wmMetreWavelengthHundredths : Nat := 165076373

/-- The second is 9,192,631,770 periods of the caesium-133 radiation (s. 2(18)). -/
def wmSecondPeriods : Nat := 9192631770

/-- The mole refers to 0.012 kilogram of carbon 12 (s. 2(13a)), i.e. twelve grams. -/
def wmMoleCarbonGrams : Nat := 12

/-- The kelvin is the fraction 1/273.16 of the triple point of water (s. 4), here in hundredths. -/
def wmKelvinDenominatorHundredths : Nat := 27316

theorem wm_s2_s4_defining_constants :
    wmCandelaDenominator = 60 ∧ wmMetreWavelengthHundredths = 165076373 ∧
    wmSecondPeriods = 9192631770 ∧ wmMoleCarbonGrams = 12 ∧ wmKelvinDenominatorHundredths = 27316 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- For pearls and precious stones the primary unit of mass is the carat, one five-thousandth of a
kilogram (s. 5(1), proviso). -/
def wmCaratsPerKilogram : Nat := 5000

def wmCaratMilligrams : Nat := 1000000 / wmCaratsPerKilogram

/-- The statutory carat is exactly 200 milligrams: five carats to the gram. -/
theorem wm_s5_1_carat_is_200_milligrams :
    wmCaratMilligrams = 200 ∧ wmCaratMilligrams * wmCaratsPerKilogram = 1000000 ∧
    5 * wmCaratMilligrams = 1000 := by
  decide

/-! ### 4.2 Secondary units: powers of ten (s. 7) -/

def wm7Text : StatutoryText :=
  { act := "Weights and Measures (International System) Act, 1967"
    citation := "Section 7, proviso"
    pdfFile := weightsPdf
    pdfPage := 6
    verbatim := "Provided that every such secondary unit except that of time shall be an integral positive or negative power of ten of the relevant primary unit." }

/-- `n` primary units make one secondary unit only if `n` is a power of ten (s. 7, proviso) —
except for time. -/
def wmIsPowerOfTen (n : Nat) : Prop := ∃ k : Nat, 10 ^ k = n

private theorem one_le_ten_pow (k : Nat) : 1 ≤ 10 ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul ih (by decide : 1 ≤ 10)

private theorem hundred_le_ten_pow (k : Nat) : 100 ≤ 10 ^ (k + 2) := by
  rw [Nat.pow_succ, Nat.pow_succ, z_mul_assoc]
  exact Nat.mul_le_mul (one_le_ten_pow k) (Nat.le_refl (10 * 10))

private theorem not_power_of_ten_between {n : Nat} (h1 : 10 < n) (h2 : n < 100) :
    ¬ wmIsPowerOfTen n := by
  intro ⟨k, hk⟩
  cases k with
  | zero =>
    rw [← hk] at h1
    exact absurd h1 (by decide)
  | succ k =>
    cases k with
    | zero =>
      rw [← hk] at h1
      exact absurd h1 (by decide)
    | succ k =>
      have h3 : 100 ≤ 10 ^ (k + 2) := hundred_le_ten_pow k
      rw [hk] at h3
      exact Nat.lt_irrefl n (Nat.lt_of_lt_of_le h2 h3)

/-- A thousand metres (the kilometre) is an admissible secondary unit. -/
theorem wm_s7_thousand_is_power_of_ten : wmIsPowerOfTen 1000 := ⟨3, rfl⟩

/-- Sixty is not a power of ten: a sixty-second minute is possible only because s. 7 excepts time. -/
theorem wm_s7_sixty_not_power_of_ten : ¬ wmIsPowerOfTen 60 :=
  not_power_of_ten_between (by decide) (by decide)

/-- Nor is twelve: a duodecimal sub-division (twelve inches to the foot) cannot be a secondary
unit. -/
theorem wm_s7_twelve_not_power_of_ten : ¬ wmIsPowerOfTen 12 :=
  not_power_of_ten_between (by decide) (by decide)

/-- Whether a secondary unit of `n` primary units is admissible for quantity `q`. -/
def wmSecondaryUnitAdmissible (q : Quantity) (n : Nat) : Prop :=
  q = .time ∨ wmIsPowerOfTen n

theorem wm_s7_minute_admissible_for_time : wmSecondaryUnitAdmissible .time 60 := Or.inl rfl

theorem wm_s7_sixty_inadmissible_for_length : ¬ wmSecondaryUnitAdmissible .length 60 := by
  intro h
  cases h with
  | inl h => exact Quantity.noConfusion h
  | inr h => exact wm_s7_sixty_not_power_of_ten h

/-! ### 4.3 Verification, transition and penalties (ss. 11, 22, 24, 35, 41) -/

def wm11Text : StatutoryText :=
  { act := "Weights and Measures (International System) Act, 1967"
    citation := "Section 11(2)"
    pdfFile := weightsPdf
    pdfPage := 7
    verbatim := "shall be verified with the reference standards at least once in every five years and marked with the date of such verification." }

/-- Secondary standards are verified against the reference standards at least once in every five
years (s. 11(2)). -/
def wmSecondaryStandardVerificationYears : Nat := 5

def wmSecondaryStandardInDate (yearsSinceVerification : Nat) : Bool :=
  decide (yearsSinceVerification ≤ wmSecondaryStandardVerificationYears)

theorem wm_s11_2_five_year_verification :
    wmSecondaryStandardInDate 5 = true ∧ wmSecondaryStandardInDate 6 = false := by
  decide

def wm22And24Text : StatutoryText :=
  { act := "Weights and Measures (International System) Act, 1967"
    citation := "Sections 22, 24(2)"
    pdfFile := weightsPdf
    pdfPage := 9
    verbatim := "shall, after the expiry of six months from the date on which this section has come into force | for such period not exceeding three years from that date, as may be specified in the notification. | (3) Whoever contravenes the provisions of sub-section (1) shall be punishable with rigorous imprisonment for a term which may extend to six months, or with fine which may extend to two thousand and five hundred rupees, or with both. | (2) Whoever contravenes the provisions of sub-section (1) shall be punishable with fine which may extend to five thousand rupees." }

/-- Non-standard units may not be used after six months from the section's coming into force
(s. 22(1)), unless continued by notification for not more than three years from that date
(s. 22(2)). -/
def wmTransitionMonths : Nat := 6

def wmContinuanceMaxYears : Nat := 3

/-- Whether an old weight or measure may still be used `months` after s. 22 came into force, given
a continuance period notified under s. 22(2).
**Interpretive note:** Section 22(2) authorizes continuance "for such period not exceeding three
years from that date, as may be specified in the notification" (which could in principle be a
fractional-year or month-denominated period, e.g. 18 months). Here `continuanceYears` models
whole-year continuance periods (`0` = none, `1..3` = 1–3 years); whether fractional or whole-year,
no lawful continuance extends use past 36 months (`wm_s22_no_use_after_three_years`). -/
def wmOldUnitUsable (months continuanceYears : Nat) : Bool :=
  decide (months ≤ wmTransitionMonths) ||
    (decide (continuanceYears ≤ wmContinuanceMaxYears) && decide (months ≤ continuanceYears * 12))

theorem wm_s22_transition_examples :
    wmOldUnitUsable 6 0 = true ∧ wmOldUnitUsable 7 0 = false ∧ wmOldUnitUsable 36 3 = true ∧
    wmOldUnitUsable 37 3 = false ∧ wmOldUnitUsable 37 4 = false := by
  decide

/-- No lawful continuance carries an old unit beyond thirty-six months. -/
theorem wm_s22_no_use_after_three_years {months continuanceYears : Nat} (h : 36 < months) :
    wmOldUnitUsable months continuanceYears = false := by
  show (decide (months ≤ 6) ||
      (decide (continuanceYears ≤ 3) && decide (months ≤ continuanceYears * 12))) = false
  rw [decide_eq_false (Nat.not_le_of_gt (Nat.lt_trans (by decide : 6 < 36) h))]
  by_cases hc : continuanceYears ≤ 3
  · have h1 : continuanceYears * 12 ≤ 36 := Nat.mul_le_mul_right 12 hc
    rw [decide_eq_true hc, decide_eq_false (Nat.not_le_of_gt (Nat.lt_of_le_of_lt h1 h))]
    rfl
  · rw [decide_eq_false hc]
    rfl

/-- The surviving penalty ceilings: s. 22(3) (six months' rigorous imprisonment or Rs 2,500),
s. 24(2) (Rs 5,000) and the rule-breach ceiling of s. 41(3) (Rs 500). -/
def wmSection22MaxMonths : Nat := 6

def wmSection22MaxFine : Nat := 2500

def wmSection24MaxFine : Nat := 5000

def wm41Sub3Text : StatutoryText :=
  { act := "Weights and Measures (International System) Act, 1967"
    citation := "Section 41(3)"
    pdfFile := weightsPdf
    pdfPage := 12
    verbatim := "provide that a breach thereof shall be punishable with fine which may extend to five hundred rupees." }

def wmRuleBreachMaxFine : Nat := 500

theorem wm_fine_ladder :
    wmSection24MaxFine = 2 * wmSection22MaxFine ∧ wmSection22MaxFine = 5 * wmRuleBreachMaxFine ∧
    wmSection22MaxMonths = 6 :=
  ⟨rfl, rfl, rfl⟩

def wm35Text : StatutoryText :=
  { act := "Weights and Measures (International System) Act, 1967"
    citation := "Section 35 (omitted)"
    pdfFile := weightsPdf
    pdfPage := 10
    verbatim := "35. Appeal. Omitted by" }

/-- Section 35 ("Appeal") stands omitted, so the Act as printed fixes no appeal period. -/
def wmAppealPeriod : Option Period := none

theorem wm_s35_no_appeal_period : wmAppealPeriod = none := rfl

/-! ### 4.4 First Schedule: conversion rates -/

def wmFirstScheduleText : StatutoryText :=
  { act := "Weights and Measures (International System) Act, 1967"
    citation := "First Schedule"
    pdfFile := weightsPdf
    pdfPage := 13
    verbatim := "1 grain __ 0.000064799 kilogram 1 ounce __ 0.0283495 kilogram 1 pound __ 0.4535924 kilogram 1 cwt __ 50.802 kilograms 1 ton __ 1016.05 kilograms 1 tola __ 0.0116638 kilogram 1 seer __ 0.93310 kilogram 1 maund __ 37.3242 kilograms | 1 inch __ 0.0255 metre (exact) 1 foot __ 0.3048 metre (exact) 1 yard __ 0.9144 metre (exact) 1 mile __ 1609.344 metres (exact) 1 nautical mile __ 1852 metres" }

/-- Length rows of the First Schedule in ten-thousandths of a metre, exactly as printed. -/
def wmInchPrinted : Nat := 255

def wmFoot : Nat := 3048

def wmYard : Nat := 9144

def wmMile : Nat := 16093440

def wmNauticalMile : Nat := 18520000

/-- The foot, yard and mile rows (all marked "exact") agree with one another. -/
theorem wm_schedule_foot_yard_mile_consistent :
    3 * wmFoot = wmYard ∧ 1760 * wmYard = wmMile ∧ 5280 * wmFoot = wmMile := by
  decide

/-- The inch row does not: twelve printed inches are 0.3060 m, not the 0.3048 m of the foot row.
The foot row implies an inch of 0.0254 m. -/
theorem wm_schedule_inch_row_inconsistent :
    12 * wmInchPrinted = 3060 ∧ 12 * wmInchPrinted ≠ wmFoot ∧ 12 * 254 = wmFoot := by
  decide

/-- Weight rows in millionths of a gram (10⁻⁹ kg), exactly as printed. -/
def wmOunce : Nat := 28349500

def wmPound : Nat := 453592400

def wmTola : Nat := 11663800

def wmSeer : Nat := 933100000

def wmMaund : Nat := 37324200000

/-- The weight rows are independently rounded, not exact multiples of one another: sixteen ounces
fall 0.4 mg short of the pound, forty seers 0.2 g short of the maund, and eighty tolas exceed the
seer by 4 mg. -/
theorem wm_schedule_weight_rows_rounded :
    wmPound - 16 * wmOunce = 400 ∧ wmMaund - 40 * wmSeer = 200000 ∧
    80 * wmTola - wmSeer = 4000 := by
  decide


/-! ## 5. Pakistan Merchant Shipping Ordinance, 2001 (LII of 2001) -/

/-! ### 5.1 Registration: charter, exemptions and the sixty-four shares (ss. 13, 15, 17) -/

def mso13Sub2Text : StatutoryText :=
  { act := "Pakistan Merchant Shipping Ordinance, 2001"
    citation := "Section 13(2)"
    pdfFile := shippingPdf
    pdfPage := 38
    verbatim := "(2) A ship on bareboat or demise charter for a period of not less than six months may be registered as a Pakistani ship" }

/-- Shortest bareboat or demise charter that supports registration as a Pakistani ship
(s. 13(2)). -/
def msoBareboatCharterMinMonths : Nat := 6

def msoBareboatRegistrable (charterMonths : Nat) (qualifiedCharterer : Bool) : Bool :=
  qualifiedCharterer && decide (msoBareboatCharterMinMonths ≤ charterMonths)

theorem mso_s13_2_six_month_charter :
    msoBareboatRegistrable 6 true = true ∧ msoBareboatRegistrable 5 true = false ∧
    msoBareboatRegistrable 12 false = false := by
  decide

def mso15Text : StatutoryText :=
  { act := "Pakistan Merchant Shipping Ordinance, 2001"
    citation := "Section 15"
    pdfFile := shippingPdf
    pdfPage := 38
    verbatim := "The following ships shall be exempted from registry under this Ordinance, namely :- (a) Ships not exceeding fifteen tonnes net registered tonnage employed solely in navigation on the rivers or coasts of Pakistan within which the managing owners of the ships are resident; (b) Ships not exceeding thirty tonnes net registered tonnage and not having a whole or fixed deck, and employed solely in fishing or trading coastwise on the shores of Pakistan; and (c) Ships belonging to Government of Pakistan except where expressly provided by notification in official Gazette." }

/-- Exemption from registry (s. 15):
* (a) not exceeding fifteen tonnes net, employed solely on the rivers or coasts of Pakistan within
  which the managing owners of the ships are resident (`riverOrCoastOnly && managingOwnersLocallyResident`);
* (b) not exceeding thirty tonnes net, without a whole or fixed deck, and employed solely in fishing
  or coastwise trade on the shores of Pakistan;
* (c) ships belonging to the Government of Pakistan, except where expressly provided by notification
  in the official Gazette (`government && !gazetteRequiresRegistration`). -/
def msoExemptFromRegistry (netTonnage : Nat)
    (riverOrCoastOnly managingOwnersLocallyResident undecked fishingOrCoastwiseOnly
      government gazetteRequiresRegistration : Bool) : Bool :=
  (government && !gazetteRequiresRegistration) ||
    (riverOrCoastOnly && managingOwnersLocallyResident && decide (netTonnage ≤ 15)) ||
    (undecked && fishingOrCoastwiseOnly && decide (netTonnage ≤ 30))

/-- A ship belonging to the Government of Pakistan is exempt under s. 15(c) only when no official
Gazette notification expressly requires its registration. -/
theorem mso_s15_government_ships_exempt (t : Nat) (r m u f : Bool) :
    msoExemptFromRegistry t r m u f true false = true := rfl

/-- Where an official Gazette notification expressly requires registration, s. 15(c) does not exempt
a Government ship (which is then exempt only if it independently qualifies under clause (a) or (b)). -/
theorem mso_s15_government_ship_not_exempt_when_notified {t : Nat} (r m u f : Bool) (h : 30 < t) :
    msoExemptFromRegistry t r m u f true true = false := by
  unfold msoExemptFromRegistry
  rw [decide_eq_false (Nat.not_le_of_gt (Nat.lt_trans (by decide : 15 < 30) h)),
    decide_eq_false (Nat.not_le_of_gt h)]
  cases r <;> cases m <;> cases u <;> cases f <;> rfl

/-- A river or coastal craft of fifteen tonnes or less whose managing owners reside in the local
area of operation is exempt under s. 15(a). -/
theorem mso_s15_small_river_craft_exempt {t : Nat} (u f g n : Bool) (h : t ≤ 15) :
    msoExemptFromRegistry t true true u f g n = true := by
  unfold msoExemptFromRegistry
  rw [decide_eq_true h]
  cases g <;> cases n <;> rfl

/-- Without local residence of the managing owners, s. 15(a) does not exempt a decked private craft
even at fifteen tonnes or less. -/
theorem mso_s15_non_resident_owners_not_exempt_under_a (t : Nat) (r f n : Bool) :
    msoExemptFromRegistry t r false false f false n = false := by
  unfold msoExemptFromRegistry
  cases r <;> rfl

/-- No privately owned ship over thirty tonnes net is exempt, whatever her build or trade. -/
theorem mso_s15_over_thirty_tonnes_never_exempt {t : Nat} (r m u f n : Bool) (h : 30 < t) :
    msoExemptFromRegistry t r m u f false n = false := by
  unfold msoExemptFromRegistry
  rw [decide_eq_false (Nat.not_le_of_gt (Nat.lt_trans (by decide : 15 < 30) h)),
    decide_eq_false (Nat.not_le_of_gt h)]
  cases r <;> cases m <;> cases u <;> cases f <;> rfl

/-- A privately owned decked ship over fifteen tonnes is not exempt even if under thirty. -/
theorem mso_s15_decked_over_fifteen_not_exempt {t : Nat} (r m f n : Bool) (h : 15 < t) :
    msoExemptFromRegistry t r m false f false n = false := by
  unfold msoExemptFromRegistry
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  cases r <;> cases m <;> rfl

theorem mso_s15_examples :
    msoExemptFromRegistry 15 true true false false false false = true ∧
    msoExemptFromRegistry 15 true false false false false false = false ∧
    msoExemptFromRegistry 16 true true false false false false = false ∧
    msoExemptFromRegistry 30 false false true true false false = true ∧
    msoExemptFromRegistry 31 false false true true false false = false ∧
    msoExemptFromRegistry 50 false false false false true false = true ∧
    msoExemptFromRegistry 50 false false false false true true = false := by
  decide

def mso17Text : StatutoryText :=
  { act := "Pakistan Merchant Shipping Ordinance, 2001"
    citation := "Section 17(a)-(d)"
    pdfFile := shippingPdf
    pdfPage := 39
    verbatim := "(a) The property in a ship shall be divided into sixty-four shares; (b) subject to the provisions of this Ordinance with respect to joint owners or owners by transmission, not more than sixty-four individuals shall be entitled to be registered at the same time as owners of any one ship; but this rule shall not affect the beneficial title or any number of persons or of any company represented by or claiming under or through any registered owner or joint owner; (c) a person shall not be entitled to be registered as owner of a fractional part of a saher in a ship; but any number of persons not exceeding five may be registered as joint owners of a ship or of any shares therein; | (d) joint owners shall be considered as constituting one person only as regards the persons entitled to be registered" }

/-- The property in a ship is divided into sixty-four shares (s. 17(a)). -/
def msoSharesPerShip : Nat := 64

/-- Not more than sixty-four individuals may be registered as owners at once (s. 17(b)). -/
def msoMaxRegisteredOwners : Nat := 64

/-- Not more than five persons may be registered as joint owners of a ship or share (s. 17(c)). -/
def msoMaxJointOwners : Nat := 5

/-- One entry in the register: a whole number of shares (s. 17(c) forbids registration of a
fractional part of a share) held by one person or jointly by several, who by s. 17(d) count as one
person. -/
structure Holding where
  shares : Nat
  jointOwners : Nat
  deriving Repr, DecidableEq

def totalShares : List Holding → Nat
  | [] => 0
  | h :: t => h.shares + totalShares t

def totalJointOwners : List Holding → Nat
  | [] => 0
  | h :: t => h.jointOwners + totalJointOwners t

/-- Every entry holds at least one whole share and names between one and five persons. -/
def holdingsWellFormed : List Holding → Bool
  | [] => true
  | h :: t =>
      decide (1 ≤ h.shares) && decide (1 ≤ h.jointOwners) &&
        decide (h.jointOwners ≤ msoMaxJointOwners) && holdingsWellFormed t

/-- A register of ownership: well-formed entries accounting for exactly sixty-four shares. -/
def msoRegisterValid (l : List Holding) : Bool :=
  holdingsWellFormed l && decide (totalShares l = msoSharesPerShip)

private theorem length_le_totalShares (l : List Holding) (h : holdingsWellFormed l = true) :
    l.length ≤ totalShares l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x t ih =>
    have h' : (decide (1 ≤ x.shares) && decide (1 ≤ x.jointOwners) &&
        decide (x.jointOwners ≤ msoMaxJointOwners) && holdingsWellFormed t) = true := h
    have h1 : 1 ≤ x.shares := of_decide_eq_true (band_left (band_left (band_left h')))
    show t.length + 1 ≤ x.shares + totalShares t
    rw [Nat.add_comm]
    exact Nat.add_le_add h1 (ih (band_right h'))

private theorem totalJointOwners_le (l : List Holding) (h : holdingsWellFormed l = true) :
    totalJointOwners l ≤ 5 * l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x t ih =>
    have h' : (decide (1 ≤ x.shares) && decide (1 ≤ x.jointOwners) &&
        decide (x.jointOwners ≤ msoMaxJointOwners) && holdingsWellFormed t) = true := h
    have h1 : x.jointOwners ≤ 5 := of_decide_eq_true (band_right (band_left h'))
    show x.jointOwners + totalJointOwners t ≤ 5 * (t.length + 1)
    rw [Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add (ih (band_right h')) h1

/-- The sixty-four-owner limit of s. 17(b) follows from sixty-four shares (s. 17(a)) and the ban
on fractional shares (s. 17(c)): a valid register has at most sixty-four entries. -/
theorem mso_s17_at_most_sixty_four_registered_owners (l : List Holding)
    (h : msoRegisterValid l = true) : l.length ≤ msoMaxRegisteredOwners := by
  have h1 : l.length ≤ totalShares l := length_le_totalShares l (band_left h)
  have h2 : totalShares l = 64 := of_decide_eq_true (band_right h)
  rw [h2] at h1
  exact h1

/-- With joint ownership at most 64 × 5 = 320 persons can be named on the register of one ship. -/
theorem mso_s17_at_most_320_named_persons (l : List Holding) (h : msoRegisterValid l = true) :
    totalJointOwners l ≤ 320 :=
  Nat.le_trans (totalJointOwners_le l (band_left h))
    (Nat.mul_le_mul_left 5 (mso_s17_at_most_sixty_four_registered_owners l h))

theorem mso_s17_register_examples :
    msoRegisterValid [⟨32, 1⟩, ⟨16, 2⟩, ⟨16, 5⟩] = true ∧
    msoRegisterValid [⟨64, 6⟩] = false ∧ msoRegisterValid [⟨63, 1⟩] = false ∧
    msoRegisterValid [⟨64, 1⟩, ⟨0, 1⟩] = false := by
  decide

/-- Thirty-three shares are the smallest majority interest; thirty-two are exactly half. -/
theorem mso_s17_majority_interest : msoSharesPerShip < 2 * 33 ∧ 2 * 32 = msoSharesPerShip := by
  decide

/-! ### 5.2 Young persons at sea (ss. 2(60), 110–112) -/

def mso2YoungPersonText : StatutoryText :=
  { act := "Pakistan Merchant Shipping Ordinance, 2001"
    citation := "Section 2(60)"
    pdfFile := shippingPdf
    pdfPage := 35
    verbatim := "“young person” means a person under eighteen years of age." }

def mso110Text : StatutoryText :=
  { act := "Pakistan Merchant Shipping Ordinance, 2001"
    citation := "Sections 110, 111(1)"
    pdfFile := shippingPdf
    pdfPage := 61
    verbatim := "No person under fifteen years of age shall be engaged or carried to sea to work in any capacity in any ship except- (a) in a school ship, or training ship in accordance with the prescribed conditions; (b) in a ship in which all persons employed are members of one family; or (c) where such person is to be employed on nominal wages and shall be under the protection of his father or other adult near male relative. | no young person shall be engaged or carried to sea to work as a trimmer or stoker in any ship." }

def mso111And112Text : StatutoryText :=
  { act := "Pakistan Merchant Shipping Ordinance, 2001"
    citation := "Sections 111(2)-(3), 112(3)"
    pdfFile := shippingPdf
    pdfPage := 62
    verbatim := "(c) to the engagement or carrying to sea of a young person over sixteen years of age to work as a trimmer or stoker on a home trade ship in accordance with the prescribed conditions. (3) Where in any port a trimmer or stoker is required for any ship, other than a home trade ship or coasting ship, and no person over eighteen years of age is available, two young persons over sixteen years of age may be engaged and carried to sea to do the work which would otherwise have been done by one person over eighteen years of age. | (3) A certificate of physical fitness required by sub-section (1) shall remain in force for two years only from the date on which it is granted." }

/-- A "young person" is a person under eighteen (s. 2(60)). Ages are in completed years. -/
def msoYoungPersonAge : Nat := 18

/-- No person under fifteen may be engaged or carried to sea to work (s. 110). -/
def msoMinimumSeaAge : Nat := 15

/-- Age a young person must be over to work as a trimmer or stoker under s. 111(2)(c), (3). -/
def msoTrimmerStokerAge : Nat := 16

def msoIsYoungPerson (age : Nat) : Bool := decide (age < msoYoungPersonAge)

/-- The three exceptions of s. 110(a)–(c). -/
inductive Section110Exception
  | schoolOrTrainingShip
  | familyShip
  | nominalWagesUnderProtection
  deriving Repr, DecidableEq

def msoMayBeEngagedAtSea (age : Nat) (exception : Option Section110Exception) : Bool :=
  exception.isSome || decide (msoMinimumSeaAge ≤ age)

theorem mso_s110_under_fifteen_barred {age : Nat} (h : age < 15) :
    msoMayBeEngagedAtSea age none = false :=
  decide_eq_false (Nat.not_le_of_gt h)

theorem mso_s110_exception_lifts_bar (age : Nat) (e : Section110Exception) :
    msoMayBeEngagedAtSea age (some e) = true := rfl

theorem mso_s110_fifteen_and_over_allowed {age : Nat} (h : 15 ≤ age) :
    msoMayBeEngagedAtSea age none = true :=
  decide_eq_true h

/-- Between fifteen and seventeen a person may go to sea yet is still a "young person", subject to
ss. 111–112. -/
theorem mso_fifteen_to_seventeen_young_but_employable {age : Nat} (h1 : 15 ≤ age) (h2 : age < 18) :
    msoMayBeEngagedAtSea age none = true ∧ msoIsYoungPerson age = true :=
  ⟨decide_eq_true h1, decide_eq_true h2⟩

/-- The trade a ship is employed in, as far as s. 111 distinguishes it. -/
inductive ShipTrade
  | homeTrade
  | coasting
  | other
  deriving Repr, DecidableEq

/-- Whether **s. 111 alone** permits a person to work as a trimmer or stoker. Adults always may.
A young person is permitted by s. 111 only (i) in a school or training ship in accordance with
prescribed conditions, (ii) in a ship mainly propelled otherwise than by steam, (iii) being over
sixteen — read as having completed sixteen years — on a home-trade ship in accordance with
prescribed conditions, or (iv) being over sixteen, on a ship other than a home-trade or coasting
ship in a port where no adult is available (s. 111(3), two young persons then replacing one adult).

**Scope note:** This predicate checks s. 111 in isolation and operates cumulatively with s. 110's
general under-15 employment bar (`msoMayBeEngagedAtSea`) and s. 112's certificate-of-physical-fitness
requirement for all young persons (e.g., s. 111(2)(b) does not override s. 110 for a person under
fifteen on a non-steam ship unless a s. 110(a)–(c) exception also applies). -/
def msoMayTrimOrStoke (age : Nat) (schoolOrTrainingShip mainlyNonSteam : Bool) (trade : ShipTrade)
    (noAdultAvailable : Bool) : Bool :=
  schoolOrTrainingShip || mainlyNonSteam ||
    (decide (msoTrimmerStokerAge ≤ age) &&
      (match trade with
       | .homeTrade => true
       | .coasting => false
       | .other => noAdultAvailable)) ||
    decide (msoYoungPersonAge ≤ age)

theorem mso_s111_adults_unrestricted {age : Nat} (s m : Bool) (t : ShipTrade) (n : Bool)
    (h18 : 18 ≤ age) : msoMayTrimOrStoke age s m t n = true := by
  have h' : msoYoungPersonAge ≤ age := h18
  unfold msoMayTrimOrStoke
  rw [decide_eq_true h']
  cases s <;> cases m <;> cases t <;> cases n <;> cases decide (msoTrimmerStokerAge ≤ age) <;> rfl

/-- Under sixteen there is no route into the stokehold of a steamship outside a school or training
ship. -/
theorem mso_s111_under_sixteen_barred_on_steamships {age : Nat} (t : ShipTrade) (n : Bool)
    (h : age < 16) : msoMayTrimOrStoke age false false t n = false := by
  have h16 : ¬ msoTrimmerStokerAge ≤ age := Nat.not_le_of_gt h
  have h18 : ¬ msoYoungPersonAge ≤ age := Nat.not_le_of_gt (Nat.lt_trans h (by decide : 16 < 18))
  unfold msoMayTrimOrStoke
  rw [decide_eq_false h16, decide_eq_false h18]
  rfl

/-- On a coasting steamship a young person may not trim or stoke at any age. -/
theorem mso_s111_no_young_stokers_on_coasting_steamships {age : Nat} (n : Bool) (h : age < 18) :
    msoMayTrimOrStoke age false false .coasting n = false := by
  have h18 : ¬ msoYoungPersonAge ≤ age := Nat.not_le_of_gt h
  unfold msoMayTrimOrStoke
  rw [decide_eq_false h18]
  cases decide (msoTrimmerStokerAge ≤ age) <;> rfl

theorem mso_s111_examples :
    msoMayTrimOrStoke 15 false false .homeTrade false = false ∧
    msoMayTrimOrStoke 16 false false .homeTrade false = true ∧
    msoMayTrimOrStoke 17 false false .other false = false ∧
    msoMayTrimOrStoke 17 false false .other true = true ∧
    msoMayTrimOrStoke 17 false true .coasting false = true ∧
    msoMayTrimOrStoke 18 false false .coasting false = true := by
  decide

/-- Although s. 111(2)(b) does not itself bar trimming or stoking on a mainly non-steam ship,
s. 110 independently bars any person under fifteen unless a s. 110(a)–(c) exception applies. -/
theorem mso_ss110_111_non_steam_does_not_override_s110 {age : Nat} (t : ShipTrade) (n : Bool)
    (h : age < 15) :
    (msoMayBeEngagedAtSea age none && msoMayTrimOrStoke age false true t n) = false := by
  rw [mso_s110_under_fifteen_barred h]
  rfl

/-- Where no adult is available, two young persons over sixteen do the work of one adult trimmer
or stoker (s. 111(3)). -/
def msoYoungStokersInPlaceOf (adults : Nat) : Nat := 2 * adults

theorem mso_s111_3_two_for_one : msoYoungStokersInPlaceOf 1 = 2 := rfl

/-- A young person's certificate of physical fitness is in force for two years only (s. 112(3)). -/
def msoFitnessCertificateYears : Nat := 2

/-- A certificate granted at sixteen or later lasts until the holder ceases to be a young person. -/
theorem mso_s112_certificate_from_sixteen_covers_minority {age : Nat} (h : 16 ≤ age) :
    msoYoungPersonAge ≤ age + msoFitnessCertificateYears :=
  Nat.add_le_add_right h 2

/-- One granted at fifteen expires while the holder is still a young person. -/
theorem mso_s112_certificate_at_fifteen_expires_in_minority :
    msoIsYoungPerson (15 + msoFitnessCertificateYears) = true := by
  decide

/-! ### 5.3 Wages and allotment (ss. 154, 168) -/

def mso154Text : StatutoryText :=
  { act := "Pakistan Merchant Shipping Ordinance, 2001"
    citation := "Section 154(1)"
    pdfFile := shippingPdf
    pdfPage := 76
    verbatim := "shall pay to every seaman his wages within five days of the seamen's discharge" }

/-- A discharged seaman's wages are payable within five days of discharge (s. 154(1)). -/
def msoWagePaymentDays : Nat := 5

def msoWagesPaidInTime (dischargeDay paidDay : Nat) : Bool :=
  decide (paidDay ≤ dischargeDay + msoWagePaymentDays)

theorem mso_s154_five_days (d : Nat) :
    msoWagesPaidInTime d (d + 5) = true ∧ msoWagesPaidInTime d (d + 6) = false :=
  ⟨decide_eq_true (Nat.le_refl (d + 5)), decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self (d + 5)))⟩

def mso168Text : StatutoryText :=
  { act := "Pakistan Merchant Shipping Ordinance, 2001"
    citation := "Section 168(2)"
    pdfFile := shippingPdf
    pdfPage := 81
    verbatim := "(2) A seaman may require that a stipulation be inserted in the agreement for the allotment, by means of an allotment note, of any part, not exceeding two-thirds, of his wages" }

/-- A seaman may allot by allotment note any part of his wages not exceeding two-thirds
(s. 168(2)). -/
def msoAllotmentLawful (wages allotted : Nat) : Bool := decide (3 * allotted ≤ 2 * wages)

theorem mso_s168_two_thirds_examples :
    msoAllotmentLawful 9000 6000 = true ∧ msoAllotmentLawful 9000 6001 = false := by
  decide

/-- Whatever is lawfully allotted, the seaman keeps at least one third of his wages. -/
theorem mso_s168_seaman_keeps_one_third {allotted retained : Nat}
    (h : msoAllotmentLawful (allotted + retained) allotted = true) :
    allotted + retained ≤ 3 * retained := by
  have h1 : 3 * allotted ≤ 2 * (allotted + retained) := of_decide_eq_true h
  have e1 : 3 * allotted = 2 * allotted + allotted := Nat.succ_mul 2 allotted
  have e2 : 2 * (allotted + retained) = 2 * allotted + 2 * retained := Nat.mul_add 2 allotted retained
  rw [e1, e2, Nat.add_comm (2 * allotted) allotted, Nat.add_comm (2 * allotted) (2 * retained)] at h1
  have h2 : allotted ≤ 2 * retained := z_le_of_add_le_add_right h1
  have e3 : 3 * retained = 2 * retained + retained := Nat.succ_mul 2 retained
  rw [e3]
  exact Nat.add_le_add_right h2 retained

/-! ### 5.4 Division of loss in collisions (s. 419) -/

def mso419Text : StatutoryText :=
  { act := "Pakistan Merchant Shipping Ordinance, 2001"
    citation := "Section 419(1)"
    pdfFile := shippingPdf
    pdfPage := 166
    verbatim := "(1) Whenever by the fault of two or more ships damage or loss is caused to one or more of them or to the cargo of one or more of them or to any property on board one or more of them, the liability to make good the damage or loss shall be in proportion to the degree in which each ship was at fault: Provided that- (a) if, having regard to all the circumstances of the case, it is not possible to establish different degrees of fault, the liability shall be apportioned equally; (b) nothing in this section shall operate so as to render any ship liable for any loss or damage to which her fault has not contributed; and" }

/-- A two-ship apportionment: the loss, each ship's degree of fault, and the share each bears. -/
structure Apportionment where
  loss : Nat
  faultA : Nat
  faultB : Nat
  shareA : Nat
  shareB : Nat
  deriving Repr, DecidableEq

/-- Liability "in proportion to the degree in which each ship was at fault" (s. 419(1)), stated
exactly by cross-multiplication. -/
def Apportionment.Proportional (a : Apportionment) : Prop :=
  a.shareA * (a.faultA + a.faultB) = a.loss * a.faultA ∧
    a.shareB * (a.faultA + a.faultB) = a.loss * a.faultB

/-- Liability "apportioned equally" (s. 419(1), proviso (a)). -/
def Apportionment.Equal (a : Apportionment) : Prop :=
  a.shareA = a.shareB ∧ a.shareA + a.shareB = a.loss

/-- Proportional shares account for the whole loss — no more and no less. -/
theorem mso_s419_shares_exhaust_loss (a : Apportionment) (hpos : 0 < a.faultA + a.faultB)
    (h : a.Proportional) : a.shareA + a.shareB = a.loss := by
  have e : (a.shareA + a.shareB) * (a.faultA + a.faultB) = a.loss * (a.faultA + a.faultB) := by
    rw [z_add_mul, h.1, h.2, Nat.mul_add]
  exact mul_right_cancel' hpos e

/-- A ship whose fault has not contributed bears nothing (s. 419(1), proviso (b)), and the ship at
fault bears the whole loss. -/
theorem mso_s419_no_fault_no_liability (a : Apportionment) (hA : a.faultA = 0)
    (hB : 0 < a.faultB) (h : a.Proportional) : a.shareA = 0 ∧ a.shareB = a.loss := by
  have h1 : a.shareA * (a.faultA + a.faultB) = a.loss * a.faultA := h.1
  rw [hA, Nat.zero_add, Nat.mul_zero] at h1
  have hz : a.shareA = 0 := mul_right_cancel' hB (h1.trans (Nat.zero_mul a.faultB).symm)
  have hpos : 0 < a.faultA + a.faultB := Nat.lt_of_lt_of_le hB (Nat.le_add_left _ _)
  have hs : a.shareA + a.shareB = a.loss := mso_s419_shares_exhaust_loss a hpos h
  rw [hz, Nat.zero_add] at hs
  exact ⟨hz, hs⟩

/-- Equal degrees of fault give equal shares: at equal fault the proportional rule and the
"apportioned equally" fallback of proviso (a) coincide. -/
theorem mso_s419_equal_fault_equal_shares (a : Apportionment) (hEq : a.faultA = a.faultB)
    (hpos : 0 < a.faultA) (h : a.Proportional) : a.Equal := by
  have hsum : 0 < a.faultA + a.faultB := Nat.lt_of_lt_of_le hpos (Nat.le_add_right _ _)
  have h1 : a.shareA * (a.faultA + a.faultB) = a.loss * a.faultA := h.1
  have h2 : a.shareB * (a.faultA + a.faultB) = a.loss * a.faultB := h.2
  rw [← hEq] at h2
  rw [← hEq] at h1
  have hsame : a.shareA = a.shareB :=
    mul_right_cancel' (Nat.lt_of_lt_of_le hpos (Nat.le_add_right _ _)) (h1.trans h2.symm)
  exact ⟨hsame, mso_s419_shares_exhaust_loss a hsum h⟩

/-- Worked example: a loss of 900,000 with fault two-to-one is borne 600,000 / 300,000. -/
theorem mso_s419_two_to_one_example :
    (Apportionment.mk 900000 2 1 600000 300000).Proportional :=
  ⟨rfl, rfl⟩

/-! ### 5.5 Salvage disputes (s. 526(5)) -/

def mso526Text : StatutoryText :=
  { act := "Pakistan Merchant Shipping Ordinance, 2001"
    citation := "Section 526(5)"
    pdfFile := shippingPdf
    pdfPage := 204
    verbatim := "(5) Any dispute arising concerning the amount under this section hall be determined upon application made by either of the parties to the dispute- (a) to the District Judge, where the amount claimed does not exceed twenty-five thousand rupees; or (b) to the High Court, where the amount claimed exceeds twenty-five thousand rupees." }

inductive SalvageForum
  | districtJudge
  | highCourt
  deriving Repr, DecidableEq

/-- Rupee amount up to which a salvage dispute goes to the District Judge (s. 526(5)). -/
def msoSalvageDistrictJudgeLimit : Nat := 25000

def msoSalvageForum (amountClaimed : Nat) : SalvageForum :=
  if amountClaimed ≤ msoSalvageDistrictJudgeLimit then .districtJudge else .highCourt

theorem mso_s526_5_district_judge {amount : Nat} (h : amount ≤ 25000) :
    msoSalvageForum amount = .districtJudge :=
  if_pos h

theorem mso_s526_5_high_court {amount : Nat} (h : 25000 < amount) :
    msoSalvageForum amount = .highCourt :=
  if_neg (Nat.not_le_of_gt h)

/-! ### 5.6 Limitation of liability (ss. 541–543) -/

def mso541aText : StatutoryText :=
  { act := "Pakistan Merchant Shipping Ordinance, 2001"
    citation := "Section 541(1)(a)"
    pdfFile := shippingPdf
    pdfPage := 208
    verbatim := "(1) The limits of liability for claims other than those mentioned in section 542, arising on any distinct occasion, shall be calculated as follows- (a) in respect of claims for loss of life or personal injury- (i) 333,000 units of account for a ship with a tonnage not exceeding 500 tons; (ii) for a ship with a tonnage in excess thereof, the following amount in addition to that mentioned in sub-clause (i) - for each ton from 501 to 3,000 tons, 500 units of account ; for each ton from 3,001 to 30,000 tons, 333 units of account ; for each ton from 30,001 to 70,000 tons 250 units of account; and for each ton in excess of 70,000 tons, 167 units of account; and" }

def mso541bText : StatutoryText :=
  { act := "Pakistan Merchant Shipping Ordinance, 2001"
    citation := "Section 541(1)(b), (2), (5), (6)"
    pdfFile := shippingPdf
    pdfPage := 209
    verbatim := "(b) in respect of any other claims- (i) 167,000 units of account for a ship with a tonnage not exceeding 500 tons; and (ii) for a ship with a tonnage in excess thereof the following amount in addition to that mentioned in sub-clause (i) - for each ton from 501 to 30,000 tons, 167 units of account ; for each ton from 30,001 to 70,000 tons, 125 units of account ; and for each ton in excess of 70,000 tons, 83 units of account. (2) In the application of sub-section (1) to a ship with a tonnage of less than 300 tons that sub-section shall have effect as if- (a) in clause (a), in sub-clause (i), for the figure “333,000” the figure “166,667” were substituted; and (b) in clause (b), in sub-clause (i), for the figure “167000” the figure “83,333” were substituted. | (5) The limit of liability for any salvor not operating from any ship or for any salvor operating solely on the ship to, or in respect of which, he is rendering salvage services, shall be calculated according to a tonnage of 1,500 tons. | (6) For the purpose of this Chapter the ship’s tonnage shall be the gross tonnage" }

def mso543Text : StatutoryText :=
  { act := "Pakistan Merchant Shipping Ordinance, 2001"
    citation := "Section 543(1)"
    pdfFile := shippingPdf
    pdfPage := 210
    verbatim := "The unit of account referred to in sections 541 and 542 is the Special Drawing right as defined by the International Monetary Fund" }

/-- The unit of account of ss. 541–542 is the Special Drawing Right of the IMF (s. 543(1)); every
limit below is in units of account, and tonnage is gross tonnage (s. 541(6)). -/
def msoUnitOfAccount : String := "Special Drawing Right"

/-- Base amount for loss of life or personal injury: 333,000 up to 500 tons, replaced by 166,667
for a ship of less than 300 tons (s. 541(1)(a)(i), (2)(a)). -/
def msoLifeBase (tons : Nat) : Nat := if tons < 300 then 166667 else 333000

/-- Base amount for any other claims: 167,000 up to 500 tons, replaced by 83,333 for a ship of less
than 300 tons (s. 541(1)(b)(i), (2)(b)). -/
def msoPropertyBase (tons : Nat) : Nat := if tons < 300 then 83333 else 167000

/-- Limit for claims for loss of life or personal injury (s. 541(1)(a)): the base, plus 500 per ton
from 501 to 3,000, 333 from 3,001 to 30,000, 250 from 30,001 to 70,000 and 167 above 70,000. -/
def msoLifeLimit (tons : Nat) : Nat :=
  msoLifeBase tons + 500 * (min tons 3000 - 500) + 333 * (min tons 30000 - 3000) +
    250 * (min tons 70000 - 30000) + 167 * (tons - 70000)

/-- Limit for any other claims (s. 541(1)(b)): the base, plus 167 per ton from 501 to 30,000, 125
from 30,001 to 70,000 and 83 above 70,000. -/
def msoPropertyLimit (tons : Nat) : Nat :=
  msoPropertyBase tons + 167 * (min tons 30000 - 500) + 125 * (min tons 70000 - 30000) +
    83 * (tons - 70000)

/-- The limits at each statutory breakpoint. -/
theorem mso_s541_life_limit_breakpoints :
    msoLifeLimit 299 = 166667 ∧ msoLifeLimit 300 = 333000 ∧ msoLifeLimit 500 = 333000 ∧
    msoLifeLimit 501 = 333500 ∧ msoLifeLimit 3000 = 1583000 ∧ msoLifeLimit 30000 = 10574000 ∧
    msoLifeLimit 70000 = 20574000 ∧ msoLifeLimit 70001 = 20574167 := by
  decide

theorem mso_s541_property_limit_breakpoints :
    msoPropertyLimit 299 = 83333 ∧ msoPropertyLimit 300 = 167000 ∧ msoPropertyLimit 500 = 167000 ∧
    msoPropertyLimit 501 = 167167 ∧ msoPropertyLimit 30000 = 5093500 ∧
    msoPropertyLimit 70000 = 10093500 ∧ msoPropertyLimit 70001 = 10093583 := by
  decide

/-- The small-ship substitution of s. 541(2) halves the combined base: 166,667 + 83,333 = 250,000
against 333,000 + 167,000 = 500,000. -/
theorem mso_s541_2_small_ship_halves_combined_base :
    2 * (msoLifeBase 299 + msoPropertyBase 299) = msoLifeBase 300 + msoPropertyBase 300 := by
  decide

/-- Below 300 tons the limits do not vary with tonnage at all. -/
theorem mso_s541_2_flat_below_300_tons {tons : Nat} (h : tons < 300) :
    msoLifeBase tons = 166667 ∧ msoPropertyBase tons = 83333 :=
  ⟨if_pos h, if_pos h⟩

private theorem msoLifeBase_mono {t u : Nat} (h : t ≤ u) : msoLifeBase t ≤ msoLifeBase u := by
  unfold msoLifeBase
  by_cases hu : u < 300
  · rw [if_pos (Nat.lt_of_le_of_lt h hu), if_pos hu]
    exact Nat.le_refl 166667
  · rw [if_neg hu]
    by_cases ht : t < 300
    · rw [if_pos ht]
      decide
    · rw [if_neg ht]
      exact Nat.le_refl 333000

private theorem msoPropertyBase_mono {t u : Nat} (h : t ≤ u) :
    msoPropertyBase t ≤ msoPropertyBase u := by
  unfold msoPropertyBase
  by_cases hu : u < 300
  · rw [if_pos (Nat.lt_of_le_of_lt h hu), if_pos hu]
    exact Nat.le_refl 83333
  · rw [if_neg hu]
    by_cases ht : t < 300
    · rw [if_pos ht]
      decide
    · rw [if_neg ht]
      exact Nat.le_refl 167000

/-- A larger ship never has a lower limit for life and injury claims. -/
theorem mso_s541_life_limit_mono {t u : Nat} (h : t ≤ u) : msoLifeLimit t ≤ msoLifeLimit u := by
  unfold msoLifeLimit
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (msoLifeBase_mono h)
    (Nat.mul_le_mul_left 500 (Nat.sub_le_sub_right (min_le_min_right' 3000 h) 500)))
    (Nat.mul_le_mul_left 333 (Nat.sub_le_sub_right (min_le_min_right' 30000 h) 3000)))
    (Nat.mul_le_mul_left 250 (Nat.sub_le_sub_right (min_le_min_right' 70000 h) 30000)))
    (Nat.mul_le_mul_left 167 (Nat.sub_le_sub_right h 70000))

/-- Nor for other claims. -/
theorem mso_s541_property_limit_mono {t u : Nat} (h : t ≤ u) :
    msoPropertyLimit t ≤ msoPropertyLimit u := by
  unfold msoPropertyLimit
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (msoPropertyBase_mono h)
    (Nat.mul_le_mul_left 167 (Nat.sub_le_sub_right (min_le_min_right' 30000 h) 500)))
    (Nat.mul_le_mul_left 125 (Nat.sub_le_sub_right (min_le_min_right' 70000 h) 30000)))
    (Nat.mul_le_mul_left 83 (Nat.sub_le_sub_right h 70000))

/-- A salvor not operating from a ship is treated as a ship of 1,500 tons (s. 541(5)). -/
def msoSalvorDeemedTonnage : Nat := 1500

theorem mso_s541_5_salvor_limits :
    msoLifeLimit msoSalvorDeemedTonnage = 833000 ∧
    msoPropertyLimit msoSalvorDeemedTonnage = 334000 := by
  decide

def mso542Text : StatutoryText :=
  { act := "Pakistan Merchant Shipping Ordinance, 2001"
    citation := "Section 542(1)"
    pdfFile := shippingPdf
    pdfPage := 209
    verbatim := "(1) In respect of claims arising on any distinct occasion for loss of life or personal injury to passengers of a ship, the limit of liability of the ships owner thereof shall be in the amount of 46,666 units of accounts multiplied by the number of passenger which the ship is authorised to carry according to the passenger ship safety certificate issued in accordance with this Ordinance but not exceeding twenty-five million units of account." }

/-- Units of account per passenger the ship is authorised to carry (s. 542(1)). -/
def msoPassengerUnitsPerHead : Nat := 46666

/-- Overall ceiling for passenger claims (s. 542(1)). -/
def msoPassengerCap : Nat := 25000000

def msoPassengerLimit (authorisedPassengers : Nat) : Nat :=
  min (msoPassengerUnitsPerHead * authorisedPassengers) msoPassengerCap

/-- Up to 535 authorised passengers the per-head amount governs … -/
theorem mso_s542_per_head_governs {n : Nat} (h : n ≤ 535) :
    msoPassengerLimit n = 46666 * n := by
  have h1 : 46666 * n ≤ 25000000 := Nat.le_trans (Nat.mul_le_mul_left 46666 h) (by decide)
  show min (46666 * n) 25000000 = 46666 * n
  rw [Nat.min_def, if_pos h1]

/-- … and from 536 passengers the twenty-five-million ceiling binds. -/
theorem mso_s542_cap_binds {n : Nat} (h : 536 ≤ n) : msoPassengerLimit n = 25000000 := by
  have h1 : 25000000 < 46666 * n :=
    Nat.lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left 46666 h)
  show min (46666 * n) 25000000 = 25000000
  rw [Nat.min_def, if_neg (Nat.not_le_of_gt h1)]

theorem mso_s542_examples :
    msoPassengerLimit 100 = 4666600 ∧ msoPassengerLimit 535 = 24966310 ∧
    msoPassengerLimit 536 = 25000000 ∧ msoPassengerLimit 2000 = 25000000 := by
  decide


/-! ## 6. Pakistan Engineering Council Act, 1975 (V of 1976) -/

/-! ### 6.1 The Council, its office-bearers and general meetings (ss. 3, 4, 6, 7) -/

def pec3Sub4Text : StatutoryText :=
  { act := "Pakistan Engineering Council Act, 1975"
    citation := "Section 3(4)"
    pdfFile := pecPdf
    pdfPage := 7
    verbatim := "(a) a Chairman, being an engineer with not less than twenty years’ standing to be nominated by the Federal Government; (b) ten members, being engineers, of whom two each shall be nominated by the Federal Government and a Provincial Government; and (c) one member, being an engineer, to be nominated by each University." }

/-- Nominated members of the first Council: ten under s. 3(4)(b) ("of whom two each shall be
nominated by the Federal Government and a Provincial Government").
**Interpretive note:** The statutory phrase "a Provincial Government" is read distributively as
each of Pakistan's four Provincial Governments, so that two nominees from the Federal Government
and two from each of the four Provincial Governments (`2 × (1 + 4) = 10`) account for the stated
ten members. -/
def pecFirstCouncilNominatedMembers : Nat := 10

/-- Size of the first Council: a Chairman, the ten nominated members and one member for each
University (s. 3(4)). -/
def pecFirstCouncilSize (universities : Nat) : Nat :=
  1 + pecFirstCouncilNominatedMembers + universities

/-- Under the distributive reading of "a Provincial Government" in s. 3(4)(b) as each of the four
Provinces, "two each" across the Federal Government and four Provincial Governments equals the
stated ten members (`2 * (1 + 4) = 10`). -/
theorem pec_s3_4_ten_is_two_each_of_five_governments :
    pecFirstCouncilNominatedMembers = 2 * (1 + 4) := rfl

theorem pec_s3_4_first_council_at_least_eleven (universities : Nat) :
    11 ≤ pecFirstCouncilSize universities :=
  Nat.le_add_right 11 universities

def pec4Sub1Text : StatutoryText :=
  { act := "Pakistan Engineering Council Act, 1975"
    citation := "Section 4(1)"
    pdfFile := pecPdf
    pdfPage := 7
    verbatim := "There shall be a Chairman, Senior Vice-Chairman and four Vice-Chairmen of the Council who shall be eminent professional engineers of known integrity, competence, standing and stature with a minimum of twenty-five years of standing." }

def pec4Sub4Text : StatutoryText :=
  { act := "Pakistan Engineering Council Act, 1975"
    citation := "Section 4(4)"
    pdfFile := pecPdf
    pdfPage := 8
    verbatim := "shall hold office for a term of three years but no person shall hold office for more than two consecutive terms." }

/-- The office-bearers: a Chairman, a Senior Vice-Chairman and four Vice-Chairmen (s. 4(1)). -/
def pecOfficeBearers : Nat := 1 + 1 + 4

/-- Minimum standing of an office-bearer (s. 4(1)). -/
def pecOfficeBearerMinStandingYears : Nat := 25

/-- Term of office (ss. 4(4), 9(3)). -/
def pecTermYears : Nat := 3

/-- No person may hold office for more than two consecutive terms (ss. 4(4), 9(3)). -/
def pecMaxConsecutiveTerms : Nat := 2

def pecMayHoldAnotherConsecutiveTerm (consecutiveTermsHeld : Nat) : Bool :=
  decide (consecutiveTermsHeld < pecMaxConsecutiveTerms)

theorem pec_s4_six_office_bearers : pecOfficeBearers = 6 := rfl

theorem pec_s4_4_third_consecutive_term_barred :
    pecMayHoldAnotherConsecutiveTerm 0 = true ∧ pecMayHoldAnotherConsecutiveTerm 1 = true ∧
    pecMayHoldAnotherConsecutiveTerm 2 = false := by
  decide

/-- The longest unbroken tenure is therefore six years. -/
theorem pec_s4_4_max_consecutive_years : pecTermYears * pecMaxConsecutiveTerms = 6 := rfl

/-- However many consecutive terms are lawfully held, the tenure stays within six years. -/
theorem pec_s4_4_consecutive_tenure_bound {terms : Nat} (h : terms ≤ pecMaxConsecutiveTerms) :
    pecTermYears * terms ≤ 6 :=
  Nat.mul_le_mul_left 3 h

def pec6Text : StatutoryText :=
  { act := "Pakistan Engineering Council Act, 1975"
    citation := "Section 6(1)(a)"
    pdfFile := pecPdf
    pdfPage := 8
    verbatim := "(a) within fourteen days of the receipt by him of a requisition signed by not less than one hundred members" }

def pec7Text : StatutoryText :=
  { act := "Pakistan Engineering Council Act, 1975"
    citation := "Section 7(2)-(3)"
    pdfFile := pecPdf
    pdfPage := 9
    verbatim := "(2) To constitute a quorum at an annual or extraordinary general meeting of the Council, the presence of not less than one hundred members shall be necessary: Provided that, in respect of the Council as constituted under sub-section (4) of section 3, this sub-section shall have effect as if, for the words “one hundred” therein the word “six” were substituted. | (3) All decisions of the Council at an annual or extraordinary general meeting shall be taken by majority of the members present and voting." }

/-- Members whose signed requisition compels an extraordinary general meeting (s. 6(1)(a)). -/
def pecRequisitionMembers : Nat := 100

/-- Days within which the Chairman must then call the meeting (s. 6(1)(a)). -/
def pecExtraordinaryMeetingDays : Nat := 14

/-- Quorum of a general meeting (s. 7(2)). -/
def pecGeneralMeetingQuorum : Nat := 100

/-- Quorum of the first Council constituted under s. 3(4) (s. 7(2), proviso). -/
def pecFirstCouncilQuorum : Nat := 6

/-- Exactly as many members as can requisition a meeting are needed to make it quorate. -/
theorem pec_ss6_7_requisition_equals_quorum : pecRequisitionMembers = pecGeneralMeetingQuorum := rfl

/-- The first Council's quorum of six is a majority of its Chairman and ten nominated members, and
is always attainable. -/
theorem pec_s7_2_first_council_quorum (universities : Nat) :
    1 + pecFirstCouncilNominatedMembers < 2 * pecFirstCouncilQuorum ∧
    pecFirstCouncilQuorum ≤ pecFirstCouncilSize universities :=
  ⟨by decide, Nat.le_trans (by decide) (pec_s3_4_first_council_at_least_eleven universities)⟩

/-- Decisions are taken by majority of the members present and voting (s. 7(3)); the Act gives no
casting vote. -/
def pecGeneralMeetingCarried (votesFor votesAgainst : Nat) : Bool := decide (votesAgainst < votesFor)

theorem pec_s7_3_tie_not_carried (n : Nat) : pecGeneralMeetingCarried n n = false :=
  decide_eq_false (Nat.lt_irrefl n)

theorem pec_s7_3_majority_carries {f a : Nat} (h : a < f) : pecGeneralMeetingCarried f a = true :=
  decide_eq_true h

/-! ### 6.2 The Governing Body and the Management Committee (ss. 9, 9A) -/

def pec9Sub2aText : StatutoryText :=
  { act := "Pakistan Engineering Council Act, 1975"
    citation := "Section 9(2)(a)-(h)"
    pdfFile := pecPdf
    pdfPage := 10
    verbatim := "shall be composed of the following sixty-six professional engineers registered with the Council with a minimum twenty years standing, namely:- (a) the Chairman, Senior Vice-Chairman and four Vice-Chairmen one from each Province who shall also be the Chairman, Senior Vice-Chairmen and Vice-Chairmen of the Governing Body; (b) the Registrar; (c) two distinguished professional engineers to be nominated by the Federal Government one member each from Azad Jammu and Kashmir and Gilgit-Baltistan; (d) one distinguished professional engineer to be nominated by each Provincial Government; (e) Five Vice-Chancellors of engineering universities (one nominated by each Provincial and one by the Federal Government); (ea) Engineer-in-Chief, Pakistan Army; (f) President or Chairman Association of Consulting Engineers (Pakistan); (g) President or Chairman All Pakistan Contractors or their nominee; (h) Elected President of the Institution of Engineering of Pakistan" }

def pec9Sub2bText : StatutoryText :=
  { act := "Pakistan Engineering Council Act, 1975"
    citation := "Section 9(2)(i)-(k), (3)-(5)"
    pdfFile := pecPdf
    pdfPage := 11
    verbatim := "(i) Forty members to be elected in the prescribed manner in proportion to the number of engineers registered in each province, by the valid professional and registered engineers whose names are borne on the Register on the thirtieth June of the year in which election to the Governing Body are to be held, physical balloting will be held and no proxy voting to be permitted; (j) Elected President of Pakistan Engineering Congress; and (k) One nominees each from the following Ministry or Organizations of the Federal Government, not below the BPS-20, namely:⎯ (i) Planning Commission; (ii) Ministry of Science and Technology; (iii) Higher Education Commission. | (3) The members of the Governing Body, other than the Registrar, shall hold office for a term of three years and no person shall hold office for more than two consecutive terms. (4) The members of the Governing Body shall be nominated or, as the case may be, elected not less than fifteen days before the term of the outgoing members is due to expire. (5) The Governing Body shall hold at least three meetings per year, the quorum for which shall be thirty per cent of the total membership of the Governing Body." }

/-- The classes of member in s. 9(2)(a)–(k). -/
inductive GoverningBodyClass
  | officeBearers              -- (a)
  | registrar                  -- (b)
  | federalNominees            -- (c)
  | provincialNominees         -- (d)
  | viceChancellors            -- (e)
  | engineerInChief            -- (ea)
  | consultingEngineers        -- (f)
  | contractors                -- (g)
  | institutionOfEngineers     -- (h)
  | elected                    -- (i)
  | engineeringCongress        -- (j)
  | federalOrganizations       -- (k)
  deriving Repr, DecidableEq

/-- Seats per class. Clause (d) is one nominee of each of the four Provincial Governments (clause
(a) speaks of "four Vice-Chairmen one from each Province"). -/
def pecGoverningBodySeats : GoverningBodyClass → Nat
  | .officeBearers => 1 + 1 + 4
  | .registrar => 1
  | .federalNominees => 2
  | .provincialNominees => 4
  | .viceChancellors => 5
  | .engineerInChief => 1
  | .consultingEngineers => 1
  | .contractors => 1
  | .institutionOfEngineers => 1
  | .elected => 40
  | .engineeringCongress => 1
  | .federalOrganizations => 3

def pecGoverningBodyClasses : List GoverningBodyClass :=
  [.officeBearers, .registrar, .federalNominees, .provincialNominees, .viceChancellors,
    .engineerInChief, .consultingEngineers, .contractors, .institutionOfEngineers, .elected,
    .engineeringCongress, .federalOrganizations]

def pecGoverningBodySize : Nat := (pecGoverningBodyClasses.map pecGoverningBodySeats).foldl (· + ·) 0

/-- The number the opening words of s. 9(2) state. -/
def pecGoverningBodyStatedSize : Nat := 66

/-- Minimum standing of every member of the Governing Body (s. 9(2)). -/
def pecGoverningBodyMinStandingYears : Nat := 20

/-- The clauses (a)–(k) add up to exactly the "sixty-six" of the opening words. -/
theorem pec_s9_2_enumeration_totals_sixty_six : pecGoverningBodySize = pecGoverningBodyStatedSize :=
  rfl

/-- The forty elected members are a majority of the sixty-six; the other twenty-six sit ex officio
or by nomination. -/
theorem pec_s9_2_elected_majority :
    pecGoverningBodySize < 2 * pecGoverningBodySeats .elected ∧
    pecGoverningBodySize - pecGoverningBodySeats .elected = 26 := by
  decide

/-- The office-bearers' twenty-five years' standing exceeds the twenty required of the body. -/
theorem pec_s9_2_office_bearers_meet_standing :
    pecGoverningBodyMinStandingYears ≤ pecOfficeBearerMinStandingYears := by
  decide

/-- The three-year term and two-consecutive-term limit of s. 9(3) apply to every member "other than
the Registrar". -/
def pecTermLimitApplies : GoverningBodyClass → Bool
  | .registrar => false
  | _ => true

theorem pec_s9_3_only_registrar_outside_term_limit (c : GoverningBodyClass) :
    pecTermLimitApplies c = true ∨ c = .registrar := by
  cases c
  case registrar => exact Or.inr rfl
  all_goals exact Or.inl rfl

/-- Members under the term limit: sixty-five of the sixty-six. -/
theorem pec_s9_3_sixty_five_term_limited :
    pecGoverningBodySize - pecGoverningBodySeats .registrar = 65 := by
  decide

/-- Nomination or election must be completed not less than fifteen days before the outgoing term
expires (s. 9(4), (6)). -/
def pecSuccessionLeadDays : Nat := 15

def pecSuccessionTimely (dayCompleted termExpiryDay : Nat) : Bool :=
  decide (dayCompleted + pecSuccessionLeadDays ≤ termExpiryDay)

theorem pec_s9_4_fifteen_days_before_expiry :
    pecSuccessionTimely 85 100 = true ∧ pecSuccessionTimely 86 100 = false := by
  decide

/-- Minimum number of meetings of the Governing Body in a year (s. 9(5)). -/
def pecGoverningBodyMinMeetingsPerYear : Nat := 3

/-- Quorum of the Governing Body as a percentage of its total membership (s. 9(5)). -/
def pecGoverningBodyQuorumPercent : Nat := 30

def pecGoverningBodyQuorate (present : Nat) : Bool :=
  decide (pecGoverningBodyQuorumPercent * pecGoverningBodySize ≤ present * 100)

/-- Thirty per cent of sixty-six is 19.8, so the quorum is exactly twenty members. -/
theorem pec_s9_5_quorum_is_twenty (present : Nat) :
    pecGoverningBodyQuorate present = decide (20 ≤ present) := by
  show decide (30 * 66 ≤ present * 100) = decide (20 ≤ present)
  by_cases h : 20 ≤ present
  · have h1 : 30 * 66 ≤ present * 100 :=
      Nat.le_trans (by decide) (Nat.mul_le_mul_right 100 h)
    rw [decide_eq_true h1, decide_eq_true h]
  · have h2 : present ≤ 19 := Nat.le_of_lt_succ (Nat.lt_of_not_ge h)
    have h3 : ¬ (30 * 66 ≤ present * 100) :=
      Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 100 h2) (by decide))
    rw [decide_eq_false h3, decide_eq_false h]

theorem pec_s9_5_quorum_examples :
    pecGoverningBodyQuorate 19 = false ∧ pecGoverningBodyQuorate 20 = true := by
  decide

/-- The quorum can be met without a single elected member: the twenty-six others suffice. -/
theorem pec_s9_5_non_elected_members_can_form_quorum :
    pecGoverningBodyQuorate (pecGoverningBodySize - pecGoverningBodySeats .elected) = true := by
  decide

def pec9AText : StatutoryText :=
  { act := "Pakistan Engineering Council Act, 1975"
    citation := "Section 9A(2)-(3)"
    pdfFile := pecPdf
    pdfPage := 11
    verbatim := "(2) The Management Committee shall be composed of the following, namely:- (a) Chairman; (b) Senior Vice-Chairman; and (c) Four Vice-Chairmen. (3) The tenure of the Management Committee shall be the same as that of the Governing Body. The Management Committee shall hold meetings at least once in a quarter, the quorum for which shall be three." }

/-- The Management Committee is the six office-bearers (s. 9A(2)). -/
def pecManagementCommitteeSize : Nat := 1 + 1 + 4

/-- Its quorum (s. 9A(3)). -/
def pecManagementCommitteeQuorum : Nat := 3

theorem pec_s9A_committee_is_the_office_bearers :
    pecManagementCommitteeSize = pecOfficeBearers ∧
    pecManagementCommitteeSize = pecGoverningBodySeats .officeBearers :=
  ⟨rfl, rfl⟩

/-- The quorum of three is exactly half the Committee — not a majority — so two quorate meetings
need share no member. -/
theorem pec_s9A_quorum_is_exactly_half :
    2 * pecManagementCommitteeQuorum = pecManagementCommitteeSize := rfl

/-- Meeting at least once a quarter means at least four meetings a year, against the Governing
Body's three. -/
theorem pec_s9A_quarterly_meetings : pecGoverningBodyMinMeetingsPerYear < 12 / 3 := by decide

/-! ### 6.3 Registration, removal and inquiries (ss. 2, 16–22, 24) -/

def pec2ProfessionalText : StatutoryText :=
  { act := "Pakistan Engineering Council Act, 1975"
    citation := "Section 2(xxiii)"
    pdfFile := pecPdf
    pdfPage := 5
    verbatim := "“professional engineer” means a person who holds an accredited engineering qualification and after obtaining a professional experience of five years" }

/-- Professional experience required of a "professional engineer" (s. 2(xxiii)). -/
def pecProfessionalExperienceYears : Nat := 5

theorem pec_s2_five_years_experience : pecProfessionalExperienceYears = 5 := rfl

def pec16Sub4Text : StatutoryText :=
  { act := "Pakistan Engineering Council Act, 1975"
    citation := "Section 16(4)"
    pdfFile := pecPdf
    pdfPage := 13
    verbatim := "(4) A certificate of registration issued under sub section (3), shall, subject to the provisions of this Act, remain in force until the thirty-first day of December of the year in which it is issued and shall thereafter be renewable for any number of years not exceeding three at a time upon payment of the prescribed fee." }

/-- A certificate remains in force until the thirty-first day of December of the year of issue,
whatever the date of issue (s. 16(4)). -/
def pecCertificateExpiryYear (issueYear : Nat) : Nat := issueYear

/-- It is then renewable for any number of years not exceeding three at a time (s. 16(4)). -/
def pecRenewalMaxYears : Nat := 3

def pecRenewalLawful (years : Nat) : Bool := decide (1 ≤ years) && decide (years ≤ pecRenewalMaxYears)

/-- Last calendar year covered by a renewal of `years` years. -/
def pecRenewedThroughYear (expiryYear years : Nat) : Nat := expiryYear + years

theorem pec_s16_4_renewal_examples :
    pecRenewalLawful 0 = false ∧ pecRenewalLawful 1 = true ∧ pecRenewalLawful 3 = true ∧
    pecRenewalLawful 4 = false := by
  decide

/-- One renewal never carries a certificate more than three years past its expiry. -/
theorem pec_s16_4_renewal_at_most_three_years {expiryYear years : Nat}
    (h : pecRenewalLawful years = true) : pecRenewedThroughYear expiryYear years ≤ expiryYear + 3 :=
  Nat.add_le_add_left (of_decide_eq_true (band_right h)) expiryYear

def pec17Sub1Text : StatutoryText :=
  { act := "Pakistan Engineering Council Act, 1975"
    citation := "Section 17(1)"
    pdfFile := pecPdf
    pdfPage := 13
    verbatim := "an enrolment committee consisting of the Chairman; Senior Vice-Chairman and Vice-Chairmen and three other members, being engineers of not less than twenty years’ standing, nominated by the Governing Body." }

/-- The enrolment committee: the six office-bearers and three other members of not less than
twenty years' standing (s. 17(1)). -/
def pecEnrolmentCommitteeSize : Nat := pecOfficeBearers + 3

theorem pec_s17_1_committee_of_nine : pecEnrolmentCommitteeSize = 9 := rfl

/-- The office-bearers are a majority of the enrolment committee. -/
theorem pec_s17_1_office_bearers_majority : pecEnrolmentCommitteeSize < 2 * pecOfficeBearers := by
  decide

def pec18And19Text : StatutoryText :=
  { act := "Pakistan Engineering Council Act, 1975"
    citation := "Sections 18(1), 19(1)(b), 19(3)"
    pdfFile := pecPdf
    pdfPage := 14
    verbatim := "may, within thirty days of the communication of the order, prefer an appeal to the Governing Body | (b) who or which has failed to have his or its certificate of registration renewed within one year of the date of its expiry; or | (3) The Council may, in its discretion, after the expiry of not less than one year following the removal from the register" }

/-- Days to appeal to the Governing Body against removal from the Register (s. 18(1)), and against
an order on a Tribunal's recommendations (s. 22(7A)). -/
def pecAppealDays : Nat := 30

def pecAppealTimely (daysSinceCommunication : Nat) : Bool :=
  decide (daysSinceCommunication ≤ pecAppealDays)

theorem pec_s18_1_thirty_day_appeal : pecAppealTimely 30 = true ∧ pecAppealTimely 31 = false := by
  decide

/-- The Registrar removes a name whose certificate has not been renewed within one year of its
expiry (s. 19(1)(b)): with expiry on 31 December of `expiryYear`, removal falls due once the
following calendar year has also ended. -/
def pecNonRenewalGraceYears : Nat := 1

def pecRemovalDueForNonRenewal (expiryYear currentYear : Nat) : Bool :=
  decide (expiryYear + pecNonRenewalGraceYears < currentYear)

theorem pec_s19_1_removal_after_one_year (y : Nat) :
    pecRemovalDueForNonRenewal y (y + 1) = false ∧ pecRemovalDueForNonRenewal y (y + 2) = true :=
  ⟨decide_eq_false (Nat.lt_irrefl (y + 1)), decide_eq_true (Nat.lt_succ_self (y + 1))⟩

/-- Fresh registration after removal may be granted only after not less than one year
(s. 19(3)). -/
def pecReRegistrationWaitYears : Nat := 1

theorem pec_s19_3_one_year_wait : pecReRegistrationWaitYears = 1 := rfl

def pec21And22Text : StatutoryText :=
  { act := "Pakistan Engineering Council Act, 1975"
    citation := "Sections 21(2), 22(4)(b)(ii)"
    pdfFile := pecPdf
    pdfPage := 15
    verbatim := "(2) A Tribunal shall consist of three members appointed by the Governing Body out of a panel of members of the Council maintained by the Committee who have professional standing of not less than ten years | (ii) removal of name from the Register for a period not exceeding five years" }

def pec22Text : StatutoryText :=
  { act := "Pakistan Engineering Council Act, 1975"
    citation := "Section 22(5)-(7A)"
    pdfFile := pecPdf
    pdfPage := 16
    verbatim := "recommend imposition upon the complainant of costs not exceeding a sum of ten thousand rupees | an amount not exceeding twice the amount of the fee received by the respondent from the complainant | shall meet to consider the recommendations of the Tribunal within a period of six weeks from the date of receipt thereof | may, within thirty days of the communication of order to him, prefer an appeal to the" }

/-- A Tribunal of Inquiry has three members of not less than ten years' professional standing
(s. 21(2)). -/
def pecTribunalSize : Nat := 3

def pecTribunalMinStandingYears : Nat := 10

/-- The standing ladder: ten years for a Tribunal, twenty for the Governing Body and the enrolment
committee, twenty-five for an office-bearer. -/
theorem pec_standing_ladder :
    pecTribunalMinStandingYears < pecGoverningBodyMinStandingYears ∧
    pecGoverningBodyMinStandingYears < pecOfficeBearerMinStandingYears := by
  decide

/-- Longest temporary removal a Tribunal may recommend (s. 22(4)(b)(ii)). -/
def pecTemporaryRemovalMaxYears : Nat := 5

def pecTemporaryRemovalLawful (years : Nat) : Bool := decide (years ≤ pecTemporaryRemovalMaxYears)

theorem pec_s22_4_five_year_removal :
    pecTemporaryRemovalLawful 5 = true ∧ pecTemporaryRemovalLawful 6 = false := by
  decide

/-- Ceiling on costs against a false and vexatious complainant (s. 22(5)). -/
def pecVexatiousCostsCap : Nat := 10000

/-- Compensation to the complainant may not exceed twice the fee the respondent received
(s. 22(6)). -/
def pecCompensationLawful (feeReceived compensation : Nat) : Bool :=
  decide (compensation ≤ 2 * feeReceived)

theorem pec_s22_6_twice_the_fee :
    pecCompensationLawful 50000 100000 = true ∧ pecCompensationLawful 50000 100001 = false := by
  decide

/-- A respondent who received no fee cannot be ordered to pay compensation. -/
theorem pec_s22_6_no_fee_no_compensation {c : Nat} (h : pecCompensationLawful 0 c = true) : c = 0 :=
  Nat.le_antisymm (of_decide_eq_true h) (Nat.zero_le c)

/-- Weeks within which the enrolment committee must meet on a Tribunal's recommendations
(s. 22(7)). -/
def pecConsiderationWeeks : Nat := 6

/-- Arithmetic sum of the s. 22(7) six-week meeting window and the s. 22(7A) thirty-day appeal
window: `6 * 7 + 30 = 72` days.
**Interpretive note:** Section 22(7) requires the enrolment committee to *meet* within six weeks
of receiving the Tribunal's recommendations, while s. 22(7A) runs the thirty-day appeal clock
from *communication* of the order, with no statutory deadline fixed for post-meeting deliberation
or dispatch. The 72-day figure therefore holds on the assumption that the order is both passed
and communicated within (at latest, on the last day of) the six-week meeting window. -/
theorem pec_s22_seventy_two_days : pecConsiderationWeeks * 7 + pecAppealDays = 72 := rfl

def pec24Sub3Text : StatutoryText :=
  { act := "Pakistan Engineering Council Act, 1975"
    citation := "Section 24(3)"
    pdfFile := pecPdf
    pdfPage := 17
    verbatim := "(3) The accounts of the Council shall be audited, before the thirtieth day of November each year" }

/-- The accounts must be audited "before the thirtieth day of November each year" (s. 24(3)). -/
def pecAuditCompletedInTime (m : Month) (day : Nat) : Bool :=
  decide (m.number < Month.november.number) ||
    (decide (m.number = Month.november.number) && decide (day < 30))

theorem pec_s24_3_audit_deadline :
    pecAuditCompletedInTime .november 29 = true ∧ pecAuditCompletedInTime .november 30 = false ∧
    pecAuditCompletedInTime .october 31 = true ∧ pecAuditCompletedInTime .december 1 = false := by
  decide

/-! ### 6.4 Penalties, supersession and inquiry (ss. 27, 29A, 30) -/

def pec27Sub1Text : StatutoryText :=
  { act := "Pakistan Engineering Council Act, 1975"
    citation := "Section 27(1)"
    pdfFile := pecPdf
    pdfPage := 18
    verbatim := "whoever undertakes any professional engineering work shall, if his name is not for the time being borne on the Register, be punishable with imprisonment for a term which may extend to six months, or with fine which may extend to ten thousand rupees, or with both, and, in the case of a continuing offence, with a further fine which may extend to two hundred rupees for every day after the first during which the offence continues." }

def pec27Sub2To4Text : StatutoryText :=
  { act := "Pakistan Engineering Council Act, 1975"
    citation := "Section 27(2)-(4)"
    pdfFile := pecPdf
    pdfPage := 19
    verbatim := "(2) After the date appointed as aforesaid, whoever employs for any professional engineering work any person whose name is not for the time being borne on the Register shall be punishable, on first conviction, with imprisonment for a term which may extend to six months, or with fine which may extend to five thousand rupees, or with both, and on a second or subsequent conviction, with imprisonment for a term which may extend to one year, or with fine which may extend to ten thousand rupees, or with both. | shall be punishable with imprisonment for a term which may extend to three months, or with fine which may extend to five hundred rupees, or with both." }

structure PecPenalty where
  maxMonths : Nat
  maxFine : Nat
  deriving Repr, DecidableEq

/-- Undertaking professional engineering work while unregistered (s. 27(1)). -/
def pecUnregisteredWorkPenalty : PecPenalty := ⟨6, 10000⟩

/-- Further fine per day "after the first during which the offence continues" (s. 27(1)). -/
def pecUnregisteredWorkDailyFine : Nat := 200

/-- Aggregate fine ceiling for an offence continuing over `days` days: the first day carries no
further fine. -/
def pecUnregisteredWorkFineCap (days : Nat) : Nat :=
  continuingCap pecUnregisteredWorkPenalty.maxFine pecUnregisteredWorkDailyFine (days - 1)

theorem pec_s27_1_fine_cap_examples :
    pecUnregisteredWorkFineCap 1 = 10000 ∧ pecUnregisteredWorkFineCap 2 = 10200 ∧
    pecUnregisteredWorkFineCap 51 = 20000 := by
  decide

theorem pec_s27_1_fine_cap_mono {d e : Nat} (h : d ≤ e) :
    pecUnregisteredWorkFineCap d ≤ pecUnregisteredWorkFineCap e :=
  continuingCap_mono _ _ (Nat.sub_le_sub_right h 1)

/-- Employing an unregistered person (s. 27(2)): first conviction, and second or subsequent. -/
def pecEmployerFirstConviction : PecPenalty := ⟨6, 5000⟩

def pecEmployerSubsequentConviction : PecPenalty := ⟨12, 10000⟩

/-- A second or subsequent conviction exactly doubles both the term and the fine. -/
theorem pec_s27_2_subsequent_conviction_doubles :
    pecEmployerSubsequentConviction.maxMonths = 2 * pecEmployerFirstConviction.maxMonths ∧
    pecEmployerSubsequentConviction.maxFine = 2 * pecEmployerFirstConviction.maxFine :=
  ⟨rfl, rfl⟩

/-- On a first conviction the employer faces the same term as the unregistered practitioner but
half the fine. -/
theorem pec_s27_employer_vs_practitioner :
    pecEmployerFirstConviction.maxMonths = pecUnregisteredWorkPenalty.maxMonths ∧
    2 * pecEmployerFirstConviction.maxFine = pecUnregisteredWorkPenalty.maxFine :=
  ⟨rfl, rfl⟩

/-- Procuring registration by fraud (s. 27(3)) and falsely pretending to be registered
(s. 27(4)) carry the same ceiling: three months, or Rs 500, or both. -/
def pecFalseRegistrationPenalty : PecPenalty := ⟨3, 500⟩

theorem pec_s27_3_4_false_registration : pecFalseRegistrationPenalty = ⟨3, 500⟩ := rfl

/-- No imprisonment under s. 27 exceeds one year and no base fine exceeds Rs 10,000. -/
theorem pec_s27_ceilings :
    pecUnregisteredWorkPenalty.maxMonths ≤ 12 ∧ pecEmployerFirstConviction.maxMonths ≤ 12 ∧
    pecEmployerSubsequentConviction.maxMonths ≤ 12 ∧ pecFalseRegistrationPenalty.maxMonths ≤ 12 ∧
    pecUnregisteredWorkPenalty.maxFine ≤ 10000 ∧ pecEmployerSubsequentConviction.maxFine ≤ 10000 := by
  decide

def pec29AAnd30Text : StatutoryText :=
  { act := "Pakistan Engineering Council Act, 1975"
    citation := "Sections 29A(1), 30(1)"
    pdfFile := pecPdf
    pdfPage := 20
    verbatim := "supersede the Council for a period of two years and may, by a like notification extend the period of supersession for a further period of one year. | (a) a person who is, or has been, or is qualified to be, a Judge of a High Court, to be appointed by the Federal Government; (b) a professional engineer, to be nominated by the Federal Government; and (c) a professional engineer, to be nominated by the Council." }

/-- The Council may be superseded for two years, extendable by one further year (s. 29A(1)). -/
def pecSupersessionYears : Nat := 2

def pecSupersessionExtensionYears : Nat := 1

theorem pec_s29A_supersession_at_most_three_years :
    pecSupersessionYears + pecSupersessionExtensionYears = 3 := rfl

/-- The longest supersession equals one full term of office. -/
theorem pec_s29A_supersession_equals_one_term :
    pecSupersessionYears + pecSupersessionExtensionYears = pecTermYears := rfl

/-- The members of a Commission of Inquiry (s. 30(1)). -/
inductive CommissionMember
  | judgeAppointedByFederalGovernment
  | engineerNominatedByFederalGovernment
  | engineerNominatedByCouncil
  deriving Repr, DecidableEq

def pecCommissionOfInquiry : List CommissionMember :=
  [.judgeAppointedByFederalGovernment, .engineerNominatedByFederalGovernment,
    .engineerNominatedByCouncil]

def CommissionMember.chosenByFederalGovernment : CommissionMember → Bool
  | .engineerNominatedByCouncil => false
  | _ => true

def CommissionMember.isEngineer : CommissionMember → Bool
  | .judgeAppointedByFederalGovernment => false
  | _ => true

/-- A Commission of three: two chosen by the Federal Government, two of them engineers, and one
nominated by the very Council under inquiry. -/
theorem pec_s30_commission_composition :
    pecCommissionOfInquiry.length = 3 ∧
    (pecCommissionOfInquiry.filter CommissionMember.chosenByFederalGovernment).length = 2 ∧
    (pecCommissionOfInquiry.filter CommissionMember.isEngineer).length = 2 :=
  ⟨rfl, rfl, rfl⟩

end Statutes.UtilitiesAndResources
