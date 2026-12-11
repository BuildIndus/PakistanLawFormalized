import Statutes.Source

/-! # Energy, Environment & Healthcare Regulatory Statutes
Formalization of exact governance compositions, quorums, term/age limits, review/appeal clocks and
penalty ceilings, read directly from the official primary-source PDFs:
1. Oil and Gas Regulatory Authority Ordinance, 2002 — Authority of 4 (s. 3), Chairman + 2 quorum
   (s. 4), staggered terms capped by retirement at 65, 40-day price-advice clock (s. 8),
   30/90-day delegatee appeal (s. 12), imprisonment ceilings (s. 25)
2. Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997 (NEPRA) —
   Authority of 5 with a provincial rotation that is an exact Latin square (s. 3), Chairman + 2
   quorum (s. 5), 3-member Appellate Tribunal (ss. 12A–12G), s. 27B fine bands, s. 31 tariff clocks
3. Pakistan Environmental Protection Act, 1997 — Council composition (s. 3), 4-month IEE/EIA
   deemed approval (s. 12(4)), s. 17 fine ceilings, Environmental Tribunal (s. 20), 30-day appeals
   (ss. 22, 23, 25)
4. Drug Regulatory Authority of Pakistan Act, 2012 — 15-member Policy Board and its 8-member
   quorum (ss. 9–10), CEO age/tenure limits (s. 5), Schedule-III penalty bands
5. Drugs Act, 1976 — sample division and 7/60/30-day testing clocks (ss. 19, 22), s. 27/28 penalty
   bands, 3-member Drug Court and 30-day appeal (s. 31)

What the PDFs do NOT contain is recorded rather than invented: the OGRA Ordinance fixes no rupee
ceiling for fines (s. 25 says only "or with fine"; s. 6(2)(p) leaves fines to be prescribed) and
no time limit for review under s. 13; the DRAP Act fixes no limitation period for appeals under
s. 30(3).

All theorems are kernel-checked with zero axioms. -/

namespace Statutes.EnergyAndHealth

private def ograPdf : String :=
  "pdfs/administrator34cd31814840fd2c6ae4ebe36e42c55b-3b3ccbe40745.pdf"

private def nepraPdf : String :=
  "pdfs/administrator43841507be454e13e49d1fe0ebf5c3b9-ff6ae7a5219a.pdf"

private def pepaPdf : String :=
  "pdfs/administrator17094efb999f9a865461eb1498175947-1869a2ab7a3f.pdf"

private def drapPdf : String :=
  "pdfs/administrator4bdd8bbbbac998fddc0f485b698b55b7-20067dea8c36.pdf"

private def drugsPdf : String :=
  "pdfs/administratorbe3c32fcd8b85a60f3851b2482a04583-0121b5bd2c01.pdf"

/-! ## 0. Shared constructive helpers (zero-axiom) -/

private theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact h
  · rfl

private theorem band_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

private theorem le_sub_of_add_le' {a b c : Nat} (h : a + b ≤ c) : a ≤ c - b := by
  have hb : b ≤ c := Nat.le_trans (Nat.le_add_left b a) h
  have e : c - b + b = c := z_sub_add_cancel hb
  exact z_le_of_add_le_add_right (Nat.le_trans h (Nat.le_of_eq e.symm))

/-- A motion is carried on binary votes cast (without abstentions) if it has a strict majority, or
on a tie if the presiding member's casting vote is in favour.
Statutory-denominator note: OGRA s. 4(2) speaks of `"the majority of its Members"`, NEPRA s. 5(4)
speaks of `"the majority of its members present"`, and DRAP s. 10(4) confers a casting vote on
equality of votes. Thus `carriedWithCastingVote` models the binary votes-cast majority (equivalent
to majority of members present when every present member casts a yes/no vote without abstention). -/
def carriedWithCastingVote (votesFor votesAgainst : Nat) (castingVoteFor : Bool) : Bool :=
  decide (votesAgainst < votesFor) || (decide (votesFor = votesAgainst) && castingVoteFor)

theorem carried_of_majority {f a : Nat} (c : Bool) (h : a < f) :
    carriedWithCastingVote f a c = true := by
  unfold carriedWithCastingVote
  rw [decide_eq_true h]
  rfl

theorem not_carried_of_minority {f a : Nat} (c : Bool) (h : f < a) :
    carriedWithCastingVote f a c = false := by
  unfold carriedWithCastingVote
  rw [decide_eq_false (Nat.lt_asymm h), decide_eq_false (Nat.ne_of_lt h)]
  rfl

/-- On a tie the outcome is exactly the presiding member's casting vote. -/
theorem tie_follows_casting_vote (n : Nat) (c : Bool) : carriedWithCastingVote n n c = c := by
  unfold carriedWithCastingVote
  rw [decide_eq_false (Nat.lt_irrefl n), decide_eq_true (rfl : n = n)]
  rfl

/-- Three votes cast can never tie. -/
theorem three_votes_never_tie {f a : Nat} (h : f + a = 3) : f ≠ a := by
  intro hfa
  rw [hfa] at h
  by_cases h1 : a ≤ 1
  · have h2 : a + a ≤ 1 + 1 := Nat.add_le_add h1 h1
    rw [h] at h2
    exact absurd h2 (by decide)
  · have h3 : 2 ≤ a := Nat.lt_of_not_ge h1
    have h4 : 2 + 2 ≤ a + a := Nat.add_le_add h3 h3
    rw [h] at h4
    exact absurd h4 (by decide)

/-- With exactly three votes cast the casting vote is never engaged. -/
theorem three_votes_casting_vote_irrelevant {f a : Nat} (h : f + a = 3) :
    carriedWithCastingVote f a true = carriedWithCastingVote f a false := by
  unfold carriedWithCastingVote
  rw [decide_eq_false (three_votes_never_tie h)]
  rfl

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

/-- With a positive daily rate the ceiling strictly increases with every further day. -/
theorem continuingCap_strict (base : Nat) {perDay : Nat} (hp : 0 < perDay) (d : Nat) :
    continuingCap base perDay d < continuingCap base perDay (d + 1) := by
  rw [continuingCap_succ]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left hp _)

/-- A statutory sentencing band. `maxYears = none` records "imprisonment for life" being available;
`cumulative = true` records "and with fine" (imprisonment AND fine), `false` records
"or with fine, or with both". `minYears = 0` means no statutory minimum term; when `minYears > 0`,
`minReducibleForSpecialReasons = true` records a **presumptive** minimum subject to an express
statutory proviso allowing a sentence below `minYears` for special reasons to be recorded (DRAP
Schedule-III clause (1), PDF p. 27; Drugs Act s. 27(1), PDF p. 21), whereas `false` records an
unqualified statutory minimum (e.g. DRAP Schedule-III clause (5); Drugs Act s. 28(1)–(2)). -/
structure PenaltyBand where
  minYears                      : Nat
  maxYears                      : Option Nat
  maxFineRupees                 : Nat
  cumulative                    : Bool
  minReducibleForSpecialReasons : Bool := false
  deriving Repr, DecidableEq

/-- A rupee fine band with a statutory floor and ceiling. -/
structure FineBand where
  minRupees : Nat
  maxRupees : Nat
  deriving Repr, DecidableEq

/-- A base fine is lawful for a band iff it lies between the floor and the ceiling (inclusive). -/
def FineBand.admits (b : FineBand) (fine : Nat) : Bool :=
  decide (b.minRupees ≤ fine) && decide (fine ≤ b.maxRupees)

/-! ## 1. Oil and Gas Regulatory Authority Ordinance, 2002 -/

/-! ### 1.1 Section 3 — composition, experience, terms, retirement -/

def ogra3Sub3Text : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 3(3)"
    pdfFile := ograPdf
    pdfPage := 8
    verbatim := "(3) The Authority shall consist of a Chairman and three additional Members out of whom one shall be designated as Member Gas, one Member as Member Oil and one Member as Member Finance." }

/-- The four seats of the Authority (s. 3(3)). -/
inductive OgraSeat
  | chairman
  | memberGas
  | memberOil
  | memberFinance
  deriving Repr, DecidableEq

def ograAdditionalMembers : List OgraSeat := [.memberGas, .memberOil, .memberFinance]

def ograSeats : List OgraSeat := .chairman :: ograAdditionalMembers

/-- Size of the Authority: a Chairman and three additional Members. -/
def ograAuthoritySize : Nat := ograSeats.length

theorem ogra_s3_3_three_additional_members : ograAdditionalMembers.length = 3 := rfl

theorem ogra_s3_3_authority_size : ograAuthoritySize = 4 := rfl

def ogra3Sub4To7Text : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 3(4)-(7)"
    pdfFile := ograPdf
    pdfPage := 8
    verbatim := "(4) The Chairman shall be an eminent professional of known integrity and competence with a minimum of twenty years of related experience in law, business, engineering, finance, accounting, economics, petroleum, technology, public administration or management. (5) The Member Oil shall be a person who holds an appropriate degree in the relevant field and is an experienced, eminent professional of known integrity and competence with a minimum of twenty years of related experience in the field of oil, including the transportation thereof. (6) The Member Gas shall be a person who holds an appropriate degree in the relevant field and is an experienced, eminent professional of known integrity and competence with a minimum of twenty years of related experience in the field of natural gas, including the transmission and distribution thereof. (7) The Member Finance shall be a person who holds an appropriate degree in the relevant field and is an experienced, eminent professional of known integrity and competence with a minimum of twenty years of related experience in the field of corporate finance or accounting." }

/-- Minimum years of related experience for each seat (s. 3(4)–(7)): twenty for all four. -/
def ograMinExperienceYears : OgraSeat → Nat
  | .chairman => 20
  | .memberOil => 20
  | .memberGas => 20
  | .memberFinance => 20

theorem ogra_s3_uniform_twenty_years_experience (s : OgraSeat) : ograMinExperienceYears s = 20 := by
  cases s <;> rfl

def ogra3Sub8Text : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 3(8)"
    pdfFile := ograPdf
    pdfPage := 8
    verbatim := "(8) Subject to sub-section (9),__ (a) the Chairman shall be appointed by the Federal Government for an initial term of four years and shall be eligible for reappointment for a similar term; (b) the Member Oil and Member Gas shall be appointed by the Federal Government for initial terms of three years and shall be eligible for reappointment for a term of four years; (c) the Member Finance shall be appointed by the Federal Government for an initial term of two years and shall be eligible for reappointment for a term of four years." }

/-- Initial term in years (s. 3(8)): Chairman 4, Member Oil / Member Gas 3, Member Finance 2. -/
def ograInitialTermYears : OgraSeat → Nat
  | .chairman => 4
  | .memberOil => 3
  | .memberGas => 3
  | .memberFinance => 2

/-- Reappointment term in years (s. 3(8)): the Chairman's "similar term" is 4; every Member's is 4. -/
def ograReappointmentTermYears : OgraSeat → Nat
  | .chairman => 4
  | .memberOil => 4
  | .memberGas => 4
  | .memberFinance => 4

theorem ogra_s3_8_reappointment_always_four (s : OgraSeat) : ograReappointmentTermYears s = 4 := by
  cases s <;> rfl

/-- The three initial terms are staggered 4 / 3 / 2, so first terms never all expire together. -/
theorem ogra_s3_8_initial_terms_staggered :
    ograInitialTermYears .chairman = 4 ∧ ograInitialTermYears .memberOil = 3 ∧
    ograInitialTermYears .memberGas = 3 ∧ ograInitialTermYears .memberFinance = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

def ogra3Sub9And12Text : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 3(9), (12)"
    pdfFile := ograPdf
    pdfPage := 9
    verbatim := "(9) The Chairman and the other Members shall retire on attaining the age of sixty-five years. | (12) Any Member may serve a maximum of two terms." }

/-- Retirement age (s. 3(9)). -/
def ograRetirementAge : Nat := 65

/-- Maximum number of terms any Member may serve (s. 3(12)). -/
def ograMaxTerms : Nat := 2

/-- Longest tenure the two permitted terms allow: initial term + one reappointment term. -/
def ograMaxTenureYears (s : OgraSeat) : Nat :=
  ograInitialTermYears s + ograReappointmentTermYears s

theorem ogra_s3_max_tenure_by_seat :
    ograMaxTenureYears .chairman = 8 ∧ ograMaxTenureYears .memberOil = 7 ∧
    ograMaxTenureYears .memberGas = 7 ∧ ograMaxTenureYears .memberFinance = 6 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem ogra_s3_max_tenure_le_eight (s : OgraSeat) : ograMaxTenureYears s ≤ 8 := by
  cases s <;> decide

/-- Years actually servable by a person appointed at `ageAtAppointment`: s. 3(8) is expressly
"Subject to sub-section (9)", so the two-term maximum is cut off by retirement at 65. -/
def ograYearsServable (s : OgraSeat) (ageAtAppointment : Nat) : Nat :=
  min (ograMaxTenureYears s) (ograRetirementAge - ageAtAppointment)

/-- No Member's service runs past the 65th birthday. -/
theorem ogra_s3_9_service_ends_by_65 (s : OgraSeat) (age : Nat) (h : age ≤ ograRetirementAge) :
    age + ograYearsServable s age ≤ ograRetirementAge := by
  unfold ograYearsServable
  have h1 : min (ograMaxTenureYears s) (ograRetirementAge - age) ≤ ograRetirementAge - age :=
    z_min_le_right _ _
  have h2 := Nat.add_le_add_left h1 age
  have h3 : age + (ograRetirementAge - age) = ograRetirementAge := by
    rw [Nat.add_comm]; exact z_sub_add_cancel h
  exact Nat.le_trans h2 (Nat.le_of_eq h3)

/-- Service never exceeds the two-term maximum for the seat. -/
theorem ogra_s3_12_service_le_two_terms (s : OgraSeat) (age : Nat) :
    ograYearsServable s age ≤ ograMaxTenureYears s :=
  z_min_le_left _ _

/-- A person young enough to finish both terms before 65 serves the full two-term maximum. -/
theorem ogra_s3_full_tenure_when_young_enough (s : OgraSeat) (age : Nat)
    (h : age + ograMaxTenureYears s ≤ ograRetirementAge) :
    ograYearsServable s age = ograMaxTenureYears s := by
  unfold ograYearsServable
  have h1 : ograMaxTenureYears s + age ≤ ograRetirementAge := by
    rw [Nat.add_comm]; exact h
  have h2 : ograMaxTenureYears s ≤ ograRetirementAge - age := le_sub_of_add_le' h1
  rw [Nat.min_def, if_pos h2]

/-- Worked cut-offs: a Chairman appointed at 57 can serve the full 8 years; appointed at 60 only 5;
a Member Finance appointed at 59 the full 6; anyone appointed at 65 or later serves 0. -/
theorem ogra_s3_servable_examples :
    ograYearsServable .chairman 57 = 8 ∧ ograYearsServable .chairman 60 = 5 ∧
    ograYearsServable .memberFinance 59 = 6 ∧ ograYearsServable .memberGas 65 = 0 := by
  decide

def ogra3Sub10Text : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 3(10)"
    pdfFile := ograPdf
    pdfPage := 9
    verbatim := "(10) In case of a vacancy occurring due to the death, resignation, retirement or removal of any Member, the Federal Government shall appoint another qualified person within a period not exceeding three months from the date the vacancy occurred." }

/-- A vacancy must be filled within three months of occurring (s. 3(10)). -/
def ograVacancyFillMonths : Nat := 3

theorem ogra_s3_10_vacancy_fill : ograVacancyFillMonths = 3 := rfl

/-! ### 1.2 Section 4 — quorum and decisions -/

def ogra2ChairmanText : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 2(ii)"
    pdfFile := ograPdf
    pdfPage := 5
    verbatim := "(ii) “Chairman” means the Member appointed as Chairman of the Authority pursuant to the provisions of this Ordinance and includes the Vice Chairman when acting in substitution thereof" }

def ogra4Sub1Text : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 4(1)"
    pdfFile := ograPdf
    pdfPage := 9
    verbatim := "(1) The Chairman and two other Members shall constitute a quorum for a meeting of the Authority requiring a decision by the Authority." }

def ogra5Sub3HeadText : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 5(3) (first part)"
    pdfFile := ograPdf
    pdfPage := 9
    verbatim := "(3) No Member shall take part in any decision, if such Member is in any way, whether directly or indirectly, concerned or interested in the decision, nor shall such Member’s presence count for the" }

def ogra5Sub3TailText : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 5(3) (continued)"
    pdfFile := ograPdf
    pdfPage := 10
    verbatim := "purpose of forming a quorum at the time of any such decision." }

/-- Quorum under s. 4(1) read with s. 5(3): the Chairman **and** two other **eligible,
non-conflicted** Members. `chairmanPresent` is true when an eligible Chairman — or, by s. 2(ii),
the Vice Chairman acting in substitution — is present; `otherMembersPresent` counts the remaining
eligible, non-conflicted Members present. Under s. 5(3) (PDF pp. 9–10), a Member who is directly or
indirectly concerned or interested in a decision cannot take part in it and their presence does not
count for forming a quorum for that matter. -/
def ograQuorate (chairmanPresent : Bool) (otherMembersPresent : Nat) : Bool :=
  chairmanPresent && decide (2 ≤ otherMembersPresent)

/-- Head-count of the smallest quorate meeting: 1 + 2 eligible, non-conflicted Members. -/
def ograQuorumSize : Nat := 1 + 2

theorem ogra_s4_1_quorum_size : ograQuorumSize = 3 := rfl

/-- Unless an eligible Chairman — or, by s. 2(ii), the Vice Chairman acting in substitution — is
present, no number of other Members forms a quorum. -/
theorem ogra_s4_1_no_quorum_without_chairman (n : Nat) : ograQuorate false n = false := rfl

/-- Every quorate meeting has at least three eligible, non-conflicted Members present. -/
theorem ogra_s4_1_quorate_attendance (n : Nat) (h : ograQuorate true n = true) :
    ograQuorumSize ≤ 1 + n :=
  Nat.add_le_add_left (of_decide_eq_true (band_right h)) 1

/-- The quorum is a strict majority of the four-Member Authority and tolerates one absence. -/
theorem ogra_s4_1_quorum_is_majority :
    ograAuthoritySize < 2 * ograQuorumSize ∧ ograAuthoritySize - ograQuorumSize = 1 := by
  decide

def ogra4Sub2Text : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 4(2)"
    pdfFile := ograPdf
    pdfPage := 9
    verbatim := "(2) The decision of the Authority shall be taken by the majority of its Members and in case of a tie, the Member presiding shall have a casting vote." }

/-- When all present Members cast binary votes without abstention (`f + a = ograQuorumSize`), a tie
is impossible at the bare quorum of three, so the casting vote of s. 4(2) is never engaged at bare
quorum and (under binary no-abstention voting with at least a quorum) can only matter when all four
Members vote. Note that s. 4(2) uses `"the majority of its Members"` rather than votes cast; an
abstention among three present Members would depart from the `f + a = 3` hypothesis. -/
theorem ogra_s4_2_casting_vote_only_at_full_strength {f a : Nat} (h : f + a = ograQuorumSize) :
    carriedWithCastingVote f a true = carriedWithCastingVote f a false :=
  three_votes_casting_vote_irrelevant h

/-- A 2–2 binary vote split of the full Authority is resolved by the presiding Member's casting vote. -/
theorem ogra_s4_2_two_two_split (c : Bool) : carriedWithCastingVote 2 2 c = c :=
  tie_follows_casting_vote 2 c

def ogra4Sub5Text : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 4(5)"
    pdfFile := ograPdf
    pdfPage := 9
    verbatim := "(5) The Chairman shall call all meetings of the Authority. The Chairman shall also call meetings of the Authority immediately on being requested in writing to do so by at least two Members of the Authority." }

/-- Members needed to requisition a meeting in writing (s. 4(5)). -/
def ograRequisitionMembers : Nat := 2

/-- Two requisitioning Members are half of the Authority, yet short of the quorum of three. -/
theorem ogra_s4_5_requisition_below_quorum :
    2 * ograRequisitionMembers = ograAuthoritySize ∧ ograRequisitionMembers < ograQuorumSize := by
  decide

def ogra5Sub5Text : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 5(5)"
    pdfFile := ograPdf
    pdfPage := 10
    verbatim := "(5) Subject to sub-section (6), it shall not be lawful for any Member, for so long as he holds office and for a period of two years thereafter, to seek or hold any office or employment nor to acquire or purchase (whether in his name or otherwise) any interest in any corporation, partnership, trust, firm or company carrying on__ (a) business in any regulated activity; or (b) the business of providing professional or Advisery services to any person undertaking any regulated activity." }

/-- Post-office cooling-off period in years (s. 5(5)). -/
def ograCoolingOffYears : Nat := 2

theorem ogra_s5_5_cooling_off : ograCoolingOffYears = 2 := rfl

/-! ### 1.3 Section 8 — 40-day sale-price advice clock -/

def ogra8Sub3Text : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 8(3)"
    pdfFile := ograPdf
    pdfPage := 13
    verbatim := "(3) The Federal Government shall, within forty days of the advice referred to in sub-sections (1) and (2), advise the Authority of the minimum charges and the sale price for each category of retail consumer for natural gas for notification in the official Gazette by the Authority of the prescribed price as determined in sub-sections (1) and (2), the minimum charges and the sale prices for each category of retail consumers for natural gas" }

def ogra8Sub4Text : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 8(4)"
    pdfFile := ograPdf
    pdfPage := 13
    verbatim := "(4) If the Federal Government fails to advise the Authority within the time specified in sub-section (3), the category wise prescribed prices so determined by the Authority under sub-sections (1) and (2), as the case may be, shall be notified by the Authority as the category wise sale prices" }

def ogra8Sub3And4ProvisosText : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 8(3) proviso and Section 8(4) proviso"
    pdfFile := ograPdf
    pdfPage := 13
    verbatim := "Provided that the Federal Government shall ensure that the sale prices so advised are not less than the revenue requirement determined by the authority. | Provided that sub-sections (1) to (4) shall not be applicable in case of RLNG price determined under section 43B." }

def ogra43BText : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 43B"
    pdfFile := ograPdf
    pdfPage := 25
    verbatim := "43B. Sale price of RLNG.—Notwithstanding anything to the contrary contained in this Ordinance or any other law for the time being in force, the Authority, in accordance with the policy guidelines issued by the Federal Government from time to time, shall determine and notify the sale price of RLNG to be charged by a licensee from its consumer." }

/-- Days the Federal Government has to advise the sale price after the Authority's advice (s. 8(3);
subject to the s. 8(3) proviso revenue-requirement floor and excluding RLNG prices governed by
s. 43B per the s. 8(4) proviso). -/
def ograPriceAdviceDays : Nat := 40

/-- s. 8(4) default for eligible non-RLNG natural-gas tariffs:
- If `isRlngUnderSec43B = true`, the s. 8(4) proviso (PDF p. 13) excludes sub-sections (1)–(4)
  altogether because RLNG sale prices are determined and notified directly by the Authority under
  s. 43B (PDF p. 25), so the s. 8(4) default does not apply (`false`).
- Otherwise (`isRlngUnderSec43B = false`), the Authority's prescribed prices are notified as the
  sale prices iff the Federal Government did not advise within forty days (`adviceDay = none` means
  it never advised). Note also that Federal Government sale-price advice under s. 8(3) is subject
  to the revenue-requirement floor in the s. 8(3) proviso (PDF p. 13). -/
def ograPrescribedPriceNotifiedAsSalePrice (isRlngUnderSec43B : Bool) (adviceDay : Option Nat) :
    Bool :=
  if isRlngUnderSec43B then false
  else
    match adviceDay with
    | none => true
    | some d => decide (ograPriceAdviceDays < d)

/-- By the s. 8(4) proviso (PDF p. 13), RLNG prices governed by s. 43B (PDF p. 25) are excluded
from the s. 8(1)–(4) prescribed-price default mechanism. -/
theorem ogra_s8_4_rlng_excluded (adviceDay : Option Nat) :
    ograPrescribedPriceNotifiedAsSalePrice true adviceDay = false := rfl

theorem ogra_s8_4_silence_triggers_default :
    ograPrescribedPriceNotifiedAsSalePrice false none = true := rfl

theorem ogra_s8_3_timely_advice_prevents_default (d : Nat) (h : d ≤ ograPriceAdviceDays) :
    ograPrescribedPriceNotifiedAsSalePrice false (some d) = false :=
  decide_eq_false (Nat.not_lt_of_ge h)

theorem ogra_s8_4_late_advice_triggers_default (d : Nat) (h : ograPriceAdviceDays < d) :
    ograPrescribedPriceNotifiedAsSalePrice false (some d) = true :=
  decide_eq_true h

/-- For eligible non-RLNG tariffs, day 40 is the last effective day and day 41 triggers the s. 8(4)
default; RLNG tariffs under s. 43B are outside s. 8(4). -/
theorem ogra_s8_boundary :
    ograPrescribedPriceNotifiedAsSalePrice false (some 40) = false ∧
    ograPrescribedPriceNotifiedAsSalePrice false (some 41) = true ∧
    ograPrescribedPriceNotifiedAsSalePrice true none = false := by
  decide

/-! ### 1.4 Sections 12–13 — appeal and review -/

def ogra12Sub1Text : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 12(1)"
    pdfFile := ograPdf
    pdfPage := 15
    verbatim := "(1) Any person aggrieved by any order or decision of the delegatees of a power delegated by the Authority under section 10 may, within thirty days of the receipt of such decision or order, prefer appeal to the Authority and Authority shall hear and decide the appeal within ninety days from the date of its presentation." }

/-- Days to appeal a delegatee's decision to the Authority, from receipt (s. 12(1)). -/
def ograAppealDays : Nat := 30

/-- Days for the Authority to hear and decide the appeal, from its presentation (s. 12(1)). -/
def ograAppealDecisionDays : Nat := 90

def ograAppealTimely (dayPresented : Nat) : Bool := decide (dayPresented ≤ ograAppealDays)

/-- Latest day (counted from receipt of the delegatee's decision) by which the Authority must
decide an appeal presented on `dayPresented`. -/
def ograAppealDecisionDue (dayPresented : Nat) : Nat := dayPresented + ograAppealDecisionDays

/-- A timely appeal must be decided within 120 days of receipt of the delegatee's decision. -/
theorem ogra_s12_1_decision_within_120_days (dayPresented : Nat)
    (h : ograAppealTimely dayPresented = true) : ograAppealDecisionDue dayPresented ≤ 120 :=
  Nat.add_le_add_right (of_decide_eq_true h) ograAppealDecisionDays

theorem ogra_s12_1_boundary :
    ograAppealTimely 30 = true ∧ ograAppealTimely 31 = false ∧ ograAppealDecisionDue 30 = 120 := by
  decide

def ogra12Sub4And5Text : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 12(4)-(5)"
    pdfFile := ograPdf
    pdfPage := 15
    verbatim := "(4) An interim order made by a High Court on an application made to it to question the validity or legal effect of any order, proceeding taken or act done by the Authority shall cease to have effect on expiration of a period of six months following the day on which it is made, unless the case is finally decided, or the interim order is withdrawn, by the Court earlier. (5) Every case in which, on application under sub-section (2), the High Court has made an interim order shall be disposed of by the High Court on merits within six months from the day on which it is made, unless the High Court is prevented from doing so for sufficient cause to be recorded." }

/-- Nominal statutory life of a High Court interim order against the Authority, in months
(s. 12(4); ceases earlier if the case is finally decided or the interim order is withdrawn earlier
by the Court). -/
def ograInterimOrderMonths : Nat := 6

/-- Nominal statutory period in months for the High Court to dispose of such a case on merits
(s. 12(5); extendable/excused if the Court is prevented from doing so for sufficient cause to be
recorded). -/
def ograHighCourtDisposalMonths : Nat := 6

/-- The two **nominal 6-month statutory clocks** coincide (6 months each). In practice they need not
co-expire: s. 12(4) terminates the interim order earlier upon final decision or withdrawal, while
s. 12(5) allows disposal beyond 6 months for sufficient cause to be recorded. -/
theorem ogra_s12_interim_order_tracks_disposal :
    ograInterimOrderMonths = 6 ∧ ograInterimOrderMonths = ograHighCourtDisposalMonths :=
  ⟨rfl, rfl⟩

def ogra13Text : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 13"
    pdfFile := ograPdf
    pdfPage := 15
    verbatim := "13. Review of Authority decision.__ The Authority may review, rescind, change, alter or vary any decision, or may rehear an application before deciding it in the event of a change in circumstances or the discovery of evidence which, in the opinion of the Authority, could not have reasonably been discovered at the time of the decision, or (in the case of a rehearing) at the time of the original hearing if consideration of the change in circumstances or of the new evidence would materially alter the decision." }

/-- Statutory time limit (days) for seeking review under s. 13: the Ordinance prescribes none. -/
def ograReviewLimitDays : Option Nat := none

theorem ogra_s13_no_statutory_review_clock : ograReviewLimitDays = none := rfl

/-! ### 1.5 Section 25 — offences -/

def ogra25Text : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 25(1)-(2)"
    pdfFile := ograPdf
    pdfPage := 20
    verbatim := "25. Offences.__ (1) Any person who__ (a) undertakes any regulated activity in contravention of this Ordinance; (b) does any act with the intention of interfering, without authorization, with any regulated activity, and thereby causes damage to any facility, plant, equipment or material employed for such regulated activity; (c) without lawful excuse, willfuly or recklessly undertakes any regulated activity which causes physical damage to the person or property of another; or (d) steals petroleum; shall be guilty of an offence punishable with imprisonment for a term which may extend to two years, or with fine, or with both, for an offence under clause (a) or clause (c) and three years, or with fine, or with both, for an offence under clause (b) or clause (d). (2) Any person who attempts or aids, abets, counsels or procures the commission of any offence under this Ordinance shall be punishable with the same punishment provided for the offence." }

def ogra6Sub2PText : StatutoryText :=
  { act := "Oil and Gas Regulatory Authority Ordinance, 2002"
    citation := "Section 6(2)(p)"
    pdfFile := ograPdf
    pdfPage := 11
    verbatim := "(p) prescribe fines for contravention of the provisions of this Ordinance, rules, regulations and terms and conditions of a licence or a decision of the Authority" }

/-- The four offences of s. 25(1), clauses (a)–(d). -/
inductive OgraOffence
  | contraveningRegulatedActivity   -- (a)
  | interferenceCausingDamage       -- (b)
  | recklessPhysicalDamage          -- (c)
  | stealingPetroleum               -- (d)
  deriving Repr, DecidableEq

/-- Maximum imprisonment in years: two for clauses (a) and (c), three for (b) and (d). -/
def ograMaxImprisonmentYears : OgraOffence → Nat
  | .contraveningRegulatedActivity => 2
  | .interferenceCausingDamage => 3
  | .recklessPhysicalDamage => 2
  | .stealingPetroleum => 3

/-- Rupee ceiling on the s. 25 fine: the Ordinance states none ("or with fine"); fines for
contraventions are left to be prescribed under s. 6(2)(p). -/
def ograFineCeilingRupees (_ : OgraOffence) : Option Nat := none

/-- s. 25(2): attempt, aiding, abetting, counselling or procuring carries the same punishment. -/
def ograAbetmentMaxImprisonmentYears (o : OgraOffence) : Nat := ograMaxImprisonmentYears o

theorem ogra_s25_imprisonment_ceilings :
    ograMaxImprisonmentYears .contraveningRegulatedActivity = 2 ∧
    ograMaxImprisonmentYears .recklessPhysicalDamage = 2 ∧
    ograMaxImprisonmentYears .interferenceCausingDamage = 3 ∧
    ograMaxImprisonmentYears .stealingPetroleum = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem ogra_s25_imprisonment_between_two_and_three (o : OgraOffence) :
    2 ≤ ograMaxImprisonmentYears o ∧ ograMaxImprisonmentYears o ≤ 3 := by
  cases o <;> decide

theorem ogra_s25_2_abetment_same_punishment (o : OgraOffence) :
    ograAbetmentMaxImprisonmentYears o = ograMaxImprisonmentYears o := rfl

theorem ogra_s25_no_statutory_rupee_ceiling (o : OgraOffence) : ograFineCeilingRupees o = none :=
  rfl

/-! ## 2. Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997 -/

/-! ### 2.1 Section 3 — composition and the provincial rotation -/

def nepra3Sub2ABText : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 3(2)(a)-(b)"
    pdfFile := nepraPdf
    pdfPage := 9
    verbatim := "(2) The Authority shall consist of a Chairman and four specialized members, to be appointed by the Federal Government and shall comprise of, — (a) the member tariff and finance who shall be a person holding a degree in the field of economics, corporate finance or chartered accountancy and is a professional of known integrity and eminence with a minimum of twelve years of related experience in the field of corporate finance or chartered accountancy and shall be nominated by the Provinces or Federal Government, as the case may be, by rotation in the following order, namely: — (i) the member representing the province of Balochistan; (ii) the member representing the province of Punjab; (iii) the member representing the province of Khyber Pakhtunkhwa; and (iv) the member representing the province of Sindh; (b) the member technical shall be a person holding an engineering degree in the fields of electricity, energy or power and is a professional of known integrity and eminence with a minimum of twelve years of related experience in the field of electrical and power services business and shall be nominated by the Provinces or Federal Government, as the case may be, by rotation in the following order, namely: — (i) the member representing the province of Sindh; (ii) the member representing the province of Khyber Pakhtunkhwa; (iii) the member representing the provinces of Punjab; and (iv) the member representing the province of Balochistan;" }

def nepra3Sub2CDText : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 3(2)(c)-(d)"
    pdfFile := nepraPdf
    pdfPage := 10
    verbatim := "(c) the member law who shall be a person holding a degree in the field of corporate and economics law and is a professional of known integrity and eminence with a minimum of twelve years of related experience in the field of corporate law and economics law and shall be nominated by the Provinces or Federal Government, as the case may be, by rotation in the following order, namely, — (i) the member representing the province of Punjab; (ii) the member representing the province of Sindh; (iii) the member representing the province of Balochistan; and (iv) the member representing the province of Khyber Pakhtunkhwa; and (d) the member development who shall be a person holding a degree in the field of economics, chartered accountancy or an engineering in electricity, energy or power and is a professional of known integrity and eminence with a minimum of twelve years of related experience in the field of public policy, renewable energy or electric power services business and shall be nominated by the Provinces or Federal Government, as the case may be, by rotation in the following order, namely:— (i) the member representing the provmce of Khyber Pakhtunkhwa; (ii) the member representing the province of Balochistan; (iii) the member representing the province of Sindh; and (iv) the member representing the province of Punjab." }

/-- The four Provinces named in the s. 3(2) rotations. -/
inductive Province
  | balochistan
  | punjab
  | khyberPakhtunkhwa
  | sindh
  deriving Repr, DecidableEq

/-- The four specialized members of the Authority (s. 3(2)(a)–(d)). -/
inductive NepraMemberSeat
  | tariffAndFinance
  | technical
  | law
  | development
  deriving Repr, DecidableEq

def nepraMemberSeats : List NepraMemberSeat :=
  [.tariffAndFinance, .technical, .law, .development]

/-- Size of the Authority: a Chairman and four specialized members. -/
def nepraAuthoritySize : Nat := 1 + nepraMemberSeats.length

theorem nepra_s3_2_authority_size : nepraAuthoritySize = 5 := rfl

/-- The statutory order of provincial rotation for each seat, exactly as enumerated (i)–(iv). -/
def nepraRotation : NepraMemberSeat → List Province
  | .tariffAndFinance => [.balochistan, .punjab, .khyberPakhtunkhwa, .sindh]
  | .technical        => [.sindh, .khyberPakhtunkhwa, .punjab, .balochistan]
  | .law              => [.punjab, .sindh, .balochistan, .khyberPakhtunkhwa]
  | .development      => [.khyberPakhtunkhwa, .balochistan, .sindh, .punjab]

def allProvinces : List Province := [.balochistan, .punjab, .khyberPakhtunkhwa, .sindh]

/-- `l` names each of the four Provinces exactly once. -/
def isProvincePermutation (l : List Province) : Bool :=
  l.length == 4 && allProvinces.all (fun p => l.contains p)

/-- The Provinces holding the four seats in rotation round `r` (0-based). -/
def nepraRound (r : Nat) : List Province :=
  nepraMemberSeats.filterMap (fun s => (nepraRotation s)[r]?)

/-- Every seat passes through all four Provinces before any Province repeats. -/
theorem nepra_s3_2_each_seat_visits_every_province (s : NepraMemberSeat) :
    isProvincePermutation (nepraRotation s) = true := by
  cases s <;> rfl

/-- The four rotation orders form an exact Latin square: in every round each Province holds
exactly one of the four specialized seats (all members serve equal three-year terms, s. 3(4)). -/
theorem nepra_s3_2_rotation_is_latin_square :
    isProvincePermutation (nepraRound 0) = true ∧ isProvincePermutation (nepraRound 1) = true ∧
    isProvincePermutation (nepraRound 2) = true ∧ isProvincePermutation (nepraRound 3) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem nepra_s3_2_rounds :
    nepraRound 0 = [.balochistan, .sindh, .punjab, .khyberPakhtunkhwa] ∧
    nepraRound 1 = [.punjab, .khyberPakhtunkhwa, .sindh, .balochistan] ∧
    nepraRound 2 = [.khyberPakhtunkhwa, .punjab, .balochistan, .sindh] ∧
    nepraRound 3 = [.sindh, .balochistan, .khyberPakhtunkhwa, .punjab] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The enumerated order is exhausted after four rounds. -/
theorem nepra_s3_2_rotation_has_four_rounds : nepraRound 4 = [] := rfl

def nepra3Sub3Text : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 3(3)"
    pdfFile := nepraPdf
    pdfPage := 10
    verbatim := "(3) The Chairman shall be a person known for his integrity and eminence having experience of not less than twelve years in any relevant field including law, business, engineering, finance, chartered accountcy or economics preferably in the electric power services business." }

/-- Minimum years of experience: twelve for the Chairman (s. 3(3)) and for each specialized
member (s. 3(2)(a)–(d)). -/
def nepraMinExperienceYears : Nat := 12

theorem nepra_s3_min_experience : nepraMinExperienceYears = 12 := rfl

/-! ### 2.2 Section 3(4)–(5) — terms, age bar, appointment clocks -/

def nepra3Sub4And5Text : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 3(4), (5) and first two provisos"
    pdfFile := nepraPdf
    pdfPage := 10
    verbatim := "(4) Every member of the Authority shall be appointed for a period of three years on such terms and conditions as may be prescribed. | (5) The Chairman *** shall, unless he resigns or is removed from office earlier as hereinafter provided, hold office for a term of four years and shall be eligible for re-appointment for similar term: | Provided that the Chairman or a member shall not be appointed under sub-section (2) if he has attained the age of sixty years; | Provided further that the process of appointment of new Chairman or member under sub-section (2) shall be finalized ninety days prior to the retirement of incumbent Chairman or member as the case may be." }

def nepra3Sub5ThirdProvisoText : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 3(5), third proviso"
    pdfFile := nepraPdf
    pdfPage := 11
    verbatim := "Provided also that the process of appointment shall be finalized within ninety days in case of vacancy created due to the death, resignation or removal of the Chairman or member." }

/-- Period of appointment of a member, in years (s. 3(4)). -/
def nepraMemberTermYears : Nat := 3

/-- Term of office of the Chairman, in years (s. 3(5)); re-appointment is for a similar term. -/
def nepraChairmanTermYears : Nat := 4

/-- Age which, once attained, bars appointment as Chairman or member (s. 3(5), first proviso). -/
def nepraAppointmentAgeBar : Nat := 60

/-- A person may be appointed only if he has **not** attained sixty. -/
def nepraAppointable (age : Nat) : Bool := decide (age < nepraAppointmentAgeBar)

theorem nepra_s3_5_age_boundary : nepraAppointable 59 = true ∧ nepraAppointable 60 = false := by
  decide

/-- A member lawfully appointed completes the three-year period before turning 63. -/
theorem nepra_s3_member_term_ends_before_63 (age : Nat) (h : nepraAppointable age = true) :
    age + nepraMemberTermYears < 63 :=
  Nat.add_lt_add_right (of_decide_eq_true h) nepraMemberTermYears

/-- A Chairman lawfully appointed completes the four-year term before turning 64. -/
theorem nepra_s3_chairman_term_ends_before_64 (age : Nat) (h : nepraAppointable age = true) :
    age + nepraChairmanTermYears < 64 :=
  Nat.add_lt_add_right (of_decide_eq_true h) nepraChairmanTermYears

/-- Days before an incumbent's retirement by which the successor's appointment must be finalized. -/
def nepraSuccessionLeadDays : Nat := 90

/-- Days to finalize an appointment after a vacancy by death, resignation or removal. -/
def nepraCasualVacancyDays : Nat := 90

theorem nepra_s3_5_appointment_clocks :
    nepraSuccessionLeadDays = 90 ∧ nepraCasualVacancyDays = 90 := ⟨rfl, rfl⟩

/-! ### 2.3 Section 5 — quorum and decisions -/

def nepra5Sub2Text : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 5(2)"
    pdfFile := nepraPdf
    pdfPage := 11
    verbatim := "(2) The Chairman and two other members shall constitute a quorum for a meeting of the Authority requiring a decision by the Authority: Provided that the members of the Authority shall nominate a member amongst themselves to work as an acting Chairman in case of absence of the Chairman, as the case may be, for meeting of the Authority." }

def nepra8ASub3Text : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 8A(3)"
    pdfFile := nepraPdf
    pdfPage := 13
    verbatim := "(3) A disclosure of interest under sub-section (2) shall be recorded in minutes of the Authority prior to any discussion of or decision on the matter and after disclosure the member of the Authority who has made the disclosure— (a) shall not, except as provided in sub-sections (7) to (10), take part or be present in any deliberation or decision of the Authority; and (b) shall be disregarded for the purpose of constitution of a quorum of the Authority." }

/-- Quorum under s. 5(2) read with s. 8A(3)(b): the Chairman and two other **eligible,
non-conflicted** members (`chairmanPresent` and `membersPresent` count only members eligible to
participate in the matter; under s. 8A(3)(b), PDF p. 13, any member who has disclosed a conflict of
interest is disregarded for constituting a quorum). If the Chairman is absent (`chairmanPresent =
false`), the s. 5(2) proviso requires the members to **nominate one amongst themselves** as acting
Chairman for the meeting, so three eligible members are needed (one nominated as acting Chairman
and two others). -/
def nepraQuorate (chairmanPresent : Bool) (membersPresent : Nat) : Bool :=
  match chairmanPresent with
  | true => decide (2 ≤ membersPresent)
  | false => decide (3 ≤ membersPresent)

def nepraQuorumSize : Nat := 1 + 2

theorem nepra_s5_2_quorum_size : nepraQuorumSize = 3 := rfl

/-- Given eligible, non-conflicted attendance (and, when the Chairman is absent, nomination of an
acting Chairman among the members present per the s. 5(2) proviso), quorum reduces to a head-count
of three eligible members. -/
theorem nepra_s5_2_quorum_is_headcount (chairmanPresent : Bool) (membersPresent : Nat) :
    nepraQuorate chairmanPresent membersPresent
      = decide (nepraQuorumSize ≤ membersPresent + chairmanPresent.toNat) := by
  cases chairmanPresent
  · rfl
  · show decide (2 ≤ membersPresent) = decide (3 ≤ membersPresent + 1)
    by_cases h : 2 ≤ membersPresent
    · rw [decide_eq_true h, decide_eq_true (Nat.succ_le_succ h)]
    · rw [decide_eq_false h, decide_eq_false (fun h' => h (Nat.le_of_succ_le_succ h'))]

/-- The quorum is a strict majority of the five-member Authority and tolerates two absences. -/
theorem nepra_s5_2_quorum_is_majority :
    nepraAuthoritySize < 2 * nepraQuorumSize ∧ nepraAuthoritySize - nepraQuorumSize = 2 := by
  decide

/-- Two quorate meetings of the five-member Authority always share at least one member:
3 + 3 exceeds 5 by one. -/
theorem nepra_s5_2_quorums_overlap : nepraQuorumSize + nepraQuorumSize - nepraAuthoritySize = 1 := by
  decide

def nepra5Sub4Text : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 5(4)"
    pdfFile := nepraPdf
    pdfPage := 11
    verbatim := "(4) The decision of the Authority shall be taken by the majority of its members present, and in case of a tie, the person presiding the meeting shall have a casting vote." }

/-- s. 5(4) counts the majority of **members present**: when all three eligible members at a bare
quorum cast binary votes without abstention (`2 + 1 = 3`), two concurring votes are a majority of
members present and carry a decision, although two is a minority of the five-member Authority. -/
theorem nepra_s5_4_two_votes_carry_at_bare_quorum (c : Bool) :
    carriedWithCastingVote 2 1 c = true ∧ 2 * 2 < nepraAuthoritySize :=
  ⟨carried_of_majority c (by decide), by decide⟩

/-- When all three present members cast binary votes without abstention (`f + a = nepraQuorumSize`),
no tie can occur and the casting vote is never engaged. -/
theorem nepra_s5_4_no_tie_at_bare_quorum {f a : Nat} (h : f + a = nepraQuorumSize) :
    carriedWithCastingVote f a true = carriedWithCastingVote f a false :=
  three_votes_casting_vote_irrelevant h

/-! ### 2.4 Sections 8A, 8B — non-disclosure of interest -/

def nepra8ASub4Text : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 8A(4)"
    pdfFile := nepraPdf
    pdfPage := 14
    verbatim := "(4) The member of the Authority who fails to disclose his interest as required by this section shall be guilty of an offence and shall on conviction be liable to imprisonment for a term which may extend to one year, or a fine not exceeding ten million rupees, or with both." }

def nepra8BSub3Text : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 8B(3)"
    pdfFile := nepraPdf
    pdfPage := 14
    verbatim := "(3) Any person referred to in sub-section (1) who fails to disclose his interest as required by this section shall be guilty of an offence and shall on conviction be liable to imprisonment for a term which may extend to one year, or a fine not exceeding ten million rupees, or with both." }

/-- Failure to disclose an interest: up to one year, or a fine not exceeding Rs. 10 million, or
both — for a member (s. 8A(4)) and for delegates, employees and advisers (s. 8B(3)) alike. -/
def nepraNonDisclosureBand : PenaltyBand :=
  { minYears := 0, maxYears := some 1, maxFineRupees := 10000000, cumulative := false }

theorem nepra_s8A_s8B_non_disclosure_ceilings :
    nepraNonDisclosureBand.maxYears = some 1 ∧ nepraNonDisclosureBand.maxFineRupees = 10000000 :=
  ⟨rfl, rfl⟩

/-! ### 2.5 Sections 12A–12G — Appellate Tribunal -/

def nepra12ASub2Text : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 12A(2)"
    pdfFile := nepraPdf
    pdfPage := 16
    verbatim := "(2) The members of the Appellate Tribunal shall be appointed by the Federal Government and shall comprise— (a) a former judge of a High Court who shall be the Chairman, for a single term of four years on such terms and conditions as may be prescribed and shall be nominated by the Provinces or Federal Government, as the case may be, by rotation in the following order, namely: — (i) the member representing the Federal Government; (ii) the member representing the Province of the Punjab; (iii) the member representing the Province of Khyber Pakhtunkhwa; (iv) the member representing the Province of Sindh; and (v) the member representing the Province of the Balochistan: Provided that the Chairman of the Appellate Tribunal shall not be appointed if he has attained the age of sixty-five years. (b) a member finance who shall be a qualified chartered accountant or a qualified cost and management accountant or a qualified chartered financial analyst and shall be nominated by the Provinces or Federal Government, as the case may be, by rotation in the following order, namely: — (i) the member representing the Province of Sindh; (ii) the member representing the Province of the Punjab; (iii) the member representing the Federal Government; (iv) the member representing the Province of Khyber Pakhtunkhwa; and (v) the member representing the Province of Balochistan; (c) a member electricity, who shall be a member of the Pakistan Engineering Council, with a specialization in electrical engineering and shall be nominated by the Provinces or the Federal Government, as the case may be, by rotation in the following order, namely: — (i) the member representing the Province of Balochistan; (ii) the member representing the Province of Khyber Pakhtunkhwa;" }

def nepra12ASub2CContinuedText : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 12A(2)(c)(iii)-(v)"
    pdfFile := nepraPdf
    pdfPage := 17
    verbatim := "(iii) the member representing the Federal Government; (iv) the member representing the Province of the Punjab; and (v) the member representing the Province of Sindh." }

/-- The five nominating units in the s. 12A(2) rotations: the Federal Government and four Provinces. -/
inductive TribunalUnit
  | federal
  | punjab
  | khyberPakhtunkhwa
  | sindh
  | balochistan
  deriving Repr, DecidableEq

/-- The three seats of the Appellate Tribunal (s. 12A(2)(a)–(c)). -/
inductive TribunalSeat
  | chairman
  | memberFinance
  | memberElectricity
  deriving Repr, DecidableEq

def tribunalSeats : List TribunalSeat := [.chairman, .memberFinance, .memberElectricity]

def tribunalSize : Nat := tribunalSeats.length

theorem nepra_s12A_tribunal_size : tribunalSize = 3 := rfl

/-- The statutory order of rotation for each Tribunal seat, exactly as enumerated (i)–(v). -/
def tribunalRotation : TribunalSeat → List TribunalUnit
  | .chairman          => [.federal, .punjab, .khyberPakhtunkhwa, .sindh, .balochistan]
  | .memberFinance     => [.sindh, .punjab, .federal, .khyberPakhtunkhwa, .balochistan]
  | .memberElectricity => [.balochistan, .khyberPakhtunkhwa, .federal, .punjab, .sindh]

def allTribunalUnits : List TribunalUnit :=
  [.federal, .punjab, .khyberPakhtunkhwa, .sindh, .balochistan]

/-- `l` names each of the five units exactly once. -/
def isUnitPermutation (l : List TribunalUnit) : Bool :=
  l.length == 5 && allTribunalUnits.all (fun u => l.contains u)

/-- The units listed in position `r` (0-based) of the three rotation orders. -/
def tribunalSlot (r : Nat) : List TribunalUnit :=
  tribunalSeats.filterMap (fun s => (tribunalRotation s)[r]?)

/-- Every Tribunal seat passes through all five units before any unit repeats. -/
theorem nepra_s12A_each_seat_visits_every_unit (s : TribunalSeat) :
    isUnitPermutation (tribunalRotation s) = true := by
  cases s <;> rfl

/-- Unlike the Authority's Latin square, the Tribunal's three orders collide positionally: the
2nd entries give Punjab two seats, the 3rd give the Federal Government two, and the 5th give
Balochistan two. (Positional only: the Chairman's term is four years, the members' three.) -/
theorem nepra_s12A_rotation_orders_collide :
    tribunalSlot 1 = [.punjab, .punjab, .khyberPakhtunkhwa] ∧
    tribunalSlot 2 = [.khyberPakhtunkhwa, .federal, .federal] ∧
    tribunalSlot 4 = [.balochistan, .balochistan, .sindh] :=
  ⟨rfl, rfl, rfl⟩

/-- The 1st and 4th entries of the three orders are pairwise distinct. -/
theorem nepra_s12A_rotation_orders_distinct_slots :
    tribunalSlot 0 = [.federal, .sindh, .balochistan] ∧
    tribunalSlot 3 = [.sindh, .khyberPakhtunkhwa, .punjab] :=
  ⟨rfl, rfl⟩

def nepra12ASub3Text : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 12A(3)"
    pdfFile := nepraPdf
    pdfPage := 17
    verbatim := "(3) The member finance and member electricity of the Appellate Tribunal shall be appointed for a period of three years on such terms and conditions as may be prescribed: Provided that no person who has attained the age of sixty years shall be appointed as member finance and member electricity:" }

/-- Term in years: Chairman a single term of four (s. 12A(2)(a)); the two members three (s. 12A(3)). -/
def tribunalTermYears : TribunalSeat → Nat
  | .chairman => 4
  | .memberFinance => 3
  | .memberElectricity => 3

/-- Age which, once attained, bars appointment: 65 for the Chairman, 60 for the members. -/
def tribunalAgeBar : TribunalSeat → Nat
  | .chairman => 65
  | .memberFinance => 60
  | .memberElectricity => 60

/-- The Chairman serves "a single term". -/
def tribunalChairmanMaxTerms : Nat := 1

def tribunalAppointable (s : TribunalSeat) (age : Nat) : Bool := decide (age < tribunalAgeBar s)

/-- Age before which a lawfully appointed holder of the seat completes the term. -/
def tribunalTermEndAgeBound (s : TribunalSeat) : Nat := tribunalAgeBar s + tribunalTermYears s

theorem nepra_s12A_term_end_age_bounds :
    tribunalTermEndAgeBound .chairman = 69 ∧ tribunalTermEndAgeBound .memberFinance = 63 ∧
    tribunalTermEndAgeBound .memberElectricity = 63 :=
  ⟨rfl, rfl, rfl⟩

theorem nepra_s12A_term_ends_before_bound (s : TribunalSeat) (age : Nat)
    (h : tribunalAppointable s age = true) :
    age + tribunalTermYears s < tribunalTermEndAgeBound s :=
  Nat.add_lt_add_right (of_decide_eq_true h) (tribunalTermYears s)

/-- The Tribunal Chairman's age bar is five years above that of the Authority's Chairman. -/
theorem nepra_tribunal_chairman_age_bar_vs_authority :
    tribunalAgeBar .chairman = nepraAppointmentAgeBar + 5 := rfl

def nepra12BText : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 12B(b)"
    pdfFile := nepraPdf
    pdfPage := 17
    verbatim := "12B. Qualifications and eligibility. — No person shall be appointed as member of the Appellate Tribunal unless he | (b) has at least fifteen years of professional work experience;" }

/-- Minimum professional work experience of a Tribunal member, in years (s. 12B(b)). -/
def tribunalMinExperienceYears : Nat := 15

/-- Tribunal members need three more years of experience than Authority members. -/
theorem nepra_s12B_experience_exceeds_authority :
    tribunalMinExperienceYears = nepraMinExperienceYears + 3 := rfl

def nepra12DText : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 12D"
    pdfFile := nepraPdf
    pdfPage := 17
    verbatim := "12D. Automatic disqualification. — If a member of the Appellate Tribunal remains absent from his position or otherwise fails to undertake his duties for any reason whatsoever for a period of three months it shall be a ground for automatic disqualification of such member." }

def nepra12FProvisosText : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 12F(1), provisos"
    pdfFile := nepraPdf
    pdfPage := 18
    verbatim := "Provided that no person shall serve as Acting Chairman for more than a period of three months: Provided further that the Federal Government shall fill a vacancy in the Appellate Tribunal within a period of three months from the date such vacancy occurs." }

/-- Months of absence that ground automatic disqualification (s. 12D). -/
def tribunalAbsenceDisqualificationMonths : Nat := 3

/-- Maximum months a person may serve as Acting Chairman (s. 12F(1), first proviso). -/
def tribunalActingChairmanMaxMonths : Nat := 3

/-- Months within which a Tribunal vacancy must be filled (s. 12F(1), second proviso). -/
def tribunalVacancyFillMonths : Nat := 3

/-- The three Tribunal continuity clocks are all three months, so an Acting Chairman's maximum
service is exactly covered by the vacancy-filling deadline. -/
theorem nepra_s12D_s12F_three_month_clocks :
    tribunalAbsenceDisqualificationMonths = 3 ∧ tribunalActingChairmanMaxMonths = 3 ∧
    tribunalVacancyFillMonths = 3 ∧ tribunalActingChairmanMaxMonths = tribunalVacancyFillMonths :=
  ⟨rfl, rfl, rfl, rfl⟩

def nepra12EText : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 12E(1)-(2)"
    pdfFile := nepraPdf
    pdfPage := 17
    verbatim := "12E. Decisions, determinations and quorum. — (1) Decisions and determinations of the Appellate Tribunal shall be taken by majority. (2) If there are less than three members of the Appellate Tribunal, the presence of two members serving shall constitute a quorum: Provided that in the case of a quorum of two, the decision shall be taken by consensus." }

def nepra12FSub2Text : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 12F(2)"
    pdfFile := nepraPdf
    pdfPage := 18
    verbatim := "(2) The absence of the Chairman or the temporary incapacity of the Chairman shall not affect the other members’ ability to act as the Appellate Tribunal and to exercise its powers and authority under this Act." }

/-- s. 12E (read with s. 12F(2)): a full 3-member Tribunal decides by majority (`2 ≤ votesFor ≤ 3`);
a 2-member panel decides only by consensus (`votesFor = 2`); any other panel size or out-of-range
vote count (`votesFor > membersParticipating`) returns `false`.
Note that `membersParticipating = 2` reflects the statutory two-member sitting conditions under
s. 12E(2) (fewer than three serving members of the Appellate Tribunal) or s. 12F(2) (absence or
temporary incapacity of the Chairman). -/
def tribunalDecisionCarried (membersParticipating votesFor : Nat) : Bool :=
  if membersParticipating = 3 then decide (2 ≤ votesFor) && decide (votesFor ≤ 3)
  else if membersParticipating = 2 then decide (votesFor = 2)
  else false

/-- However the Tribunal is lawfully constituted (3-member full panel, or 2-member sitting under
s. 12E(2) / s. 12F(2)), a carried decision always has at least two concurring votes and never
exceeds the participating panel size. -/
theorem nepra_s12E_decision_needs_two_votes (m v : Nat) (h : tribunalDecisionCarried m v = true) :
    2 ≤ v ∧ v ≤ m := by
  unfold tribunalDecisionCarried at h
  by_cases h3 : m = 3
  · rw [if_pos h3] at h
    rw [h3]
    exact ⟨of_decide_eq_true (band_left h), of_decide_eq_true (band_right h)⟩
  · rw [if_neg h3] at h
    by_cases h2 : m = 2
    · rw [if_pos h2] at h
      have hv : v = 2 := of_decide_eq_true h
      rw [h2, hv]
      exact ⟨Nat.le_refl 2, Nat.le_refl 2⟩
    · rw [if_neg h2] at h
      exact Bool.noConfusion h

/-- A single member can never constitute the Tribunal. -/
theorem nepra_s12E_single_member_cannot_decide (v : Nat) : tribunalDecisionCarried 1 v = false :=
  rfl

/-- With a quorum of two, one dissent blocks the decision; with three it does not. -/
theorem nepra_s12E_dissent_effect :
    tribunalDecisionCarried 2 1 = false ∧ tribunalDecisionCarried 2 2 = true ∧
    tribunalDecisionCarried 3 2 = true ∧ tribunalDecisionCarried 3 1 = false := by
  decide

/-- Out-of-range vote counts exceeding the participating panel size (such as `(3, 4)` or `(2, 3)`)
are rejected. -/
theorem nepra_s12E_votes_bounded_by_panel :
    tribunalDecisionCarried 3 3 = true ∧ tribunalDecisionCarried 3 4 = false ∧
    tribunalDecisionCarried 2 3 = false := by
  decide

def nepra12GSub1Text : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 12G(1)"
    pdfFile := nepraPdf
    pdfPage := 18
    verbatim := "(1) Any person aggrieved by a decision or order of the Authority or a single member thereof or a Tribunal established under section 11 may, within thirty days of the decision or order, prefer an appeal to the Appellate Tribunal in the prescribed manner and the Appellate Tribunal shall decide such appeal within three months after filing of the appeal." }

def nepra12GSub2ProvisoText : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 12G(2), proviso"
    pdfFile := nepraPdf
    pdfPage := 18
    verbatim := "Provided that if the decision under appeal is a determination of tariff by the Authority, then the Appellate Tribunal may in case of disagreement with the determination of the Authority, remand the matter back to the Authority with relevant guidelines, which shall be duly considered by the Authority which shall be bound to review its determination within one month of the receipt of such guidelines from the Appellate Tribunal." }

def nepra12GSub4Text : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 12G(4)"
    pdfFile := nepraPdf
    pdfPage := 18
    verbatim := "(4) The Appellate Tribunal shall provide copies of its decision to all the appellants and the respondents including the Authority or Tribunal, as the case may be, not later than five days from the date of rendering its decision." }

/-- Days to appeal to the Appellate Tribunal, from the decision or order (s. 12G(1)). -/
def tribunalAppealDays : Nat := 30

/-- Months for the Tribunal to decide, from filing (s. 12G(1)). -/
def tribunalDecisionMonths : Nat := 3

/-- Months for the Authority to review a remanded tariff determination (s. 12G(2), proviso). -/
def tribunalRemandReviewMonths : Nat := 1

/-- Days to furnish copies of the Tribunal's decision (s. 12G(4)). -/
def tribunalCopyDays : Nat := 5

def tribunalAppealTimely (dayFiled : Nat) : Bool := decide (dayFiled ≤ tribunalAppealDays)

theorem nepra_s12G_clocks :
    tribunalAppealDays = 30 ∧ tribunalDecisionMonths = 3 ∧ tribunalRemandReviewMonths = 1 ∧
    tribunalCopyDays = 5 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem nepra_s12G_1_boundary :
    tribunalAppealTimely 30 = true ∧ tribunalAppealTimely 31 = false := by
  decide

/-! ### 2.6 Section 27B — fine bands -/

def nepra27BHeadText : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 27B (opening words and clause (a), first part)"
    pdfFile := nepraPdf
    pdfPage := 33
    verbatim := "27B. Penalty for default or contravention. — Any person who acts in contravention of this Act or the rules and regulations made thereunder or fails to comply with the conditions of a licence issued or registration granted to that person and such person is a party to such contravention shall be punishable in case of— (a) a company, with a minimum fine of ten million Rupees which may extend to two hundred million Rupees and, in the case of a continuing default, with an" }

def nepra27BTailText : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 27B(a) (continued) and (b)"
    pdfFile := nepraPdf
    pdfPage := 34
    verbatim := "additional fine which may extend to one hundred thousand Rupees for every day during which the contravention continues; and (b) an individual, with a minimum fine of one million Rupees which may extend to ten million Rupees and, in the case of a continuing default, with an additional fine which may extend to ten thousand Rupees for every day during which the contravention continues:" }

/-- Company: minimum Rs. 10 million, extendable to Rs. 200 million. -/
def nepraCompanyFine : FineBand := { minRupees := 10000000, maxRupees := 200000000 }

/-- Individual: minimum Rs. 1 million, extendable to Rs. 10 million. -/
def nepraIndividualFine : FineBand := { minRupees := 1000000, maxRupees := 10000000 }

/-- Additional fine ceiling per day of continuing default: company. -/
def nepraCompanyDailyFine : Nat := 100000

/-- Additional fine ceiling per day of continuing default: individual. -/
def nepraIndividualDailyFine : Nat := 10000

/-- Overall s. 27B ceiling after `days` days of continuing default. -/
def nepraFineCeiling (isCompany : Bool) (days : Nat) : Nat :=
  match isCompany with
  | true => continuingCap nepraCompanyFine.maxRupees nepraCompanyDailyFine days
  | false => continuingCap nepraIndividualFine.maxRupees nepraIndividualDailyFine days

theorem nepra_s27B_bands_wellformed :
    nepraCompanyFine.minRupees ≤ nepraCompanyFine.maxRupees ∧
    nepraIndividualFine.minRupees ≤ nepraIndividualFine.maxRupees := by
  decide

/-- The company band is 10× the individual floor, 20× the individual ceiling and 10× the daily rate. -/
theorem nepra_s27B_company_multiples :
    nepraCompanyFine.minRupees = 10 * nepraIndividualFine.minRupees ∧
    nepraCompanyFine.maxRupees = 20 * nepraIndividualFine.maxRupees ∧
    nepraCompanyDailyFine = 10 * nepraIndividualDailyFine := by
  decide

/-- The individual ceiling coincides exactly with the company floor (Rs. 10 million). -/
theorem nepra_s27B_individual_ceiling_is_company_floor :
    nepraIndividualFine.maxRupees = nepraCompanyFine.minRupees := rfl

/-- Hence no lawful company fine is ever below a lawful individual fine. -/
theorem nepra_s27B_company_fine_never_below_individual (c i : Nat)
    (hc : nepraCompanyFine.admits c = true) (hi : nepraIndividualFine.admits i = true) : i ≤ c :=
  Nat.le_trans (of_decide_eq_true (band_right hi)) (of_decide_eq_true (band_left hc))

/-- The statutory minimum binds: a company fine of Rs. 9,999,999 is unlawful, as is an individual
fine of Rs. 999,999. -/
theorem nepra_s27B_floor_binds :
    nepraCompanyFine.admits 9999999 = false ∧ nepraCompanyFine.admits 10000000 = true ∧
    nepraIndividualFine.admits 999999 = false ∧ nepraIndividualFine.admits 1000000 = true := by
  decide

theorem nepra_s27B_ceiling_no_continuing_default (isCompany : Bool) :
    nepraFineCeiling isCompany 0
      = (match isCompany with
         | true => nepraCompanyFine.maxRupees
         | false => nepraIndividualFine.maxRupees) := by
  cases isCompany <;> rfl

/-- Thirty days of continuing default: Rs. 203 million (company), Rs. 10.3 million (individual). -/
theorem nepra_s27B_ceiling_thirty_days :
    nepraFineCeiling true 30 = 203000000 ∧ nepraFineCeiling false 30 = 10300000 := by
  decide

theorem nepra_s27B_ceiling_mono (isCompany : Bool) {d e : Nat} (h : d ≤ e) :
    nepraFineCeiling isCompany d ≤ nepraFineCeiling isCompany e := by
  cases isCompany
  · exact continuingCap_mono _ _ h
  · exact continuingCap_mono _ _ h

/-! ### 2.7 Section 31 — tariff clocks -/

def nepra31Sub6Text : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 31(6)"
    pdfFile := nepraPdf
    pdfPage := 37
    verbatim := "(6) The time frame for determination by the Authority on tariff petition shall not exceed four months after the date of admission of the tariff petition:" }

def nepra31Sub7Text : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 31(7)"
    pdfFile := nepraPdf
    pdfPage := 37
    verbatim := "(7) Notification of the Authority’s approved tariff or uniform tariff, as the case may be; rates, charges, and other terms and conditions for the supply of electric power services shall be made, in the official Gazette, by the Federal Government within thirty days of intimation of the same by the Authority." }

def nepra31Sub7ProvisoText : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 31(7), proviso (i), (ii), (iv)"
    pdfFile := nepraPdf
    pdfPage := 38
    verbatim := "(i) the Federal Government may, as soon as may be, but not later than thirty days of receipt of the Authority’s intimation of its approved tariff of public sector licensees involved in distribution and supply business, require the Authority to reconsider its determination of such tariff to the extent of issues common to these licensees. Whereupon the Authority shall, within thirty days, determine these after reconsideration and intimate the same to the Federal Government; | (ii) the Authority may, on a quarterly basis and not later than a period of fifteen days, make quarterly adjustments in the approved tariff | The Federal Government may, as soon as may be, but not later than fifteen days of receipt of the Authority’s intimation of its recommendation for adjustment, require the Authority to reconsider its determination of such quarterly adjustment. | the Authority shall, within fifteen days, determine such adjustments after reconsideration | (iv) the Authority may, on a monthly basis and not later than a period of seven days, make adjustments in the approved tariff on account of any variations in the fuel charges" }

/-- Maximum months for a tariff determination after admission of the petition (s. 31(6)). -/
def nepraTariffDeterminationMonths : Nat := 4

/-- Days for the Federal Government to notify the approved tariff (s. 31(7)). -/
def nepraTariffNotificationDays : Nat := 30

/-- Days for the Federal Government to seek reconsideration (proviso (i)). -/
def nepraReconsiderationRequestDays : Nat := 30

/-- Days for the Authority to determine after reconsideration (proviso (i)). -/
def nepraReconsiderationDecisionDays : Nat := 30

/-- Days for each step of the quarterly-adjustment track (proviso (ii)): the Authority's
adjustment, the Federal Government's reconsideration request, the Authority's re-determination. -/
def nepraQuarterlyStepDays : Nat := 15

/-- Days for the monthly fuel-charge adjustment (proviso (iv)). -/
def nepraMonthlyFuelAdjustmentDays : Nat := 7

theorem nepra_s31_clocks :
    nepraTariffDeterminationMonths = 4 ∧ nepraTariffNotificationDays = 30 ∧
    nepraReconsiderationRequestDays = 30 ∧ nepraReconsiderationDecisionDays = 30 ∧
    nepraQuarterlyStepDays = 15 ∧ nepraMonthlyFuelAdjustmentDays = 7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The reconsideration window is the same thirty days as the notification window. -/
theorem nepra_s31_7_reconsideration_window_equals_notification_window :
    nepraReconsiderationRequestDays = nepraTariffNotificationDays := rfl

/-- A reconsideration sought on day `d ≤ 30` after intimation is decided by day 60 at the latest. -/
theorem nepra_s31_7_reconsideration_decided_within_60_days (d : Nat)
    (h : d ≤ nepraReconsiderationRequestDays) : d + nepraReconsiderationDecisionDays ≤ 60 :=
  Nat.add_le_add_right h nepraReconsiderationDecisionDays

/-- A quarterly-adjustment reconsideration sought on day `d ≤ 15` is decided by day 30. -/
theorem nepra_s31_7_quarterly_reconsideration_within_30_days (d : Nat)
    (h : d ≤ nepraQuarterlyStepDays) : d + nepraQuarterlyStepDays ≤ 30 :=
  Nat.add_le_add_right h nepraQuarterlyStepDays

/-- The Tribunal's three months plus the one-month remand review equal the four months the
Authority has for the original determination. -/
theorem nepra_appeal_plus_remand_equals_determination_window :
    tribunalDecisionMonths + tribunalRemandReviewMonths = nepraTariffDeterminationMonths := rfl

/-! ### 2.8 Sections 35A, 38 — complaint offices and provincial inspection appeals -/

def nepra35ASub3Text : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 35A(3)(b), (d)"
    pdfFile := nepraPdf
    pdfPage := 41
    verbatim := "(b) an employee of a licensee who is found to be party to the contravention complained of, to imprisonment for a term which may extend to three years or to a fine which may extend to ten million Rupees or to both; | (d) any other individual who is found to be party to the contravention complained of, to imprisonment for a term which may extend to three years or to a fine which may extend to ten million Rupees or to both." }

/-- Employee of a licensee, or any other individual, party to a wilful contravention: up to three
years, or a fine up to Rs. 10 million, or both. -/
def nepraComplaintOfficeIndividualBand : PenaltyBand :=
  { minYears := 0, maxYears := some 3, maxFineRupees := 10000000, cumulative := false }

/-- The s. 35A(3) individual fine ceiling equals the s. 27B individual ceiling. -/
theorem nepra_s35A_individual_ceilings :
    nepraComplaintOfficeIndividualBand.maxYears = some 3 ∧
    nepraComplaintOfficeIndividualBand.maxFineRupees = nepraIndividualFine.maxRupees :=
  ⟨rfl, rfl⟩

def nepra38Sub3Text : StatutoryText :=
  { act := "Regulation of Generation, Transmission and Distribution of Electric Power Act, 1997"
    citation := "Section 38(3)"
    pdfFile := nepraPdf
    pdfPage := 42
    verbatim := "(3) Any person aggrieved by any decision or order of the Provincial Office of Inspection may, within thirty days of the receipt of the order, prefer an appeal to the Authority in the specified manner and the Authority shall decide such appeal within sixty days." }

/-- Days to appeal a Provincial Office of Inspection order to the Authority (s. 38(3)). -/
def nepraInspectionAppealDays : Nat := 30

/-- Days for the Authority to decide that appeal (s. 38(3)). -/
def nepraInspectionAppealDecisionDays : Nat := 60

/-- An appeal filed on day `d ≤ 30` after receipt of the order is decided within 90 days of receipt. -/
theorem nepra_s38_3_decision_within_90_days (d : Nat) (h : d ≤ nepraInspectionAppealDays) :
    d + nepraInspectionAppealDecisionDays ≤ 90 :=
  Nat.add_le_add_right h nepraInspectionAppealDecisionDays

/-! ## 3. Pakistan Environmental Protection Act, 1997 -/

/-! ### 3.1 Section 3 — Pakistan Environmental Protection Council -/

def pepa3Sub1Text : StatutoryText :=
  { act := "Pakistan Environmental Protection Act, 1997"
    citation := "Section 3(1)(i)-(vi)"
    pdfFile := pepaPdf
    pdfPage := 8
    verbatim := "(i) Prime Minister or such other person as the Prime Minister may nominate in this behalf. Chairperson. (ii) Minister In charge of the Ministry or Division dealing with the subject of environment. Vice‑Chairperson (iii) Chief Ministers of the Provinces. Members (iv) Ministers In charge of the subject of environment in the Provinces. Members (v) Such other persons not exceeding thirty‑five as the Federal Government may appoint, of which at least twenty shall be non‑official including five representatives of the Chambers of Commerce and Industry and industrial associations and one or more representatives of the Chambers of Agriculture, the medical and legal professions, trade unions, and non‑governmental organizations concerned with the environment and development, and scientists, technical experts and educationists. Members (vi) Secretary to the Government of Pakistan, in-charge of the Ministry or Division dealing with the subject of environment. Member/ Secretary." }

/-- Ex-officio members when there are `provinces` Provinces: the Prime Minister or nominee
(Chairperson), the Minister (Vice-Chairperson), one Chief Minister and one environment Minister
per Province, and the Secretary (Member/Secretary). -/
def pepaExOfficioMembers (provinces : Nat) : Nat := 1 + 1 + provinces + provinces + 1

/-- Ceiling on "such other persons" the Federal Government may appoint (s. 3(1)(v)). -/
def pepaMaxAppointed : Nat := 35

/-- Minimum number of appointed persons who must be non-official (s. 3(1)(v)). -/
def pepaMinNonOfficial : Nat := 20

/-- Representatives of Chambers of Commerce and Industry and industrial associations included
among the non-officials (s. 3(1)(v)). -/
def pepaChamberRepresentatives : Nat := 5

/-- Largest possible Council for `provinces` Provinces. -/
def pepaCouncilMaxSize (provinces : Nat) : Nat := pepaExOfficioMembers provinces + pepaMaxAppointed

/-- With four Provinces: 11 ex-officio members and a Council of at most 46. -/
theorem pepa_s3_1_council_size_four_provinces :
    pepaExOfficioMembers 4 = 11 ∧ pepaCouncilMaxSize 4 = 46 := by
  decide

/-- Numeric head-count check for an appointed panel under s. 3(1)(v): total appointees at most 35,
of whom at least 20 are non-official. This checks the **numeric bounds only**; full compliance with
s. 3(1)(v) (PDF p. 8) also requires representation of the named non-official constituencies (five
representatives of Chambers of Commerce and Industry / industrial associations, plus one or more
representatives of Chambers of Agriculture, the medical and legal professions, trade unions,
environmental/development NGOs, and scientists, technical experts and educationists). -/
def pepaAppointedPanelValid (officials nonOfficials : Nat) : Bool :=
  decide (officials + nonOfficials ≤ pepaMaxAppointed) && decide (pepaMinNonOfficial ≤ nonOfficials)

/-- At most fifteen of the appointed persons can be officials. -/
theorem pepa_s3_1_at_most_fifteen_official_appointees (o n : Nat)
    (h : pepaAppointedPanelValid o n = true) : o ≤ 15 := by
  have h1 : o + n ≤ pepaMaxAppointed := of_decide_eq_true (band_left h)
  have h2 : pepaMinNonOfficial ≤ n := of_decide_eq_true (band_right h)
  have h3 : o + 20 ≤ 15 + 20 := Nat.le_trans (Nat.add_le_add_left h2 o) h1
  exact z_le_of_add_le_add_right h3

/-- Non-officials always outnumber officials among the appointed persons. -/
theorem pepa_s3_1_non_officials_outnumber_official_appointees (o n : Nat)
    (h : pepaAppointedPanelValid o n = true) : o < n :=
  Nat.lt_of_lt_of_le
    (Nat.lt_of_le_of_lt (pepa_s3_1_at_most_fifteen_official_appointees o n h) (by decide))
    (of_decide_eq_true (band_right h))

/-- The five chamber/industry representatives fit within the twenty-person non-official minimum,
and the extreme numerically valid official/non-official splits are 15 + 20 and 0 + 35. -/
theorem pepa_s3_1_panel_examples :
    pepaChamberRepresentatives ≤ pepaMinNonOfficial ∧
    pepaAppointedPanelValid 15 20 = true ∧ pepaAppointedPanelValid 0 35 = true ∧
    pepaAppointedPanelValid 16 20 = false ∧ pepaAppointedPanelValid 16 19 = false := by
  decide

def pepa3Sub2And4Text : StatutoryText :=
  { act := "Pakistan Environmental Protection Act, 1997"
    citation := "Section 3(2), (4)"
    pdfFile := pepaPdf
    pdfPage := 8
    verbatim := "(2) The Members of the Council, other than ex-officio members, shall be appointed in accordance with the prescribed procedure and shall hold office for a term of three years. | (4) The Council shall hold meetings as and when necessary, but not less than two meetings shall be held in a year." }

/-- Term of office of non-ex-officio Council members, in years (s. 3(2)). -/
def pepaCouncilTermYears : Nat := 3

/-- Minimum number of Council meetings in a year (s. 3(4)). -/
def pepaMinMeetingsPerYear : Nat := 2

/-- Over one three-year term the Council must meet at least six times. -/
theorem pepa_s3_meetings_per_term :
    pepaCouncilTermYears = 3 ∧ pepaMinMeetingsPerYear = 2 ∧
    pepaCouncilTermYears * pepaMinMeetingsPerYear = 6 :=
  ⟨rfl, rfl, rfl⟩

/-! ### 3.2 Section 12(4)–(5) — four-month IEE/EIA review clock and deemed approval -/

def pepa12Sub4And5Text : StatutoryText :=
  { act := "Pakistan Environmental Protection Act, 1997"
    citation := "Section 12(4)-(5)"
    pdfFile := pepaPdf
    pdfPage := 16
    verbatim := "(4) The Federal Agency shall communicate its approval or otherwise within a period of four months from the date the initial environmental examination or environmental impact assessment is filed complete in all respects in accordance with the prescribed procedure, failing which the initial environmental examination or, as the case may be, the environmental impact assessment shall be deemed to have been approved, to the extent to which it does not contravene the provisions of this Act and the rules and regulations made thereunder. (5) Subject to sub-section (4) the Federal Government may in a particular case extend the aforementioned period of four months if the nature of the project so warrants." }

def pepa12Sub6Text : StatutoryText :=
  { act := "Pakistan Environmental Protection Act, 1997"
    citation := "Section 12(6)"
    pdfFile := pepaPdf
    pdfPage := 17
    verbatim := "(6) The provisions of sub-sections (1), (2), (3), (4) and (5) shall apply to such categories of projects and in such manner as may be prescribed." }

/-- Months the Federal Agency has to communicate its approval or otherwise (s. 12(4)). -/
def pepaReviewMonths : Nat := 4

/-- Review period after any extension granted by the Federal Government under s. 12(5). -/
def pepaReviewPeriod (extensionMonths : Nat) : Nat := pepaReviewMonths + extensionMonths

/-- **Statutory timing trigger** for deemed approval under s. 12(4)–(5): the review period has
fully elapsed since an IEE/EIA was filed complete in all respects in accordance with prescribed
procedure (`monthsElapsed` complete months) and the Agency communicated nothing within it.
Actual legal effect of deemed approval is additionally subject to:
- s. 12(4) substantive compliance (PDF p. 16): deemed approved only `"to the extent to which it
  does not contravene the provisions of this Act and the rules and regulations made thereunder"`;
- s. 12(6) scope (PDF p. 17): sub-sections (1)–(5) apply only to prescribed categories of projects
  and in the prescribed manner. -/
def pepaDeemedApproved (extensionMonths monthsElapsed : Nat) (communicatedWithinPeriod : Bool) :
    Bool :=
  !communicatedWithinPeriod && decide (pepaReviewPeriod extensionMonths ≤ monthsElapsed)

theorem pepa_s12_4_review_period_unextended : pepaReviewPeriod 0 = 4 := rfl

/-- A communication within the period always prevents the deemed-approval timing trigger. -/
theorem pepa_s12_4_communication_bars_deeming (ext m : Nat) :
    pepaDeemedApproved ext m true = false := rfl

/-- No deemed approval while the review period is still running. -/
theorem pepa_s12_4_no_deeming_within_period (ext m : Nat) (h : m < pepaReviewPeriod ext) :
    pepaDeemedApproved ext m false = false := by
  unfold pepaDeemedApproved
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  rfl

/-- Once the review period has run out in silence, the **statutory timing trigger** of s. 12(4)
fires (subject to the s. 12(4) Act/rules/regulations compliance condition and s. 12(6) prescribed
project-category and procedural conditions). -/
theorem pepa_s12_4_silence_deems_approval (ext m : Nat) (h : pepaReviewPeriod ext ≤ m) :
    pepaDeemedApproved ext m false = true := by
  unfold pepaDeemedApproved
  rw [decide_eq_true h]
  rfl

/-- Deemed approval, once it has arisen, persists. -/
theorem pepa_s12_4_deeming_persists (ext m m' : Nat) (c : Bool)
    (h : pepaDeemedApproved ext m c = true) (hm : m ≤ m') :
    pepaDeemedApproved ext m' c = true := by
  cases c
  · exact pepa_s12_4_silence_deems_approval ext m'
      (Nat.le_trans (of_decide_eq_true (band_right h)) hm)
  · exact Bool.noConfusion h

/-- An extension under s. 12(5) defers deemed approval by exactly its length. -/
theorem pepa_s12_5_extension_defers_deeming :
    pepaDeemedApproved 0 3 false = false ∧ pepaDeemedApproved 0 4 false = true ∧
    pepaDeemedApproved 2 4 false = false ∧ pepaDeemedApproved 2 5 false = false ∧
    pepaDeemedApproved 2 6 false = true := by
  decide

/-! ### 3.3 Section 17 — penalties -/

def pepa17Sub1Text : StatutoryText :=
  { act := "Pakistan Environmental Protection Act, 1997"
    citation := "Section 17(1)"
    pdfFile := pepaPdf
    pdfPage := 18
    verbatim := "(1) Whoever contravenes or fails to comply with the provisions of sections 11, 12, 13, or section 16 or any order issued thereunder shall be punishable with fine which may extend to one million rupees, and in the case of a continuing contravention or failure, with an additional fine which may extend to one hundred thousand rupees for everyday during which such contravention or failure continues" }

def pepa17Sub1ProvisoText : StatutoryText :=
  { act := "Pakistan Environmental Protection Act, 1997"
    citation := "Section 17(1), proviso"
    pdfFile := pepaPdf
    pdfPage := 18
    verbatim := "Provided that if contravention of the provisions of section 11 also constitutes contravention of the provisions of section 15, such contravention shall be punishable under sub-section (2) only." }

def pepa17Sub2Text : StatutoryText :=
  { act := "Pakistan Environmental Protection Act, 1997"
    citation := "Section 17(2)"
    pdfFile := pepaPdf
    pdfPage := 18
    verbatim := "(2) Whoever contravenes or fails to comply with the provisions of section 14 or 15 or any rule or regulation or conditions of any licence, any order or direction issued by the Council or by the Federal Agency or Provincial Agency shall be punishable with fine which may extend to one hundred thousand rupees, and in case of continuing contravention, or failure with an additional fine which extend to one thousand rupees for every day during which such contravention continues." }

def pepa17Sub4And7Text : StatutoryText :=
  { act := "Pakistan Environmental Protection Act, 1997"
    citation := "Section 17(4), Section 17(5)(d) proviso, and Section 17(7)"
    pdfFile := pepaPdf
    pdfPage := 19
    verbatim := "(4) Where an accused has been convicted of an offence under sub-section (1) and the Environmental Tribunal is satisfied that as a result of the commission of the offence monetary benefits have accrued to the offender, the Environmental Tribunal may order the offender to pay, in addition to the fines under sub-section (1), further additional fine commensurate with the amount of the monetary benefits. | Provided that for a period of three years from the date of commencement of this Act, the sentence of imprisonment shall be passed only in respect of persons who have been previously convicted for more than once for any contravention of sections 11, 13, 14 or 16 involving hazardous waste; | (7) Where the Director‑General of the Federal Agency or of a Provincial Agency is of the opinion that a person had contravened any provision of this Act, he may, subject to the rules, by notice in writing to that person require him to pay to the Federal Agency or, as the case may be, Provincial Agency an administrative penalty in the amount set out in the notice for each day the contravention continues; and a person who pays an administrative penalty for a contravention shall not be charged under this Act with an offence in respect of such contravention." }

/-- s. 17(1) (contravention of ss. 11, 12, 13 or 16, subject to the s. 17(1) proviso routing
simultaneous s. 11/s. 15 contraventions to s. 17(2) only): base fine ceiling. -/
def pepaMajorBaseFine : Nat := 1000000

/-- s. 17(1): additional fine ceiling per day of continuing contravention. -/
def pepaMajorDailyFine : Nat := 100000

/-- s. 17(2) (contravention of ss. 14, 15 — including simultaneous s. 11/s. 15 contraventions per
the s. 17(1) proviso — rules, licences, orders): base fine ceiling. -/
def pepaMinorBaseFine : Nat := 100000

/-- s. 17(2): additional fine ceiling per day of continuing contravention. -/
def pepaMinorDailyFine : Nat := 1000

/-- Ceiling on the **base-plus-continuing fine component** under s. 17(1). Note three statutory
overlays:
1. **s. 17(1) proviso (PDF p. 18):** a contravention of s. 11 that also contravenes s. 15 (motor
   vehicles) is punishable under s. 17(2) only (`pepaMinorFineCap`), not s. 17(1).
2. **s. 17(4) (PDF p. 19):** where monetary benefits accrued to the offender from a s. 17(1)
   offence, the Environmental Tribunal may impose a **further additional fine commensurate with the
   monetary benefits** on top of the s. 17(1) base-plus-continuing fines.
3. **s. 17(7) (PDF p. 19):** payment of an administrative penalty bars charging the person with an
   offence under the Act for that contravention. -/
def pepaMajorFineCap (days : Nat) : Nat := continuingCap pepaMajorBaseFine pepaMajorDailyFine days

/-- Ceiling on the **base-plus-continuing fine component** under s. 17(2) (subject to the s. 17(7)
bar on criminal prosecution after payment of an administrative penalty). -/
def pepaMinorFineCap (days : Nat) : Nat := continuingCap pepaMinorBaseFine pepaMinorDailyFine days

theorem pepa_s17_base_ceilings :
    pepaMajorFineCap 0 = 1000000 ∧ pepaMinorFineCap 0 = 100000 := ⟨rfl, rfl⟩

/-- s. 17(1) is 10× s. 17(2) on the base fine and 100× on the daily fine; the s. 17(2) base
ceiling equals the s. 17(1) daily ceiling. -/
theorem pepa_s17_ratios :
    pepaMajorBaseFine = 10 * pepaMinorBaseFine ∧ pepaMajorDailyFine = 100 * pepaMinorDailyFine ∧
    pepaMinorBaseFine = pepaMajorDailyFine := by
  decide

/-- For every duration the s. 17(2) base-plus-continuing fine component is below that of s. 17(1). -/
theorem pepa_s17_minor_cap_le_major_cap (d : Nat) : pepaMinorFineCap d ≤ pepaMajorFineCap d :=
  Nat.add_le_add (by decide) (Nat.mul_le_mul_right d (by decide))

/-- Every further day of continuing contravention strictly raises both base-plus-continuing caps. -/
theorem pepa_s17_caps_strictly_increasing (d : Nat) :
    pepaMajorFineCap d < pepaMajorFineCap (d + 1) ∧ pepaMinorFineCap d < pepaMinorFineCap (d + 1) :=
  ⟨continuingCap_strict pepaMajorBaseFine (by decide) d,
   continuingCap_strict pepaMinorBaseFine (by decide) d⟩

/-- The daily component overtakes the base ceiling after 10 days under s. 17(1) but only after 100
days under s. 17(2); thirty days under s. 17(1) allow up to Rs. 4 million in base-plus-continuing
fines (before any s. 17(4) monetary-benefit fine). -/
theorem pepa_s17_continuing_examples :
    pepaMajorFineCap 10 = 2 * pepaMajorBaseFine ∧ pepaMinorFineCap 100 = 2 * pepaMinorBaseFine ∧
    pepaMajorFineCap 30 = 4000000 ∧ pepaMinorFineCap 30 = 130000 := by
  decide

def pepa17Sub5Text : StatutoryText :=
  { act := "Pakistan Environmental Protection Act, 1997"
    citation := "Section 17(5)(b)"
    pdfFile := pepaPdf
    pdfPage := 19
    verbatim := "(5) Where a person convicted under sub­section (1) or sub­section (2); and had been previously convicted for any contravention under this Act, the Environmental Tribunal or, as the case may be, Environmental Magistrate may, in addition to the punishment awarded thereunder | (b) sentence him to imprisonment for a term which may extend up to two years" }

/-- Imprisonment ceiling (years) available under s. 17(5)(b) only against a previously convicted
person. (Historically, the proviso to s. 17(5)(d), PDF p. 19, further restricted imprisonment
during the first three years from commencement of the 1997 Act to persons previously convicted more
than once for a contravention of ss. 11, 13, 14 or 16 involving hazardous waste.) -/
def pepaRepeatOffenderMaxImprisonmentYears : Nat := 2

/-- Post-transitional s. 17(5)(b) imprisonment ceiling: unavailable on a first conviction and capped
at two years on a subsequent conviction (subject historically to the first-three-years
hazardous-waste proviso in s. 17(5)(d), PDF p. 19). -/
def pepaMaxImprisonmentYears (previouslyConvicted : Bool) : Nat :=
  match previouslyConvicted with
  | true => pepaRepeatOffenderMaxImprisonmentYears
  | false => 0

theorem pepa_s17_5_imprisonment_only_for_repeat_offenders :
    pepaMaxImprisonmentYears false = 0 ∧ pepaMaxImprisonmentYears true = 2 := ⟨rfl, rfl⟩

/-! ### 3.4 Sections 20–21 — Environmental Tribunal -/

def pepa20Text : StatutoryText :=
  { act := "Pakistan Environmental Protection Act, 1997"
    citation := "Section 20(2)-(4)"
    pdfFile := pepaPdf
    pdfPage := 20
    verbatim := "(2) An Environmental Tribunal shall consist of a Chairperson who is, or has been, or is qualified for appointment as, a Judge of the High Court to be appointed after consultation with the Chief Justice of the High Court and two members to be appointed by the Federal Government of which at least one shall be a technical member with suitable professional qualifications and experience in the environmental field as may be prescribed. (3) For every sitting of the Environmental Tribunal, the presence of the Chairperson and not less than one Member shall be necessary. (4) A decision of an Environmental Tribunal shall be expressed in terms of the opinion of the majority of its members, including the Chairperson, or if the case has been decided by the Chairperson and only one of the members and there is a difference of opinion between them, the decision of the Environmental Tribunal shall be expressed in terms of the opinion of the Chairperson." }

/-- An Environmental Tribunal: a Chairperson and two members (s. 20(2)). -/
def envTribunalSize : Nat := 1 + 2

/-- At least one of the two members must be a technical member (s. 20(2)). -/
def envTribunalMinTechnicalMembers : Nat := 1

theorem pepa_s20_2_tribunal_size :
    envTribunalSize = 3 ∧ envTribunalMinTechnicalMembers = 1 := ⟨rfl, rfl⟩

/-- A sitting needs the Chairperson and not less than one Member (s. 20(3)). -/
def envTribunalSittingValid (chairpersonPresent : Bool) (membersPresent : Nat) : Bool :=
  chairpersonPresent && decide (1 ≤ membersPresent)

/-- The two members can never sit without the Chairperson. -/
theorem pepa_s20_3_no_sitting_without_chairperson (n : Nat) :
    envTribunalSittingValid false n = false := rfl

theorem pepa_s20_3_minimum_bench :
    envTribunalSittingValid true 1 = true ∧ envTribunalSittingValid true 0 = false := by
  decide

/-- Outcome under s. 20(4) from the Chairperson's opinion and the opinions of the members who
sat (`true` = for the proposition). Three opinions: the majority. Chairperson and one member: they
either agree or, on a difference, the Chairperson's opinion prevails. Otherwise no valid sitting. -/
def envTribunalDecision (chairperson : Bool) (members : List Bool) : Option Bool :=
  match members with
  | [_] => some chairperson
  | [m1, m2] => some ((chairperson && m1) || (chairperson && m2) || (m1 && m2))
  | _ => none

/-- On a two-person bench the decision is always the Chairperson's opinion. -/
theorem pepa_s20_4_two_person_bench_follows_chairperson (c m : Bool) :
    envTribunalDecision c [m] = some c := rfl

/-- On the full bench the decision is the opinion held by at least two of the three. -/
theorem pepa_s20_4_full_bench_is_majority (c m1 m2 : Bool) :
    envTribunalDecision c [m1, m2] = some (decide (2 ≤ c.toNat + m1.toNat + m2.toNat)) := by
  cases c <;> cases m1 <;> cases m2 <;> rfl

/-- On the full bench the two members can outvote the Chairperson. -/
theorem pepa_s20_4_members_can_outvote_chairperson (c : Bool) :
    envTribunalDecision c [!c, !c] = some (!c) := by
  cases c <;> rfl

/-- On the full bench the Chairperson's opinion decides exactly when the members are split. -/
theorem pepa_s20_4_split_members_follow_chairperson (c m : Bool) :
    envTribunalDecision c [m, !m] = some c := by
  cases c <;> cases m <;> rfl

/-- Without a member, or with more than two, there is no decision under s. 20. -/
theorem pepa_s20_no_decision_outside_bench (c : Bool) :
    envTribunalDecision c [] = none ∧ envTribunalDecision c [true, true, true] = none :=
  ⟨rfl, rfl⟩

def pepa21Sub2And3HeadText : StatutoryText :=
  { act := "Pakistan Environmental Protection Act, 1997"
    citation := "Section 21(2) and Section 21(3)(a)"
    pdfFile := pepaPdf
    pdfPage := 21
    verbatim := "(2) All contravention punishable under sub-section (1) of section 17 shall exclusively be triable by an Environmental Tribunal. (3) An Environmental Tribunal shall not take cognizance of any offence triable under sub-section (2) except on a complaint in writing by‑‑ (a) the Federal Agency or any Government Agency or local council ; and" }

def pepa21Sub3Text : StatutoryText :=
  { act := "Pakistan Environmental Protection Act, 1997"
    citation := "Section 21(3)(b)"
    pdfFile := pepaPdf
    pdfPage := 21
    verbatim := "(b) any aggrieved person, who has given notice of not less than thirty days to the Federal Agency or the Provincial Agency concerned of the alleged contravention and of his intention to make a complaint to the Environment Tribunal." }

/-- Minimum days of advance notice an aggrieved person must give to the concerned Agency before
complaining to the Environmental Tribunal (s. 21(3)(b)). -/
def pepaComplaintNoticeDays : Nat := 30

/-- Models **only the 30-day advance-notice duration** required by s. 21(3)(b) (PDF p. 21). Full
cognizance by an Environmental Tribunal under s. 21(2)–(3) additionally requires a **complaint in
writing** by an **aggrieved person** (or, under s. 21(3)(a), by the Federal Agency, a Government
Agency, or a local council) concerning a contravention punishable under **s. 17(1)** (exclusively
triable by the Tribunal under s. 21(2)). -/
def pepaPrivateComplaintCognizable (noticeDaysGiven : Nat) : Bool :=
  decide (pepaComplaintNoticeDays ≤ noticeDaysGiven)

/-- Boundary on the 30-day advance-notice duration of s. 21(3)(b) (assuming the remaining s. 21(2)–(3)
requirements of a written complaint by an aggrieved person on a s. 17(1) matter are met). -/
theorem pepa_s21_3_notice_boundary :
    pepaPrivateComplaintCognizable 29 = false ∧ pepaPrivateComplaintCognizable 30 = true := by
  decide

def pepa21Sub10Text : StatutoryText :=
  { act := "Pakistan Environmental Protection Act, 1997"
    citation := "Section 21(10)"
    pdfFile := pepaPdf
    pdfPage := 22
    verbatim := "(10) Where the Environmental Tribunal is satisfied that a complaint made to it under subsection (3) is false and vexatious to the knowledge of the complainant, it may, by an order, direct the complainant to pay to the person complained against such compensatory costs which may extend to one hundred thousand rupees." }

/-- Ceiling on compensatory costs for a false and vexatious complaint (s. 21(10)). -/
def pepaVexatiousComplaintCostsCap : Nat := 100000

/-- The costs ceiling equals the s. 17(2) base fine ceiling. -/
theorem pepa_s21_10_costs_cap :
    pepaVexatiousComplaintCostsCap = 100000 ∧ pepaVexatiousComplaintCostsCap = pepaMinorBaseFine :=
  ⟨rfl, rfl⟩

/-! ### 3.5 Sections 22, 23, 25 — thirty-day appeal clocks -/

def pepa22Sub1Text : StatutoryText :=
  { act := "Pakistan Environmental Protection Act, 1997"
    citation := "Section 22(1)"
    pdfFile := pepaPdf
    pdfPage := 22
    verbatim := "(1) Any person aggrieved by any order or direction of the Federal Agency or any Provincial Agency under any provision of this Act and rules or regulations made thereunder may prefer an appeal with the Environmental Tribunal within thirty days of the date of communication of the impugned order or direction to such person." }

def pepa23Text : StatutoryText :=
  { act := "Pakistan Environmental Protection Act, 1997"
    citation := "Section 23(1)-(2)"
    pdfFile := pepaPdf
    pdfPage := 22
    verbatim := "(1) Any person aggrieved by any final order or by any sentence of the Environmental Tribunal passed under this Act may, within thirty days of communication of such order or sentence, prefer an appeal to the High Court. (2) An appeal under sub-section (1) shall be heard by a Bench of not less than two Judges." }

def pepa25Text : StatutoryText :=
  { act := "Pakistan Environmental Protection Act, 1997"
    citation := "Section 25"
    pdfFile := pepaPdf
    pdfPage := 23
    verbatim := "25. Appeals from orders of Environmental Magistrates.—Any person convicted of any contravention of this Act or the rules or regulations by an Environmental Magistrate may, within thirty days from the date of his conviction, appeal to the Court of Sessions, whose decision thereon shall be final." }

/-- Days to appeal an Agency order to the Environmental Tribunal, from communication (s. 22(1)). -/
def pepaTribunalAppealDays : Nat := 30

/-- Days to appeal any **final** order or sentence of the Environmental Tribunal to the High Court,
from communication (s. 23(1), PDF p. 22 — interlocutory orders are not appealable under s. 23(1)). -/
def pepaHighCourtAppealDays : Nat := 30

/-- Minimum number of Judges on the High Court Bench hearing the appeal (s. 23(2)). -/
def pepaHighCourtMinBench : Nat := 2

/-- Days to appeal an Environmental Magistrate's conviction to the Court of Sessions (s. 25). -/
def pepaSessionsAppealDays : Nat := 30

def pepaAppealTimely (limitDays dayFiled : Nat) : Bool := decide (dayFiled ≤ limitDays)

/-- All three PEPA appeal clocks are thirty days. -/
theorem pepa_appeal_clocks_uniform :
    pepaTribunalAppealDays = 30 ∧ pepaHighCourtAppealDays = 30 ∧ pepaSessionsAppealDays = 30 ∧
    pepaHighCourtMinBench = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem pepa_s22_s23_boundary :
    pepaAppealTimely pepaTribunalAppealDays 30 = true ∧
    pepaAppealTimely pepaTribunalAppealDays 31 = false ∧
    pepaAppealTimely pepaHighCourtAppealDays 30 = true ∧
    pepaAppealTimely pepaHighCourtAppealDays 31 = false := by
  decide

/-- Two successive timely appeals (Agency → Tribunal → High Court) consume at most sixty days of
limitation in total, excluding the time the Tribunal takes to decide. -/
theorem pepa_two_tier_limitation_budget (d1 d2 : Nat)
    (h1 : pepaAppealTimely pepaTribunalAppealDays d1 = true)
    (h2 : pepaAppealTimely pepaHighCourtAppealDays d2 = true) : d1 + d2 ≤ 60 :=
  Nat.add_le_add (of_decide_eq_true h1) (of_decide_eq_true h2)

/-! ## 4. Drug Regulatory Authority of Pakistan Act, 2012 -/

/-- One lakh rupees. -/
def lakh : Nat := 100000

/-! ### 4.1 Sections 5 and 14 — Chief Executive Officer -/

def drap5Sub1Text : StatutoryText :=
  { act := "Drug Regulatory Authority of Pakistan Act, 2012"
    citation := "Section 5(1)(a)-(b)"
    pdfFile := drapPdf
    pdfPage := 9
    verbatim := "(a) has a post graduate degree in Pharmacy or medicine with an age not less than 45 years or more than 56 years, with a minimum of twenty years experience in management or pharmaceutical field or regulatory affairs, in public sector, or if no such person of aforesaid qualifications is available in the public sector, then a person possessing above qualifications and experience from the private sector; (b) the tenure of appointment of CEO shall be for a period of three years, extendable on the recommendation of the Board for one year only;" }

def drap14Sub2Text : StatutoryText :=
  { act := "Drug Regulatory Authority of Pakistan Act, 2012"
    citation := "Section 14(2)"
    pdfFile := drapPdf
    pdfPage := 15
    verbatim := "(2) The age of superannuation for each employee shall be sixty years." }

/-- Minimum age at appointment as CEO (s. 5(1)(a)). -/
def drapCeoMinAge : Nat := 45

/-- Maximum age at appointment as CEO (s. 5(1)(a)). -/
def drapCeoMaxAge : Nat := 56

/-- Minimum years of experience for the CEO (s. 5(1)(a)). -/
def drapCeoMinExperienceYears : Nat := 20

/-- Tenure of the CEO in years (s. 5(1)(b)). -/
def drapCeoTenureYears : Nat := 3

/-- The single permitted extension, in years (s. 5(1)(b): "for one year only"). -/
def drapCeoExtensionYears : Nat := 1

def drapCeoMaxTenureYears : Nat := drapCeoTenureYears + drapCeoExtensionYears

/-- Age of superannuation for each employee of the Authority (s. 14(2)). -/
def drapSuperannuationAge : Nat := 60

/-- "an age not less than 45 years or more than 56 years". -/
def drapCeoEligibleAge (age : Nat) : Bool :=
  decide (drapCeoMinAge ≤ age) && decide (age ≤ drapCeoMaxAge)

theorem drap_s5_1_age_boundaries :
    drapCeoEligibleAge 44 = false ∧ drapCeoEligibleAge 45 = true ∧
    drapCeoEligibleAge 56 = true ∧ drapCeoEligibleAge 57 = false := by
  decide

theorem drap_s5_1_max_tenure : drapCeoMaxTenureYears = 4 := rfl

/-- The oldest eligible appointee, serving the full extended tenure, leaves office exactly at the
s. 14(2) superannuation age: 56 + 3 + 1 = 60. -/
theorem drap_s5_latest_entry_meets_superannuation :
    drapCeoMaxAge + drapCeoMaxTenureYears = drapSuperannuationAge := rfl

/-- Every lawfully appointed CEO completes even the extended tenure by age sixty. -/
theorem drap_s5_ceo_tenure_ends_by_sixty (age : Nat) (h : drapCeoEligibleAge age = true) :
    age + drapCeoMaxTenureYears ≤ drapSuperannuationAge :=
  Nat.add_le_add_right (of_decide_eq_true (band_right h)) drapCeoMaxTenureYears

/-- The youngest eligible CEO must have begun the qualifying experience by age 25. -/
theorem drap_s5_experience_starts_by_25 : drapCeoMinAge - drapCeoMinExperienceYears = 25 := rfl

def drap5Sub6Text : StatutoryText :=
  { act := "Drug Regulatory Authority of Pakistan Act, 2012"
    citation := "Section 5(6)"
    pdfFile := drapPdf
    pdfPage := 10
    verbatim := "(6) In case of occurrence of vacancy of CEO the Federal Government is authorised to appoint any person having prescribed qualification as CEO for a period of three months or till the appointment of CEO, whichever is earlier." }

/-- Maximum months of a stop-gap CEO appointment on a vacancy (s. 5(6)). -/
def drapActingCeoMaxMonths : Nat := 3

theorem drap_s5_6_acting_ceo : drapActingCeoMaxMonths = 3 := rfl

/-! ### 4.2 Sections 9–10 — Policy Board -/

def drap9Sub1Text : StatutoryText :=
  { act := "Drug Regulatory Authority of Pakistan Act, 2012"
    citation := "Section 9(1)"
    pdfFile := drapPdf
    pdfPage := 13
    verbatim := "(1) The general direction, administration and monitoring of the Authority shall vest in the Policy Board which shall consist of fifteen members, namely:⸻ (a) Secretary of the concerned Division (Federal Secretary BS- 22) Chairperson (b) CEO Member (c) Representative of Ministry of Law and Justice not below BPS-20 Member (d) Secretary of the concerned Department, Government of the Balochistan Member (e) Secretary of the concerned Department, Government of the Sindh Member (f) Secretary of the concerned Department, Government of the Khyber Pakhtunkhwa Member (g) Secretary of the concerned Department, Government of the Punjab Member (h) Secretary of the concerned Department, Government of the Gilgit-Baltistan Member (i) Representative from Federally Administered Tribal Area Member (j) Six experts from the public and private sector with equal representation from each Province, these members shall be from different specialties as defined in sub-section (3) below. Member" }

/-- The classes of Policy Board member enumerated in s. 9(1)(a)–(j). -/
inductive DrapBoardClass
  | chairperson          -- (a) Secretary of the concerned Division
  | ceo                  -- (b)
  | lawAndJusticeRep     -- (c)
  | healthSecretary      -- (d)–(h) Balochistan, Sindh, Khyber Pakhtunkhwa, Punjab, Gilgit-Baltistan
  | fataRep              -- (i)
  | expert               -- (j)
  deriving Repr, DecidableEq

def drapBoardClasses : List DrapBoardClass :=
  [.chairperson, .ceo, .lawAndJusticeRep, .healthSecretary, .fataRep, .expert]

/-- Seats per class, as enumerated. -/
def drapBoardSeats : DrapBoardClass → Nat
  | .chairperson => 1
  | .ceo => 1
  | .lawAndJusticeRep => 1
  | .healthSecretary => 5
  | .fataRep => 1
  | .expert => 6

/-- Total of the enumerated seats. -/
def drapBoardEnumeratedSize : Nat := (drapBoardClasses.map drapBoardSeats).foldl (· + ·) 0

/-- The size the opening words state: "fifteen members". -/
def drapBoardStatedSize : Nat := 15

/-- The enumeration (a)–(j) adds up to exactly the stated fifteen. -/
theorem drap_s9_1_enumeration_matches_stated_size :
    drapBoardEnumeratedSize = drapBoardStatedSize := rfl

/-- Nine ex-officio members and six experts. -/
theorem drap_s9_1_ex_officio_and_experts :
    drapBoardEnumeratedSize - drapBoardSeats .expert = 9 ∧ drapBoardSeats .expert = 6 :=
  ⟨rfl, rfl⟩

/-- The six experts match the six territorial seats of clauses (d)–(i) one for one. -/
theorem drap_s9_1_experts_match_territorial_seats :
    drapBoardSeats .expert = drapBoardSeats .healthSecretary + drapBoardSeats .fataRep := rfl

/-- Clause (j) asks for "equal representation from each Province" among six experts, but six is
not a multiple of four (clauses (d)–(g) name four Provinces): no whole number `k` of experts per
Province gives `4 * k = 6`. -/
theorem drap_s9_1_six_experts_not_equally_divisible_among_four_provinces (k : Nat) :
    4 * k ≠ drapBoardSeats .expert := by
  intro h
  by_cases h1 : k ≤ 1
  · have h2 : 4 * k ≤ 4 * 1 := Nat.mul_le_mul_left 4 h1
    rw [h] at h2
    exact absurd h2 (by decide)
  · have h3 : 2 ≤ k := Nat.lt_of_not_ge h1
    have h4 : 4 * 2 ≤ 4 * k := Nat.mul_le_mul_left 4 h3
    rw [h] at h4
    exact absurd h4 (by decide)

def drap9Sub3Text : StatutoryText :=
  { act := "Drug Regulatory Authority of Pakistan Act, 2012"
    citation := "Section 9(3)"
    pdfFile := drapPdf
    pdfPage := 13
    verbatim := "(3) The Federal Government shall, by notification in the official Gazette, appoint six expert members, with representation from the Provinces, under clause (j) of sub-section (1) preferably one from each province having specialty in the fields of drug manufacturing, quality control, drug regulation, public health, pharmacy services, health finance, health economics, health management, pharmacology, or biotechnology:" }

def drap9Sub3ProvisoText : StatutoryText :=
  { act := "Drug Regulatory Authority of Pakistan Act, 2012"
    citation := "Section 9(3), first proviso"
    pdfFile := drapPdf
    pdfPage := 14
    verbatim := "Provided that unless earlier removed by the Federal Government the term of the expert member shall be two years and shall be eligible for one more similar term only." }

/-- Term of an expert member in years (s. 9(3), first proviso). -/
def drapExpertTermYears : Nat := 2

/-- An expert member is "eligible for one more similar term only": two terms at most. -/
def drapExpertMaxTerms : Nat := 2

theorem drap_s9_3_expert_max_tenure : drapExpertTermYears * drapExpertMaxTerms = 4 := rfl

/-- An expert member's maximum tenure equals the CEO's maximum tenure (four years). -/
theorem drap_expert_and_ceo_max_tenure_coincide :
    drapExpertTermYears * drapExpertMaxTerms = drapCeoMaxTenureYears := rfl

def drap9Sub5Text : StatutoryText :=
  { act := "Drug Regulatory Authority of Pakistan Act, 2012"
    citation := "Section 9(5)"
    pdfFile := drapPdf
    pdfPage := 14
    verbatim := "(5) Notwithstanding the composition of the Board constituted by the Federal Government under sub-section (1), the Board may increase or decrease the number of its members and prescribe the qualifications and procedure for their appointment." }

def drap10Text : StatutoryText :=
  { act := "Drug Regulatory Authority of Pakistan Act, 2012"
    citation := "Section 10(2), (4), (6)"
    pdfFile := drapPdf
    pdfPage := 14
    verbatim := "(2) The meetings of the Board shall be held at twice a year or more as and when required. | (4) A simple majority of the total membership shall constitute the quorum for a meeting of the Board and in case of equality of votes, the Chairperson or the person presiding over the meeting shall have a casting vote. | (6) The Board meeting shall be called by giving an advance notice of at least seven days." }

/-- Quorum under s. 10(4): a simple majority of the total membership, i.e. more than half. The
total is a parameter because s. 9(5) lets the Board increase or decrease its own number. -/
def drapQuorate (totalMembership present : Nat) : Bool := decide (totalMembership < 2 * present)

/-- The quorum of the statutory fifteen-member Board. -/
def drapStatutoryQuorum : Nat := 8

/-- Minimum Board meetings a year (s. 10(2)). -/
def drapMinMeetingsPerYear : Nat := 2

/-- Minimum days of advance notice for a Board meeting (s. 10(6)). -/
def drapMeetingNoticeDays : Nat := 7

/-- Eight or more members present always form a quorum of the fifteen-member Board. -/
theorem drap_s10_4_eight_suffice (q : Nat) (h : drapStatutoryQuorum ≤ q) :
    drapQuorate drapBoardStatedSize q = true :=
  decide_eq_true (Nat.lt_of_lt_of_le (by decide : 15 < 2 * 8) (Nat.mul_le_mul_left 2 h))

/-- Fewer than eight never do: eight is exactly the quorum. -/
theorem drap_s10_4_eight_necessary (q : Nat) (h : drapQuorate drapBoardStatedSize q = true) :
    drapStatutoryQuorum ≤ q := by
  have hq : 15 < 2 * q := of_decide_eq_true h
  by_cases h8 : 8 ≤ q
  · exact h8
  · have h7 : q ≤ 7 := Nat.le_of_lt_succ (Nat.lt_of_not_ge h8)
    have h14 : 2 * q ≤ 2 * 7 := Nat.mul_le_mul_left 2 h7
    exact absurd (Nat.lt_of_lt_of_le hq h14) (by decide)

/-- The nine ex-officio members can form a quorum on their own; the six experts cannot. -/
theorem drap_s10_4_ex_officio_quorate_experts_not :
    drapQuorate drapBoardStatedSize 9 = true ∧
    drapQuorate drapBoardStatedSize (drapBoardSeats .expert) = false := by
  decide

/-- An even-sized Board (s. 9(5)) needs strictly more than half: 8 of 16 is not a quorum. -/
theorem drap_s10_4_exact_half_is_not_quorum :
    drapQuorate 16 8 = false ∧ drapQuorate 16 9 = true ∧ drapQuorate 14 8 = true := by
  decide

/-- At the bare quorum of eight (assuming all eight present members cast binary votes without
abstention), a 4–4 tie is possible and is settled by the casting vote. -/
theorem drap_s10_4_tie_at_bare_quorum (c : Bool) : carriedWithCastingVote 4 4 c = c :=
  tie_follows_casting_vote 4 c

theorem drap_s10_meeting_rules : drapMinMeetingsPerYear = 2 ∧ drapMeetingNoticeDays = 7 :=
  ⟨rfl, rfl⟩

/-! ### 4.3 Sections 25, 26, 30 — reporting, information penalty, appeals -/

def drap25Sub1Text : StatutoryText :=
  { act := "Drug Regulatory Authority of Pakistan Act, 2012"
    citation := "Section 25(1)"
    pdfFile := drapPdf
    pdfPage := 18
    verbatim := "(1) Within three months of the conclusion of each financial year, the Authority shall submit an annual report to the Federal Government" }

def drap26Text : StatutoryText :=
  { act := "Drug Regulatory Authority of Pakistan Act, 2012"
    citation := "Section 26"
    pdfFile := drapPdf
    pdfPage := 18
    verbatim := "26. Power to call for information.___The Authority may call for any person, involved directly or indirectly, and reasonably believed to having such information in his control or possession which is required for carrying out the purposes of this Act. The person so called upon to provide such information shall do so within the period prescribed by the Authority and in case of failure to do so he shall be punished by imposition of such penalty which may not exceed one hundred thousand rupees." }

/-- Months after the financial year within which the annual report is due (s. 25(1)). -/
def drapAnnualReportMonths : Nat := 3

/-- Ceiling on the penalty for failing to furnish information (s. 26). -/
def drapInformationPenaltyCap : Nat := 100000

theorem drap_s25_s26 : drapAnnualReportMonths = 3 ∧ drapInformationPenaltyCap = lakh := ⟨rfl, rfl⟩

def drap30Sub3Text : StatutoryText :=
  { act := "Drug Regulatory Authority of Pakistan Act, 2012"
    citation := "Section 30(3)"
    pdfFile := drapPdf
    pdfPage := 19
    verbatim := "(3) Appeals against the decisions of the Authority shall be referred to the Board, which shall formulate an Appellate Board from among its members, who shall decide the case on merit." }

/-- Limitation period (days) for an appeal under s. 30(3): the Act prescribes none. -/
def drapAppealLimitDays : Option Nat := none

theorem drap_s30_3_no_statutory_appeal_clock : drapAppealLimitDays = none := rfl

/-! ### 4.4 Schedule-III — penalty bands -/

def drapSchedule3FirstText : StatutoryText :=
  { act := "Drug Regulatory Authority of Pakistan Act, 2012"
    citation := "Schedule-III, clauses (1)-(3)"
    pdfFile := drapPdf
    pdfPage := 27
    verbatim := "(1) Whoever himself or by any other person on his behalf,— (a) exports, imports, manufactures for sale or sells any spurious therapeutic good or any therapeutic good which is not registered; (b) manufactures for sale any therapeutic good without a license; (c) imports without license any therapeutic good for the import of which a license is required; Shall be punishable with imprisonment for a term which shall not be less than three years or more than ten years and with fine which may extend to ten lakh rupees: Provided that the Drug Court may, for any special reasons to be recorded, award a sentence of imprisonment for a term of less than three years. (2) Whoever himself or by any other person on his behalf, — (a) imports, manufactures for sale or sells any counterfeit therapeutic good; or (b) gives to the purchaser a false warranty in respect of any therapeutic good sold by him that the therapeutic good does not in any way contravene the provisions of Schedule II and is not able to prove that, when he gave the warranty, he had good and sufficient reason to believe the same to be true; or (c) applies or permits to be applied to any therapeutic good sold, or stocked or exhibited for sale, by him, whether the container or a label or in any other manner, a warranty given in respect of any other therapeutic good; or (d) imports, manufactures for sales or sells any therapeutic good under a name other than the registered name; or (e) exports, imports, manufactures for sale or sells any therapeutic good with which any substance, which should not actually be its component, or has been mixed or packed it so as to reduce its quality or strength or for which any such substance has been substituted wholly or in part, shall be punishable with imprisonment for a term which may extend to seven years, or with fine which may extend to five lakh rupees or with both. (3) Obstruction of Inspector.⸻ Whoever obstructs an Inspector in the exercise of any power conferred upon him by or under this Act, or disobeys the lawful authority of any Inspector, shall be punishable with imprisonment for a term which may extend to one year, or with fine which may extend to one lakh rupees, or with both." }

def drapSchedule3SecondText : StatutoryText :=
  { act := "Drug Regulatory Authority of Pakistan Act, 2012"
    citation := "Schedule-III, clauses (4)-(7)"
    pdfFile := drapPdf
    pdfPage := 28
    verbatim := "(4) Contravention of rules.⸻ Subject to the provisions of clauses (1), (2) and (3), whoever himself or by any other person on his behalf contravenes any of the provisions of this Act or any rule shall be punishable with imprisonment for a term which may extend to five years, or with fine which may extend to one lakh rupees, or with both. (5) Penalty for subsequent offence.⸻ Whoever having been convicted of an offence under clause (1) of Schedule-III is convicted for a subsequent offence under that section shall be punishable with imprisonment for life or with imprisonment which shall not be less than five years and with fine which may extend to five hundred thousand rupees. (6) Penalty for violating the prohibitions. ⸻Whoever himself or by any other person on his behalf violates any prohibitions specified in Schedule-II shall be punished with imprisonment for a term up to five years and with fine up to five hundred thousand rupees. (7) Recovery for overcharging.⸻ Where any person has been convicted under the provisions of paragraph (3) of heading “A” of Schedule-II, he shall be liable to the punishment as below.____ (i) a fine equal to overcharged amount based on country-wide average sale of the respective drug in the last three financial years along-with 20% surcharge, if he is a manufacturer or importer; (ii) a fine of rupees 02 million to 10 million, if he is a distributor; (iii) a fine of rupees 0.1 million to 01 million, if he is a retailer;" }

/-- The four parallel offence classes of DRAP Schedule-III clauses (1)–(4) and Drugs Act
s. 27(1)–(4). -/
inductive DrugOffenceClass
  | spuriousUnregisteredOrUnlicensed   -- clause / sub-section (1)
  | counterfeitOrFalseWarranty         -- clause / sub-section (2)
  | obstructingInspector               -- clause / sub-section (3)
  | otherContravention                 -- clause / sub-section (4)
  deriving Repr, DecidableEq

/-- DRAP Schedule-III clauses (1)–(4). Note that clause (1)'s 3-year minimum is **presumptive**,
expressly subject to the proviso (PDF p. 27) allowing the Drug Court to award a sentence of less
than 3 years for special reasons to be recorded (`minReducibleForSpecialReasons = true`). -/
def drapPenalty : DrugOffenceClass → PenaltyBand
  | .spuriousUnregisteredOrUnlicensed =>
      { minYears := 3, maxYears := some 10, maxFineRupees := 10 * lakh, cumulative := true,
        minReducibleForSpecialReasons := true }
  | .counterfeitOrFalseWarranty =>
      { minYears := 0, maxYears := some 7, maxFineRupees := 5 * lakh, cumulative := false }
  | .obstructingInspector =>
      { minYears := 0, maxYears := some 1, maxFineRupees := 1 * lakh, cumulative := false }
  | .otherContravention =>
      { minYears := 0, maxYears := some 5, maxFineRupees := 1 * lakh, cumulative := false }

/-- Schedule-III clause (5): subsequent clause-(1) offence — imprisonment for life, or an
unqualified minimum of five years (no special-reasons reduction proviso, PDF p. 28), and fine up to
Rs. 500,000. -/
def drapSubsequentPenalty : PenaltyBand :=
  { minYears := 5, maxYears := none, maxFineRupees := 500000, cumulative := true,
    minReducibleForSpecialReasons := false }

/-- Schedule-III clause (6): violating a Schedule-II prohibition — up to five years and fine up
to Rs. 500,000. -/
def drapProhibitionPenalty : PenaltyBand :=
  { minYears := 0, maxYears := some 5, maxFineRupees := 500000, cumulative := true }

theorem drap_schIII_fine_ceilings :
    (drapPenalty .spuriousUnregisteredOrUnlicensed).maxFineRupees = 1000000 ∧
    (drapPenalty .counterfeitOrFalseWarranty).maxFineRupees = 500000 ∧
    (drapPenalty .obstructingInspector).maxFineRupees = 100000 ∧
    (drapPenalty .otherContravention).maxFineRupees = 100000 ∧
    drapSubsequentPenalty.maxFineRupees = 500000 ∧ drapProhibitionPenalty.maxFineRupees = 500000 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem drap_schIII_imprisonment_terms :
    (drapPenalty .spuriousUnregisteredOrUnlicensed).minYears = 3 ∧
    (drapPenalty .spuriousUnregisteredOrUnlicensed).minReducibleForSpecialReasons = true ∧
    (drapPenalty .spuriousUnregisteredOrUnlicensed).maxYears = some 10 ∧
    (drapPenalty .counterfeitOrFalseWarranty).maxYears = some 7 ∧
    (drapPenalty .obstructingInspector).maxYears = some 1 ∧
    (drapPenalty .otherContravention).maxYears = some 5 ∧
    drapSubsequentPenalty.minYears = 5 ∧
    drapSubsequentPenalty.minReducibleForSpecialReasons = false ∧
    drapSubsequentPenalty.maxYears = none ∧
    drapProhibitionPenalty.maxYears = some 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Drafting anomaly on the face of Schedule-III: the fine ceiling for a **subsequent** clause-(1)
offence ("five hundred thousand rupees") is exactly half the ceiling for the **first** offence
("ten lakh rupees"), although the minimum term rises from a presumptive three years (reducible for
recorded special reasons) to an unqualified five years. -/
theorem drap_schIII_subsequent_fine_ceiling_is_half_first_offence :
    2 * drapSubsequentPenalty.maxFineRupees
      = (drapPenalty .spuriousUnregisteredOrUnlicensed).maxFineRupees ∧
    drapSubsequentPenalty.maxFineRupees
      < (drapPenalty .spuriousUnregisteredOrUnlicensed).maxFineRupees ∧
    (drapPenalty .spuriousUnregisteredOrUnlicensed).minYears < drapSubsequentPenalty.minYears := by
  decide

/-- Clause (7): overcharging distributor — "rupees 02 million to 10 million". -/
def drapDistributorOverchargeFine : FineBand := { minRupees := 2000000, maxRupees := 10000000 }

/-- Clause (7): overcharging retailer — "rupees 0.1 million to 01 million". -/
def drapRetailerOverchargeFine : FineBand := { minRupees := 100000, maxRupees := 1000000 }

/-- Clause (7): surcharge on the overcharged amount for a manufacturer or importer, per cent. -/
def drapOverchargeSurchargePercent : Nat := 20

/-- Exact Schedule-III clause (7)(i) fine scaled by 100 (i.e., in **paisa** when `overcharged` is
in whole rupees): `overcharged * (100 + 20) = overcharged * 120`, with **zero flooring error**.
Per Schedule-III(7)(i) (PDF p. 28), `overcharged` is the `"overcharged amount based on country-wide
average sale of the respective drug in the last three financial years"`. -/
def drapManufacturerOverchargeFineX100 (overcharged : Nat) : Nat :=
  overcharged * (100 + drapOverchargeSurchargePercent)

/-- Whole-rupee **floor** of the Schedule-III clause (7)(i) fine (`overcharged + 20%` truncated down
to whole rupees; exact whenever `overcharged` is a multiple of 5, otherwise truncates fractional
rupees — use `drapManufacturerOverchargeFineX100` for exact paisa-level arithmetic). Per
Schedule-III(7)(i) (PDF p. 28), `overcharged` is based on country-wide average sale of the
respective drug in the last three financial years. -/
def drapManufacturerOverchargeFine (overcharged : Nat) : Nat :=
  overcharged + overcharged * drapOverchargeSurchargePercent / 100

theorem drap_schIII_7_manufacturer_exact_x100 (overcharged : Nat) :
    drapManufacturerOverchargeFineX100 overcharged = overcharged * 120 := rfl

theorem drap_schIII_7_manufacturer_x100_mono {a b : Nat} (h : a ≤ b) :
    drapManufacturerOverchargeFineX100 a ≤ drapManufacturerOverchargeFineX100 b :=
  Nat.mul_le_mul_right 120 h

/-- Exact paisa-scaled examples (zero flooring error even for amounts not divisible by 5, e.g.
Rs. 1 → 120 paisa = Rs. 1.20; Rs. 3 → 360 paisa = Rs. 3.60) alongside whole-rupee examples. -/
theorem drap_schIII_7_manufacturer_examples :
    drapManufacturerOverchargeFineX100 1 = 120 ∧
    drapManufacturerOverchargeFineX100 3 = 360 ∧
    drapManufacturerOverchargeFineX100 1000000 = 120000000 ∧
    drapManufacturerOverchargeFine 1000000 = 1200000 ∧
    drapManufacturerOverchargeFine 50000000 = 60000000 ∧ drapManufacturerOverchargeFine 0 = 0 := by
  decide

/-- The distributor band is 20× the retailer floor and 10× the retailer ceiling. -/
theorem drap_schIII_7_band_multiples :
    drapDistributorOverchargeFine.minRupees = 20 * drapRetailerOverchargeFine.minRupees ∧
    drapDistributorOverchargeFine.maxRupees = 10 * drapRetailerOverchargeFine.maxRupees := by
  decide

/-- The bands do not overlap: every lawful distributor fine strictly exceeds every lawful
retailer fine. -/
theorem drap_schIII_7_distributor_fine_exceeds_retailer (d r : Nat)
    (hd : drapDistributorOverchargeFine.admits d = true)
    (hr : drapRetailerOverchargeFine.admits r = true) : r < d :=
  Nat.lt_of_lt_of_le
    (Nat.lt_of_le_of_lt (of_decide_eq_true (band_right hr)) (by decide : 1000000 < 2000000))
    (of_decide_eq_true (band_left hd))

/-! ### 4.5 Schedule-V — inspectors: evidence hold and samples -/

def drapSchedule5HoldText : StatutoryText :=
  { act := "Drug Regulatory Authority of Pakistan Act, 2012"
    citation := "Schedule-V, Powers of Inspectors, clause (1)(i)"
    pdfFile := drapPdf
    pdfPage := 30
    verbatim := "(i) forbid for a reasonable period, not exceeding four weeks or such further period, which shall not be more than three months" }

def drapSchedule5AuthProvisoText : StatutoryText :=
  { act := "Drug Regulatory Authority of Pakistan Act, 2012"
    citation := "Schedule-V, Powers of Inspectors, clause (1), first proviso"
    pdfFile := drapPdf
    pdfPage := 30
    verbatim := "Provided that the powers under Paragraph (f) to (j) shall be exercisable only by an Inspector specifically authorized in this behalf, by an order in writing, by the Government appointing him, subject to such conditions as may be specified in such order:" }

def drapSchedule5SampleText : StatutoryText :=
  { act := "Drug Regulatory Authority of Pakistan Act, 2012"
    citation := "Schedule-V, Procedure for Inspectors, clauses (2)-(3)"
    pdfFile := drapPdf
    pdfPage := 31
    verbatim := "(2) Where an Inspector takes a sample of a therapeutic good for the purpose of test or analysis, he shall intimate such purpose in writing in the prescribed form to the person from whom he takes it and, in the presence of such person unless he willfully absents himself, shall divided the sample into four portions and effectively seal and suitable mark the same and permit such persons to add his own seal, if any, and mark to all or any of the portions so sealed and marked: Provided that, where the sample is taken from premises whereon the drug is being manufactured, it shall be necessary to divide the sample into three portions only: | (3) The Inspector shall return one portion of a sample so divided or one container, as the case may be, to the person from whom he takes it, and shall retain the remainder and dispose of the same within seven days as follows" }

def drapSchedule5SampleExceptionsText : StatutoryText :=
  { act := "Drug Regulatory Authority of Pakistan Act, 2012"
    citation := "Schedule-V, Procedure for Inspectors, clause (2) provisos and clause (4)"
    pdfFile := drapPdf
    pdfPage := 31
    verbatim := "Provided further that, where the therapeutic good is made up in containers of small volume, instead of dividing a sample as aforesaid, the Inspector may, and if the therapeutic good be such that it is likely to deteriorate or be otherwise damaged by exposure shall, take three or four, as the case may be, of the said containers after suitably marking the same and, where necessary, sealing them: Provided also that if the contents of one container are insufficient for the laboratory test and analysis, the Inspector may increase the number of the containers in order to make the sample sufficient for this purpose. | (4) Where an Inspector seizes any therapeutic good containing any filthy or putrid substance, vermin, worm, rodent, insect or any foreign matter which is visible to the naked eye, and the sample is such that it cannot or need not be divided, he shall effectively seal and suitably mark the same and permit the person from whom he seizes the therapeutic good to add his own seal, if any, and mark to it and shall produce the same before the Drug Court, or the Provincial Quality Control Board, or the Licensing Board or the Registration Board, as the case may be, before which proceedings are instituted or action is initiated in respect of the drug." }

/-- Weeks a **specifically authorised** Inspector may forbid removal/disposal of evidence on his
own authority (Schedule-V, Powers of Inspectors, clause (1)(i)). By the first proviso to clause (1)
(PDF p. 30), powers under Paragraphs (f)–(j) — including the clause (1)(i) evidence hold — are
exercisable **only by an Inspector specifically authorized in writing** by the appointing
Government, subject to specified conditions. -/
def drapEvidenceHoldWeeks : Nat := 4

/-- Ceiling in months on the further evidence-hold period by a specifically authorised Inspector
with approval of the Provincial Quality Control Board, Licensing Board, or Registration Board
(Schedule-V, Powers of Inspectors, clause (1)(i) & first proviso, PDF p. 30). -/
def drapEvidenceHoldFurtherMonths : Nat := 3

/-- Ordinary portion count into which a divisible sample of a therapeutic good is divided
(Schedule-V, Procedure for Inspectors, clause (2)): 4 portions, or 3 at manufacturing premises.
Subject to statutory exceptions on PDF p. 31:
- **Small-volume containers / exposure-sensitive goods** (clause (2), second & third provisos):
  the Inspector takes 3 or 4 containers instead of dividing, and may increase container count if
  one container is insufficient for laboratory test and analysis;
- **Visibly contaminated goods** (clause (4)): filthy/putrid matter, vermin, insects or foreign
  matter visible to the naked eye that cannot or need not be divided are sealed undivided and
  produced before the Drug Court or relevant Board. -/
def drapSamplePortions (takenAtManufacturingPremises : Bool) : Nat :=
  match takenAtManufacturingPremises with
  | true => 3
  | false => 4

/-- Days within which the Inspector must dispose of the retained portions. -/
def drapSampleDisposalDays : Nat := 7

theorem drap_schV_inspector_rules :
    drapEvidenceHoldWeeks = 4 ∧ drapEvidenceHoldFurtherMonths = 3 ∧
    drapSamplePortions false = 4 ∧ drapSamplePortions true = 3 ∧ drapSampleDisposalDays = 7 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 5. Drugs Act, 1976 -/

/-! ### 5.1 Section 9(8) — Appellate Board -/

def drugs9Sub8Text : StatutoryText :=
  { act := "Drugs Act, 1976"
    citation := "Section 9(8)"
    pdfFile := drugsPdf
    pdfPage := 12
    verbatim := "(8) The Appellate Board shall meet at least every month and shall decide any appeal preferred to it within sixty days of receipt of appeal unless the Board is prevented from doing so for sufficient cause to be recorded." }

/-- Implied minimum annual meeting count from s. 9(8)'s **per-month** mandate (`"shall meet at
least every month"`, PDF p. 12 — stricter than any arbitrary 12 meetings in a year). -/
def drugsAppellateBoardMeetingsPerYear : Nat := 12

/-- Nominal days from receipt within which the Appellate Board is to decide an appeal under s. 9(8)
(PDF p. 12: expressly qualified by `"unless the Board is prevented from doing so for sufficient
cause to be recorded"`). -/
def drugsAppellateBoardDecisionDays : Nat := 60

theorem drugs_s9_8_appellate_board :
    drugsAppellateBoardMeetingsPerYear = 12 ∧ drugsAppellateBoardDecisionDays = 60 := ⟨rfl, rfl⟩

/-! ### 5.2 Sections 18–19 — evidence hold and division of samples -/

def drugs18Text : StatutoryText :=
  { act := "Drugs Act, 1976"
    citation := "Section 18(1)(i)"
    pdfFile := drugsPdf
    pdfPage := 15
    verbatim := "(i) forbid for a reasonable period, not exceeding two weeks or such further period, which shall not be more than three months" }

def drugs18ProvisoText : StatutoryText :=
  { act := "Drugs Act, 1976"
    citation := "Section 18(1), proviso"
    pdfFile := drugsPdf
    pdfPage := 16
    verbatim := "Provided that the powers under clauses (f) to (j) shall be exercisable only by an Inspector specifically authorised in this behalf, by an order in writing, by the Government appointing him, subject to such conditions as may be specified in such order" }

/-- Weeks a **specifically authorised** Inspector may forbid removal/disposal of evidence on his
own authority (s. 18(1)(i)). By the proviso to s. 18(1) (PDF p. 16), powers under clauses (f)–(j)
— including the clause (i) evidence hold — are exercisable **only by an Inspector specifically
authorised in writing** by the appointing Government, subject to specified conditions. -/
def drugsEvidenceHoldWeeks : Nat := 2

/-- Ceiling in months on the further evidence-hold period by a specifically authorised Inspector
with approval of the Provincial Quality Control Board, Central Licensing Board, Registration Board,
or licensing authority (s. 18(1)(i) & proviso, PDF pp. 15–16). -/
def drugsEvidenceHoldFurtherMonths : Nat := 3

theorem drugs_s18_evidence_hold :
    drugsEvidenceHoldWeeks = 2 ∧ drugsEvidenceHoldFurtherMonths = 3 := ⟨rfl, rfl⟩

def drugs19Sub2Text : StatutoryText :=
  { act := "Drugs Act, 1976"
    citation := "Section 19(2)"
    pdfFile := drugsPdf
    pdfPage := 16
    verbatim := "(2) Where an Inspector takes a sample of a drug for the purpose of test or analysis, he shall intimate such purpose in writing in the prescribed form to the person from whom he takes it and, in the presence of such person unless he wilfully absents himself, shall divide the sample into five portions and effectively seal and suitably mark the same and permit such person to add his own seal, if any, and mark to all or any of the portions so sealed and marked: Provided that, where the sample is taken from premises whereon the drug is being manufactured, it shall be necessary to divide the sample into three portions only:" }

def drugs19Sub2ProvisosText : StatutoryText :=
  { act := "Drugs Act, 1976"
    citation := "Section 19(2), second and third provisos"
    pdfFile := drugsPdf
    pdfPage := 16
    verbatim := "Provided further that, where the drug is made up in containers of small volume, instead of dividing a sample as aforesaid, the Inspector may, and if the drug be such that it is likely to deteriorate or be otherwise damaged by exposure shall, take three or four, as the case may be, of the said containers after suitably marking the same and, where necessary, sealing them: Provided further that if the contents of one container are insufficient for the laboratory test and analysis, the Inspector may increase the number of the containers in order to make the sample sufficient for this purpose." }

def drugs19Sub3Text : StatutoryText :=
  { act := "Drugs Act, 1976"
    citation := "Section 19(3)(i)-(iii)"
    pdfFile := drugsPdf
    pdfPage := 16
    verbatim := "(3) The Inspector shall restore one portion of a sample so divided or one container, as the case may be, to the person from whom he takes it, and shall retain the remainder and dispose of the same within seven days as follows :- (i) one portion or sample he shall send to the Government Analyst concerned for test and analysis; (ii) the second he shall send to the Chairman Provincial Quality Control Board or the Central Licensing Board or the Registration Board, as the case may be; | (iii) the third, where taken, he shall send to the warrantor, if any, named under the proviso to sub-section (3) of section 32" }

def drugs19Sub3ivText : StatutoryText :=
  { act := "Drugs Act, 1976"
    citation := "Section 19(3)(iv)"
    pdfFile := drugsPdf
    pdfPage := 17
    verbatim := "(iv) the fourth, where taken, he shall send to the person purporting to be its manufacturer or importer, as the case may be" }

def drugs19Sub4Text : StatutoryText :=
  { act := "Drugs Act, 1976"
    citation := "Section 19(4)"
    pdfFile := drugsPdf
    pdfPage := 17
    verbatim := "(4) Where an Inspector seizes any drug containing any filthy or putrid substance, vermin, worm, rodent, insect or any foreign matter which is visible to the naked eye, and the sample is such that it cannot or need not be divided, he shall effectively seal and suitably mark the same and permit the person from whom he seizes the drug to add his own seal if any, and mark to it and shall produce the same before the Drug Court or the Central Licensing Board or the Registration Board, as the case may be, before which proceedings are instituted or action is initiated in respect of the drug." }

/-- Ordinary portion count into which a divisible sample of a drug is divided (s. 19(2)): five, or
three only when taken from the premises where the drug is being manufactured.
Subject to statutory exceptions:
- **Small-volume containers / exposure-sensitive drugs** (s. 19(2), second & third provisos,
  PDF p. 16): instead of dividing, the Inspector takes `"three or four, as the case may be"`
  containers (wording retained even after the 2002 amendment raised the general portion count to
  five) and may increase the number of containers if one is insufficient for lab test and analysis;
- **Visibly contaminated drugs** (s. 19(4), PDF p. 17): filthy/putrid substance, vermin, insects or
  foreign matter visible to the naked eye that cannot or need not be divided are sealed undivided
  and produced before the Drug Court or relevant Board. -/
def drugsSamplePortions (takenAtManufacturingPremises : Bool) : Nat :=
  match takenAtManufacturingPremises with
  | true => 3
  | false => 5

/-- Nominal statutory recipient slots under s. 19(3). Note that clause (iii) sends the third
retained portion to `"the warrantor, if any, named under the proviso to sub-section (3) of section
32"`, and clauses (iii)–(iv) both apply `"where taken"`. -/
inductive SampleRecipient
  | personSampled            -- one portion restored
  | governmentAnalyst        -- (i)
  | boardChairman            -- (ii)
  | warrantor                -- (iii) "the third, where taken ... warrantor, if any"
  | manufacturerOrImporter   -- (iv) "the fourth, where taken"
  deriving Repr, DecidableEq

/-- Nominal statutory recipient slots for an ordinary divisible sample under s. 19(3) (3 slots at
manufacturing premises; 5 nominal slots elsewhere, where the `warrantor` slot applies `"if any"` is
named under s. 32(3) proviso). -/
def drugsSampleRecipients (takenAtManufacturingPremises : Bool) : List SampleRecipient :=
  match takenAtManufacturingPremises with
  | true => [.personSampled, .governmentAnalyst, .boardChairman]
  | false =>
      [.personSampled, .governmentAnalyst, .boardChairman, .warrantor, .manufacturerOrImporter]

/-- Days within which the Inspector must dispose of the retained portions (s. 19(3)). -/
def drugsSampleDisposalDays : Nat := 7

theorem drugs_s19_2_portions : drugsSamplePortions false = 5 ∧ drugsSamplePortions true = 3 :=
  ⟨rfl, rfl⟩

/-- The ordinary portion count of s. 19(2) matches the **nominal statutory recipient slots** of
s. 19(3) (one restored plus four or two dispatched; actual dispatch under s. 19(3)(iii) occurs to a
warrantor `"if any"` is named under s. 32(3) proviso). -/
theorem drugs_s19_portions_match_recipients (atManufacturer : Bool) :
    (drugsSampleRecipients atManufacturer).length = drugsSamplePortions atManufacturer := by
  cases atManufacturer <;> rfl

theorem drugs_s19_3_disposal_days : drugsSampleDisposalDays = 7 := rfl

/-! ### 5.3 Section 22 — Government Analyst's report -/

def drugs22Sub2Text : StatutoryText :=
  { act := "Drugs Act, 1976"
    citation := "Section 22(2)"
    pdfFile := drugsPdf
    pdfPage := 18
    verbatim := "(2) The Government Analyst, as far as may be, shall submit the report referred to in sub-section (1) within sixty days of the receipt by him of the sample of the drug" }

def drugs22Sub4Text : StatutoryText :=
  { act := "Drugs Act, 1976"
    citation := "Section 22(4)"
    pdfFile := drugsPdf
    pdfPage := 18
    verbatim := "(4) Notwithstanding anything contained in any other law for the time being in force, any document purporting to be a report signed by a Government Analyst shall be admissible as evidence of the facts stated therein without formal proof and such evidence shall be conclusive unless the person from whom the sample was taken or the said warrantor has, within thirty days of the receipt of a copy of the report notified in writing to the Inspector or Provincial Quality Control Board or, as the case may be, the Central Licensing Board or the Registration Board or the Drug Court before which any proceedings in respect of the sample are pending that he intends to adduce evidence in controversion of the report." }

/-- Ordinary statutory target in days from receipt of the sample for the Government Analyst's
report; s. 22(2) (PDF p. 18) expressly qualifies this clock with `"as far as may be"`. -/
def drugsAnalystReportDays : Nat := 60

/-- Days from **receipt of a copy of the report** for the sampled person or warrantor to notify in
writing an intention to adduce evidence in controversion (s. 22(4), PDF p. 18). -/
def drugsControversionNoticeDays : Nat := 30

/-- Ordinary target day by which the report is due (`"as far as may be"`, s. 22(2)) when the
Government Analyst received the sample on `receiptDay`. -/
def drugsAnalystReportDue (receiptDay : Nat) : Nat := receiptDay + drugsAnalystReportDays

/-- Timing rule of s. 22(4) (PDF p. 18): given `noticeDay` measured in days **after receipt of a
copy of the report** (`none` = no valid written notice given), the report becomes conclusive unless
controversion notice is given within 30 days. Substantively, defeating conclusiveness requires
**written notification** by **the person from whom the sample was taken or the warrantor**, sent to
the Inspector, relevant Board, or Drug Court before which proceedings are pending, stating an
intention to adduce evidence in controversion of the report. -/
def drugsAnalystReportConclusive (noticeDay : Option Nat) : Bool :=
  match noticeDay with
  | none => true
  | some d => decide (drugsControversionNoticeDays < d)

/-- **Ordinary target** upper bound: a sample dispatched within the seven days of s. 19(3) and
received on the day of dispatch yields a report target no later than day 67 after sampling
(subject to postal/transit time before receipt and s. 22(2)'s `"as far as may be"` qualification). -/
theorem drugs_s19_s22_report_due_by_day_67 (receiptDay : Nat)
    (h : receiptDay ≤ drugsSampleDisposalDays) : drugsAnalystReportDue receiptDay ≤ 67 :=
  Nat.add_le_add_right h drugsAnalystReportDays

theorem drugs_s22_4_no_notice_report_conclusive : drugsAnalystReportConclusive none = true := rfl

theorem drugs_s22_4_timely_notice_reopens_report (d : Nat) (h : d ≤ drugsControversionNoticeDays) :
    drugsAnalystReportConclusive (some d) = false :=
  decide_eq_false (Nat.not_lt_of_ge h)

theorem drugs_s22_4_late_notice_ineffective (d : Nat) (h : drugsControversionNoticeDays < d) :
    drugsAnalystReportConclusive (some d) = true :=
  decide_eq_true h

theorem drugs_s22_4_boundary :
    drugsAnalystReportConclusive (some 30) = false ∧
    drugsAnalystReportConclusive (some 31) = true := by
  decide

/-! ### 5.4 Sections 27–28 — penalty bands -/

def drugs27FirstText : StatutoryText :=
  { act := "Drugs Act, 1976"
    citation := "Section 27(1)-(3)"
    pdfFile := drugsPdf
    pdfPage := 21
    verbatim := "27. Penalties.— (1) Whoever himself or by any other person on his behalf⎯ (a) exports, imports, manufactures for sale or sells any spurious drug or any drug which is not registered; (b) manufactures for sale any drug without a licence ; or (c) imports without licence any drug for the import of which a licence is required; shall be punishable with imprisonment for a term which shall not be less than three years or more than ten years and with fine which may extend to one lakh rupees: Provided that the Drug Court may, for any special reasons to be recorded, award a sentence of imprisonment for a term of less than three years. (2) Whoever himself or by any other person on his behalf⎯ (a) imports, manufactures for sale or sells any counterfeit drug ; or (b) gives to the purchaser a false warranty in respect of any drug sold by him that the drug does not in any way contravene the provisions of section 23 and is not able to prove that, when he gave the warranty, he had good and sufficient reason to believe the same to be true ; or (c) applies or permits to be applied to any drug sold, or stocked or exhibited for sale, by him, whether on the container or a label or in any other manner, a warranty given in respect of any other drug ; or (d) imports, manufactures for sale or sells any drug under a name other than the registered name ; or (e) exports, imports, manufactures for sale or sells any drug with which any substance, which should not actually be its component, has been mixed or packed so as to reduce its quality or strength or for which any such substance has been substituted wholly or in part; shall be punishable with imprisonment for a term which may extend to seven years, or with fine which may extend to one lakh rupees, or with both. (3) Whoever obstructs an Inspector in the exercise of any power conferred upon him by or under this Act, or disobeys the lawful authority of any Inspector, shall be punishable with imprisonment for a term which may extend to one year, or with fine which may extend to ten thousand rupees, or with both." }

def drugs27Sub4And28Text : StatutoryText :=
  { act := "Drugs Act, 1976"
    citation := "Section 27(4) and Section 28"
    pdfFile := drugsPdf
    pdfPage := 22
    verbatim := "(4) Subject to the provisions of sub-section (1), sub-section (2) and sub-section (3), whoever himself or by any other person on his behalf contravenes any of the provisions of this Act or any rule shall be punishable with imprisonment for a term which may extend to five years, or with fine which may extend to fifty thousand rupees, or with both. 28. Penalty for subsequent offence.— (1) Whoever having been convicted of an offence under sub-section (1) of section 27 is convicted for a subsequent offence under that sub-section shall be punishable with imprisonment for life or with imprisonment which shall not be less than five years and with fine which may extend to two lakh rupees. (2) Whoever having been convicted of an offence under sub-section (2) of section 27 is convicted for a subsequent offence under that sub-section shall be punishable with imprisonment for a term which shall not be less than two years or more than ten years, or with fine which may extend to two lakh rupees, or with both. (3) Whoever having been convicted of an offence under sub-section (4) of section 27 is convicted for a subsequent offence under that sub-section shall be punishable with imprisonment for a term which may extend to seven years, or with fine which may extend to one lakh rupees, or with both." }

/-- Drugs Act s. 27(1)–(4). Note that s. 27(1)'s 3-year minimum is **presumptive**, expressly
subject to the proviso (PDF p. 21) allowing the Drug Court to award a sentence of less than 3 years
for special reasons to be recorded (`minReducibleForSpecialReasons = true`). -/
def drugsPenalty : DrugOffenceClass → PenaltyBand
  | .spuriousUnregisteredOrUnlicensed =>
      { minYears := 3, maxYears := some 10, maxFineRupees := 1 * lakh, cumulative := true,
        minReducibleForSpecialReasons := true }
  | .counterfeitOrFalseWarranty =>
      { minYears := 0, maxYears := some 7, maxFineRupees := 1 * lakh, cumulative := false }
  | .obstructingInspector =>
      { minYears := 0, maxYears := some 1, maxFineRupees := 10000, cumulative := false }
  | .otherContravention =>
      { minYears := 0, maxYears := some 5, maxFineRupees := 50000, cumulative := false }

/-- Drugs Act s. 28(1)–(3): subsequent offences under s. 27(1), (2) and (4) (the s. 28(1) 5-year
and s. 28(2) 2-year minimums carry no special-reasons reduction proviso, PDF p. 22). Section 28 has
no subsequent-offence band for obstruction under s. 27(3). -/
def drugsSubsequentPenalty : DrugOffenceClass → Option PenaltyBand
  | .spuriousUnregisteredOrUnlicensed =>
      some { minYears := 5, maxYears := none, maxFineRupees := 2 * lakh, cumulative := true,
             minReducibleForSpecialReasons := false }
  | .counterfeitOrFalseWarranty =>
      some { minYears := 2, maxYears := some 10, maxFineRupees := 2 * lakh, cumulative := false,
             minReducibleForSpecialReasons := false }
  | .obstructingInspector => none
  | .otherContravention =>
      some { minYears := 0, maxYears := some 7, maxFineRupees := 1 * lakh, cumulative := false }

theorem drugs_s27_fine_ceilings :
    (drugsPenalty .spuriousUnregisteredOrUnlicensed).maxFineRupees = 100000 ∧
    (drugsPenalty .counterfeitOrFalseWarranty).maxFineRupees = 100000 ∧
    (drugsPenalty .obstructingInspector).maxFineRupees = 10000 ∧
    (drugsPenalty .otherContravention).maxFineRupees = 50000 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem drugs_s27_imprisonment_terms :
    (drugsPenalty .spuriousUnregisteredOrUnlicensed).minYears = 3 ∧
    (drugsPenalty .spuriousUnregisteredOrUnlicensed).minReducibleForSpecialReasons = true ∧
    (drugsPenalty .spuriousUnregisteredOrUnlicensed).maxYears = some 10 ∧
    (drugsPenalty .counterfeitOrFalseWarranty).maxYears = some 7 ∧
    (drugsPenalty .obstructingInspector).maxYears = some 1 ∧
    (drugsPenalty .otherContravention).maxYears = some 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Only the s. 27(1) band is cumulative ("and with fine") and carries a **presumptive 3-year
minimum subject to the special-reasons proviso** (PDF p. 21), which expressly permits the Drug
Court to award a term of less than 3 years for special reasons to be recorded. -/
theorem drugs_s27_only_first_class_has_presumptive_floor (c : DrugOffenceClass) :
    ((drugsPenalty c).cumulative = true ↔ c = .spuriousUnregisteredOrUnlicensed) ∧
    (0 < (drugsPenalty c).minYears ↔ c = .spuriousUnregisteredOrUnlicensed) ∧
    ((drugsPenalty c).minReducibleForSpecialReasons = true
      ↔ c = .spuriousUnregisteredOrUnlicensed) := by
  cases c <;> decide

/-- Wherever s. 28 provides a subsequent-offence band, its fine ceiling is exactly double the
first-offence ceiling of s. 27. -/
theorem drugs_s28_subsequent_fine_ceiling_doubles (c : DrugOffenceClass) (b : PenaltyBand)
    (h : drugsSubsequentPenalty c = some b) :
    b.maxFineRupees = 2 * (drugsPenalty c).maxFineRupees := by
  cases c <;> cases h <;> rfl

/-- Section 28 never lowers the statutory minimum term, raising s. 27(1)'s presumptive 3-year floor
to an unqualified 5-year floor and s. 27(2)'s lack of floor to an unqualified 2-year floor. -/
theorem drugs_s28_minimum_term_never_falls (c : DrugOffenceClass) (b : PenaltyBand)
    (h : drugsSubsequentPenalty c = some b) : (drugsPenalty c).minYears ≤ b.minYears := by
  cases c <;> cases h <;> decide

theorem drugs_s28_obstruction_has_no_subsequent_band :
    drugsSubsequentPenalty .obstructingInspector = none := rfl

/-! ### 5.5 Section 31 — Drug Courts -/

def drugs31Sub2Text : StatutoryText :=
  { act := "Drugs Act, 1976"
    citation := "Section 31(2)"
    pdfFile := drugsPdf
    pdfPage := 23
    verbatim := "(2) A Drug Court shall consist of a person who is, or has been, or is qualified for appointment as, a Judge of a High Court, who shall be the Chairman, and two members being persons who, in the opinion of the Federal Government, are experts in the medical or pharmaceutical fields : Provided that for deciding applications of bail the Chairman and any one member shall constitute full quorum of a Drug Court." }

/-- A Drug Court: a Chairman and two expert members (s. 31(2)). -/
def drugCourtSize : Nat := 1 + 2

/-- "Full quorum" for deciding bail applications: the Chairman and any one member. -/
def drugCourtBailQuorumSize : Nat := 1 + 1

def drugCourtBailQuorate (chairmanPresent : Bool) (membersPresent : Nat) : Bool :=
  chairmanPresent && decide (1 ≤ membersPresent)

theorem drugs_s31_2_court_size : drugCourtSize = 3 := rfl

theorem drugs_s31_2_bail_quorum :
    drugCourtBailQuorumSize = 2 ∧ drugCourtBailQuorate true 1 = true ∧
    drugCourtBailQuorate true 0 = false := by
  decide

/-- The two expert members can never decide bail without the Chairman. -/
theorem drugs_s31_2_no_bail_without_chairman (n : Nat) : drugCourtBailQuorate false n = false :=
  rfl

/-- The bail quorum is a strict majority of the Court and tolerates one absent member. -/
theorem drugs_s31_2_bail_quorum_is_majority :
    drugCourtSize < 2 * drugCourtBailQuorumSize ∧ drugCourtSize - drugCourtBailQuorumSize = 1 := by
  decide

def drugs31Sub7Text : StatutoryText :=
  { act := "Drugs Act, 1976"
    citation := "Section 31(7)"
    pdfFile := drugsPdf
    pdfPage := 24
    verbatim := "(7) A person sentenced by a Drug Court may prefer an appeal to a bench of the High Court consisting of not less than two Judges within thirty days of the judgment." }

def drugs31Sub8Text : StatutoryText :=
  { act := "Drugs Act, 1976"
    citation := "Section 31(8)"
    pdfFile := drugsPdf
    pdfPage := 24
    verbatim := "(8) The provisions of sections 5 and 12 of the Limitation Act, 1908 (IX of 1908), shall be applicable to an appeal referred to in sub-section (7)." }

/-- **Nominal statutory period** in days from the judgment to appeal a Drug Court sentence to the
High Court under s. 31(7). By s. 31(8) (PDF p. 24), sections 5 and 12 of the Limitation Act, 1908
expressly apply to this appeal (sufficient-cause condonation under s. 5, and exclusion of the day
of judgment and time requisite for obtaining copies under s. 12). -/
def drugsAppealDays : Nat := 30

/-- Minimum number of Judges on the High Court bench hearing the appeal (s. 31(7)). -/
def drugsAppealMinBench : Nat := 2

/-- Checks whether `dayFiled` lies within the **nominal** 30-day statutory period of s. 31(7),
before applying the Limitation Act, 1908 overlay expressly incorporated by s. 31(8) (PDF p. 24:
s. 5 condonation of delay for sufficient cause, and s. 12 exclusion of the day of judgment and
requisite copy time). -/
def drugsAppealTimely (dayFiled : Nat) : Bool := decide (dayFiled ≤ drugsAppealDays)

/-- Nominal 30-day appeal boundary and 2-Judge bench requirement of s. 31(7); by s. 31(8)
(PDF p. 24), Limitation Act, 1908 ss. 5 and 12 apply for sufficient-cause condonation and exclusion
of judgment day / requisite copy time. -/
theorem drugs_s31_7_appeal :
    drugsAppealDays = 30 ∧ drugsAppealMinBench = 2 ∧ drugsAppealTimely 30 = true ∧
    drugsAppealTimely 31 = false := by
  decide

/-! ## 6. Cross-statute comparisons -/

/-- DRAP Schedule-III reproduces the Drugs Act s. 27 **presumptive statutory imprisonment bands**
class by class — including the 3-year presumptive floor of clause (1) / s. 27(1) together with its
express special-reasons proviso (`minReducibleForSpecialReasons = true`, DRAP PDF p. 27; Drugs Act
PDF p. 21). -/
theorem drap_schIII_keeps_drugs_act_imprisonment_terms (c : DrugOffenceClass) :
    (drapPenalty c).minYears = (drugsPenalty c).minYears ∧
    (drapPenalty c).maxYears = (drugsPenalty c).maxYears ∧
    (drapPenalty c).cumulative = (drugsPenalty c).cumulative ∧
    (drapPenalty c).minReducibleForSpecialReasons
      = (drugsPenalty c).minReducibleForSpecialReasons := by
  cases c <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- …but multiplies the fine ceilings by 10, 5, 10 and 2 respectively. -/
theorem drap_schIII_fine_ceiling_multiples_of_drugs_act :
    (drapPenalty .spuriousUnregisteredOrUnlicensed).maxFineRupees
      = 10 * (drugsPenalty .spuriousUnregisteredOrUnlicensed).maxFineRupees ∧
    (drapPenalty .counterfeitOrFalseWarranty).maxFineRupees
      = 5 * (drugsPenalty .counterfeitOrFalseWarranty).maxFineRupees ∧
    (drapPenalty .obstructingInspector).maxFineRupees
      = 10 * (drugsPenalty .obstructingInspector).maxFineRupees ∧
    (drapPenalty .otherContravention).maxFineRupees
      = 2 * (drugsPenalty .otherContravention).maxFineRupees := by
  decide

/-- The 2012 fine ceiling is never below the 1976 ceiling. -/
theorem drap_schIII_fine_ceiling_never_below_drugs_act (c : DrugOffenceClass) :
    (drugsPenalty c).maxFineRupees ≤ (drapPenalty c).maxFineRupees := by
  cases c <;> decide

/-- For a subsequent spurious-drug offence the two statutes move in opposite directions: the
Drugs Act doubles its fine ceiling (1 → 2 lakh) while DRAP Schedule-III halves its own
(10 → 5 lakh); the unqualified minimum term is five years under both. -/
theorem subsequent_spurious_offence_contrast :
    drugsSubsequentPenalty .spuriousUnregisteredOrUnlicensed
      = some { minYears := 5, maxYears := none, maxFineRupees := 200000, cumulative := true,
               minReducibleForSpecialReasons := false } ∧
    drapSubsequentPenalty
      = { minYears := 5, maxYears := none, maxFineRupees := 500000, cumulative := true,
          minReducibleForSpecialReasons := false } :=
  ⟨rfl, rfl⟩

/-- Ordinary sample-handling and evidence-hold numbers differ between the two drug statutes: five
divisible portions under the Drugs Act against four under DRAP Schedule-V (three under both at
manufacturing premises, subject to small-volume and visibly-contaminated exceptions), a two-week
against a four-week evidence hold (both requiring written special authorization of the Inspector),
and the same seven-day disposal and three-month Board-approved further hold. -/
theorem drugs_act_vs_drap_inspector_rules :
    drugsSamplePortions false = drapSamplePortions false + 1 ∧
    drugsSamplePortions true = drapSamplePortions true ∧
    drapEvidenceHoldWeeks = 2 * drugsEvidenceHoldWeeks ∧
    drugsEvidenceHoldFurtherMonths = drapEvidenceHoldFurtherMonths ∧
    drugsSampleDisposalDays = drapSampleDisposalDays := by
  decide

/-- The three adjudicatory bodies are all benches of three with a judicially qualified chair. -/
theorem adjudicatory_bodies_have_three_members :
    tribunalSize = 3 ∧ envTribunalSize = 3 ∧ drugCourtSize = 3 := ⟨rfl, rfl, rfl⟩

/-- Every nominal appeal limitation period these statutes state in days is thirty days (the DRAP
Act states none for s. 30(3) appeals; Drugs Act s. 31(8) expressly overlays Limitation Act ss. 5
and 12, and PEPA s. 23(1) covers final orders/sentences). -/
theorem appeal_clocks_uniformly_thirty_days :
    ograAppealDays = 30 ∧ tribunalAppealDays = 30 ∧ nepraInspectionAppealDays = 30 ∧
    pepaTribunalAppealDays = 30 ∧ pepaHighCourtAppealDays = 30 ∧ pepaSessionsAppealDays = 30 ∧
    drugsAppealDays = 30 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The nominal time allowed to the appellate body to decide differs: 90 days (OGRA s. 12(1)),
60 days (NEPRA s. 38(3)), 60 days (Drugs Act s. 9(8), extendable for recorded sufficient cause),
three months (NEPRA Appellate Tribunal). -/
theorem appeal_decision_clocks :
    ograAppealDecisionDays = 90 ∧ nepraInspectionAppealDecisionDays = 60 ∧
    drugsAppellateBoardDecisionDays = 60 ∧ tribunalDecisionMonths = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Regulator quorums (counting eligible, non-conflicted members): 3 of 4 (OGRA), 3 of 5 (NEPRA),
8 of 15 (DRAP Policy Board) — each a strict majority of the full body. -/
theorem regulator_quorums_are_strict_majorities :
    ograAuthoritySize < 2 * ograQuorumSize ∧ nepraAuthoritySize < 2 * nepraQuorumSize ∧
    drapBoardStatedSize < 2 * drapStatutoryQuorum := by
  decide

/-- Both High Court appeals (PEPA s. 23(2), Drugs Act s. 31(7)) require a bench of at least two. -/
theorem high_court_appeal_benches : pepaHighCourtMinBench = 2 ∧ drugsAppealMinBench = 2 :=
  ⟨rfl, rfl⟩

/-- Experience thresholds: 20 years (OGRA Members, DRAP CEO), 15 (NEPRA Appellate Tribunal),
12 (NEPRA Authority). -/
theorem experience_thresholds :
    ograMinExperienceYears .chairman = 20 ∧ drapCeoMinExperienceYears = 20 ∧
    tribunalMinExperienceYears = 15 ∧ nepraMinExperienceYears = 12 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Age limits: OGRA Members retire at 65; NEPRA bars appointment at 60 (65 for the Tribunal
Chairman); DRAP employees superannuate at 60. -/
theorem age_limits :
    ograRetirementAge = 65 ∧ nepraAppointmentAgeBar = 60 ∧ tribunalAgeBar .chairman = 65 ∧
    drapSuperannuationAge = 60 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The daily continuing-contravention ceiling for a company under NEPRA s. 27B equals that under
PEPA s. 17(1): Rs. 100,000 a day. -/
theorem daily_continuing_fine_ceilings_coincide : nepraCompanyDailyFine = pepaMajorDailyFine := rfl

end Statutes.EnergyAndHealth
