import Statutes.Source

/-! # Elections Act, 2017 (Act XXXIII of 2017)
Formalization of exact numerical thresholds, tie-breaking rules, calendars, and
campaign-spending ceilings from the official Pakistan Code PDF (amended through Act XV of 2024):
1. Section 9(1) Explanation — Women voter turnout `< 10%` presumption for voiding a poll
2. Section 95(5), (7) — Mandatory recount thresholds (`min(5%, 8000/4000)` or `excluded ≥ margin`)
3. Section 97(1)–(2), (5)–(6) — Equality of votes (2-way split-term by lot vs. ≥3-way 60-day re-poll)
4. Section 107(2) — Senate election calendar minimum stage schedule
5. Section 132(3)–(4) — Election expense ceilings and voucher threshold

Every formalized rule sits beside its verbatim `StatutoryText`. All theorems are
kernel-checked with zero axioms. -/

namespace Statutes.Elections

private def electionsPdf : String :=
  "pdfs/administratorf21c97fb85cfdc593f840a4c008caa45-c44c93519aca.pdf"

/-! ## 1. Section 9(1) Explanation — 10% Women Voter Turnout Presumption -/

def sec9WomenTurnoutText : StatutoryText :=
  { act := "Elections Act, 2017 (XXXIII of 2017)"
    citation := "Section 9(1) Explanation"
    pdfFile := electionsPdf
    pdfPage := 18
    verbatim := "Explanation.— If the turnout of women voters is less than ten percent of the total votes polled in a constituency, the Commission may presume that the women voters have been restrained through an agreement from casting their votes and may declare, polling at one or more polling stations or election in the whole constituency, void." }

/-- Exact integer test for `womenVotes < 10% of totalVotesPolled` (`10 * womenVotes < totalVotes`). -/
def womenTurnoutBelowTenPercent (womenVotes totalVotes : Nat) : Bool :=
  decide (10 * womenVotes < totalVotes)

/-- **Exact Ratio Characterization of Section 9(1) Explanation:**
When `totalVotes = menVotes + womenVotes`, the `< 10%` void-poll presumption is avoided
if and only if `menVotes ≤ 9 * womenVotes` (women cast at least `1/9` as many votes as men). -/
theorem s9_women_turnout_safe_iff (menVotes womenVotes : Nat) :
    womenTurnoutBelowTenPercent womenVotes (menVotes + womenVotes) = false ↔
    menVotes ≤ 9 * womenVotes := by
  dsimp only [womenTurnoutBelowTenPercent]
  have h10 : 10 * womenVotes = 9 * womenVotes + womenVotes := by
    rw [Nat.succ_mul]
  constructor
  · intro hf
    by_cases hlt : 10 * womenVotes < menVotes + womenVotes
    · rw [decide_eq_true hlt] at hf; exact Bool.noConfusion hf
    · have hge : menVotes + womenVotes ≤ 10 * womenVotes := Nat.le_of_not_lt hlt
      rw [h10] at hge
      exact z_le_of_add_le_add_right hge
  · intro hle
    have hge : menVotes + womenVotes ≤ 10 * womenVotes := by
      rw [h10]; exact Nat.add_le_add_right hle womenVotes
    exact decide_eq_false (Nat.not_lt_of_ge hge)

/-! ## 2. Section 95(5) & (7) — Mandatory Recount & Consolidation Deadlines -/

def sec95Sub5Text : StatutoryText :=
  { act := "Elections Act, 2017 (XXXIII of 2017)"
    citation := "Section 95(5) (substituted by Act XLIV of 2023)"
    pdfFile := electionsPdf
    pdfPage := 57
    verbatim := "(5) Before commencement of the proceedings, the Returning Officer shall recount the ballot papers of one or more polling stations if a request or challenge in writing is made to that effect by a contesting candidate or his election agent and__ (a) the margin of victory between returned and runner up candidates is less than five percent of the total votes polled in the constituency or eight thousand votes in case of National Assembly constituency and four thousand votes in case of a Provincial Assembly constituency, as the case may be, whichever is less; or (b) the number of votes excluded from the count by the Presiding Officer are equal to or more than the margin of victory: Provided that the Returning Officer shall recount only once." }

def sec95Sub7ProvisoText : StatutoryText :=
  { act := "Elections Act, 2017 (XXXIII of 2017)"
    citation := "Section 95(7) Proviso"
    pdfFile := electionsPdf
    pdfPage := 57
    verbatim := "Provided that where the Returning Officer has recounted the votes under sub-section (5) or sub-section (6), the consolidation proceedings shall be completed within__ (a) seven days after the polling day in the case of elections to the National Assembly; and (b) five days after the polling day in the case of elections to a Provincial Assembly." }

inductive AssemblyKind where
  | nationalAssembly
  | provincialAssembly
  deriving DecidableEq, Repr

def recountFlatCap : AssemblyKind → Nat
  | .nationalAssembly   => 8000
  | .provincialAssembly => 4000

def recountConsolidationDays : AssemblyKind → Nat
  | .nationalAssembly   => 7
  | .provincialAssembly => 5

/-- Limb (a) of Section 95(5): margin is strictly less than BOTH `5% of totalPolled`
(`20 * margin < totalPolled`) AND the statutory flat cap (`8,000` NA / `4,000` PA). -/
def recountLimbA (a : AssemblyKind) (totalPolled margin : Nat) : Bool :=
  decide (20 * margin < totalPolled) && decide (margin < recountFlatCap a)

/-- Limb (b) of Section 95(5): votes excluded by the Presiding Officer are `≥ margin`. -/
def recountLimbB (margin excludedVotes : Nat) : Bool :=
  decide (margin ≤ excludedVotes)

/-- Full Section 95(5) mandatory recount trigger (assuming timely written request). -/
def mandatoryRecount (a : AssemblyKind) (totalPolled margin excludedVotes : Nat) : Bool :=
  recountLimbA a totalPolled margin || recountLimbB margin excludedVotes

/-- **Exact NA Recount Crossover at 160,000 Votes:**
In a National Assembly constituency, `5%` of `totalPolled` is `≤ 8,000` whenever
`totalPolled ≤ 160,000` (so the 5% cap binds), and `≥ 8,000` whenever
`totalPolled ≥ 160,000` (so the flat 8,000 cap binds). -/
theorem s95_na_crossover_at_160k (totalPolled margin : Nat) :
    (totalPolled ≤ 160000 → 20 * margin < totalPolled → margin < 8000) ∧
    (160000 ≤ totalPolled → margin < 8000 → 20 * margin < totalPolled) := by
  constructor
  · intro hT hlt
    have h1 : 20 * margin < 20 * 8000 :=
      Nat.lt_of_lt_of_le hlt (Nat.le_trans hT (by decide : 160000 ≤ 20 * 8000))
    by_cases hm : margin < 8000
    · exact hm
    · have hge : 20 * 8000 ≤ 20 * margin := Nat.mul_le_mul_left 20 (Nat.le_of_not_lt hm)
      exact absurd h1 (Nat.not_lt_of_ge hge)
  · intro hT hm
    have h1 : 20 * margin < 20 * 8000 := by
      have hsucc : margin + 1 ≤ 8000 := hm
      have hmul : 20 * (margin + 1) ≤ 20 * 8000 := Nat.mul_le_mul_left 20 hsucc
      rw [Nat.mul_add, Nat.mul_one] at hmul
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 20)) hmul
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (by decide : 20 * 8000 ≤ 160000) hT)

/-- **Exact PA Recount Crossover at 80,000 Votes:**
In a Provincial Assembly constituency, the exact crossover between 5% and 4,000 votes
is `totalPolled = 80,000`. -/
theorem s95_pa_crossover_at_80k (totalPolled margin : Nat) :
    (totalPolled ≤ 80000 → 20 * margin < totalPolled → margin < 4000) ∧
    (80000 ≤ totalPolled → margin < 4000 → 20 * margin < totalPolled) := by
  constructor
  · intro hT hlt
    have h1 : 20 * margin < 20 * 4000 :=
      Nat.lt_of_lt_of_le hlt (Nat.le_trans hT (by decide : 80000 ≤ 20 * 4000))
    by_cases hm : margin < 4000
    · exact hm
    · have hge : 20 * 4000 ≤ 20 * margin := Nat.mul_le_mul_left 20 (Nat.le_of_not_lt hm)
      exact absurd h1 (Nat.not_lt_of_ge hge)
  · intro hT hm
    have h1 : 20 * margin < 20 * 4000 := by
      have hsucc : margin + 1 ≤ 4000 := hm
      have hmul : 20 * (margin + 1) ≤ 20 * 4000 := Nat.mul_le_mul_left 20 hsucc
      rw [Nat.mul_add, Nat.mul_one] at hmul
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 20)) hmul
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (by decide : 20 * 4000 ≤ 80000) hT)

/-- **Limb (b) Override:** Even if a victory margin far exceeds BOTH `5%` and `8,000`,
excluded ballots `≥ margin` STILL trigger a mandatory recount under Section 95(5)(b). -/
theorem s95_excluded_ballots_override (a : AssemblyKind) (totalPolled margin excluded : Nat)
    (hexc : margin ≤ excluded) :
    mandatoryRecount a totalPolled margin excluded = true := by
  dsimp only [mandatoryRecount, recountLimbB]
  rw [decide_eq_true hexc]
  cases recountLimbA a totalPolled margin <;> rfl

/-! ## 3. Section 97 — Equality of Votes (Split-Term vs. 60-Day Fresh Poll) -/

def sec97EqualityText : StatutoryText :=
  { act := "Elections Act, 2017 (XXXIII of 2017)"
    citation := "Section 97(1)–(2), (6)"
    pdfFile := electionsPdf
    pdfPage := 58
    verbatim := "97. Equality of votes.— (1) Where, after consolidation of the Results of the Count, there is equality of votes between two contesting candidates, the Returning Officer shall declare both the candidates as returned and each one of them shall be entitled to represent his constituency in the respective Assembly for half of its term of office. (2) The Returning Officer shall draw a lot in respect of the returned candidates referred to in subsection (1) to determine as to who shall serve as Member of the Assembly for the first half of its term of office and the name of the candidate, whose name is drawn in the lot, shall be notified as such in the official Gazette by the Commission." }

def sec97Sub6Text : StatutoryText :=
  { act := "Elections Act, 2017 (XXXIII of 2017)"
    citation := "Section 97(6)"
    pdfFile := electionsPdf
    pdfPage := 58
    verbatim := "(6) Where, on consolidation of results, there is equality of votes among more than two contesting candidates, the Commission shall issue fresh Election Programme for the constituency and determine the date of polling day which shall not be later than sixty days from the date of consolidation of results of the constituency." }

inductive TieResolution where
  | singleWinner
  | bothReturnedHalfTermByLot
  | freshPollWithinDays (maxDays : Nat)
  deriving DecidableEq, Repr

/-- Section 97 statutory resolution given the number of top-tied candidates (`≥ 1`). -/
def resolveTopTie (topTiedCandidates : Nat) : TieResolution :=
  if topTiedCandidates ≤ 1 then
    .singleWinner
  else if topTiedCandidates = 2 then
    .bothReturnedHalfTermByLot
  else
    .freshPollWithinDays 60

theorem s97_exact_two_way_tie_splits_term :
    resolveTopTie 2 = .bothReturnedHalfTermByLot := rfl

theorem s97_three_or_more_tie_requires_fresh_poll_60d (n : Nat) (hn : 3 ≤ n) :
    resolveTopTie n = .freshPollWithinDays 60 := by
  dsimp only [resolveTopTie]
  have h1 : ¬ n ≤ 1 := fun h => absurd (Nat.le_trans hn h) (by decide)
  have h2 : ¬ n = 2 := fun heq => by rw [heq] at hn; exact absurd hn (by decide)
  rw [if_neg h1, if_neg h2]

/-! ## 4. Section 107(2) — Senate Election Calendar Arithmetic -/

def sec107SenateCalendarText : StatutoryText :=
  { act := "Elections Act, 2017 (XXXIII of 2017)"
    citation := "Section 107(2)(a)–(h)"
    pdfFile := electionsPdf
    pdfPage := 63
    verbatim := "(a) the last date for making nominations, which shall be the second day after the publication of the notification or, if that day is a public holiday, the next succeeding day which is not a public holiday; (b) the last date for publication of the names of the nominated candidates, which shall be the day following the last date of filing of nomination papers; (c) the last date for the scrutiny of the nominations, which shall be the third day following the last date for making nominations or, if that day is a public holiday, the next succeeding day which is not a public holiday; (d) the last date for filing of appeals against acceptance or rejection of nominations, which shall be the second day following the last date for the scrutiny of nominations or, if that day is a public holiday, the next succeeding day which is not a public holiday; (e) the last date for decision of appeals, which shall be the second day following the last date for filing of appeals or, if that day is a public holiday, the next succeeding day which is not a public holiday; (f) the last date for publication of the revised list of candidates, which shall be the day following the last date for decision of appeals; (g) the last date for the withdrawal of candidature, which shall be the day following the last date of publication of revised list of candidates or, if that day is a public holiday, the next succeeding day which is not a public holiday; and (h) the date on which a poll shall, if necessary, be taken, which shall be a date not earlier than the seventh day after the publication of the revised list of candidates." }

/-- Non-holiday minimum day offsets (from notification = day 0) for each stage of a
Senate election under Section 107(2)(a)–(h). -/
structure SenateSchedule where
  nominations   : Nat := 2
  publishNames  : Nat := 2 + 1
  scrutiny      : Nat := 2 + 3
  appealsFiling : Nat := 2 + 3 + 2
  appealsDecide : Nat := 2 + 3 + 2 + 2
  revisedList   : Nat := 2 + 3 + 2 + 2 + 1
  withdrawal    : Nat := 2 + 3 + 2 + 2 + 1 + 1
  earliestPoll  : Nat := 2 + 3 + 2 + 2 + 1 + 7
  deriving DecidableEq, Repr

/-- **Section 107(2) Schedule Consistency & Minimum Duration:**
Every stage in the statutory Senate calendar strictly follows its statutory anchor,
and the earliest legally permissible polling day is **Day 17** after notification
(with any public holidays only shifting stages later). -/
theorem s107_senate_calendar_strict_order_and_min_17 :
    let s : SenateSchedule := {}
    s.nominations = 2 ∧
    s.publishNames = 3 ∧
    s.scrutiny = 5 ∧
    s.appealsFiling = 7 ∧
    s.appealsDecide = 9 ∧
    s.revisedList = 10 ∧
    s.withdrawal = 11 ∧
    s.earliestPoll = 17 ∧
    s.nominations < s.publishNames ∧
    s.publishNames < s.scrutiny ∧
    s.scrutiny < s.appealsFiling ∧
    s.appealsFiling < s.appealsDecide ∧
    s.appealsDecide < s.revisedList ∧
    s.revisedList < s.withdrawal ∧
    s.withdrawal < s.earliestPoll := by
  decide +kernel

/-! ## 5. Section 132(3)–(4) — Election Expense Ceilings & Voucher Threshold -/

def sec132ExpensesText : StatutoryText :=
  { act := "Elections Act, 2017 (XXXIII of 2017)"
    citation := "Section 132(3)–(4)"
    pdfFile := electionsPdf
    pdfPage := 72
    verbatim := "(3) The election expenses of a contesting candidate shall not exceed— (a) one million and five hundred thousand rupees for election to a seat in the Senate; (b) ten million rupees for election to a seat in the National Assembly; and (c) four million rupees for election to a seat in a Provincial Assembly. (4) A candidate shall, through bills, receipts and other documents, vouch for every payment made in respect of election expenses, except where the amount is less than one thousand rupees." }

inductive ElectionHouse where
  | senate
  | provincialAssembly
  | nationalAssembly
  deriving DecidableEq, Repr

def expenseCeilingRupees : ElectionHouse → Nat
  | .senate             => 1500000
  | .provincialAssembly => 4000000
  | .nationalAssembly   => 10000000

def requiresExpenseVoucher (paymentRupees : Nat) : Bool :=
  decide (1000 ≤ paymentRupees)

theorem s132_expense_ceiling_ordering :
    expenseCeilingRupees .senate < expenseCeilingRupees .provincialAssembly ∧
    expenseCeilingRupees .provincialAssembly < expenseCeilingRupees .nationalAssembly := by
  decide +kernel

theorem s132_voucher_boundary :
    requiresExpenseVoucher 999 = false ∧
    requiresExpenseVoucher 1000 = true := by
  decide +kernel

end Statutes.Elections
