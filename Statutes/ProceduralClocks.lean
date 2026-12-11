import Statutes.Source
import Statutes.Limitation
import Statutes.NegotiableAndRTI

/-! # Procedural clocks and time-computation rules
Four federal statutes, every number checked against the official primary-source PDF:

1. General Clauses Act, 1897 — s. 9 ("from" excludes / "to" includes) and s. 10 (court or office
   closed on the last day → next day afterwards on which it is open; not for Limitation Act
   matters), with the **three-way statutory holiday theorem** against Limitation Act s. 4
   (forward) and NIA s. 25 (backward).
2. Arbitration Act, 1940 — s. 8(2) (Court appointment after fifteen clear days), s. 9(b) (other
   party appointing its own arbitrator as sole arbitrator after fifteen clear days, subject to
   the Court's proviso power), s. 9 Explanation (one-month evidentiary threshold for neglect or
   refusal), First Schedule paras 2–5 (implied under s. 3 unless a different intention is
   expressed: umpire appointed within one month; award within four months; umpire enters upon
   expiry or written deadlock notice and awards within two months, both extendable by the Court).
3. Anti-Rape (Investigation and Trial) Act, 2021 — s. 16(1) (trial "preferably within four
   months"), s. 18(2)–(4) (record in three days, appeal within thirty days, appeal decided
   "preferably within six months"). The Act contains NO numeric investigation deadline
   (s. 9 prescribes none).
4. Domestic Violence (Prevention and Protection) Act, 2026 — s. 4 penalty band, s. 5(2)–(4)
   (first hearing within 7 days, show cause within 7 days, decision within 90 days),
   s. 12 breach penalty, s. 13 (appeals: 30 days / 60 days; 10 days). No numeric deadline is
   prescribed for interim orders (s. 7: "at any time and stage").

All hand-written theorems are kernel-checked with zero axioms. -/

namespace Statutes.ProceduralClocks

open Statutes.NegotiableAndRTI

private def gcaPdf : String :=
  "pdfs/administratore8a332cad1093952d0ecb86288b38c75-ded5b433181b.pdf"

private def arbPdf : String :=
  "pdfs/administrator0a802e3468735238090ceede22ccfd11-8a813506a0a5.pdf"

private def antiRapePdf : String :=
  "pdfs/administratordcbf53fa2d37ade990bcaa63630e66ff-686488eff203.pdf"

private def dvPdf : String :=
  "pdfs/administratorfd0bad6f790f8ac1f9d8579e7485cd82-2f4bbe454d62.pdf"

/-! ## A uniform representation of a statutory clock -/

inductive ClockUnit where
  | days
  | months
  deriving DecidableEq, Repr

/-- Statutory force of a printed period:
* `mandatory`: the text says "shall" / "within" (binding statutory limit, subject to any express
  judicial extension power);
* `directory`: the text says "preferably" (aspirational disposal target);
* `evidentiary`: noncompliance within the period "may constitute" a statutory trigger (e.g.,
  Arbitration Act s. 9 Explanation: neglect or refusal to act), not a preferred performance
  deadline. -/
inductive ClockForce where
  | mandatory
  | directory
  | evidentiary
  deriving DecidableEq, Repr

structure Clock where
  amount : Nat
  unit : ClockUnit
  force : ClockForce
  deriving DecidableEq, Repr

/-! ## 1. General Clauses Act, 1897 — ss. 9 and 10 -/

def gcaS9Text : StatutoryText :=
  { act := "General Clauses Act, 1897 (X of 1897)"
    citation := "Section 9(1)"
    pdfFile := gcaPdf
    pdfPage := 17
    verbatim := "In any Central Act or Regulation made after the commencement of this Act, it shall be sufficient, for the purpose of excluding the first in a series of days or any other period of time, to use the word “from”, and, for the purpose of including the last in a series of days or any other period of time, to use the word “to”." }

/-- Ordinal day `k` lies in the series "from `a` to `b`": `a` is excluded, `b` included. -/
def s9Includes (a b k : Nat) : Bool :=
  decide (a < k) && decide (k ≤ b)

/-- **s. 9:** the word "from" excludes the first day. -/
theorem s9_from_excludes_first (a b : Nat) : s9Includes a b a = false := by
  dsimp only [s9Includes]
  rw [decide_eq_false (Nat.lt_irrefl a)]
  rfl

/-- **s. 9:** the word "to" includes the last day (when the series is non-empty). -/
theorem s9_to_includes_last (a b : Nat) (h : a < b) : s9Includes a b b = true := by
  dsimp only [s9Includes]
  rw [decide_eq_true h, decide_eq_true (Nat.le_refl b)]
  rfl

/-- **s. 9 agrees with NIA s. 24:** "n days from `a`" are exactly the `n` days after `a`, up to
and including `a + n`; `a` is never counted and `a + n` is counted (for `n ≥ 1`). -/
theorem s9_from_to_period (a n : Nat) :
    (s24CountedDays a n).length = n ∧
    (∀ x, x ∈ s24CountedDays a n → s9Includes a (a + n) x = true) ∧
    (0 < n → s24DaysAfterOrd a n ∈ s24CountedDays a n) := by
  have ⟨h1, h2, h3⟩ := s24_excludes_anchor_day a n
  refine ⟨h1, ?_, h3⟩
  intro x hx
  have ⟨ha, hb⟩ := h2 x hx
  have hb' : x ≤ a + n := hb
  dsimp only [s9Includes]
  rw [decide_eq_true ha, decide_eq_true hb']
  rfl

def gcaS10Text : StatutoryText :=
  { act := "General Clauses Act, 1897 (X of 1897)"
    citation := "Section 10(1)"
    pdfFile := gcaPdf
    pdfPage := 18
    verbatim := "Where, by any Central Act or Regulation made after the commencement of this Act, any act or proceeding is directed or allowed to be done or taken in any Court or office on a certain day or within a prescribed period, then, if the Court or office is closed on that day or the last day of the prescribed period, the act or proceeding shall be considered as done or taken in due time if it is done or taken on the next day afterwards on which the Court or office is open:" }

def gcaS10ProvisoText : StatutoryText :=
  { act := "General Clauses Act, 1897 (X of 1897)"
    citation := "Section 10(1), proviso"
    pdfFile := gcaPdf
    pdfPage := 18
    verbatim := "Provided that nothing in this section shall apply to any act or proceeding to which the Limitation Act, 1908 (IX of 1908), applies." }

/-- s. 10: the first day on or after `d` on which the Court or office is open (`closed` is the
closure calendar). `fuel` bounds the number of candidate days searched; `none` = none found. -/
def gcaNextOpen (closed : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, d => match closed d with
    | true => gcaNextOpen closed f (d + 1)
    | false => some d

/-- s. 10 with its proviso: for an act or proceeding governed by the Limitation Act the General
Clauses Act gives no extension (the Limitation Act's own s. 4 governs instead). -/
def gcaS10Day (limitationGoverned : Bool) (closed : Nat → Bool) (fuel d : Nat) : Option Nat :=
  match limitationGoverned with
  | true => some d
  | false => gcaNextOpen closed fuel d

theorem gcaNextOpen_spec (closed : Nat → Bool) :
    ∀ (fuel d r : Nat), gcaNextOpen closed fuel d = some r →
      d ≤ r ∧ closed r = false ∧ ∀ k, d ≤ k → k < r → closed k = true := by
  intro fuel
  induction fuel with
  | zero => intro d r h; cases h
  | succ f ih =>
    intro d r h
    cases hd : closed d with
    | false =>
      have h' : some d = some r := by
        have e : gcaNextOpen closed (f + 1) d = some d := by
          dsimp only [gcaNextOpen]; rw [hd]
        rw [← e]; exact h
      cases h'
      refine ⟨Nat.le_refl d, hd, ?_⟩
      intro k hk1 hk2
      exact absurd (Nat.lt_of_le_of_lt hk1 hk2) (Nat.lt_irrefl d)
    | true =>
      have h' : gcaNextOpen closed f (d + 1) = some r := by
        have e : gcaNextOpen closed (f + 1) d = gcaNextOpen closed f (d + 1) := by
          dsimp only [gcaNextOpen]; rw [hd]
        rw [← e]; exact h
      have ⟨h1, h2, h3⟩ := ih (d + 1) r h'
      refine ⟨Nat.le_of_succ_le h1, h2, ?_⟩
      intro k hk1 hk2
      cases Nat.eq_or_lt_of_le hk1 with
      | inl heq => rw [← heq]; exact hd
      | inr hlt => exact h3 k hlt hk2

/-- **s. 10 moves strictly forward:** if the Court or office is closed on the last day, the act
is in time on a strictly LATER day, the very next open day. -/
theorem gca_s10_closed_moves_forward (closed : Nat → Bool) (d f r : Nat)
    (hd : closed d = true) (hr : gcaNextOpen closed f d = some r) :
    d < r ∧ closed r = false ∧ ∀ k, d ≤ k → k < r → closed k = true := by
  have ⟨h1, h2, h3⟩ := gcaNextOpen_spec closed f d r hr
  refine ⟨?_, h2, h3⟩
  cases Nat.eq_or_lt_of_le h1 with
  | inl heq =>
    rw [← heq, hd] at h2
    cases h2
  | inr hlt => exact hlt

/-- **s. 10 fixed point:** if the Court or office is open on the last day, nothing moves. -/
theorem gca_s10_open_unchanged (closed : Nat → Bool) (d f : Nat) (hd : closed d = false) :
    gcaNextOpen closed (f + 1) d = some d := by
  dsimp only [gcaNextOpen]; rw [hd]

/-- **s. 10 proviso:** for Limitation-Act matters the General Clauses Act never extends time. -/
theorem gca_s10_proviso_excludes_limitation (closed : Nat → Bool) (fuel d : Nat) :
    gcaS10Day true closed fuel d = some d := rfl

/-- General Clauses Act s. 10 and Limitation Act s. 4 compute the same day under the
shared-calendar assumption that both provisions are evaluated against the same court/office
closure calendar `closed` (in practice, court closure dates under Limitation Act s. 4 and
office closure dates under GCA s. 10 can differ). -/
theorem gca_s10_eq_limitation_s4 (closed : Nat → Bool) :
    ∀ (f d : Nat), gcaNextOpen closed f d = s4ReopenDay closed d f := by
  intro f
  induction f with
  | zero => intro d; rfl
  | succ f ih =>
    intro d
    cases hd : closed d with
    | false => dsimp only [gcaNextOpen, s4ReopenDay]; rw [hd]
    | true =>
      dsimp only [gcaNextOpen, s4ReopenDay]; rw [hd]
      exact ih (d + 1)

/-- **Three-way statutory holiday theorem.** On a critical day `m` that is a holiday / closure
(one shared calendar `cal`), if all three searches return a day:
* General Clauses Act s. 10 gives `c`, strictly AFTER `m`;
* Limitation Act s. 4 gives `b = c` — the General Clauses Act agrees with it exactly, and filing
  on that day is timely under `Statutes.Limitation.isSuitTimely`;
* NIA s. 25 gives `a`, strictly BEFORE `m` — the exact opposite direction: `a + 2 ≤ c`,
  `a ≠ c`. -/
theorem three_way_holiday (cal : Nat → Bool) (m f a b c : Nat) (pleaded : Bool)
    (hm : cal m = true)
    (ha : s25DueDay cal m = some a) (hb : s4ReopenDay cal m f = some b)
    (hc : gcaNextOpen cal f m = some c) :
    c = b ∧ m < c ∧ a < m ∧ a + 2 ≤ c ∧ a ≠ c ∧
    Statutes.Limitation.isSuitTimely .ordinary m c true c pleaded = true := by
  have hcb : c = b := by
    have e := gca_s10_eq_limitation_s4 cal f m
    rw [hc, hb] at e
    cases e
    rfl
  have ⟨h1, h2, h3, h4, h5, h6⟩ := public_holiday_inversion cal m f a b pleaded hm ha hb
  have hmc : m < c := by rw [hcb]; exact h2
  refine ⟨hcb, hmc, h1, ?_, ?_, ?_⟩
  · rw [hcb]; exact h3
  · rw [hcb]; exact h4
  · rw [hcb]; exact h5

/-- **Three-way agreement characterization:** Assuming one shared holiday/closure calendar `cal`
(in practice, court/office closure calendars under GCA s. 10 / Limitation Act s. 4 and public
holidays notified under NIA s. 25 may differ), General Clauses Act s. 10 and Limitation Act s. 4
(always equal on that calendar) coincide with NIA s. 25 exactly when the critical day is not a
holiday. -/
theorem three_way_agree_iff (cal : Nat → Bool) (m f a b c : Nat)
    (ha : s25DueDay cal m = some a) (hb : s4ReopenDay cal m f = some b)
    (hc : gcaNextOpen cal f m = some c) :
    c = b ∧ (a = c ↔ cal m = false) := by
  have hcb : c = b := by
    have e := gca_s10_eq_limitation_s4 cal f m
    rw [hc, hb] at e
    cases e
    rfl
  refine ⟨hcb, ?_⟩
  rw [hcb]
  exact public_holiday_rules_agree_iff cal m f a b ha hb

/-- Worked example: Independence Day 2025 (14 Aug). The General Clauses Act carries a deadline
of 14 Aug to Friday 15 Aug, while NIA s. 25 moves a maturity on 14 Aug back to 13 Aug. -/
theorem gca_independence_day_2025 :
    (match gcaNextOpen independenceDay2025Calendar 7 (toOrdinal ⟨2025, 8, 14⟩) with
      | none => none
      | some d => some (ofOrdinal d)) = some (⟨2025, 8, 15⟩ : Date) := by
  decide +kernel

/-! ## 2. Arbitration Act, 1940 — clocks -/

def arbS8_2Text : StatutoryText :=
  { act := "Arbitration Act, 1940 (X of 1940)"
    citation := "Section 8(2)"
    pdfFile := arbPdf
    pdfPage := 6
    verbatim := "If the appointment is not made within fifteen clear days after the service of the said notice, the Court may, on the application of the party who gave the notice and after giving the other parties an opportunity of being heard, appoint an arbitrator or arbitrators or umpire, as the case may be" }

def arbS9bText : StatutoryText :=
  { act := "Arbitration Act, 1940 (X of 1940)"
    citation := "Section 9(b) and proviso"
    pdfFile := arbPdf
    pdfPage := 6
    verbatim := "if one party fails to appoint an arbitrator, either originally or by way of substitution as aforesaid, for fifteen clear days after the service by the other party of a notice in writing to make the appointment, such other party having appointed his arbitrator before giving the notice, the party who has appointed an arbitrator may appoint that arbitrator to act as sole arbitrator in the reference, and his award shall be binding on both parties as if he had been appointed by consent: | Provided that the Court may set aside any appointment as sole arbitrator made under clause (b) and either, on sufficient cause being shown, allow further time to the defaulting party to appoint an arbitrator or pass such other order as it thinks fit." }

def arbS9ExplanationText : StatutoryText :=
  { act := "Arbitration Act, 1940 (X of 1940)"
    citation := "Section 9, Explanation"
    pdfFile := arbPdf
    pdfPage := 6
    verbatim := "The fact that an arbitrator or umpire, after a request by either party to enter on and proceed with the reference, does not within one month comply with the request may constitute a neglect or refusal to act within the meaning of section 8 and this section." }

def arbSchedule2Text : StatutoryText :=
  { act := "Arbitration Act, 1940 (X of 1940)"
    citation := "First Schedule, para 2"
    pdfFile := arbPdf
    pdfPage := 16
    verbatim := "If the reference is to an even number of arbitrators, the arbitrators shall appoint an umpire not later than one month from the latest date of their respective appointments." }

def arbSchedule3Text : StatutoryText :=
  { act := "Arbitration Act, 1940 (X of 1940)"
    citation := "First Schedule, para 3"
    pdfFile := arbPdf
    pdfPage := 16
    verbatim := "The arbitrators shall make their award within four months after entering on the reference or after having been called upon to act by notice in writing from any party to the arbitration agreement or within such extended time as the Court may allow." }

def arbSchedule4Text : StatutoryText :=
  { act := "Arbitration Act, 1940 (X of 1940)"
    citation := "First Schedule, para 4"
    pdfFile := arbPdf
    pdfPage := 16
    verbatim := "If the arbitrators have allowed their time to expire without making an award or have delivered to any party to the arbitration agreement or to the umpire a notice in writing stating that they cannot agree, the umpire shall forthwith enter on the reference in lieu of the arbitrators." }

def arbSchedule5Text : StatutoryText :=
  { act := "Arbitration Act, 1940 (X of 1940)"
    citation := "First Schedule, para 5"
    pdfFile := arbPdf
    pdfPage := 16
    verbatim := "The umpire shall make his award within two months of entering on the reference or within such extended time as the Court may allow." }

/-- Clear days required after service of written notice: under s. 8(2) before the Court may
appoint an arbitrator or umpire, and under s. 9(b) before the noticing party (having already
appointed its own arbitrator) may appoint that arbitrator as sole arbitrator. -/
def arbNoticeClearDays : Nat := 15

/-- Under s. 8(2), if no appointment is made after service of a s. 8(1) notice to concur, the
*Court* may appoint on `today` (on application and after hearing the other parties) only once
fifteen CLEAR days — excluding the day of service and the day of appointment — have elapsed
since `served`. -/
def arbCourtMayAppoint (served today : Nat) : Bool :=
  decide (served + arbNoticeClearDays < today)

/-- Under s. 9(b), where each party is to appoint one of two arbitrators and one party fails to
appoint for fifteen CLEAR days after written notice from the *other party* (who has already
appointed its arbitrator), that *other party* — not the Court — may appoint its own arbitrator
as sole arbitrator (subject to the Court's proviso power to set aside the sole-arbitrator
appointment and allow further time or pass such other order as it thinks fit). -/
def arbPartyMayAppointSole (served today : Nat) : Bool :=
  decide (served + arbNoticeClearDays < today)

def arbUmpireAppointClock : Clock := ⟨1, .months, .mandatory⟩
def arbArbitratorsAwardClock : Clock := ⟨4, .months, .mandatory⟩
def arbUmpireAwardClock : Clock := ⟨2, .months, .mandatory⟩

/-- s. 9 Explanation: an evidentiary threshold (`may constitute` neglect or refusal to act under
ss. 8 and 9 if an arbitrator or umpire does not comply within one month of a party's request),
not a preferred performance deadline. -/
def arbNeglectClock : Clock := ⟨1, .months, .evidentiary⟩

theorem arb_exact_numbers :
    arbNoticeClearDays = 15 ∧
    arbUmpireAppointClock = ⟨1, .months, .mandatory⟩ ∧
    arbArbitratorsAwardClock = ⟨4, .months, .mandatory⟩ ∧
    arbUmpireAwardClock = ⟨2, .months, .mandatory⟩ ∧
    arbNeglectClock = ⟨1, .months, .evidentiary⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **ss. 8(2) and 9(b) fifteen clear days:** on the 15th day after service neither the Court
(under s. 8(2)) nor the noticing party (appointing its own arbitrator as sole arbitrator under
s. 9(b), subject to the Court's proviso power to set aside or allow further time) may yet act;
the first day either power arises is the 16th (`served + 16`). -/
theorem arb_fifteen_clear_days (served : Nat) :
    arbCourtMayAppoint served (served + 15) = false ∧
    arbCourtMayAppoint served (served + 16) = true ∧
    arbPartyMayAppointSole served (served + 15) = false ∧
    arbPartyMayAppointSole served (served + 16) = true := by
  dsimp only [arbCourtMayAppoint, arbPartyMayAppointSole, arbNoticeClearDays]
  rw [decide_eq_false (Nat.lt_irrefl _), decide_eq_true (Nat.lt_succ_self _)]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Under s. 8(2), once the Court may appoint, it may on every later day too. -/
theorem arb_court_may_appoint_monotone (served t u : Nat) (h : t ≤ u)
    (ht : arbCourtMayAppoint served t = true) : arbCourtMayAppoint served u = true := by
  dsimp only [arbCourtMayAppoint] at ht ⊢
  have h1 := of_decide_eq_true ht
  exact decide_eq_true (Nat.lt_of_lt_of_le h1 h)

/-- Under First Schedule paras 3–5 (implied into an arbitration agreement under s. 3 unless the
parties express a different intention), assuming sequential expiry — i.e., the arbitrators' full
four-month period under para 3 expires before the umpire enters on the reference under para 4 —
the combined period is `4 + 2 = 6` months (each extendable by the Court). This sequential total
does not apply if the arbitrators deliver a written notice of disagreement earlier under para 4,
which allows the umpire to enter forthwith before the four months expire. -/
theorem arb_sequential_expiry_timeline_six_months :
    arbArbitratorsAwardClock.amount + arbUmpireAwardClock.amount = 6 := rfl

/-! ## 3. Anti-Rape (Investigation and Trial) Act, 2021 — clocks -/

def antiRapeS16Text : StatutoryText :=
  { act := "Anti-Rape (Investigation and Trial) Act, 2021 (Act XXX of 2021)"
    citation := "Section 16(1)"
    pdfFile := antiRapePdf
    pdfPage := 9
    verbatim := "The Court upon taking cognizance of a case, under this Act shall decide the case expeditiously, preferably within four months." }

def antiRapeS18_2Text : StatutoryText :=
  { act := "Anti-Rape (Investigation and Trial) Act, 2021 (Act XXX of 2021)"
    citation := "Section 18(2)"
    pdfFile := antiRapePdf
    pdfPage := 10
    verbatim := "the record of the trial shall be transmitted to the concerned High Court within three days of the decision." }

def antiRapeS18_3Text : StatutoryText :=
  { act := "Anti-Rape (Investigation and Trial) Act, 2021 (Act XXX of 2021)"
    citation := "Section 18(3)"
    pdfFile := antiRapePdf
    pdfPage := 10
    verbatim := "An appeal under sub-section (1) may be preferred within thirty days of the final judgment by the Special Court." }

def antiRapeS18_4Text : StatutoryText :=
  { act := "Anti-Rape (Investigation and Trial) Act, 2021 (Act XXX of 2021)"
    citation := "Section 18(4)"
    pdfFile := antiRapePdf
    pdfPage := 10
    verbatim := "An appeal preferred under sub-section (1) shall be decided by a division bench of the High Court, as soon as practicable, preferably within six months from its institution." }

def antiRapeTrialClock : Clock := ⟨4, .months, .directory⟩
def antiRapeRecordClock : Clock := ⟨3, .days, .mandatory⟩
def antiRapeAppealFilingClock : Clock := ⟨30, .days, .mandatory⟩
def antiRapeAppealDecisionClock : Clock := ⟨6, .months, .directory⟩

/-- Exact numbers (4 months trial, 3 days record, 30 days appeal, 6 months appeal decision);
the two court-disposal targets are directory ("preferably"), the two filing/transmission
clocks are mandatory. -/
theorem antiRape_exact_clocks :
    antiRapeTrialClock = ⟨4, .months, .directory⟩ ∧
    antiRapeRecordClock = ⟨3, .days, .mandatory⟩ ∧
    antiRapeAppealFilingClock = ⟨30, .days, .mandatory⟩ ∧
    antiRapeAppealDecisionClock = ⟨6, .months, .directory⟩ := ⟨rfl, rfl, rfl, rfl⟩

/-- Time to lodge an appeal under s. 18(3): filing is permitted on judgment day `judgmentDay`
itself (after pronouncement) through day `judgmentDay + 30` inclusive. GCA s. 9 excludes
`judgmentDay` from the 30-day count (making `judgmentDay + 30` the 30th day), rather than
prohibiting same-day filing. -/
def antiRapeAppealInTime (judgmentDay filingDay : Nat) : Bool :=
  decide (judgmentDay ≤ filingDay) &&
    decide (filingDay ≤ judgmentDay + antiRapeAppealFilingClock.amount)

/-- **s. 18(3) appeal window:** same-day filing on `j` (after pronouncement) and filing through
day `j + 30` are timely; filing before judgment day or on day `j + 31` is out of time. -/
theorem antiRape_appeal_window (j : Nat) :
    antiRapeAppealInTime j j = true ∧
    antiRapeAppealInTime j (j + 30) = true ∧
    antiRapeAppealInTime j (j + 31) = false ∧
    (∀ f, f < j → antiRapeAppealInTime j f = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [antiRapeAppealInTime, antiRapeAppealFilingClock]
    rw [decide_eq_true (Nat.le_refl j), decide_eq_true (Nat.le_add_right j 30)]
    rfl
  · dsimp only [antiRapeAppealInTime, antiRapeAppealFilingClock]
    rw [decide_eq_true (Nat.le_add_right j 30), decide_eq_true (Nat.le_refl (j + 30))]
    rfl
  · dsimp only [antiRapeAppealInTime, antiRapeAppealFilingClock]
    rw [decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self (j + 30)))]
    exact Bool.and_false _
  · intro f hf
    dsimp only [antiRapeAppealInTime]
    rw [decide_eq_false (Nat.not_le_of_gt hf)]
    rfl

/-! ## 4. Domestic Violence (Prevention and Protection) Act, 2026 — clocks -/

def dvS4OpeningText : StatutoryText :=
  { act := "Domestic Violence (Prevention and Protection) Act, 2026"
    citation := "Section 4(1) (opening)"
    pdfFile := dvPdf
    pdfPage := 5
    verbatim := "4. Punishment.―(1) If the offence does not fall under the Penal Code, the act of domestic violence shall be punishable with simple imprisonment of a maximum period of three years and not less" }

def dvS4Text : StatutoryText :=
  { act := "Domestic Violence (Prevention and Protection) Act, 2026"
    citation := "Section 4(1) (continuation)"
    pdfFile := dvPdf
    pdfPage := 6
    verbatim := "than six months depending on the gravity of the act of domestic violence committed, and a fine of one hundred-thousand Rupees and minimum of twenty-thousand Rupees shall also be paid as compensation to the aggrieved person." }

def dvS4DefaultText : StatutoryText :=
  { act := "Domestic Violence (Prevention and Protection) Act, 2026"
    citation := "Section 4(2)"
    pdfFile := dvPdf
    pdfPage := 6
    verbatim := "In default of payment of fine, the court may award simple imprisonment of three months." }

def dvS5_2Text : StatutoryText :=
  { act := "Domestic Violence (Prevention and Protection) Act, 2026"
    citation := "Section 5(2)"
    pdfFile := dvPdf
    pdfPage := 6
    verbatim := "The court shall fix the first date of hearing, which shall not exceed seven days from the date of the receipt of the petition by the court." }

def dvS5_3Text : StatutoryText :=
  { act := "Domestic Violence (Prevention and Protection) Act, 2026"
    citation := "Section 5(3)"
    pdfFile := dvPdf
    pdfPage := 6
    verbatim := "Upon receipt of the petition, the court shall, with or without issuing an interim order, issue a notice upon the person complained against and call upon him or her to show cause within seven days of receipt of notice" }

def dvS5_4Text : StatutoryText :=
  { act := "Domestic Violence (Prevention and Protection) Act, 2026"
    citation := "Section 5(4)"
    pdfFile := dvPdf
    pdfPage := 6
    verbatim := "The petition made under sub-section (1) shall be decided within a period of ninety days and any adjournment shall be granted for reasons to be recorded in writing by the Court." }

def dvS7Text : StatutoryText :=
  { act := "Domestic Violence (Prevention and Protection) Act, 2026"
    citation := "Section 7(1)"
    pdfFile := dvPdf
    pdfPage := 6
    verbatim := "In any proceeding under this Act, the court may pass such interim order at any time and stage of the petition as it deems just and proper." }

def dvS12Text : StatutoryText :=
  { act := "Domestic Violence (Prevention and Protection) Act, 2026"
    citation := "Section 12(1)"
    pdfFile := dvPdf
    pdfPage := 9
    verbatim := "A breach of protection order, or of the interim order or of the residence order, or of a custody order by the respondent shall be an offence and shall be punishable with imprisonment of one year and with fine of one hundred thousand Rupees which shall be paid to the aggrieved person." }

def dvS13_1Text : StatutoryText :=
  { act := "Domestic Violence (Prevention and Protection) Act, 2026"
    citation := "Section 13(1)"
    pdfFile := dvPdf
    pdfPage := 9
    verbatim := "Any person aggrieved by order of the court under section 12 may file an appeal to the court of sessions within thirty days of the passing of the order of sentence and the Court of sessions shall decide the appeal within sixty days." }

def dvS13_2Text : StatutoryText :=
  { act := "Domestic Violence (Prevention and Protection) Act, 2026"
    citation := "Section 13(2)"
    pdfFile := dvPdf
    pdfPage := 9
    verbatim := "Any person aggrieved by the final decision of the Court may, within ten days of the final Judgment or order of the Court prefer an appeal to the Court of sessions." }

def dvFirstHearingClock : Clock := ⟨7, .days, .mandatory⟩
def dvShowCauseClock : Clock := ⟨7, .days, .mandatory⟩
def dvDecisionClock : Clock := ⟨90, .days, .mandatory⟩
def dvSentenceAppealFilingClock : Clock := ⟨30, .days, .mandatory⟩
def dvSentenceAppealDecisionClock : Clock := ⟨60, .days, .mandatory⟩
def dvFinalOrderAppealClock : Clock := ⟨10, .days, .mandatory⟩

theorem dv_exact_clocks :
    dvFirstHearingClock = ⟨7, .days, .mandatory⟩ ∧
    dvShowCauseClock = ⟨7, .days, .mandatory⟩ ∧
    dvDecisionClock = ⟨90, .days, .mandatory⟩ ∧
    dvSentenceAppealFilingClock = ⟨30, .days, .mandatory⟩ ∧
    dvSentenceAppealDecisionClock = ⟨60, .days, .mandatory⟩ ∧
    dvFinalOrderAppealClock = ⟨10, .days, .mandatory⟩ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- s. 5(2): the first hearing falls on or after `receipt` and no later than `receipt + 7`
(dates strictly before receipt return `false`). -/
def dvFirstHearingOk (receipt hearing : Nat) : Bool :=
  decide (receipt ≤ hearing) && decide (hearing ≤ receipt + dvFirstHearingClock.amount)

/-- s. 5(4): the petition is decided on or after `receipt` and no later than `receipt + 90`
(dates strictly before receipt return `false`). Because s. 5(4) states "within a period of
ninety days" without expressly naming the starting event, measuring from petition receipt is a
contextual anchor read with s. 5(1)–(3). -/
def dvDecisionOk (receipt decision : Nat) : Bool :=
  decide (receipt ≤ decision) && decide (decision ≤ receipt + dvDecisionClock.amount)

theorem dv_first_hearing_boundary (r : Nat) :
    dvFirstHearingOk r r = true ∧
    dvFirstHearingOk r (r + 7) = true ∧
    dvFirstHearingOk r (r + 8) = false ∧
    (∀ h, h < r → dvFirstHearingOk r h = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [dvFirstHearingOk, dvFirstHearingClock]
    rw [decide_eq_true (Nat.le_refl r), decide_eq_true (Nat.le_add_right r 7)]
    rfl
  · dsimp only [dvFirstHearingOk, dvFirstHearingClock]
    rw [decide_eq_true (Nat.le_add_right r 7), decide_eq_true (Nat.le_refl (r + 7))]
    rfl
  · dsimp only [dvFirstHearingOk, dvFirstHearingClock]
    rw [decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self (r + 7)))]
    exact Bool.and_false _
  · intro h hh
    dsimp only [dvFirstHearingOk]
    rw [decide_eq_false (Nat.not_le_of_gt hh)]
    rfl

theorem dv_decision_boundary (r : Nat) :
    dvDecisionOk r r = true ∧
    dvDecisionOk r (r + 90) = true ∧
    dvDecisionOk r (r + 91) = false ∧
    (∀ d, d < r → dvDecisionOk r d = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [dvDecisionOk, dvDecisionClock]
    rw [decide_eq_true (Nat.le_refl r), decide_eq_true (Nat.le_add_right r 90)]
    rfl
  · dsimp only [dvDecisionOk, dvDecisionClock]
    rw [decide_eq_true (Nat.le_add_right r 90), decide_eq_true (Nat.le_refl (r + 90))]
    rfl
  · dsimp only [dvDecisionOk, dvDecisionClock]
    rw [decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self (r + 90)))]
    exact Bool.and_false _
  · intro d hd
    dsimp only [dvDecisionOk]
    rw [decide_eq_false (Nat.not_le_of_gt hd)]
    rfl

/-- Penalty band, s. 4 (where the offence does not fall under the Penal Code): simple
imprisonment between 6 months and 3 years (36 months); fine between Rs 20,000 and Rs 100,000
payable as compensation; under s. 4(2) the 3-month simple imprisonment in default of payment of
fine is discretionary ("the court may award"). -/
def dvS4MinMonths : Nat := 6
def dvS4MaxMonths : Nat := 36
def dvS4MinFine : Nat := 20000
def dvS4MaxFine : Nat := 100000
def dvS4DefaultMonths : Nat := 3

/-- Section 12 breach penalty: one year of imprisonment and a fine of Rs 100,000. -/
def dvS12Months : Nat := 12
def dvS12Fine : Nat := 100000

theorem dv_penalty_band_exact :
    dvS4MinMonths = 6 ∧ dvS4MaxMonths = 36 ∧ dvS4MinFine = 20000 ∧
    dvS4MaxFine = 100000 ∧ dvS4DefaultMonths = 3 ∧ dvS12Months = 12 ∧ dvS12Fine = 100000 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The s. 4 band is non-empty and the s. 12 breach penalty lies inside the s. 4 band for
imprisonment, and at the s. 4 fine ceiling. -/
theorem dv_penalty_band_coherent :
    dvS4MinMonths ≤ dvS4MaxMonths ∧ dvS4MinFine ≤ dvS4MaxFine ∧
    dvS4MinMonths ≤ dvS12Months ∧ dvS12Months ≤ dvS4MaxMonths ∧ dvS12Fine = dvS4MaxFine := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩ <;> decide

/-- The DV Act's 90-day disposal rule is mandatory, whereas the Anti-Rape Act's four-month trial
target is only directory; and 90 days is shorter than any four calendar months (≥ 4 × 28 days). -/
theorem dv_decision_stricter_than_antirape_trial :
    dvDecisionClock.force = .mandatory ∧ antiRapeTrialClock.force = .directory ∧
    dvDecisionClock.amount < 4 * 28 := by
  refine ⟨rfl, rfl, ?_⟩
  decide

end Statutes.ProceduralClocks
