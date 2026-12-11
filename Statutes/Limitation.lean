import Statutes.Source

/-! # Limitation Act, 1908 (Act IX of 1908)
Formalization of the core statutory limitation rules from the official Pakistan Code PDF:
1. Section 3 & Section 4 — Mandatory dismissal after expiry & court-closed extension
2. Section 6(1), Section 7 & Section 8 — Legal disability, joint plaintiffs, pre-emption exclusion,
   and the 3-year post-cessation cap (with 4 official statutory Illustrations verified: 6(a), 8(a)–(c))
3. Section 9 — Continuous running of time & debtor-administrator suspension proviso
4. Section 10 — Express trustees never barred by any length of time
5. Section 19 & Section 20 — Written acknowledgment / part-payment reset (and non-revival after expiry)

Every formalized rule sits beside its verbatim `StatutoryText`. All theorems are
kernel-checked with zero axioms. -/

namespace Statutes.Limitation

private def limitationPdf : String :=
  "pdfs/administrator3294e35255f255ea96b3356091fb4844-99f2a0fee4ac.pdf"

/-! ## Constructive zero-axiom `Nat.max` / `Nat.min` helpers -/

private theorem le_max_left (a b : Nat) : a ≤ max a b :=
  z_le_max_left a b

private theorem le_max_right (a b : Nat) : b ≤ max a b :=
  z_le_max_right a b

private theorem min_le_left (a b : Nat) : min a b ≤ a :=
  z_min_le_left a b

private theorem min_le_right (a b : Nat) : min a b ≤ b :=
  z_min_le_right a b

/-! ## 1. Section 6, Section 7 & Section 8 (Legal disability & 3-year cap) -/

def sec6DisabilityText : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "Section 6(1)"
    pdfFile := limitationPdf
    pdfPage := 5
    verbatim := "Where a person entitled to institute a suit or proceeding or make an application for the execution of a decree is, at the time from which the period of limitation is to be reckoned, a minor, or insane, or an idiot, he may institute the suit or proceeding or make the application within the same period after the disability has ceased, as would otherwise have been allowed from the time prescribed therefore in the third column of the first schedule or in section 48 of the Code of Civil Procedure, 1908 (Act V of 1908)." }

def sec7JointPlaintiffsText : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "Section 7"
    pdfFile := limitationPdf
    pdfPage := 6
    verbatim := "Where one of several persons jointly entitled to institute a suit or proceeding or make an application for the execution of a decree is under any such disability, and a discharge can be given without the concurrence of such person, time will run against them all: but, where no such discharge can be given, time will not run as against any of them until one of them becomes capable of giving such discharge without the concurrence of the others or until the disability has ceased." }

def sec8SpecialExceptionsText : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "Section 8"
    pdfFile := limitationPdf
    pdfPage := 6
    verbatim := "Nothing in section 6 or in section 7 applies to suits to enforce rights of pre-emption, or shall be deemed to extend, for more than three years from the cessation of the disability or the death of the person affected thereby, the period within which any suit must be instituted or application made." }

inductive SuitCategory where
  | ordinary
  | preemption
  | expressTrust
  deriving DecidableEq, Repr

structure DisabilityCase where
  category           : SuitCategory
  accrualYear        : Nat
  prescribedYears    : Nat
  disabledAtAccrual  : Bool
  dischargeableByCoPlaintiff : Bool
  cessationOrDeathYear : Nat
  deriving DecidableEq, Repr

/-- Closed-form statutory deadline (in years) combining Sections 6(1)/(3) (single disability
or non-disabled legal representative), 7, and 8:
- Pre-emption suits (`s. 8`) and joint claims where a co-plaintiff can give discharge
  without concurrence (`s. 7`) get only the ordinary deadline `accrual + prescribed`.
- Otherwise, a plaintiff under legal disability at accrual gets
  `max (accrual + prescribed) (cessation + min prescribed 3)`:
  disability can NEVER shorten the ordinary period, nor extend it beyond `min(prescribed, 3)`
  years after cessation or death. (Successive disabilities under s. 6(2) and a disabled
  legal representative under s. 6(4) shift the effective cessation year to when the later
  disability ceases.) -/
def disabilityDeadlineYears (c : DisabilityCase) : Nat :=
  let ordinary := c.accrualYear + c.prescribedYears
  match c.category with
  | .preemption => ordinary
  | .ordinary | .expressTrust =>
    if !c.disabledAtAccrual || c.dischargeableByCoPlaintiff then
      ordinary
    else
      max ordinary (c.cessationOrDeathYear + min c.prescribedYears 3)

/-- **Official Illustration 6(a):** Right to sue for boat hire (`3 years`) accrues during
minority; plaintiff attains majority `4 years` after accrual → deadline is `7` (`3 years`
from attaining majority). -/
theorem s6_illustration_a :
    disabilityDeadlineYears
      { category := .ordinary, accrualYear := 0, prescribedYears := 3,
        disabledAtAccrual := true, dischargeableByCoPlaintiff := false,
        cessationOrDeathYear := 4 } = 7 := by
  decide +kernel

/-- **Official Illustration 8(a):** Right to sue for a legacy (`12 years`) accrues during
minority; plaintiff attains majority `11 years` after accrual → `1 year` ordinary remaining,
extended by `2 years` to `14` (`3 years` from attaining majority). -/
theorem s8_illustration_a :
    disabilityDeadlineYears
      { category := .ordinary, accrualYear := 0, prescribedYears := 12,
        disabledAtAccrual := true, dischargeableByCoPlaintiff := false,
        cessationOrDeathYear := 11 } = 14 := by
  decide +kernel

/-- **Official Illustration 8(b):** Right to sue for an hereditary office (`12 years`)
accrues while insane; plaintiff recovers `6 years` after accrual → `6 years` remain under
ordinary law, NO extension (`deadline = 12`). -/
theorem s8_illustration_b :
    disabilityDeadlineYears
      { category := .ordinary, accrualYear := 0, prescribedYears := 12,
        disabledAtAccrual := true, dischargeableByCoPlaintiff := false,
        cessationOrDeathYear := 6 } = 12 := by
  decide +kernel

/-- **Official Illustration 8(c):** Right to sue as landlord (`12 years`) accrues to an
idiot who dies `3 years` after accrual → `9 years` remain under ordinary law (`deadline = 12`),
assuming the representative is not himself under disability under s. 6(4). -/
theorem s8_illustration_c :
    disabilityDeadlineYears
      { category := .ordinary, accrualYear := 0, prescribedYears := 12,
        disabledAtAccrual := true, dischargeableByCoPlaintiff := false,
        cessationOrDeathYear := 3 } = 12 := by
  decide +kernel

/-- **Universal Theorem (Never Shortens):** Sections 6–8 can NEVER shorten the ordinary
limitation period for any suit or disability history. -/
theorem disability_never_shortens (c : DisabilityCase) :
    c.accrualYear + c.prescribedYears ≤ disabilityDeadlineYears c := by
  dsimp only [disabilityDeadlineYears]
  cases c.category
  · by_cases h : !c.disabledAtAccrual || c.dischargeableByCoPlaintiff
    · rw [if_pos h]; exact Nat.le_refl _
    · rw [if_neg h]; exact le_max_left _ _
  · exact Nat.le_refl _
  · by_cases h : !c.disabledAtAccrual || c.dischargeableByCoPlaintiff
    · rw [if_pos h]; exact Nat.le_refl _
    · rw [if_neg h]; exact le_max_left _ _

/-- **Universal Theorem (Section 8 Three-Year Cap):** Whenever disability strictly extends
the ordinary deadline, the extended deadline is bounded by BOTH `cessation + 3` and
`cessation + prescribedYears`. -/
theorem s8_extension_capped_at_three_and_prescribed (c : DisabilityCase)
    (hext : c.accrualYear + c.prescribedYears < disabilityDeadlineYears c) :
    disabilityDeadlineYears c ≤ c.cessationOrDeathYear + 3 ∧
    disabilityDeadlineYears c ≤ c.cessationOrDeathYear + c.prescribedYears := by
  rcases c with ⟨cat, acc, per, dis, disch, cess⟩
  dsimp only [disabilityDeadlineYears] at hext ⊢
  cases cat
  · by_cases h : !dis || disch
    · rw [if_pos h] at hext
      exact absurd hext (Nat.lt_irrefl _)
    · rw [if_neg h] at hext ⊢
      rw [Nat.max_def] at hext ⊢
      by_cases hm : acc + per ≤ cess + min per 3
      · rw [if_pos hm]
        exact ⟨Nat.add_le_add_left (min_le_right per 3) _,
               Nat.add_le_add_left (min_le_left per 3) _⟩
      · rw [if_neg hm] at hext
        exact absurd hext (Nat.lt_irrefl _)
  · exact absurd hext (Nat.lt_irrefl _)
  · by_cases h : !dis || disch
    · rw [if_pos h] at hext
      exact absurd hext (Nat.lt_irrefl _)
    · rw [if_neg h] at hext ⊢
      rw [Nat.max_def] at hext ⊢
      by_cases hm : acc + per ≤ cess + min per 3
      · rw [if_pos hm]
        exact ⟨Nat.add_le_add_left (min_le_right per 3) _,
               Nat.add_le_add_left (min_le_left per 3) _⟩
      · rw [if_neg hm] at hext
        exact absurd hext (Nat.lt_irrefl _)

/-- **Section 8 Pre-emption Exclusion:** Pre-emption suits never receive any disability extension. -/
theorem s8_preemption_never_extended (c : DisabilityCase) (hp : c.category = .preemption) :
    disabilityDeadlineYears c = c.accrualYear + c.prescribedYears := by
  dsimp only [disabilityDeadlineYears]; rw [hp]

/-- **Section 7 Co-plaintiff Discharge:** When a co-plaintiff can give discharge without
concurrence, time runs against all jointly entitled plaintiffs regardless of disability. -/
theorem s7_dischargeable_runs_against_all (c : DisabilityCase)
    (hd : c.dischargeableByCoPlaintiff = true) :
    disabilityDeadlineYears c = c.accrualYear + c.prescribedYears := by
  dsimp only [disabilityDeadlineYears]
  rw [hd]
  cases c.category <;> cases c.disabledAtAccrual <;> rfl

/-! ## 2. Sections 3, 4, 9 & 10 (Dismissal, Court Closed, Administration Suspension, Express Trust) -/

def sec3DismissalText : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "Section 3"
    pdfFile := limitationPdf
    pdfPage := 4
    verbatim := "Subject to the provisions contained in sections 4 to 25 (inclusive), every suit institute, appeal preferred, and application made, after the period of limitation prescribed therefore by the first schedule shall be dismissed, although limitation has not been set up as a defence." }

def sec4CourtClosedText : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "Section 4"
    pdfFile := limitationPdf
    pdfPage := 4
    verbatim := "Where the period of limitation prescribed for any suit, appeal or application expires on a day when the Court is closed, the suit, appeal or application may be instituted, preferred or made on the day that the Court re-opens." }

def sec9ContinuousText : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "Section 9"
    pdfFile := limitationPdf
    pdfPage := 7
    verbatim := "Where once time has begun to run, no subsequent disability or inability to sue stops it : Provided that where letters of administration to the estate of a creditor have been granted to his debtor, the running of the time prescribed for a suit to recover the debt shall be suspended while the administration continues." }

def sec10ExpressTrustText : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "Section 10"
    pdfFile := limitationPdf
    pdfPage := 7
    verbatim := "Notwithstanding anything hereinbefore contained, no suit against a person in whom property has become vested in trust for any specific purpose, or against his legal representatives or assigns (not being assigns for valuable consideration), for the purpose of following in his or their hands such property or the proceeds thereof, or for an account of such property or proceeds shall be barred by any length of time." }

/-- Effective deadline (in days) incorporating Section 9's proviso: if letters of
administration to the creditor's estate are granted to the debtor BEFORE expiry
(`adminStartDay ≤ baseDeadlineDays`), running of time is suspended for `debtorAdminDays`;
post-expiry administration does not revive an already-barred debt. -/
def deadlineWithSec9 (baseDeadlineDays adminStartDay debtorAdminDays : Nat) (isDebtSuit : Bool) : Nat :=
  if isDebtSuit && decide (adminStartDay ≤ baseDeadlineDays) then
    baseDeadlineDays + debtorAdminDays
  else
    baseDeadlineDays

/-- Whether a suit filed on `filingDay` is timely under Sections 3, 4, and 10
(note: under s. 3, dismissal is mandatory after expiry even when `limitationPleaded = false`). -/
def isSuitTimely (cat : SuitCategory) (deadlineDay filingDay : Nat)
    (courtClosedOnExpiry : Bool) (reopenDay : Nat) (_limitationPleaded : Bool) : Bool :=
  match cat with
  | .expressTrust => true
  | .ordinary | .preemption =>
    if filingDay ≤ deadlineDay then
      true
    else
      courtClosedOnExpiry && decide (filingDay = reopenDay)

/-- **Section 3 Sua Sponte Dismissal:** Timeliness does not depend on whether the defendant
pleads limitation as a defence. -/
theorem s3_independent_of_defence (cat : SuitCategory) (d f r : Nat) (cl : Bool) :
    isSuitTimely cat d f cl r true = isSuitTimely cat d f cl r false := rfl

/-- **Section 10 Perpetual Trust Actionability:** A suit against an express trustee to
follow trust property or for an account is NEVER barred at any finite time `t`. -/
theorem s10_express_trust_never_barred (d t r : Nat) (cl pl : Bool) :
    isSuitTimely .expressTrust d t cl r pl = true := rfl

/-- **Section 4 Court-Closed Rule:** If the court is closed on the expiry day, filing on
the day the court re-opens is timely even though `reopenDay > deadlineDay`. -/
theorem s4_court_closed_reopen_timely (cat : SuitCategory) (d r : Nat) (pl : Bool) :
    isSuitTimely cat d r true r pl = true := by
  dsimp only [isSuitTimely]
  cases cat
  · by_cases h : r ≤ d
    · rw [if_pos h]
    · rw [if_neg h, decide_eq_true rfl]; rfl
  · by_cases h : r ≤ d
    · rw [if_pos h]
    · rw [if_neg h, decide_eq_true rfl]; rfl
  · rfl

/-! ## 3. Section 19 & Section 20 (Written Acknowledgment / Payment Reset) -/

def sec19AcknowledgmentText : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "Section 19(1)"
    pdfFile := limitationPdf
    pdfPage := 9
    verbatim := "Where, before the expiration of the period prescribed for a suit or application respect of any property or right, an acknowledgment of liability in respect of such property or right has been made in writing signed by the party against whom such property or right is claimed, or by some person through whom he derives title or liability, a fresh period of limitation shall be computed from the time which the acknowledgment was so signed." }

def sec20PaymentText : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "Section 20(1)"
    pdfFile := limitationPdf
    pdfPage := 10
    verbatim := "Where payment on account of a debt or of interest on a legacy is made before the expiration of the prescribed period by the person liable to pay the debt or legacy, or by his duly authorised agent, a fresh period of limitation shall be computed from the time when the payment was made: Provided that * * * an acknowledgment of the payment appears in the handwriting of, or in a writing signed by, the person making the payment." }

/-- Effect of a signed written acknowledgment (s. 19) or acknowledged part-payment (s. 20)
occurring at `ackTime`: if made before expiry (`ackTime ≤ currentDeadline`), a fresh
`prescribedPeriod` runs from `ackTime`; if made after expiry (`ackTime > currentDeadline`),
it does NOT revive the time-barred claim. -/
def deadlineAfterAckOrPayment (currentDeadline prescribedPeriod ackTime : Nat)
    (inWritingSigned : Bool) : Nat :=
  if inWritingSigned && decide (ackTime ≤ currentDeadline) then
    max currentDeadline (ackTime + prescribedPeriod)
  else
    currentDeadline

/-- **Section 19/20 Non-Revival Theorem:** A signed acknowledgment or payment made AFTER
the prescribed period has expired NEVER revives or extends the deadline. -/
theorem s19_late_ack_never_revives (d p t : Nat) (signed : Bool) (hlate : d < t) :
    deadlineAfterAckOrPayment d p t signed = d := by
  dsimp only [deadlineAfterAckOrPayment]
  have hnot : ¬ (t ≤ d) := Nat.not_le_of_gt hlate
  rw [decide_eq_false hnot]
  cases signed <;> rfl

/-- **Section 19/20 Fresh Period Theorem:** A timely signed acknowledgment/payment before
expiry yields a deadline at least `ackTime + prescribedPeriod` and never shorter than before. -/
theorem s19_timely_ack_grants_fresh_period (d p t : Nat) (htimely : t ≤ d) :
    t + p ≤ deadlineAfterAckOrPayment d p t true ∧
    d ≤ deadlineAfterAckOrPayment d p t true := by
  dsimp only [deadlineAfterAckOrPayment]
  rw [decide_eq_true htimely]
  exact ⟨le_max_right d (t + p), le_max_left d (t + p)⟩

end Statutes.Limitation
