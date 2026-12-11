import Statutes.Source

/-! # Factory hours and holidays, parental leave, and wage payments

These rules model the cited editions of the official PDFs, not provincial successor
enactments or the contents of individual exemption orders. The Factories Act hours use
the applicable statutory day/week (including the special rules in ss. 35(3) and 46).
Working-time predicates take durations or times in minutes; years of age are completed years.
-/

namespace Statutes.LabourHoursAndLeave

private def factoriesPdf : String :=
  "pdfs/administratorf38efe0a6e760531f05b4a29ba4ba215-7a792a1890ba.pdf"

private def parentalPdf : String :=
  "pdfs/administrator52d428dc1de9385c0d68100d38b772c4-e466811b239d.pdf"

private def wagesPdf : String :=
  "pdfs/administrator8820e88efaf7eedabf5c1d8c73b3dee5-661e03021056.pdf"

/-! ## Factories Act, 1934 -/

def adultWeeklyHourCapText : StatutoryText :=
  { act := "Factories Act, 1934 (XXV of 1934)"
    citation := "Section 34"
    pdfFile := factoriesPdf
    pdfPage := 28
    verbatim := "No adult worker shall be allowed to work in a factory for more than forty-eight hours in any week, or, where the factory is a seasonal one, for more than fifty hours in any week : Provided that an adult worker in a * factory engaged in work which for technical reasons must be continuous throughout the day may work for fifty-six hours in any week." }

/-- The s. 34 cap before separate exemptions under ss. 43–44. The proviso applies to
work that must run continuously throughout the day for technical reasons. -/
def adultWeeklyHourCap (seasonal technicalContinuousWork : Bool) : Nat :=
  if technicalContinuousWork then 56 else if seasonal then 50 else 48

def adultDailyHourCapText : StatutoryText :=
  { act := "Factories Act, 1934 (XXV of 1934)"
    citation := "Section 36"
    pdfFile := factoriesPdf
    pdfPage := 29
    verbatim := "No adult worker shall be allowed to work in a factory for more than nine hours in any day : Provided that a male adult worker in a seasonal factory may work for ten hours in any day." }

/-- The s. 36 cap before any applicable exemption. Seasonal status alone is not enough. -/
def adultDailyHourCap (seasonal maleAdult : Bool) : Nat :=
  if seasonal && maleAdult then 10 else 9

theorem adult_weekly_caps :
    adultWeeklyHourCap false false = 48 ∧ adultWeeklyHourCap true false = 50 ∧
    ∀ seasonal, adultWeeklyHourCap seasonal true = 56 := by
  refine ⟨rfl, rfl, ?_⟩
  intro seasonal
  rfl

theorem adult_daily_caps :
    adultDailyHourCap false false = 9 ∧ adultDailyHourCap false true = 9 ∧
    adultDailyHourCap true false = 9 ∧ adultDailyHourCap true true = 10 := by
  decide +kernel

private def restSchedule (periodLimit minimumRest : Nat) (secondIntervalLimit : Option Nat) :
    Nat → Nat → List (Nat × Nat) → Bool
  | _, _, [] => true
  | worked, breaks, (work, followingRest) :: tail =>
    let total := worked + work
    decide (0 < work) && decide (work ≤ periodLimit) &&
      (tail.isEmpty || decide (0 < followingRest)) &&
      (decide (total ≤ periodLimit) || decide (1 ≤ breaks)) &&
      (match secondIntervalLimit with
        | none => true
        | some limit => decide (total ≤ limit) || decide (2 ≤ breaks)) &&
      restSchedule periodLimit minimumRest secondIntervalLimit total
        (if minimumRest ≤ followingRest then breaks + 1 else breaks) tail

def adultRestScheduleAllowedText : StatutoryText :=
  { act := "Factories Act, 1934 (XXV of 1934)"
    citation := "Section 37(a)–(b)"
    pdfFile := factoriesPdf
    pdfPage := 29
    verbatim := "(a) so that no period shall exceed six hours, and so that no worker shall work for more than six hours before he has had an interval for rest of at least one hour ; or (b) so that no period shall exceed five hours and so that no worker shall work for more than five hours before he has had an interval for rest of at least half an hours, or for more than eight and a half hours before he has had at least two such intervals." }

/-- Each pair is one actual uninterrupted work period and the following actual rest
interval, in order, both in minutes. Zero work is not a period. The whole schedule
must satisfy either (a) or (b); a rest after crossing a threshold cannot cure it. -/
def adultRestScheduleAllowed (periods : List (Nat × Nat)) : Bool :=
  restSchedule (6 * 60) 60 none 0 0 periods ||
    restSchedule (5 * 60) 30 (some (8 * 60 + 30)) 0 0 periods

theorem adult_rest_schedule_boundaries :
    adultRestScheduleAllowed [(360, 60), (180, 0)] = true ∧
    adultRestScheduleAllowed [(360, 59), (180, 0)] = false ∧
    adultRestScheduleAllowed [(300, 30), (210, 30), (30, 0)] = true ∧
    adultRestScheduleAllowed [(300, 30), (210, 29), (30, 0)] = false ∧
    adultRestScheduleAllowed [(300, 30), (210, 0)] = true ∧
    adultRestScheduleAllowed [(60, 60), (360, 0), (60, 0)] = false := by
  decide +kernel

def adultSpreadOverAllowedText : StatutoryText :=
  { act := "Factories Act, 1934 (XXV of 1934)"
    citation := "Section 38"
    pdfFile := factoriesPdf
    pdfPage := 29
    verbatim := "The periods of work of an adult worker in a factory shall be so arranged that alongwith his intervals for rest under section 37, they shall not spread over more than twelve hours in any day, save with the permission of the Provincial Government and subject to such conditions as it may impose, either generally or in the case of any particular factory." }

/-- Work plus rest in the daily spread; permission must cover the given schedule and
its imposed conditions must be met. -/
def adultSpreadOverAllowed (spreadMinutes : Nat) (coveredByPermission : Bool) : Bool :=
  decide (spreadMinutes ≤ 12 * 60) || coveredByPermission

theorem adult_spread_over_boundary :
    adultSpreadOverAllowed 720 false = true ∧ adultSpreadOverAllowed 721 false = false ∧
    adultSpreadOverAllowed 721 true = true := by
  decide +kernel

def overtimeEntitlementText : StatutoryText :=
  { act := "Factories Act, 1934 (XXV of 1934)"
    citation := "Section 47(1)(a)–(b)"
    pdfFile := factoriesPdf
    pdfPage := 33
    verbatim := "(a) in a non-seasonal factory works for more than nine hours in any day or for more than forty-eight hours in any week, or (b) in a seasonal factory works for more than nine hours in any day or for more than fifty hours in any week, ___ he shall be entitled in respect of the overtime worked to pay at the rate of twice his ordinary rate of pay." }

/-- Either threshold triggers entitlement. These are not the s. 34 or s. 36 work caps. -/
def overtimeEntitlement (seasonal : Bool) (dailyMinutes weeklyMinutes : Nat) : Bool :=
  decide (9 * 60 < dailyMinutes) ||
    decide ((if seasonal then 50 else 48) * 60 < weeklyMinutes)

def overtimePayRateText : StatutoryText :=
  { act := "Factories Act, 1934 (XXV of 1934)"
    citation := "Section 47(1), concluding words"
    pdfFile := factoriesPdf
    pdfPage := 33
    verbatim := "he shall be entitled in respect of the overtime worked to pay at the rate of twice his ordinary rate of pay." }

/-- The s. 47 rate on overtime worked. The input is the s. 47 Explanation ordinary rate
of pay (all contractual remuneration less the four listed exclusions), not basic pay as
such. -/
def overtimePayRate (ordinaryRate : Nat) : Nat := 2 * ordinaryRate

theorem overtime_thresholds_and_rate :
    overtimeEntitlement false 540 2880 = false ∧
    overtimeEntitlement false 540 2881 = true ∧
    overtimeEntitlement true 540 3000 = false ∧
    overtimeEntitlement true 540 3001 = true ∧
    overtimeEntitlement true 541 3000 = true ∧
    ∀ ordinaryRate, overtimePayRate ordinaryRate = 2 * ordinaryRate := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

def annualHolidaysChapterAppliesText : StatutoryText :=
  { act := "Factories Act, 1934 (XXV of 1934)"
    citation := "Section 49A(1)"
    pdfFile := factoriesPdf
    pdfPage := 34
    verbatim := "The provisions of this Chapter shall not apply to a seasonal factory." }

/-- The seasonal exclusion. An applicable s. 49G exemption is a separate question. -/
def annualHolidaysChapterApplies (seasonal : Bool) : Bool := !seasonal

def annualHolidayDaysText : StatutoryText :=
  { act := "Factories Act, 1934 (XXV of 1934)"
    citation := "Section 49B(1)"
    pdfFile := factoriesPdf
    pdfPage := 35
    verbatim := "Every worker who has completed a period of twelve months continuous service in a factory shall be allowed, during the subsequent period of twelve months, holidays for a period of * * * fourteen consecutive days, inclusive of the day or days, if any, on which he is entitled to a holiday under sub-section (1) of section 35." }

/-- The base number of consecutive days in the following twelve-month period, including
s. 35(1) weekly holidays. Input is credited continuous service, not months actually
worked without interruption. `none` means no base entitlement under this provision. -/
def annualHolidayDays (seasonal : Bool) (creditedContinuousMonths : Nat) : Option Nat :=
  if annualHolidaysChapterApplies seasonal && decide (12 ≤ creditedContinuousMonths)
    then some 14 else none

def annualHolidayCarryForwardText : StatutoryText :=
  { act := "Factories Act, 1934 (XXV of 1934)"
    citation := "Section 49B(2)"
    pdfFile := factoriesPdf
    pdfPage := 35
    verbatim := "If a worker fails in any one such period of twelve months to take the whole of the holidays allowed to him under sub-section (1), any holidays not taken by him shall be added to the holidays to be allowed to him under sub-section (1) in the succeeding period of twelve months, so however that the total number of days holidays which may be carried forward to a succeeding period shall not exceed * * * fourteen." }

def annualHolidayCarryForward (unusedDays : Nat) : Nat := min unusedDays 14

def annualHolidayServiceContinuityText : StatutoryText :=
  { act := "Factories Act, 1934 (XXV of 1934)"
    citation := "Section 49B, Explanation"
    pdfFile := factoriesPdf
    pdfPage := 35
    verbatim := "A worker shall be deemed to have completed a period of twelve months continuous service in a factory notwithstanding any interruption in service during those twelve months brought about by sickness, accident or authorised leave not exceeding ninety days in the aggregate for all three, or by a lock-out, or by a strike which is not an illegal strike, or by intermittent periods of involuntary unemployment not exceeding thirty days in the aggregate ; and authorised leave shall be deemed not to include any weekly holiday allowed under section 35 which occurs at beginning or end of an interruption brought about by the leave." }

/-- Whether interruptions leave the requisite period continuous. The combined leave
count excludes the specified boundary weekly holidays. Lock-outs and lawful strikes
are neither counted in these two aggregates nor classified as unprotected. -/
def annualHolidayServiceContinuity (sicknessAccidentAndAuthorizedLeaveDays
    intermittentInvoluntaryUnemploymentDays : Nat) (hasUnprotectedInterruption : Bool) : Bool :=
  decide (sicknessAccidentAndAuthorizedLeaveDays ≤ 90) &&
    decide (intermittentInvoluntaryUnemploymentDays ≤ 30) && !hasUnprotectedInterruption

theorem annual_holiday_boundaries :
    annualHolidayDays false 11 = none ∧ annualHolidayDays false 12 = some 14 ∧
    annualHolidayDays true 12 = none ∧ annualHolidayCarryForward 15 = 14 ∧
    annualHolidayServiceContinuity 90 30 false = true ∧
    annualHolidayServiceContinuity 91 30 false = false ∧
    annualHolidayServiceContinuity 90 31 false = false := by
  decide +kernel

theorem annual_holiday_carry_forward_cap (unusedDays : Nat) :
    annualHolidayCarryForward unusedDays ≤ 14 :=
  z_min_le_right unusedDays 14

inductive FactoryAgeClass where
  | child
  | adolescent
  | adult
  deriving DecidableEq, Repr

def factoryAgeClassText : StatutoryText :=
  { act := "Factories Act, 1934 (XXV of 1934)"
    citation := "Section 2(a)–(c)"
    pdfFile := factoriesPdf
    pdfPage := 6
    verbatim := "(a) “adolescent” means a person who has completed his fifteenth but has not completed his seventeenth year ; (b) “adult” means a person who has completed his seventeenth year ; (c) “child” means a person who has not completed his fifteenth year ;" }

def factoryAgeClass (completedYears : Nat) : FactoryAgeClass :=
  if completedYears < 15 then .child else if completedYears < 17 then .adolescent else .adult

def meetsFactoryMinimumAgeText : StatutoryText :=
  { act := "Factories Act, 1934 (XXV of 1934)"
    citation := "Section 50"
    pdfFile := factoriesPdf
    pdfPage := 36
    verbatim := "No child who has not completed his fourteenth year shall be allowed to work in any factory." }

def meetsFactoryMinimumAge (completedYears : Nat) : Bool := decide (14 ≤ completedYears)

def factoryYouthCredentialsAllowedText : StatutoryText :=
  { act := "Factories Act, 1934 (XXV of 1934)"
    citation := "Section 51(a)–(b)"
    pdfFile := factoriesPdf
    pdfPage := 36
    verbatim := "No child who has completed his fourteenth year and no adolescent shall be allowed to work in any factory unless___ (a) a certificate of fitness granted to him under section 52 is in the custody of the manager of the factory, and (b) he carries while he is at work a token giving a reference to such certificate." }

/-- Age floor and youth credential requirements only. Other restrictions still apply. -/
def factoryYouthCredentialsAllowed (completedYears : Nat)
    (managerHoldsFitnessCertificate carriesMatchingToken : Bool) : Bool :=
  meetsFactoryMinimumAge completedYears &&
    (decide (17 ≤ completedYears) || (managerHoldsFitnessCertificate && carriesMatchingToken))

def adolescentDeemedAdultForChapterIVText : StatutoryText :=
  { act := "Factories Act, 1934 (XXV of 1934)"
    citation := "Section 53(1)"
    pdfFile := factoriesPdf
    pdfPage := 37
    verbatim := "An adolescent who has been granted a certificate of fitness to work in a factory as an adult, under clause (b) of sub-section (2) of section 52, and who, while at work in a factory, carries a token giving reference to the certificate, shall be deemed to be an adult for all the purposes of Chapter IV." }

/-- The adult classification applies only to Chapter IV. Without a token a certificate
holder is not deemed an adult, and s. 51 independently prohibits work. -/
def adolescentDeemedAdultForChapterIV (adultFitnessCertificate carriesMatchingToken : Bool) :
    Bool := adultFitnessCertificate && carriesMatchingToken

def adolescentDeemedChildText : StatutoryText :=
  { act := "Factories Act, 1934 (XXV of 1934)"
    citation := "Section 53(2)"
    pdfFile := factoriesPdf
    pdfPage := 37
    verbatim := "An adolescent who has not been granted a certificate of fitness work in a factory as an adult under sub-section (2) of section 52 shall, notwithstanding his age, be deemed to be a child for the purposes of this Act." }

def adolescentDeemedChild (adultFitnessCertificate : Bool) : Bool := !adultFitnessCertificate

def childDailyScheduleAllowedText : StatutoryText :=
  { act := "Factories Act, 1934 (XXV of 1934)"
    citation := "Section 54(1)–(2)"
    pdfFile := factoriesPdf
    pdfPage := 37
    verbatim := "No child shall be allowed to work in a factory for more than five hours in any day. (2) The hours of work of a child shall be so arranged that they shall not spread over more than seven-and-a-half hours in any day." }

/-- Includes adolescents deemed children under s. 53(2); separate from the time-of-day
rule, weekly holiday requirement, and same-day double-employment prohibition. -/
def childDailyScheduleAllowed (workMinutes spreadMinutes : Nat) : Bool :=
  decide (workMinutes ≤ 5 * 60) && decide (spreadMinutes ≤ 7 * 60 + 30)

def youthWorkWindowAllowedText : StatutoryText :=
  { act := "Factories Act, 1934 (XXV of 1934)"
    citation := "Section 54(3)"
    pdfFile := factoriesPdf
    pdfPage := 37
    verbatim := "No child or adolesent shall be allowed to work in a factory except between 6 A. M. and 7 P.M. : Provided that the Provincial Government may, by notification in the official Gazette, in respect of any class or classes of factories and for the whole year or any part of it, vary these limits to any span of thirteen hours between 5 A. M. and 7-30 P.M.." }

/-- Applies to both children and adolescents. Times are minutes after midnight. `some`
must be the actual alternative window notified in the Official Gazette for the given
factory class and time of year; the function also checks the statutory limits on it. -/
def youthWorkWindowAllowed (startMinute endMinute : Nat)
    (gazettedWindow : Option (Nat × Nat)) : Bool :=
  let (opens, closes) := gazettedWindow.getD (6 * 60, 19 * 60)
  decide (5 * 60 ≤ opens) && decide (closes = opens + 13 * 60) &&
    decide (closes ≤ 19 * 60 + 30) &&
    decide (opens ≤ startMinute) && decide (startMinute ≤ endMinute) &&
    decide (endMinute ≤ closes)

theorem factory_youth_age_boundaries :
    meetsFactoryMinimumAge 13 = false ∧ meetsFactoryMinimumAge 14 = true ∧
    factoryAgeClass 14 = .child ∧ factoryAgeClass 15 = .adolescent ∧
    factoryAgeClass 16 = .adolescent ∧ factoryAgeClass 17 = .adult ∧
    factoryYouthCredentialsAllowed 14 true false = false ∧
    factoryYouthCredentialsAllowed 14 true true = true ∧
    adolescentDeemedAdultForChapterIV true true = true ∧
    adolescentDeemedAdultForChapterIV true false = false ∧ adolescentDeemedChild false = true := by
  decide +kernel

theorem factory_youth_hours_boundaries :
    childDailyScheduleAllowed 300 450 = true ∧ childDailyScheduleAllowed 301 450 = false ∧
    childDailyScheduleAllowed 300 451 = false ∧
    youthWorkWindowAllowed 360 1140 none = true ∧
    youthWorkWindowAllowed 359 1140 none = false ∧
    youthWorkWindowAllowed 360 1141 none = false ∧
    youthWorkWindowAllowed 300 1080 (some (300, 1080)) = true ∧
    youthWorkWindowAllowed 390 1170 (some (390, 1170)) = true ∧
    youthWorkWindowAllowed 390 1170 (some (391, 1171)) = false := by
  decide +kernel

/-! ## Maternity and Paternity Leave Act, 2023 -/

def parentalLeaveActAppliesText : StatutoryText :=
  { act := "Maternity and Paternity Leave Act, 2023 (XXXI of 2023)"
    citation := "Section 1(2)"
    pdfFile := parentalPdf
    pdfPage := 2
    verbatim := "It shall apply to all public and private establishments under administrative control of the Federal Government wherever they may be." }

/-- Applies to public and private establishments alike under federal administrative control. -/
def parentalLeaveActApplies (underFederalAdministrativeControl : Bool) : Bool :=
  underFederalAdministrativeControl

/-- The latter two alternatives classify leave actually granted on those terms.
They do not assert an independent entitlement to a grant. -/
inductive ParentalLeaveBasis where
  | fullPayOutsideLeaveAccount (days : Nat)
  | withinDueAndAdmissibleLeaveAccount
  | extraordinaryWithoutPay
  deriving Repr

def maternityFullPayOutsideAccountDaysText : StatutoryText :=
  { act := "Maternity and Paternity Leave Act, 2023 (XXXI of 2023)"
    citation := "Section 3(1)–(2)"
    pdfFile := parentalPdf
    pdfPage := 3
    verbatim := "Maternity leave shall in the prescribed manner be granted on full pay outside the leave account to a female employee on her option to the extent of one hundred and eighty days on first birth, one hundred and twenty days on second birth and ninety days on third birth from the date of commencement thereof. (2) Such maternity leave may not be granted for more than three time in the entire service of the female employee except when such leave is granted within her leave account due and admissible to her or as an extra ordinary leave without pay." }

/-- Maximum days from commencement, for an otherwise covered female employee opting
in in the prescribed manner. Birth numbers are one-based; grants are counted over her
entire service. `none` rules out the full-pay outside-account entitlement only. -/
def maternityFullPayOutsideAccountDays (birthNumber priorOutsideAccountGrants : Nat) : Option Nat :=
  if priorOutsideAccountGrants < 3 then
    match birthNumber with
    | 1 => some 180
    | 2 => some 120
    | 3 => some 90
    | _ => none
  else none

def maternityLeaveWithinLimitsText : StatutoryText :=
  { act := "Maternity and Paternity Leave Act, 2023 (XXXI of 2023)"
    citation := "Section 3(2)"
    pdfFile := parentalPdf
    pdfPage := 3
    verbatim := "Such maternity leave may not be granted for more than three time in the entire service of the female employee except when such leave is granted within her leave account due and admissible to her or as an extra ordinary leave without pay." }

/-- The two exceptional bases do not carry the duration or frequency entitlement of
s. 3(1). Passing the s. 3 limit check does not itself grant either kind of leave. -/
def maternityLeaveWithinLimits (birthNumber priorOutsideAccountGrants : Nat) :
    ParentalLeaveBasis → Bool
  | .fullPayOutsideLeaveAccount days =>
    match maternityFullPayOutsideAccountDays birthNumber priorOutsideAccountGrants with
    | some limit => decide (days ≤ limit)
    | none => false
  | .withinDueAndAdmissibleLeaveAccount | .extraordinaryWithoutPay => true

def paternityFullPayOutsideAccountDaysText : StatutoryText :=
  { act := "Maternity and Paternity Leave Act, 2023 (XXXI of 2023)"
    citation := "Section 4(1)–(2)"
    pdfFile := parentalPdf
    pdfPage := 3
    verbatim := "A male employee expecting his wife to give birth to a child shall, at his option, be granted paternity leave on full pay not exceeding thirty days outside his leave account from the date of its commencement. (2) Such paternity leave may not be granted for more than three times in the entire service of the male employee except when such leave is granted within his leave account due and admissible to him or as an extra ordinary leave without pay." }

/-- Maximum days from commencement, for an otherwise covered male employee opting in
while expecting his wife to give birth. Grants are counted over his entire service. -/
def paternityFullPayOutsideAccountDays (priorOutsideAccountGrants : Nat) : Option Nat :=
  if priorOutsideAccountGrants < 3 then some 30 else none

def paternityLeaveWithinLimitsText : StatutoryText :=
  { act := "Maternity and Paternity Leave Act, 2023 (XXXI of 2023)"
    citation := "Section 4(2)"
    pdfFile := parentalPdf
    pdfPage := 3
    verbatim := "Such paternity leave may not be granted for more than three times in the entire service of the male employee except when such leave is granted within his leave account due and admissible to him or as an extra ordinary leave without pay." }

/-- Passing the s. 4 limit check does not itself grant due/admissible account leave
or extraordinary unpaid leave. -/
def paternityLeaveWithinLimits (priorOutsideAccountGrants : Nat) : ParentalLeaveBasis → Bool
  | .fullPayOutsideLeaveAccount days =>
    match paternityFullPayOutsideAccountDays priorOutsideAccountGrants with
    | some limit => decide (days ≤ limit)
    | none => false
  | .withinDueAndAdmissibleLeaveAccount | .extraordinaryWithoutPay => true

theorem maternity_leave_boundaries :
    maternityFullPayOutsideAccountDays 1 0 = some 180 ∧
    maternityFullPayOutsideAccountDays 2 1 = some 120 ∧
    maternityFullPayOutsideAccountDays 3 2 = some 90 ∧
    maternityFullPayOutsideAccountDays 4 2 = none ∧
    maternityFullPayOutsideAccountDays 3 3 = none ∧
    maternityLeaveWithinLimits 4 3 (.fullPayOutsideLeaveAccount 1) = false ∧
    maternityLeaveWithinLimits 4 3 .withinDueAndAdmissibleLeaveAccount = true ∧
    maternityLeaveWithinLimits 4 3 .extraordinaryWithoutPay = true := by
  decide +kernel

theorem paternity_leave_boundaries :
    paternityFullPayOutsideAccountDays 2 = some 30 ∧
    paternityFullPayOutsideAccountDays 3 = none ∧
    paternityLeaveWithinLimits 2 (.fullPayOutsideLeaveAccount 31) = false ∧
    paternityLeaveWithinLimits 3 (.fullPayOutsideLeaveAccount 1) = false ∧
    paternityLeaveWithinLimits 3 .withinDueAndAdmissibleLeaveAccount = true ∧
    paternityLeaveWithinLimits 3 .extraordinaryWithoutPay = true := by
  decide +kernel

def parentalLeavePenaltyCapsText : StatutoryText :=
  { act := "Maternity and Paternity Leave Act, 2023 (XXXI of 2023)"
    citation := "Section 5"
    pdfFile := parentalPdf
    pdfPage := 3
    verbatim := "A person who contravenes any provision of this Act shall be deemed to have committed an offence punishable with imprisonment of either description for a term which may extend to six months or a fine which may extend to one hundred thousand rupees or with both." }

/-- Maximum imprisonment in months, maximum fine in rupees. The Act allows either
kind of penalty or both; neither maximum is a mandatory sentence. -/
def parentalLeavePenaltyCaps : Nat × Nat := (6, 100000)

theorem parental_leave_penalty_caps :
    parentalLeavePenaltyCaps.1 = 6 ∧ parentalLeavePenaltyCaps.2 = 100000 :=
  ⟨rfl, rfl⟩

/-! ## Payment of Wages Act, 1936 -/

def wagePeriodAllowedText : StatutoryText :=
  { act := "Payment of Wages Act, 1936 (IV of 1936)"
    citation := "Section 4(2)"
    pdfFile := wagesPdf
    pdfPage := 6
    verbatim := "No wage-period shall exceed one month." }

/-- `hasRemainder` records any time beyond the completed calendar months. A month
is not replaced by a fixed day count. -/
def wagePeriodAllowed (completedCalendarMonths : Nat) (hasRemainder : Bool) : Bool :=
  decide (completedCalendarMonths < 1) ||
    (decide (completedCalendarMonths = 1) && !hasRemainder)

theorem wage_period_boundary :
    wagePeriodAllowed 0 true = true ∧ wagePeriodAllowed 1 false = true ∧
    wagePeriodAllowed 1 true = false ∧ wagePeriodAllowed 2 false = false := by
  decide +kernel

def regularWageDeadlineDaysText : StatutoryText :=
  { act := "Payment of Wages Act, 1936 (IV of 1936)"
    citation := "Section 5(1)(a)–(b)"
    pdfFile := wagesPdf
    pdfPage := 6
    verbatim := "(a) any railway, factory or industrial establishment upon or in which less than one thousand persons are employed, shall be paid before the expiry of the seventh day, (b) any other railway, factory or industrial establishment, shall be paid before the expiry of the tenth day, after the last day of the wage-period in respect of which the wages are payable." }

/-- The last permissible calendar day after the last day of the wage period, unless
an applicable s. 5(3) railway exemption provides otherwise. While s. 1(4) extends the
Payment of Wages Act to commercial establishments, s. 5(1)(a)–(b) literally names a
“railway, factory or industrial establishment”. -/
def regularWageDeadlineDays (personsEmployed : Nat) : Nat :=
  if personsEmployed < 1000 then 7 else 10

def regularWagePaydayAllowedText : StatutoryText :=
  { act := "Payment of Wages Act, 1936 (IV of 1936)"
    citation := "Section 5(4)"
    pdfFile := wagesPdf
    pdfPage := 6
    verbatim := "All payments of wages shall be made on a working-day." }

def regularWagePaydayAllowed (personsEmployed calendarDaysAfterPeriodEnd : Nat)
    (paymentOnWorkingDay : Bool) : Bool :=
  decide (calendarDaysAfterPeriodEnd ≤ regularWageDeadlineDays personsEmployed) &&
    paymentOnWorkingDay

def terminationWagePaydayAllowedText : StatutoryText :=
  { act := "Payment of Wages Act, 1936 (IV of 1936)"
    citation := "Section 5(2) and (4)"
    pdfFile := wagesPdf
    pdfPage := 6
    verbatim := "Where the employment of any person is terminated by or on behalf of the employer, the wages earned by him shall be paid before the expiry of the second working day from the day on which his employment is terminated. | All payments of wages shall be made on a working-day." }

/-- Special deadline only for termination by or on behalf of the employer, subject
to s. 5(3). Count working days after termination, not calendar days. -/
def terminationWagePaydayAllowed (workingDaysAfterTermination : Nat)
    (paymentOnWorkingDay : Bool) : Bool :=
  decide (workingDaysAfterTermination ≤ 2) && paymentOnWorkingDay

theorem wage_payment_deadline_boundaries :
    regularWagePaydayAllowed 999 7 true = true ∧ regularWagePaydayAllowed 999 8 true = false ∧
    regularWagePaydayAllowed 1000 10 true = true ∧
    regularWagePaydayAllowed 1000 11 true = false ∧
    regularWagePaydayAllowed 1000 10 false = false ∧
    terminationWagePaydayAllowed 2 true = true ∧ terminationWagePaydayAllowed 3 true = false ∧
    terminationWagePaydayAllowed 2 false = false := by
  decide +kernel

def permittedWageDeductionKindText : StatutoryText :=
  { act := "Payment of Wages Act, 1936 (IV of 1936)"
    citation := "Section 7(2)(a)–(k)"
    pdfFile := wagesPdf
    pdfPage := 7
    verbatim := "(a) fines ; (b) deductions for absence from duty ; (c) deductions for damage to or loss of goods expressly entrusted to the employed person for custody, or for loss of money for which he is required to account, where such damage or loss is directly attributable to his neglect or default ; (d) deductions for house-accommodation supplied by the employer ; | (e) deductions for such amenities and services supplied by the employer | Provincial Government may, by general or special order , authorise; | The word “services” in this sub-clause does not include the supply of tools and raw materials required for the purposes of employment. | (f) deductions for recovery of advances or for adjustment of over-payments of wages; (g) deductions of income-tax payable by the employed person; (h) deductions required to be made by order of a Court or other authority competent to make such order; (i) deductions for subscriptions to, and for repayment of advances from, any provident fund to which the Provident Funds Act, 1925 (XIX of 1925), applies or any recognised provident fund | or any provident fund approved in this behalf by the Provincial Government, during the continuance of such approval; | (j) deductions for payments to co-operative societies approved by the Provincial Government or to a scheme of insurance maintained by the Pakistan Post Office and (k) deductions, made with the written authorisation of the employed person, in furtherance of any War Savings Scheme, approved by the Provincial Government, for the purchase of securities of the Government of Pakistan, or the Government of the United Kingdom." }

/-- The closed classes in s. 7(2), not blanket permissions for instances of each class. -/
inductive PermittedWageDeductionKind where
  | fine
  | absence
  | entrustedGoodsDamageOrLossOrAccountableMoneyLoss
  | employerSuppliedHousing
  | authorizedAmenitiesOrServices
  | advanceRecoveryOrOverpaymentAdjustment
  | incomeTax
  | courtOrCompetentAuthorityOrder
  | qualifyingProvidentFund
  | approvedCooperativeOrPostOfficeInsurance
  | authorizedWarSavings
  deriving DecidableEq, Repr

def wageDeductionAllowedText : StatutoryText :=
  { act := "Payment of Wages Act, 1936 (IV of 1936)"
    citation := "Section 7(1) and (2), opening words"
    pdfFile := wagesPdf
    pdfPage := 6
    verbatim := "the wages of an employed person shall be paid to him without deductions of any kind except those authorised by or under this Act. | Every payment made by the employed person to the employer or his agent shall, for the purposes of this Act, be deemed to be a deduction from wages. | Deductions from the wages of an employed person shall be made only in accordance with the provisions of this Act, and may be of the following kinds only, namely" }

/-- A deduction must fall in a listed class and meet the applicable statutory conditions.
The same test applies to payments to the employer or its agent. This edition of s. 7
contains no percentage ceiling on aggregate deductions; particular categories are
subject to their own limits. -/
def wageDeductionAllowed (kind : Option PermittedWageDeductionKind)
    (meetsApplicableConditions : Bool) : Bool :=
  kind.isSome && meetsApplicableConditions

theorem wage_deduction_requires_listed_kind_and_conditions (kind : PermittedWageDeductionKind) :
    wageDeductionAllowed none true = false ∧
    wageDeductionAllowed (some kind) false = false ∧
    wageDeductionAllowed (some kind) true = true := ⟨rfl, rfl, rfl⟩

def wageFineAmountAllowedText : StatutoryText :=
  { act := "Payment of Wages Act, 1936 (IV of 1936)"
    citation := "Section 8(4)"
    pdfFile := wagesPdf
    pdfPage := 8
    verbatim := "The total amount of fine which may be imposed in any one wage period on any employed person shall not exceed an amount equal to half an anna in the rupee of the wages payable to him in respect of that wage-period." }

/-- Half an anna per rupee (16 annas per rupee) is exactly 1/32, or 3.125%.
The aggregate fine and the wages for the same wage period must use the same monetary
unit. Cross-multiplication avoids any rounded percentage or rounded currency value. -/
def wageFineAmountAllowed (aggregateFine wagesPayable : Nat) : Bool :=
  decide (aggregateFine * 32 ≤ wagesPayable)

def wageFineAgeAllowedText : StatutoryText :=
  { act := "Payment of Wages Act, 1936 (IV of 1936)"
    citation := "Section 8(5)"
    pdfFile := wagesPdf
    pdfPage := 8
    verbatim := "No fine shall be imposed on any employed person who is under the age of fifteen years." }

def wageFineAgeAllowed (completedYears : Nat) : Bool := decide (15 ≤ completedYears)

def wageFineRecoveryAllowedText : StatutoryText :=
  { act := "Payment of Wages Act, 1936 (IV of 1936)"
    citation := "Section 8(6)–(7)"
    pdfFile := wagesPdf
    pdfPage := 8
    verbatim := "No fine imposed on any employed person shall be recovered from him by installments or after the expiry of sixty days from the day on which it was imposed. (7) Every fine shall be deemed to have been imposed on the day of the act or omission in respect of which it was imposed." }

/-- Measure the recovery period from the act or omission, not from the later date
when the employer decides to impose the fine. This checks recovery, not the separate
notice, approval and opportunity-to-show-cause conditions under s. 8(1)–(3). -/
def wageFineRecoveryAllowed (daysAfterActOrOmission : Nat) (recoveredInInstallments : Bool) :
    Bool :=
  decide (daysAfterActOrOmission ≤ 60) && !recoveredInInstallments

theorem wage_fine_boundaries :
    wageFineAmountAllowed 3125 100000 = true ∧ wageFineAmountAllowed 3126 100000 = false ∧
    wageFineAgeAllowed 14 = false ∧ wageFineAgeAllowed 15 = true ∧
    wageFineRecoveryAllowed 60 false = true ∧ wageFineRecoveryAllowed 61 false = false ∧
    wageFineRecoveryAllowed 60 true = false := by
  decide +kernel

end Statutes.LabourHoursAndLeave
